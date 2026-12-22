//! Stack allocation via deterministic block-entry templates and edge fixups.
//!
//! - Each block `B` has a unique entry template `StackIn(B) = P(B) ++ T(B)`.
//!   - `P(B)` is a stack-resident parameter prefix:
//!     - function args for the entry block
//!     - non-spilled phi results for other blocks
//!   - `T(B)` is a transfer region: live-in, non-phi values in a chosen order.
//!     - `T(B)` is frozen from the first real predecessor stack, a chosen pending merge stack, or
//!       a deterministic fallback when the block must be emitted before any predecessor is planned.
//!   - How each block obtains its entry stack (opaque terminal chain / inherited single-pred /
//!     frozen merge / function entry) and the `Pending -> Frozen` freeze lifecycle live in one
//!     place: the block-entry state machine in `entry.rs` (`record_edge` + `resolve_entry`).
//! - For merge blocks, all incoming edges are normalized to the same `StackIn(B)` (often a no-op);
//!   spilled phi results are stored on the incoming edge instead of being carried in `P(B)`.
//! - Each edge fixup is a parallel copy. Storing a spilled phi result overwrites that phi's old
//!   value, which may be another source on the same edge, so the store waits until no pending read
//!   needs the old value. Stores waiting on a stack phi's read follow normalization, and copy
//!   cycles are broken one at a time by holding one old value on the stack, so the fixup's stack
//!   growth stays bounded however many phis it copies.
//! - When a value cannot be duplicated from within `DUP16` reach, it is added to `spill_set`
//!   and reloaded from memory; `spill_set` is discovered via a monotone fixed point. Only the
//!   spilled values the final plan reloads are stored and assigned a stack object.
//! - Scratch spill slots use block liveness plus phi-edge interference, because phi sources and
//!   results are simultaneous edge assignments even though normal liveness treats phi operands as
//!   predecessor-tail uses.
//! - Every stored, non-rematerialized spilled value gets its own stack object. Final spill words are
//!   shared only between objects whose emitted loads and stores never overlap
//!   (`isa::evm::machine::final_spills`).
//!
//! Notes specific to this codebase:
//! - Run `StackifyEdgeSplitter` before this allocator: it canonicalizes all-identical branches
//!   and establishes all split preconditions, splitting critical edges, duplicate-target edge
//!   slots, and every multiway edge whose target is already planned when the branch is reached
//!   (a self-loop or backedge, e.g. a multiway self-loop on the entry block). Splitting only
//!   critical edges is not enough.
//! - Internal calls rely on an implicit return address value on the EVM stack.
//!   The allocator models this as a special stack item barrier to avoid popping
//!   into the caller's preserved stack segment.

mod alloc;
mod block;
mod br_table;
mod builder;
mod driver;
mod entry;
mod planner;
mod rescue;
mod slots;
mod spill;
mod sym_stack;
mod templates;
mod terminal_chain;
mod trace;
mod uses;

pub(crate) use alloc::SpillStorage;
pub use alloc::StackifyAlloc;
pub(crate) use builder::{
    HOT_IMMEDIATE_SIZE_MIN_BLOCK_USES, HOT_IMMEDIATE_SIZE_MIN_MATERIALIZATION_BYTES,
};
pub use builder::{StackifyBuilder, StackifySearchProfile};
pub(crate) use planner::StackifySearchCache;
pub(crate) use sym_stack::StackItem;
pub(crate) use trace::StackifyTrace;

use builder::StackifyContext;

const DUP_MAX: usize = 16; // DUP16 duplicates stack[15]
const SWAP_DEPTH_MAX: usize = 16; // SWAP16 swaps stack[0] and stack[16]
const SWAP_WINDOW_MAX: usize = SWAP_DEPTH_MAX + 1; // reachable items (incl. top)
/// Maximum `SWAP*` chain length used to consume a last-use operand directly from the stack.
///
/// This is a purely local heuristic: we rotate a last-use value up (preserving the current
/// operand prefix order) so the instruction consumes it, avoiding a `DUP*` + later cleanup.
const CONSUME_LAST_USE_MAX_SWAPS: usize = 4;

#[cfg(test)]
mod tests {
    use super::StackifyBuilder;
    use crate::{
        analysis::func_behavior::analyze_module,
        domtree::DomTree,
        liveness::{InstLiveness, Liveness},
        stackalloc::{Action, Allocator, StackifyEdgeSplitter, canonicalize_value_alias},
    };
    use cranelift_entity::SecondaryMap;
    use sonatina_ir::{
        ValueId,
        cfg::ControlFlowGraph,
        inst::{control_flow, control_flow::BranchKind, evm},
    };
    use sonatina_parser::parse_module;
    use std::fmt::Write;

    #[test]
    fn scratch_spills_respect_scratch_live_values() {
        const SRC: &str = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/test_files/evm/spill.sntn"
        ));

        let parsed = parse_module(SRC).unwrap();
        let spill_func = parsed
            .debug
            .func_order
            .iter()
            .copied()
            .find(|&f| parsed.module.ctx.func_sig(f, |sig| sig.name() == "spill"))
            .expect("missing spill func");

        parsed.module.func_store.modify(spill_func, |function| {
            let mut cfg = ControlFlowGraph::new();
            cfg.compute(function);

            StackifyEdgeSplitter::run(function, &mut cfg);

            let mut liveness = Liveness::new();
            liveness.compute(function, &cfg);

            let mut dom = DomTree::new();
            dom.compute(&cfg);

            let mut inst_live = InstLiveness::new();
            inst_live.compute(function, &cfg, &liveness);
            let scratch_live_values = inst_live.call_live_values(function);
            assert!(
                !scratch_live_values.is_empty(),
                "expected some scratch-live values"
            );

            let alloc = StackifyBuilder::new(function, &cfg, &dom, &liveness, 16)
                .with_scratch_slots(vec![scratch_live_values.clone(); 2])
                .compute();

            for v in function.dfg.value_ids() {
                if alloc.scratch_slot(v).is_some() {
                    assert!(
                        !scratch_live_values.contains(v),
                        "scratch spill used for a scratch-live value"
                    );
                }
            }

            assert!(
                scratch_live_values
                    .iter()
                    .any(|v| alloc.spill_obj(v).is_some()),
                "expected at least one scratch-live value to spill to a stack object"
            );
        });
    }

    #[test]
    fn br_table_case_actions_are_stored_by_case_order_for_alias_scrutinees() {
        const SRC: &str = r#"
target = "evm-ethereum-osaka"

func public %dispatch(v0.i256) -> i32 {
block0:
    v1.i256 = add v0 0.i256;
    br_table v1 block3 (0.i256 block1) (11.i256 block2);

block1:
    return 100.i32;

block2:
    return 200.i32;

block3:
    return 300.i32;
}
"#;

        let parsed = parse_module(SRC).expect("module parses");
        let fref = parsed
            .module
            .funcs()
            .into_iter()
            .find(|&f| {
                parsed
                    .module
                    .ctx
                    .func_sig(f, |sig| sig.name() == "dispatch")
            })
            .expect("missing dispatch");

        parsed.module.func_store.view(fref, |function| {
            let mut cfg = ControlFlowGraph::new();
            cfg.compute(function);

            let mut dom = DomTree::new();
            dom.compute(&cfg);

            let term = function
                .layout
                .iter_all_insts()
                .find(|&inst| {
                    matches!(
                        function
                            .dfg
                            .branch_info(inst)
                            .map(|branch| branch.branch_kind()),
                        Some(BranchKind::BrTable(_))
                    )
                })
                .expect("missing br_table terminator");
            let scrutinee = *function
                .dfg
                .cast_br_table(term)
                .expect("br_table terminator should downcast")
                .scrutinee();
            let arg = function.arg_values[0];
            let mut value_aliases: SecondaryMap<ValueId, Option<ValueId>> = SecondaryMap::new();
            for value in function.dfg.value_ids() {
                value_aliases[value] = Some(value);
            }
            value_aliases[scrutinee] = Some(arg);

            let mut liveness = Liveness::new();
            liveness.compute_with_value_normalizer(function, &cfg, |v| {
                canonicalize_value_alias(&value_aliases, v)
            });

            let alloc = StackifyBuilder::new(function, &cfg, &dom, &liveness, 16)
                .with_value_aliases(&value_aliases)
                .compute();

            // The br_table terminator's accumulated pre-actions (dead-prefix cleanup,
            // reachability rescue, prologue injection) are read from `pre_actions[term]` like
            // every other instruction and are no longer hoisted into case 0. For this function
            // that set is empty; the stored case lists therefore hold only per-case compare
            // preparation, in IR case order.
            assert!(
                alloc.pre_actions[term].is_empty(),
                "br_table pre-actions are read from pre_inst, not hoisted into case 0"
            );
            assert_eq!(alloc.brtable_actions[term].len(), 2);

            let first = alloc.br_table_case(term, 0);
            let second = alloc.br_table_case(term, 1);
            // Case 0 is exactly its compare preparation (materializing the case scrutinee), with
            // no hoisted cleanup/rescue prefix in front of it.
            assert!(
                matches!(first.as_slice(), [Action::Push(_)]),
                "case 0 should hold only compare preparation, not a hoisted base-action prefix"
            );
            assert!(
                matches!(second.first(), Some(Action::Push(_))),
                "expected later br_table case to include compare preparation"
            );
        });
    }

    #[test]
    fn diamond_aligns_swapped_phis_above_an_unchanged_transfer() {
        let parsed = parse_module(
            r#"
target = "evm-ethereum-osaka"

func public %pair(v0.i256, v1.i256, v2.i256, v3.i1) -> i256 {
block0:
    br v3 block1 block2;
block1:
    jump block3;
block2:
    jump block3;
block3:
    v4.i256 = phi (v0 block1) (v2 block2);
    v5.i256 = phi (v2 block1) (v0 block2);
    v6.i256 = sub v4 v5;
    v7.i256 = add v6 v1;
    return v7;
}
"#,
        )
        .unwrap();
        let func = parsed.debug.func_order[0];
        parsed.module.func_store.view(func, |f| {
            let mut cfg = ControlFlowGraph::new();
            cfg.compute(f);
            let mut dom = DomTree::new();
            dom.compute(&cfg);
            let mut live = Liveness::new();
            live.compute(f, &cfg);
            let alloc = StackifyBuilder::new(f, &cfg, &dom, &live, 16).compute();
            let terms: Vec<_> = f
                .layout
                .iter_block()
                .map(|b| f.layout.last_inst_of(b).unwrap())
                .collect();
            let actions = |i: usize| alloc.pre_actions[terms[i]].as_slice();
            assert_eq!(actions(0), &[Action::StackSwap(1), Action::StackSwap(3)]);
            assert!(actions(1).is_empty());
            assert_eq!(actions(2), &[Action::StackSwap(1)]);
        });
    }

    #[test]
    fn entry_backedge_jump_emits_fixup_at_terminator() {
        const SRC: &str = r#"
target = "evm-ethereum-osaka"

func public %loop(v0.i256, v1.i256) -> i256 {
block0:
    v2.i1 = eq v0 0.i256;
    br v2 block2 block1;

block1:
    v3.i256 = add v0 1.i256;
    jump block0;

block2:
    return v0;
}
"#;

        let parsed = parse_module(SRC).expect("module parses");
        let fref = parsed
            .module
            .funcs()
            .into_iter()
            .find(|&f| parsed.module.ctx.func_sig(f, |sig| sig.name() == "loop"))
            .expect("missing loop");

        parsed.module.func_store.view(fref, |function| {
            let mut cfg = ControlFlowGraph::new();
            cfg.compute(function);

            let mut liveness = Liveness::new();
            liveness.compute(function, &cfg);

            let mut dom = DomTree::new();
            dom.compute(&cfg);

            let v1 = parsed.debug.value(fref, "v1").expect("v1 exists");
            let entry = cfg.entry().expect("entry block exists");
            let backedge_block = function
                .layout
                .iter_block()
                .find(|&block| block != entry)
                .expect("backedge block exists");
            let jump_inst = function
                .layout
                .last_inst_of(backedge_block)
                .expect("backedge terminator exists");

            let branch = function
                .dfg
                .branch_info(jump_inst)
                .expect("terminator is control flow");
            assert!(
                matches!(branch.branch_kind(), BranchKind::Jump(_)),
                "expected unconditional backedge"
            );

            let alloc = StackifyBuilder::new(function, &cfg, &dom, &liveness, 16).compute();

            assert!(
                alloc.pre_actions[jump_inst]
                    .iter()
                    .any(|action| matches!(action, Action::SpillLoad(..))),
                "expected backedge to entry to reload the dropped entry arg:\npre_actions={:?}",
                alloc.pre_actions[jump_inst]
            );
            assert!(
                alloc.spill_obj(v1).is_some(),
                "expected dropped entry arg to become spill-reloadable on the backedge"
            );
        });
    }

    #[test]
    fn loop_phi_survives_spilling_live_through_values() {
        // The outer counter is below 18 values needed after the inner loop.
        // Spilling those values brings the counter within DUP reach again.
        let mut src = String::from(
            r#"
target = "evm-ethereum-osaka"
func public %f() -> i32 {
block0:
    jump block1;
block1:
    v0.i32 = phi (1.i32 block0) (v40 block3);
"#,
        );
        for i in 1..=18 {
            writeln!(src, "v{i}.i32 = add 1.i32 {i}.i32;").unwrap();
        }
        src.push_str(
            r#"
    jump block2;
block2:
    v19.i32 = phi (0.i32 block1) (v20 block2);
    v42.i32 = add v1 v2;
    v43.i32 = add v3 v4;
    v44.i32 = add v5 v6;
    v45.i32 = add v42 v43;
    v46.i32 = add v44 v45;
    v47.i32 = add v0 v46;
    v20.i32 = add v19 1.i32;
    v21.i1 = eq v20 v47;
    br v21 block3 block2;
block3:
    v22.i32 = add v0 v1;
"#,
        );
        for i in 2..=18 {
            writeln!(src, "v{}.i32 = add v{} v{i};", i + 21, i + 20).unwrap();
        }
        src.push_str(
            r#"
    v40.i32 = add v0 1.i32;
    v41.i1 = eq v40 40.i32;
    br v41 block4 block1;
block4:
    return v39;
}"#,
        );
        let parsed = parse_module(&src).unwrap();
        let fref = parsed.module.funcs()[0];
        parsed.module.func_store.modify(fref, |function| {
            let mut cfg = ControlFlowGraph::new();
            cfg.compute(function);
            StackifyEdgeSplitter::run(function, &mut cfg);
            let mut liveness = Liveness::new();
            liveness.compute(function, &cfg);
            let mut dom = DomTree::new();
            dom.compute(&cfg);
            let alloc = StackifyBuilder::new(function, &cfg, &dom, &liveness, 16).compute();
            let phi = parsed.debug.value(fref, "v0").unwrap();
            assert!(alloc.spill_obj(phi).is_none());
        });
    }

    #[test]
    fn spilled_merge_phi_store_avoids_out_of_range_dup() {
        let mut src = String::from(
            r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1) -> i32 {
block0:
    br v0 block1 block2;

block1:
"#,
        );
        for i in 0..18 {
            let _ = writeln!(&mut src, "    v{}.i32 = add {i}.i32 1.i32;", i + 1);
        }
        src.push_str(
            r#"
    jump block3;

block2:
"#,
        );
        for i in 0..18 {
            let _ = writeln!(&mut src, "    v{}.i32 = add {}.i32 1.i32;", i + 19, 100 + i);
        }
        src.push_str(
            r#"
    jump block3;

block3:
"#,
        );
        for i in 0..18 {
            let _ = writeln!(
                &mut src,
                "    v{}.i32 = phi (v{} block1) (v{} block2);",
                i + 37,
                i + 1,
                i + 19
            );
        }
        src.push_str(
            r#"
    v55.i32 = add v54 1.i32;
"#,
        );
        for (idx, phi) in (37..54).enumerate() {
            let acc = 55 + idx;
            let next = acc + 1;
            let _ = writeln!(&mut src, "    v{next}.i32 = add v{acc} v{phi};");
        }
        src.push_str(
            r#"
    return v72;
}
"#,
        );

        let parsed = parse_module(&src).expect("module parses");
        let fref = parsed
            .module
            .funcs()
            .into_iter()
            .find(|&f| parsed.module.ctx.func_sig(f, |sig| sig.name() == "f"))
            .expect("missing f");

        parsed.module.func_store.modify(fref, |function| {
            let mut cfg = ControlFlowGraph::new();
            cfg.compute(function);

            StackifyEdgeSplitter::run(function, &mut cfg);

            let mut liveness = Liveness::new();
            liveness.compute(function, &cfg);

            let mut dom = DomTree::new();
            dom.compute(&cfg);

            let deep_phi = parsed.debug.value(fref, "v54").expect("v54 exists");
            let alloc = StackifyBuilder::new(function, &cfg, &dom, &liveness, 16).compute();

            assert!(
                alloc.spill_obj(deep_phi).is_some(),
                "expected deepest phi to spill so merge repair must store it"
            );
            assert!(
                alloc.pre_actions.values().any(|actions| {
                    actions
                        .iter()
                        .any(|action| matches!(action, Action::SpillStore(..)))
                }),
                "expected merge repair to emit at least one spill store"
            );
            assert!(
                alloc.pre_actions.values().all(|actions| {
                    actions
                        .iter()
                        .all(|action| !matches!(action, Action::StackDup(slot) if *slot >= super::DUP_MAX as u8))
                }),
                "unexpected out-of-range DUP in merge repair: {:?}",
                alloc.pre_actions
            );
        });
    }

    #[test]
    fn terminal_jump_chain_to_shared_revert_sink_skips_fixups() {
        const SRC: &str = r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1, v1.i256) {
block0:
    br v0 block1 block2;

block1:
    jump block3;

block2:
    jump block3;

block3:
    evm_revert 0.i256 0.i256;
}
"#;

        let parsed = parse_module(SRC).expect("module parses");
        let fref = parsed
            .module
            .funcs()
            .into_iter()
            .find(|&f| parsed.module.ctx.func_sig(f, |sig| sig.name() == "f"))
            .expect("missing f");

        parsed.module.func_store.view(fref, |function| {
            let mut cfg = ControlFlowGraph::new();
            cfg.compute(function);

            let mut liveness = Liveness::new();
            liveness.compute(function, &cfg);

            let mut dom = DomTree::new();
            dom.compute(&cfg);

            let sink = function
                .layout
                .iter_block()
                .find(|&block| {
                    function.layout.last_inst_of(block).is_some_and(|inst| {
                        function.dfg.downcast::<&evm::EvmRevert>(inst).is_some()
                    })
                })
                .expect("revert sink exists");
            let alloc = StackifyBuilder::new(function, &cfg, &dom, &liveness, 16).compute();

            for pred in cfg.preds_of(sink).copied() {
                let jump = function
                    .layout
                    .last_inst_of(pred)
                    .expect("pred terminator exists");
                let branch = function
                    .dfg
                    .branch_info(jump)
                    .expect("pred terminator is control flow");
                assert!(
                    matches!(branch.branch_kind(), BranchKind::Jump(_)),
                    "expected unconditional jump predecessor"
                );
                assert!(
                    alloc.pre_actions[jump].is_empty(),
                    "terminal jump chain should not normalize stack into revert sink: {:?}",
                    alloc.pre_actions[jump]
                );
            }
        });
    }

    #[test]
    fn terminal_jump_chain_to_noreturn_helper_sink_skips_fixups() {
        const SRC: &str = r#"
target = "evm-ethereum-osaka"

func private %halt() {
block0:
    evm_revert 0.i256 0.i256;
}

func public %f(v0.i1, v1.i256) {
block0:
    br v0 block1 block2;

block1:
    jump block3;

block2:
    jump block3;

block3:
    call %halt;
    unreachable;
}
"#;

        let parsed = parse_module(SRC).expect("module parses");
        analyze_module(&parsed.module);
        let fref = parsed
            .module
            .funcs()
            .into_iter()
            .find(|&f| parsed.module.ctx.func_sig(f, |sig| sig.name() == "f"))
            .expect("missing f");

        parsed.module.func_store.view(fref, |function| {
            let mut cfg = ControlFlowGraph::new();
            cfg.compute(function);

            let mut liveness = Liveness::new();
            liveness.compute(function, &cfg);

            let mut dom = DomTree::new();
            dom.compute(&cfg);

            let sink = function
                .layout
                .iter_block()
                .find(|&block| {
                    function.layout.last_inst_of(block).is_some_and(|inst| {
                        function.dfg.downcast::<&control_flow::Unreachable>(inst)
                        .is_some()
                    })
                })
                .expect("unreachable sink exists");
            let alloc = StackifyBuilder::new(function, &cfg, &dom, &liveness, 16).compute();

            for pred in cfg.preds_of(sink).copied() {
                let jump = function
                    .layout
                    .last_inst_of(pred)
                    .expect("pred terminator exists");
                let branch = function
                    .dfg
                    .branch_info(jump)
                    .expect("pred terminator is control flow");
                assert!(
                    matches!(branch.branch_kind(), BranchKind::Jump(_)),
                    "expected unconditional jump predecessor"
                );
                assert!(
                    alloc.pre_actions[jump].is_empty(),
                    "terminal jump chain should not normalize stack into noreturn helper sink: {:?}",
                    alloc.pre_actions[jump]
                );
            }
        });
    }

    #[test]
    fn terminal_branch_region_skips_fixups() {
        const SRC: &str = r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1, v1.i256) {
block0:
    br v0 block1 block2;

block1:
    jump block3;

block2:
    jump block3;

block3:
    v2.i1 = eq 0.i1 0.i1;
    br v2 block4 block5;

block4:
    evm_revert 0.i256 0.i256;

block5:
    evm_stop;
}
"#;

        let parsed = parse_module(SRC).expect("module parses");
        let fref = parsed
            .module
            .funcs()
            .into_iter()
            .find(|&f| parsed.module.ctx.func_sig(f, |sig| sig.name() == "f"))
            .expect("missing f");

        parsed.module.func_store.view(fref, |function| {
            let mut cfg = ControlFlowGraph::new();
            cfg.compute(function);

            let mut liveness = Liveness::new();
            liveness.compute(function, &cfg);

            let mut dom = DomTree::new();
            dom.compute(&cfg);

            let region = function
                .layout
                .iter_block()
                .find(|&block| {
                    function.layout.last_inst_of(block).is_some_and(|inst| {
                        function
                            .dfg
                            .branch_info(inst)
                            .is_some_and(|branch| matches!(branch.branch_kind(), BranchKind::Br(_)))
                    })
                })
                .expect("terminal branching region exists");
            let alloc = StackifyBuilder::new(function, &cfg, &dom, &liveness, 16).compute();

            for pred in cfg.preds_of(region).copied() {
                let jump = function
                    .layout
                    .last_inst_of(pred)
                    .expect("pred terminator exists");
                let branch = function
                    .dfg
                    .branch_info(jump)
                    .expect("pred terminator is control flow");
                assert!(
                    matches!(branch.branch_kind(), BranchKind::Jump(_)),
                    "expected unconditional jump predecessor"
                );
                assert!(
                    alloc.pre_actions[jump].is_empty(),
                    "terminal branching region should not normalize stack on incoming jumps: {:?}",
                    alloc.pre_actions[jump]
                );
            }
        });
    }

    #[test]
    fn shared_terminal_sink_with_live_in_still_repairs_edges() {
        const SRC: &str = r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1, v1.i256) {
block0:
    br v0 block1 block2;

block1:
    v2.i256 = add 1.i256 2.i256;
    jump block3;

block2:
    jump block3;

block3:
    v3.i256 = add v1 1.i256;
    evm_revert 0.i256 0.i256;
}
"#;

        let parsed = parse_module(SRC).expect("module parses");
        let fref = parsed
            .module
            .funcs()
            .into_iter()
            .find(|&f| parsed.module.ctx.func_sig(f, |sig| sig.name() == "f"))
            .expect("missing f");

        parsed.module.func_store.view(fref, |function| {
            let mut cfg = ControlFlowGraph::new();
            cfg.compute(function);

            let mut liveness = Liveness::new();
            liveness.compute(function, &cfg);

            let mut dom = DomTree::new();
            dom.compute(&cfg);

            let sink = function
                .layout
                .iter_block()
                .find(|&block| {
                    function.layout.last_inst_of(block).is_some_and(|inst| {
                        function.dfg.downcast::<&evm::EvmRevert>(inst).is_some()
                    })
                })
                .expect("revert sink exists");
            let alloc = StackifyBuilder::new(function, &cfg, &dom, &liveness, 16).compute();

            assert!(
                cfg.preds_of(sink).copied().any(|pred| {
                    let jump = function
                        .layout
                        .last_inst_of(pred)
                        .expect("pred terminator exists");
                    alloc.pre_actions[jump]
                        .iter()
                        .any(|action| matches!(action, Action::Pop))
                }),
                "expected sink with a live-in to keep edge-repair pops on incoming jumps: {:?}",
                alloc.pre_actions,
            );
        });
    }
}
