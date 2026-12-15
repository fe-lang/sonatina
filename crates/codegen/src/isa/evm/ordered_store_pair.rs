use std::sync::Arc;

use smallvec::smallvec;
use sonatina_ir::{
    BlockId, ControlFlowGraph, Function, InstId, Type, Value, ValueId,
    inst::{
        control_flow::{Br, Jump, Phi},
        data::Mstore,
        downcast,
    },
    isa::{Isa, evm::Evm},
    module::ModuleCtx,
};

use crate::{domtree::DomTree, liveness::Liveness};

use super::{
    ptr_escape::PtrEscapeSummaries,
    ptr_provenance::{ProvenanceInfo, compute_provenance},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct StorePairPlan {
    head: BlockId,
    arm_a: BlockId,
    arm_b: BlockId,
    join: BlockId,
    a_stores: [InstId; 2],
    b_stores: [InstId; 2],
    addrs: [ValueId; 2],
    values: [ValueId; 2],
}

#[derive(Clone, Copy)]
struct ArmStores {
    stores: [InstId; 2],
    addrs: [ValueId; 2],
    values: [ValueId; 2],
    join: BlockId,
}

/// Sinks a diamond whose two single-entry arms contain strictly a swapped pair
/// of typed `i256` `mstore` instructions to identical dominating addresses:
///
/// ```text
/// arm_a: mstore a0 v0 i256; mstore a1 v1 i256; jump join;
/// arm_b: mstore a0 v1 i256; mstore a1 v0 i256; jump join;
/// ```
///
/// into two leading phis and the same two `mstore`s in their original order at
/// the start of `join`, leaving `arm_a` and `arm_b` as empty phi-carrying jump
/// blocks. Store order is strictly preserved so overlapping writes (e.g.
/// offsets `40` and `58` before a 76-byte `keccak256`) keep exact semantics.
pub(crate) fn sink_ordered_store_pairs(
    function: &mut Function,
    module: &ModuleCtx,
    isa: &Evm,
    ptr_escape: &PtrEscapeSummaries,
    prefer_size: bool,
) -> bool {
    let Some(entry) = function.layout.entry_block() else {
        return false;
    };

    let mut cfg = ControlFlowGraph::default();
    cfg.compute(function);
    let mut domtree = DomTree::default();
    domtree.compute(&cfg);

    let mut candidates = Vec::new();
    for head in function.layout.iter_block() {
        if let Some(plan) = match_store_pair(function, &cfg, &domtree, isa, entry, head) {
            candidates.push(plan);
        }
    }
    if candidates.is_empty() {
        return false;
    }

    // In speed mode, avoid sinking when either stored scalar remains live at
    // `join`: introducing two swapped phis alongside a live-through copy adds
    // edge copies/shuffles that outweigh the small code-size saving.
    let liveness = if prefer_size {
        None
    } else {
        let mut live = Liveness::default();
        live.compute(function, &cfg);
        Some(live)
    };

    // Compute pointer provenance lazily only when at least one structural
    // candidate exists.
    let prov = compute_provenance(function, module, isa, ptr_escape);
    let plans: Vec<_> = candidates
        .into_iter()
        .filter(|plan| {
            values_have_safe_provenance(&prov, plan.values)
                && liveness
                    .as_ref()
                    .is_none_or(|live| !stored_values_live_at_join(function, live, *plan))
        })
        .collect();
    if plans.is_empty() {
        return false;
    }

    for plan in plans {
        apply_store_pair_plan(function, isa, plan);
    }
    true
}

fn stored_values_live_at_join(
    function: &Function,
    liveness: &Liveness,
    plan: StorePairPlan,
) -> bool {
    let live_in = liveness.block_live_ins(plan.join);
    let [v0, v1] = plan.values;
    plan.values.into_iter().any(|val| {
        if function.dfg.value_is_imm(val) || matches!(function.dfg.value(val), Value::Zero { .. }) {
            return false;
        }
        if live_in.contains(val) {
            return true;
        }
        for inst in function.layout.iter_inst(plan.join) {
            let Some(phi) = function.dfg.cast_phi(inst) else {
                break;
            };
            let matches_reused = phi_matches_pair(phi, plan.arm_a, v0, plan.arm_b, v1)
                || phi_matches_pair(phi, plan.arm_a, v1, plan.arm_b, v0);
            if !matches_reused
                && phi
                    .args()
                    .iter()
                    .any(|&(arg, pred)| arg == val && (pred == plan.arm_a || pred == plan.arm_b))
            {
                return true;
            }
        }
        false
    })
}

fn match_store_pair(
    function: &Function,
    cfg: &ControlFlowGraph,
    domtree: &DomTree,
    isa: &Evm,
    entry: BlockId,
    head: BlockId,
) -> Option<StorePairPlan> {
    if !domtree.is_reachable(head) {
        return None;
    }

    let is = isa.inst_set();
    let term = function.layout.last_inst_of(head)?;
    let br = downcast::<&Br>(is, function.dfg.inst(term))?;
    let arm_a = *br.nz_dest();
    let arm_b = *br.z_dest();

    if arm_a == arm_b
        || arm_a == head
        || arm_b == head
        || arm_a == entry
        || arm_b == entry
        || !function.layout.is_block_inserted(arm_a)
        || !function.layout.is_block_inserted(arm_b)
    {
        return None;
    }

    if !has_exact_single_pred(cfg, arm_a, head) || !has_exact_single_pred(cfg, arm_b, head) {
        return None;
    }

    let a = match_arm(function, isa, arm_a)?;
    let b = match_arm(function, isa, arm_b)?;
    let join = a.join;
    if b.join != join
        || join == head
        || join == arm_a
        || join == arm_b
        || join == entry
        || !function.layout.is_block_inserted(join)
    {
        return None;
    }

    if !has_exact_two_preds(cfg, join, arm_a, arm_b) {
        return None;
    }
    first_non_phi_in_block(function, join)?;

    // Never reorder stores or create address phis: corresponding positions must
    // use identical address ValueIds.
    if a.addrs != b.addrs {
        return None;
    }

    let [v0, v1] = a.values;
    if v0 == v1 || b.values != [v1, v0] {
        return None;
    }

    // All addresses and scalar values must dominate `head` (available before
    // the branch).
    if !value_dominates_block(function, domtree, a.addrs[0], head)
        || !value_dominates_block(function, domtree, a.addrs[1], head)
        || !value_dominates_block(function, domtree, v0, head)
        || !value_dominates_block(function, domtree, v1, head)
    {
        return None;
    }

    Some(StorePairPlan {
        head,
        arm_a,
        arm_b,
        join,
        a_stores: a.stores,
        b_stores: b.stores,
        addrs: a.addrs,
        values: [v0, v1],
    })
}

fn match_arm(function: &Function, isa: &Evm, block: BlockId) -> Option<ArmStores> {
    let is = isa.inst_set();
    let mut insts = function.layout.iter_inst(block);
    let inst0 = insts.next()?;
    let inst1 = insts.next()?;
    let inst2 = insts.next()?;
    if insts.next().is_some() {
        return None;
    }

    if !function.dfg.inst_results(inst0).is_empty() || !function.dfg.inst_results(inst1).is_empty()
    {
        return None;
    }

    let store0 = downcast::<&Mstore>(is, function.dfg.inst(inst0))?;
    let store1 = downcast::<&Mstore>(is, function.dfg.inst(inst1))?;
    let jump = downcast::<&Jump>(is, function.dfg.inst(inst2))?;

    if *store0.ty() != Type::I256 || *store1.ty() != Type::I256 {
        return None;
    }

    let v0 = *store0.value();
    let v1 = *store1.value();
    if function.dfg.value_ty(v0) != Type::I256 || function.dfg.value_ty(v1) != Type::I256 {
        return None;
    }

    Some(ArmStores {
        stores: [inst0, inst1],
        addrs: [*store0.addr(), *store1.addr()],
        values: [v0, v1],
        join: *jump.dest(),
    })
}

fn has_exact_single_pred(cfg: &ControlFlowGraph, block: BlockId, pred: BlockId) -> bool {
    cfg.pred_num_of(block) == 1 && cfg.preds_of(block).copied().next() == Some(pred)
}

fn has_exact_two_preds(
    cfg: &ControlFlowGraph,
    block: BlockId,
    pred_a: BlockId,
    pred_b: BlockId,
) -> bool {
    if cfg.pred_num_of(block) != 2 {
        return false;
    }
    let mut preds = cfg.preds_of(block).copied();
    match (preds.next(), preds.next(), preds.next()) {
        (Some(p0), Some(p1), None) => {
            (p0 == pred_a && p1 == pred_b) || (p0 == pred_b && p1 == pred_a)
        }
        _ => false,
    }
}

fn value_dominates_block(
    function: &Function,
    domtree: &DomTree,
    value: ValueId,
    block: BlockId,
) -> bool {
    match function.dfg.value(value) {
        Value::Inst { inst, .. } => {
            function.layout.is_inst_inserted(*inst)
                && domtree.dominates(function.layout.inst_block(*inst), block)
        }
        Value::Arg { .. } | Value::Immediate { .. } | Value::Global { .. } | Value::Zero { .. } => {
            true
        }
    }
}

fn values_have_safe_provenance(prov: &ProvenanceInfo, values: [ValueId; 2]) -> bool {
    values.into_iter().all(|value| prov.value[value].is_empty())
}

fn first_non_phi_in_block(function: &Function, block: BlockId) -> Option<InstId> {
    let mut inst = function.layout.first_inst_of(block);
    while let Some(inst_id) = inst {
        if !function.dfg.is_phi(inst_id) {
            return Some(inst_id);
        }
        inst = function.layout.next_inst_of(inst_id);
    }
    None
}

fn apply_store_pair_plan(function: &mut Function, isa: &Evm, plan: StorePairPlan) {
    let is = isa.inst_set();
    let anchor = first_non_phi_in_block(function, plan.join)
        .expect("matched join block must contain a non-phi instruction");

    let [v0, v1] = plan.values;
    let phi0 = find_or_insert_phi(
        function, isa, plan.join, anchor, plan.arm_a, v0, plan.arm_b, v1,
    );
    let phi1 = find_or_insert_phi(
        function, isa, plan.join, anchor, plan.arm_a, v1, plan.arm_b, v0,
    );

    let store0 = function
        .dfg
        .make_inst(Mstore::new(is, plan.addrs[0], phi0, Type::I256));
    function.layout.insert_inst_before(store0, anchor);
    merge_store_attribution(function, store0, plan.a_stores[0], plan.b_stores[0]);

    let store1 = function
        .dfg
        .make_inst(Mstore::new(is, plan.addrs[1], phi1, Type::I256));
    function.layout.insert_inst_before(store1, anchor);
    merge_store_attribution(function, store1, plan.a_stores[1], plan.b_stores[1]);

    let old_stores = [
        plan.a_stores[0],
        plan.a_stores[1],
        plan.b_stores[0],
        plan.b_stores[1],
    ];
    for inst in old_stores {
        function.layout.remove_inst(inst);
    }
    function.erase_insts(&old_stores);
}

#[allow(clippy::too_many_arguments)]
fn find_or_insert_phi(
    function: &mut Function,
    isa: &Evm,
    join: BlockId,
    anchor: InstId,
    arm_a: BlockId,
    val_a: ValueId,
    arm_b: BlockId,
    val_b: ValueId,
) -> ValueId {
    let mut inst = function.layout.first_inst_of(join);
    while let Some(inst_id) = inst {
        let Some(phi) = function.dfg.cast_phi(inst_id) else {
            break;
        };
        if let Some(res) = function.dfg.inst_result(inst_id)
            && function.dfg.value_ty(res) == Type::I256
            && phi_matches_pair(phi, arm_a, val_a, arm_b, val_b)
        {
            return res;
        }
        inst = function.layout.next_inst_of(inst_id);
    }

    let is = isa.inst_set();
    let phi_inst = function
        .dfg
        .make_inst(Phi::new(is, smallvec![(val_a, arm_a), (val_b, arm_b)]));
    function.layout.insert_inst_before(phi_inst, anchor);
    let phi_val = function.dfg.make_value(Value::Inst {
        inst: phi_inst,
        result_idx: 0,
        ty: Type::I256,
    });
    function.dfg.attach_result(phi_inst, phi_val);
    phi_val
}

fn phi_matches_pair(
    phi: &Phi,
    arm_a: BlockId,
    val_a: ValueId,
    arm_b: BlockId,
    val_b: ValueId,
) -> bool {
    match phi.args().as_slice() {
        [(v0, b0), (v1, b1)] => {
            (*b0 == arm_a && *v0 == val_a && *b1 == arm_b && *v1 == val_b)
                || (*b0 == arm_b && *v0 == val_b && *b1 == arm_a && *v1 == val_a)
        }
        _ => false,
    }
}

fn merge_store_attribution(function: &mut Function, dst: InstId, a: InstId, b: InstId) {
    if let (Some(oa), Some(ob)) = (
        function.inst_frontend_origin(a),
        function.inst_frontend_origin(b),
    ) && oa == ob
    {
        let origin = Arc::from(oa);
        function.set_inst_frontend_origin(dst, origin);
    }
    if let (Some(pa), Some(pb)) = (function.inst_provenance(a), function.inst_provenance(b))
        && pa == pb
    {
        let provenance = pa.to_owned();
        function.set_inst_provenance(dst, provenance);
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use sonatina_ir::{
        Module,
        inst::{data::Mstore, downcast},
        ir_writer::FuncWriter,
        isa::{Isa, evm::Evm},
        module::FuncRef,
    };
    use sonatina_parser::parse_module;
    use sonatina_verifier::{VerificationLevel, VerifierConfig, verify_module_or_panic};

    use super::sink_ordered_store_pairs;
    use crate::isa::evm::compute_ptr_escape_summaries;

    fn run_pass_on_func_with_mode(module: &Module, func: FuncRef, prefer_size: bool) -> bool {
        let config = VerifierConfig::for_level(VerificationLevel::Full);
        verify_module_or_panic(module, &config);

        let isa = Evm::new(module.ctx.triple);
        let funcs = module.funcs();
        let summaries = compute_ptr_escape_summaries(module, &funcs, &isa);
        let changed = module.func_store.modify(func, |function| {
            sink_ordered_store_pairs(function, &module.ctx, &isa, &summaries, prefer_size)
        });

        verify_module_or_panic(module, &config);
        changed
    }

    fn run_pass_on_func(module: &Module, func: FuncRef) -> bool {
        run_pass_on_func_with_mode(module, func, false)
    }

    fn dump_func(module: &Module, func: FuncRef) -> String {
        module.func_store.view(func, |function| {
            FuncWriter::new(func, function).dump_string()
        })
    }

    fn count_mstores(module: &Module, func: FuncRef) -> usize {
        let isa = Evm::new(module.ctx.triple);
        let is = isa.inst_set();
        module.func_store.view(func, |function| {
            function
                .layout
                .iter_all_insts()
                .filter(|&inst| downcast::<&Mstore>(is, function.dfg.inst(inst)).is_some())
                .count()
        })
    }

    fn count_phis_in_block(module: &Module, func: FuncRef, block_idx: usize) -> usize {
        module.func_store.view(func, |function| {
            let block = function.layout.iter_block().nth(block_idx).expect("block");
            function
                .layout
                .iter_inst(block)
                .filter(|&inst| function.dfg.is_phi(inst))
                .count()
        })
    }

    #[test]
    fn sinks_overlapping_word_store_pair_preserving_order_and_idempotence() {
        let source = r#"
target = "evm-ethereum-osaka"

func public %merkle_step(v0.i1, v1.i256, v2.i256, v3.i256) -> i256 {
block0:
    v4.i256 = add v3 40.i256;
    v5.i256 = add v3 58.i256;
    br v0 block1 block2;

block1:
    mstore v4 v1 i256;
    mstore v5 v2 i256;
    jump block3;

block2:
    mstore v4 v2 i256;
    mstore v5 v1 i256;
    jump block3;

block3:
    v6.i256 = evm_keccak256 v3 76.i256;
    return v6;
}
"#;
        let module = parse_module(source).expect("parse").module;
        let func = module.funcs()[0];

        assert!(run_pass_on_func(&module, func));
        assert_eq!(count_mstores(&module, func), 2);
        assert_eq!(count_phis_in_block(&module, func, 3), 2);

        let after = dump_func(&module, func);
        // Verify exact store order in block3: v4 before v5, both before keccak256.
        let join_section = after.split("block3:").nth(1).expect("block3");
        let pos_v4 = join_section.find("mstore v4 ").expect("mstore v4");
        let pos_v5 = join_section.find("mstore v5 ").expect("mstore v5");
        let pos_hash = join_section.find("evm_keccak256").expect("keccak256");
        assert!(pos_v4 < pos_v5 && pos_v5 < pos_hash, "{after}");

        // Second pass must be a no-op (idempotent).
        assert!(!run_pass_on_func(&module, func));
        assert_eq!(dump_func(&module, func), after);
    }

    #[test]
    fn sinks_swapped_pair_inside_loop() {
        let source = r#"
target = "evm-ethereum-osaka"

func public %merkle_loop(v0.i256, v1.i256, v2.i256) -> i256 {
block0:
    v3.i256 = add v2 40.i256;
    v4.i256 = add v2 58.i256;
    jump block1;

block1:
    v5.i256 = phi (v0 block0) (v11 block4);
    v6.i256 = phi (v1 block0) (v8 block4);
    v7.i256 = phi (0.i256 block0) (v12 block4);
    v8.i256 = shr 1.i256 v6;
    v9.i256 = and v6 1.i256;
    v10.i1 = is_zero v9;
    v14.i256 = evm_calldata_load v7;
    br v10 block2 block3;

block2:
    mstore v3 v5 i256;
    mstore v4 v14 i256;
    jump block4;

block3:
    mstore v3 v14 i256;
    mstore v4 v5 i256;
    jump block4;

block4:
    v11.i256 = evm_keccak256 v2 76.i256;
    v12.i256 = add v7 1.i256;
    v13.i1 = lt v12 4.i256;
    br v13 block1 block5;

block5:
    return v11;
}
"#;
        let module = parse_module(source).expect("parse").module;
        let func = module.funcs()[0];

        assert!(run_pass_on_func(&module, func));
        assert_eq!(count_mstores(&module, func), 2);
        assert!(!run_pass_on_func(&module, func));
    }

    #[test]
    fn sinks_back_to_back_straight_line_diamonds() {
        let source = r#"
target = "evm-ethereum-osaka"

func public %two_diamonds(v0.i1, v1.i1, v2.i256, v3.i256, v4.i256) -> i256 {
block0:
    v5.i256 = add v4 40.i256;
    v6.i256 = add v4 58.i256;
    br v0 block1 block2;

block1:
    mstore v5 v2 i256;
    mstore v6 v3 i256;
    jump block3;

block2:
    mstore v5 v3 i256;
    mstore v6 v2 i256;
    jump block3;

block3:
    br v1 block4 block5;

block4:
    mstore v5 v2 i256;
    mstore v6 v3 i256;
    jump block6;

block5:
    mstore v5 v3 i256;
    mstore v6 v2 i256;
    jump block6;

block6:
    v7.i256 = evm_keccak256 v4 76.i256;
    return v7;
}
"#;
        let module = parse_module(source).expect("parse").module;
        let func = module.funcs()[0];

        assert!(run_pass_on_func_with_mode(&module, func, true));
        assert_eq!(count_mstores(&module, func), 4);
        assert_eq!(count_phis_in_block(&module, func, 3), 2);
        assert_eq!(count_phis_in_block(&module, func, 6), 2);
        assert!(!run_pass_on_func_with_mode(&module, func, true));
    }

    #[test]
    fn preserves_existing_join_phis_and_reuses_matching_phis() {
        let source = r#"
target = "evm-ethereum-osaka"

func public %with_existing_phis(v0.i1, v1.i256, v2.i256, v3.i256) -> i256 {
block0:
    v4.i256 = add v3 40.i256;
    v5.i256 = add v3 58.i256;
    br v0 block1 block2;

block1:
    mstore v4 v1 i256;
    mstore v5 v2 i256;
    jump block3;

block2:
    mstore v4 v2 i256;
    mstore v5 v1 i256;
    jump block3;

block3:
    v6.i256 = phi (11.i256 block1) (22.i256 block2);
    v7.i256 = phi (v2 block2) (v1 block1);
    v8.i256 = evm_keccak256 v3 76.i256;
    v9.i256 = add v6 v7;
    v10.i256 = add v9 v8;
    return v10;
}
"#;
        let module = parse_module(source).expect("parse").module;
        let func = module.funcs()[0];

        assert!(run_pass_on_func(&module, func));
        assert_eq!(count_mstores(&module, func), 2);
        // Existing unrelated phi v6 + existing matching phi v7 (reused!) + 1 new phi = 3 total.
        assert_eq!(count_phis_in_block(&module, func, 3), 3);

        let after = dump_func(&module, func);
        let join_section = after.split("block3:").nth(1).expect("block3");
        assert!(join_section.contains("mstore v4 v7 i256;"), "{after}");
        assert!(!run_pass_on_func(&module, func));
    }

    #[test]
    fn preserves_matching_attribution_and_drops_conflicting_attribution() {
        let source = r#"
target = "evm-ethereum-osaka"

func public %attr_test(v0.i1, v1.i256, v2.i256, v3.i256) {
block0:
    v4.i256 = add v3 40.i256;
    v5.i256 = add v3 58.i256;
    br v0 block1 block2;

block1:
    mstore v4 v1 i256;
    mstore v5 v2 i256;
    jump block3;

block2:
    mstore v4 v2 i256;
    mstore v5 v1 i256;
    jump block3;

block3:
    return;
}
"#;
        let module = parse_module(source).expect("parse").module;
        let func = module.funcs()[0];
        let isa = Evm::new(module.ctx.triple);
        let is = isa.inst_set();

        module.func_store.modify(func, |function| {
            let blocks: Vec<_> = function.layout.iter_block().collect();
            let a_stores: Vec<_> = function.layout.iter_inst(blocks[1]).take(2).collect();
            let b_stores: Vec<_> = function.layout.iter_inst(blocks[2]).take(2).collect();

            // First pair has matching origin & provenance; second pair conflicts.
            function.set_inst_frontend_origin(a_stores[0], Arc::from("origin:first"));
            function.set_inst_frontend_origin(b_stores[0], Arc::from("origin:first"));
            function.set_inst_provenance(a_stores[0], "prov:first".to_string());
            function.set_inst_provenance(b_stores[0], "prov:first".to_string());

            function.set_inst_frontend_origin(a_stores[1], Arc::from("origin:arm_a"));
            function.set_inst_frontend_origin(b_stores[1], Arc::from("origin:arm_b"));
            function.set_inst_provenance(a_stores[1], "prov:arm_a".to_string());
            function.set_inst_provenance(b_stores[1], "prov:arm_b".to_string());
        });

        assert!(run_pass_on_func(&module, func));

        module.func_store.view(func, |function| {
            let join = function.layout.iter_block().nth(3).expect("join");
            let stores: Vec<_> = function
                .layout
                .iter_inst(join)
                .filter(|&inst| downcast::<&Mstore>(is, function.dfg.inst(inst)).is_some())
                .collect();
            assert_eq!(stores.len(), 2);
            assert_eq!(
                function.inst_frontend_origin(stores[0]),
                Some("origin:first")
            );
            assert_eq!(function.inst_provenance(stores[0]), Some("prov:first"));
            assert_eq!(function.inst_frontend_origin(stores[1]), None);
            assert_eq!(function.inst_provenance(stores[1]), None);
        });
    }

    #[test]
    fn rejects_ineligible_shapes_and_pointer_derived_values() {
        let cases = [
            (
                "third predecessor to join",
                r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1, v1.i1, v2.i256, v3.i256, v4.i256) {
block0:
    v5.i256 = add v4 40.i256;
    v6.i256 = add v4 58.i256;
    br v0 block1 block4;

block1:
    br v1 block2 block3;

block2:
    mstore v5 v2 i256;
    mstore v6 v3 i256;
    jump block4;

block3:
    mstore v5 v3 i256;
    mstore v6 v2 i256;
    jump block4;

block4:
    return;
}
"#,
            ),
            (
                "address mismatch",
                r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1, v1.i256, v2.i256, v3.i256) {
block0:
    v4.i256 = add v3 40.i256;
    v5.i256 = add v3 58.i256;
    v6.i256 = add v3 72.i256;
    br v0 block1 block2;

block1:
    mstore v4 v1 i256;
    mstore v5 v2 i256;
    jump block3;

block2:
    mstore v4 v2 i256;
    mstore v6 v1 i256;
    jump block3;

block3:
    return;
}
"#,
            ),
            (
                "reversed store address order",
                r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1, v1.i256, v2.i256, v3.i256) {
block0:
    v4.i256 = add v3 40.i256;
    v5.i256 = add v3 58.i256;
    br v0 block1 block2;

block1:
    mstore v4 v1 i256;
    mstore v5 v2 i256;
    jump block3;

block2:
    mstore v5 v1 i256;
    mstore v4 v2 i256;
    jump block3;

block3:
    return;
}
"#,
            ),
            (
                "interleaved side effect in one arm",
                r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1, v1.i256, v2.i256, v3.i256) {
block0:
    v4.i256 = add v3 40.i256;
    v5.i256 = add v3 58.i256;
    br v0 block1 block2;

block1:
    mstore v4 v1 i256;
    evm_sstore 0.i256 1.i256;
    mstore v5 v2 i256;
    jump block3;

block2:
    mstore v4 v2 i256;
    mstore v5 v1 i256;
    jump block3;

block3:
    return;
}
"#,
            ),
            (
                "alloca-derived stored value",
                r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1, v1.i256, v2.i256) {
block0:
    v3.*i256 = alloca i256;
    v4.i256 = ptr_to_int v3 i256;
    v5.i256 = add v2 40.i256;
    v6.i256 = add v2 58.i256;
    br v0 block1 block2;

block1:
    mstore v5 v4 i256;
    mstore v6 v1 i256;
    jump block3;

block2:
    mstore v5 v1 i256;
    mstore v6 v4 i256;
    jump block3;

block3:
    return;
}
"#,
            ),
            (
                "malloc-derived stored value",
                r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1, v1.i256, v2.i256) {
block0:
    v3.*i8 = evm_malloc 64.i256;
    v4.i256 = ptr_to_int v3 i256;
    v5.i256 = add v4 16.i256;
    v6.i256 = add v2 40.i256;
    v7.i256 = add v2 58.i256;
    br v0 block1 block2;

block1:
    mstore v6 v5 i256;
    mstore v7 v1 i256;
    jump block3;

block2:
    mstore v6 v1 i256;
    mstore v7 v5 i256;
    jump block3;

block3:
    return;
}
"#,
            ),
            (
                "pointer parameter derived stored value",
                r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1, v1.*i8, v2.i256, v3.i256) {
block0:
    v4.i256 = ptr_to_int v1 i256;
    v5.i256 = add v3 40.i256;
    v6.i256 = add v3 58.i256;
    br v0 block1 block2;

block1:
    mstore v5 v4 i256;
    mstore v6 v2 i256;
    jump block3;

block2:
    mstore v5 v2 i256;
    mstore v6 v4 i256;
    jump block3;

block3:
    return;
}
"#,
            ),
            (
                "identical stored values",
                r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1, v1.i256, v2.i256) {
block0:
    v3.i256 = add v2 40.i256;
    v4.i256 = add v2 58.i256;
    br v0 block1 block2;

block1:
    mstore v3 v1 i256;
    mstore v4 v1 i256;
    jump block3;

block2:
    mstore v3 v1 i256;
    mstore v4 v1 i256;
    jump block3;

block3:
    return;
}
"#,
            ),
            (
                "non-swapped pairs",
                r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1, v1.i256, v2.i256, v3.i256, v4.i256) {
block0:
    v5.i256 = add v4 40.i256;
    v6.i256 = add v4 58.i256;
    br v0 block1 block2;

block1:
    mstore v5 v1 i256;
    mstore v6 v2 i256;
    jump block3;

block2:
    mstore v5 v1 i256;
    mstore v6 v3 i256;
    jump block3;

block3:
    return;
}
"#,
            ),
            (
                "narrow non-i256 stores",
                r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1, v1.i64, v2.i64, v3.i256) {
block0:
    v4.i256 = add v3 40.i256;
    v5.i256 = add v3 58.i256;
    br v0 block1 block2;

block1:
    mstore v4 v1 i64;
    mstore v5 v2 i64;
    jump block3;

block2:
    mstore v4 v2 i64;
    mstore v5 v1 i64;
    jump block3;

block3:
    return;
}
"#,
            ),
        ];

        for (name, source) in cases {
            let module = parse_module(source)
                .unwrap_or_else(|e| panic!("{name}: {e:?}"))
                .module;
            let func = module.funcs()[0];
            let before = dump_func(&module, func);
            assert!(
                !run_pass_on_func(&module, func),
                "expected rejection for `{name}`"
            );
            assert_eq!(dump_func(&module, func), before, "{name}");
        }
    }

    #[test]
    fn live_through_stored_operand_skipped_in_speed_mode_but_sunk_in_size_mode() {
        let source = r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1, v1.i256, v2.i256, v3.i256) -> i256 {
block0:
    v4.i256 = add v3 40.i256;
    v5.i256 = add v3 58.i256;
    br v0 block1 block2;

block1:
    mstore v4 v1 i256;
    mstore v5 v2 i256;
    jump block3;

block2:
    mstore v4 v2 i256;
    mstore v5 v1 i256;
    jump block3;

block3:
    v6.i256 = evm_keccak256 v3 76.i256;
    v7.i256 = sub v6 v1;
    return v7;
}
"#;
        let speed_mod = parse_module(source).expect("parse speed").module;
        let speed_fn = speed_mod.funcs()[0];
        assert!(
            !run_pass_on_func_with_mode(&speed_mod, speed_fn, false),
            "speed mode must skip sinking when a stored operand stays live past join"
        );
        assert_eq!(count_mstores(&speed_mod, speed_fn), 4);

        let size_mod = parse_module(source).expect("parse size").module;
        let size_fn = size_mod.funcs()[0];
        assert!(
            run_pass_on_func_with_mode(&size_mod, size_fn, true),
            "size mode must retain sinking win for live-through stored operands"
        );
        assert_eq!(count_mstores(&size_mod, size_fn), 2);
    }

    #[test]
    fn non_reused_join_phi_blocks_speed_sinking_while_immediates_and_zeros_allow_it() {
        let non_reused_phi_src = r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1, v1.i256, v2.i256, v3.i256) -> i256 {
block0:
    v4.i256 = add v3 40.i256;
    v5.i256 = add v3 58.i256;
    br v0 block1 block2;

block1:
    mstore v4 v1 i256;
    mstore v5 v2 i256;
    jump block3;

block2:
    mstore v4 v2 i256;
    mstore v5 v1 i256;
    jump block3;

block3:
    v6.i256 = phi (v1 block1) (99.i256 block2);
    v7.i256 = evm_keccak256 v3 76.i256;
    v8.i256 = add v6 v7;
    return v8;
}
"#;
        let mod_phi = parse_module(non_reused_phi_src).expect("parse").module;
        let fn_phi = mod_phi.funcs()[0];
        assert!(
            !run_pass_on_func_with_mode(&mod_phi, fn_phi, false),
            "non-reused join phi referencing stored value must block speed-mode sinking"
        );
        assert!(
            run_pass_on_func_with_mode(&mod_phi, fn_phi, true),
            "size mode must still sink with non-reused join phi"
        );

        let imm_src = r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1, v1.i256, v2.i256) -> i256 {
block0:
    v3.i256 = add v2 40.i256;
    v4.i256 = add v2 58.i256;
    br v0 block1 block2;

block1:
    mstore v3 7.i256 i256;
    mstore v4 v1 i256;
    jump block3;

block2:
    mstore v3 v1 i256;
    mstore v4 7.i256 i256;
    jump block3;

block3:
    v5.i256 = evm_keccak256 v2 76.i256;
    v6.i256 = add v5 7.i256;
    return v6;
}
"#;
        let mod_imm = parse_module(imm_src).expect("parse").module;
        let fn_imm = mod_imm.funcs()[0];
        assert!(
            run_pass_on_func_with_mode(&mod_imm, fn_imm, false),
            "immediate stored values must not block speed-mode sinking"
        );
    }
}
