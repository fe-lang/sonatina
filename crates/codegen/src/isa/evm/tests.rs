use super::{
    test_util::{bogota_backend, osaka_backend, prepare_root},
    *,
};
use crate::{
    analysis::func_behavior,
    critical_edge::CriticalEdgeSplitter,
    domtree::DomTree,
    liveness::{InstLiveness, Liveness},
    machinst::{
        lower::{LoweredFunction, SectionWorkModule},
        vcode::{Label, VCode, VCodeFixup},
    },
    module_analysis::CallGraphSchedule,
    object::{CompileOptions, PcAttribution, SymbolId, UnmappedReason, link::link_section},
    optim::{
        dead_func::{collect_object_roots, run_dead_func_elim},
        pipeline::Pipeline,
    },
    stackalloc::{
        Action, Actions, Allocator, SpillWord, StackifyAlloc, StackifyBuilder,
        StackifyEdgeSplitter, StackifySearchProfile,
    },
};
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::{SmallVec, smallvec};
use sonatina_ir::{
    BlockId, Function, Immediate, InstId, InstSetBase, InstSetExt, Module, ValueId,
    cfg::ControlFlowGraph,
    inst::evm::inst_set::EvmInstKind,
    ir_writer::FuncWriter,
    isa::Isa,
    module::ModuleCtx,
    object::{ObjectName, SectionName},
};
use sonatina_parser::parse_module;
use sonatina_triple::{Architecture, EvmVersion, OperatingSystem, TargetTriple, Vendor};
use std::sync::Arc;

use self::{
    dyn_sp::DynSpInitKind,
    emit::{
        FinalAlloc, evm_emission_block_order, materialize_jumpdests,
        prune_redundant_opcode_sequences, rewrite_evm_local_fallthrough_layout,
    },
    machine::{
        final_spills::{
            compute_malloc_spill_bounds, spill_word_accesses, unread_spill_stores,
            unstored_spill_loads,
        },
        module::FuncMachineMap,
        placement::{
            EvmMemoryPlacementPlan, MallocPlacement, MemoryPlacementSection,
            compute_semantic_memory_placement,
        },
    },
    memory_plan::{
        ArenaCostModel, BackendSpillPlan, BackendSpillReserve, DYN_SP_SLOT, ProgramMemoryPlan,
        compute_abs_clobber_words, compute_semantic_program_memory_plan,
    },
    prepare::compute_return_escape_caller_clamp_words,
};

struct PlanTestCtx {
    module: sonatina_ir::Module,
    funcs: Vec<FuncRef>,
    names: FxHashMap<String, FuncRef>,
    plan: ProgramMemoryPlan,
}

/// Every spill load reads a word that was stored on every path to it. A
/// value spilled by one stackify plan may have every use reached on the stack
/// by the final one; such a value must not be stored, so every spill store
/// has a load that may read it.
#[test]
fn fixtures_store_exactly_the_spills_they_reload() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/test_files/evm");
    let mut paths: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "sntn"))
        .collect();
    paths.sort();
    assert!(!paths.is_empty());
    let check = |path: &std::path::PathBuf| {
        let source = std::fs::read_to_string(path).unwrap();
        if source.contains("#! evm.error:") {
            return Vec::new();
        }
        let reach = source
            .split_once("stack_reach:")
            .and_then(|(_, rest)| {
                rest.trim_start()
                    .split(|c: char| !c.is_ascii_digit())
                    .next()
            })
            .map_or(16, |reach| reach.parse().unwrap());
        let mut unread = Vec::new();
        for (optimize, profile) in [
            (false, StackifySearchProfile::Fast),
            (true, StackifySearchProfile::GreedyWide),
            (true, StackifySearchProfile::Exact),
        ] {
            let mut parsed = parse_module(&source).unwrap();
            if optimize {
                Pipeline::speed().run(&mut parsed.module);
                let roots = collect_object_roots(&parsed.module);
                run_dead_func_elim(&mut parsed.module, &roots, Default::default());
            }
            let funcs: Vec<FuncRef> = parsed
                .debug
                .func_order
                .iter()
                .copied()
                .filter(|func| {
                    parsed.module.ctx.declared_funcs.contains_key(func)
                        && parsed
                            .module
                            .ctx
                            .func_sig(*func, |sig| sig.linkage().has_definition())
                })
                .collect();
            let prepared = EvmBackend::new(Evm::new(parsed.module.ctx.triple))
                .with_stackify_reach_depth(reach)
                .with_stackify_search_profile(profile)
                .prepare_section(SectionWorkModule::from_roots(
                    &parsed.module,
                    funcs[0],
                    &funcs[1..],
                    &[],
                ))
                .unwrap();
            for &func in prepared.funcs() {
                let alloc = &prepared.function_plan(func).unwrap().alloc;
                let stores = prepared.module().func_store.view(func, |function| {
                    let mut cfg = ControlFlowGraph::new();
                    cfg.compute(function);
                    let accesses = spill_word_accesses(function, alloc, |action| match *action {
                        Action::SpillLoad(_, SpillWord::Abs(addr)) => Some(((0, addr), false)),
                        Action::SpillStore(_, SpillWord::Abs(addr)) => Some(((0, addr), true)),
                        Action::SpillLoad(_, SpillWord::Obj(obj)) => {
                            Some(((1, obj.as_u32()), false))
                        }
                        Action::SpillStore(_, SpillWord::Obj(obj)) => {
                            Some(((1, obj.as_u32()), true))
                        }
                        _ => None,
                    });
                    (
                        unread_spill_stores(&cfg, &accesses),
                        unstored_spill_loads(&cfg, &accesses),
                    )
                });
                if stores != (0, 0) {
                    let name = prepared
                        .module()
                        .ctx
                        .func_sig(func, |sig| sig.name().to_string());
                    unread.push(format!(
                        "{}: %{name} ({profile:?}): {} unread stores, {} unstored loads",
                        path.display(),
                        stores.0,
                        stores.1
                    ));
                }
            }
        }
        unread
    };
    let workers = std::thread::available_parallelism().map_or(1, usize::from);
    let unread: Vec<String> = std::thread::scope(|scope| {
        let handles: Vec<_> = paths
            .chunks(paths.len().div_ceil(workers))
            .map(|chunk| scope.spawn(|| chunk.iter().flat_map(check).collect::<Vec<_>>()))
            .collect();
        handles
            .into_iter()
            .flat_map(|handle| handle.join().unwrap())
            .collect()
    });
    assert!(
        unread.is_empty(),
        "spill stores without a reload, or loads without a store:\n{}",
        unread.join("\n")
    );
}

#[test]
fn unknown_contents_keep_branch_exclusive_allocations_disjoint() {
    let source = include_str!("../../../test_files/evm/branch_exclusive_unknown_storage.sntn");
    let ctx = plan_test_ctx_from_src(source);
    let plan = &ctx.plan.funcs[&ctx.names["entry"]];
    assert_eq!(plan.scratch_words + plan.stable_words, 6);
}

fn plan_test_ctx_from_src(src: &str) -> PlanTestCtx {
    let parsed = parse_module(src).expect("module parses");
    let funcs = parsed.module.funcs();
    let isa = Evm::new(TargetTriple {
        architecture: Architecture::Evm,
        vendor: Vendor::Ethereum,
        operating_system: OperatingSystem::Evm(EvmVersion::Osaka),
    });
    let ptr_escape = compute_ptr_escape_summaries(&parsed.module, &funcs, &isa);
    let backend = EvmBackend::new(isa);

    let mut analyses: FxHashMap<FuncRef, memory_plan::FuncPreAnalysis> = FxHashMap::default();
    for &func in &funcs {
        parsed.module.func_store.modify(func, |function| {
            analyses.insert(
                func,
                compute_test_pre_analysis(function, &parsed.module.ctx, &backend, &ptr_escape),
            );
        });
    }

    let plan = compute_semantic_program_memory_plan(
        &parsed.module,
        &crate::module_analysis::CallGraphSchedule::compute(&parsed.module, &funcs),
        &analyses,
        &ptr_escape,
        &isa,
        &ArenaCostModel::default(),
    );

    let mut names: FxHashMap<String, FuncRef> = FxHashMap::default();
    for &func in &funcs {
        let name = parsed
            .module
            .ctx
            .func_sig(func, |sig| sig.name().to_string());
        names.insert(name, func);
    }

    PlanTestCtx {
        module: parsed.module,
        funcs,
        names,
        plan,
    }
}

fn compute_test_pre_analysis(
    function: &mut Function,
    module: &ModuleCtx,
    backend: &EvmBackend,
    ptr_escape: &PtrEscapeSummaries,
) -> memory_plan::FuncPreAnalysis {
    let mut cfg = ControlFlowGraph::new();
    cfg.compute(function);

    CriticalEdgeSplitter::new().run(function, &mut cfg);

    let mut dom = DomTree::new();
    dom.compute(&cfg);

    let mut liveness = Liveness::new();
    liveness.compute(function, &cfg);

    let mut inst_liveness = InstLiveness::new();
    inst_liveness.compute(function, &cfg, &liveness);

    let prov = crate::isa::evm::ptr_provenance::compute_provenance(
        function,
        module,
        &backend.isa,
        ptr_escape,
    );
    let heap_bound_prov =
        super::heap_plan::compute_heap_bound_provenance(function, module, &backend.isa, &prov);
    memory_plan::FuncPreAnalysis {
        block_order: dom.rpo().to_owned(),
        value_aliases: backend.compute_high_evm_value_aliases(function, module),
        cfg,
        inst_liveness,
        prov,
        heap_bound_prov,
    }
}

fn compute_test_stackify_alloc(function: &mut Function) -> StackifyAlloc {
    let mut cfg = ControlFlowGraph::new();
    cfg.compute(function);

    StackifyEdgeSplitter::run(function, &mut cfg);

    let mut liveness = Liveness::new();
    liveness.compute(function, &cfg);

    let mut dom = DomTree::new();
    dom.compute(&cfg);

    StackifyBuilder::new(function, &cfg, &dom, &liveness, 16).compute()
}

fn find_func(module: &Module, name: &str) -> FuncRef {
    module
        .funcs()
        .into_iter()
        .find(|&func| module.ctx.func_sig(func, |sig| sig.name() == name))
        .expect("function exists")
}

fn work_module_with_entry(
    module: &Module,
    _funcs: &[FuncRef],
    entry: FuncRef,
) -> SectionWorkModule {
    SectionWorkModule::from_roots(module, entry, &[], &[])
}

fn work_module(module: &Module, funcs: &[FuncRef]) -> SectionWorkModule {
    work_module_with_entry(module, funcs, funcs[0])
}

#[test]
fn free_ptr_restore_preserves_heap_published_by_a_callee() {
    let parsed = parse_module(include_str!(
        "../../../test_files/evm/callee_heap_escape_free_ptr.sntn"
    ))
    .expect("module parses");
    let backend = osaka_backend();
    let entry = find_func(&parsed.module, "entry");
    let placement = compute_test_memory_placement(&parsed.module, &backend, entry, &[]);
    assert!(
        !placement.funcs[&find_func(&parsed.module, "forward")].restores_free_ptr,
        "callee's published allocation prevents heap restoration"
    );
}

#[test]
fn free_ptr_restore_follows_final_transient_mallocs() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func private %fill(v0.*i256) {
block0:
    mstore v0 1.i256 i256;
    return;
}

func private %scratch() {
block0:
    v0.*i256 = evm_malloc 32.i256;
    mstore v0 2.i256 i256;
    return;
}

func private %transient() -> i256 {
block0:
    v0.*i256 = evm_malloc 32.i256;
    call %fill v0;
    v1.i256 = mload v0 i256;
    return v1;
}

func private %persistent() -> i256 {
block0:
    v0.*i256 = evm_malloc 32.i256;
    call %fill v0;
    call %scratch;
    v1.i256 = mload v0 i256;
    return v1;
}

func private %reverting(v0.i1) -> i256 {
block0:
    br v0 block1 block2;
block1:
    v1.*i256 = evm_malloc 32.i256;
    call %scratch;
    mstore v1 3.i256 i256;
    v2.i256 = ptr_to_int v1 i256;
    evm_revert v2 32.i256;
block2:
    return 4.i256;
}

func public %entry(v0.i1) {
block0:
    v1.i256 = call %transient;
    v2.i256 = call %persistent;
    v3.i256 = call %reverting v0;
    v4.i256 = add v1 v2;
    v5.i256 = add v4 v3;
    mstore 0.i256 v5 i256;
    evm_return 0.i256 32.i256;
}
"#,
    )
    .expect("module parses");
    let backend = osaka_backend();
    let entry = find_func(&parsed.module, "entry");
    let placement = compute_test_memory_placement(&parsed.module, &backend, entry, &[]);
    let restores = |name| placement.funcs[&find_func(&parsed.module, name)].restores_free_ptr;
    assert!(
        !restores("transient"),
        "a call that cannot allocate leaves the buffer transient, with nothing to release"
    );
    assert!(
        restores("persistent"),
        "an allocating call makes the buffer persistent, released on return"
    );
    assert!(
        !restores("reverting"),
        "a persistent buffer that no return follows needs no release"
    );
}

fn first_memory_op(lowered: &LoweredFunction<OpCode>) -> Option<u8> {
    lowered
        .block_order
        .iter()
        .flat_map(|&block| lowered.vcode.block_insns(block))
        .map(|inst| lowered.vcode.insts[inst] as u8)
        .find(|op| *op == OpCode::MLOAD as u8 || *op == OpCode::MSTORE as u8)
}

fn lowered_bytes(lowered: &LoweredFunction<OpCode>) -> Vec<u8> {
    let mut bytes = Vec::new();
    for &block in &lowered.block_order {
        for inst in lowered.vcode.block_insns(block) {
            bytes.push(lowered.vcode.insts[inst] as u8);
            if let Some((_, imm)) = lowered.vcode.inst_imm_bytes.get(inst) {
                bytes.extend_from_slice(imm);
            }
        }
    }
    bytes
}

fn contains_subsequence(bytes: &[u8], needle: &[u8]) -> bool {
    bytes.windows(needle.len()).any(|window| window == needle)
}

fn rewrite_local_fallthrough_order_from_src(
    src: &str,
    func_name: &str,
    block_order: &[u32],
) -> Vec<u32> {
    rewrite_local_fallthrough_order_from_src_with_profile(src, func_name, block_order, true)
}

fn rewrite_local_fallthrough_order_from_src_with_profile(
    src: &str,
    func_name: &str,
    block_order: &[u32],
    prefer_speed: bool,
) -> Vec<u32> {
    let parsed = parse_module(src).expect("module parses");
    let func = find_func(&parsed.module, func_name);
    let block_order: Vec<_> = block_order.iter().copied().map(BlockId).collect();

    parsed.module.func_store.view(func, |function| {
        rewrite_evm_local_fallthrough_layout(
            function,
            &FxHashMap::default(),
            block_order,
            prefer_speed,
        )
        .into_iter()
        .map(|block| block.0)
        .collect()
    })
}

const HOT_LOOP_EXIT_LAYOUT_SRC: &str = r#"
target = "evm-ethereum-osaka"

func public %main(v0.i256) -> i256 {
block0:
    jump block3;

block3:
    v1.i256 = phi (0.i256 block0) (v2 block4);
    v3.i1 = gt v1 v0;
    br v3 block1 block4;

block4:
    v2.i256 = add v1 1.i256;
    jump block3;

block1:
    return v1;
}
"#;

const HOT_LOOP_LT_SRC: &str = r#"
target = "evm-ethereum-osaka"

func public %main(v0.i256) -> i256 {
block0:
    jump block3;

block3:
    v1.i256 = phi (0.i256 block0) (v2 block4);
    v3.i1 = lt v1 v0;
    br v3 block4 block1;

block4:
    v2.i256 = add v1 1.i256;
    jump block3;

block1:
    return v1;
}
"#;

const HOT_LOOP_LT_MULTI_BLOCK_BODY_SRC: &str = r#"
target = "evm-ethereum-osaka"

func public %main(v0.i1, v1.i256) -> i256 {
block0:
    jump block3;

block3:
    v2.i256 = phi (0.i256 block0) (v5 block7);
    v3.i1 = lt v2 v1;
    br v3 block4 block5;

block4:
    br v0 block6 block7;

block6:
    v4.i256 = add v2 2.i256;
    jump block7;

block7:
    v5.i256 = phi (v2 block4) (v4 block6);
    v6.i256 = add v5 1.i256;
    jump block3;

block5:
    return v2;
}
"#;

const HOT_LOOP_MULTI_PRED_BODY_SRC: &str = r#"
target = "evm-ethereum-osaka"

func public %main(v0.i1, v1.i256) -> i256 {
block0:
    br v0 block2 block3;

block2:
    jump block4;

block3:
    v4.i256 = phi (0.i256 block0) (v5 block4);
    v6.i1 = gt v4 v1;
    br v6 block1 block4;

block4:
    v5.i256 = add v4 1.i256;
    jump block3;

block1:
    return v4;
}
"#;

const HOT_LOOP_LATCH_SRC: &str = r#"
target = "evm-ethereum-osaka"

func public %main(v0.i256) -> i256 {
block0:
    jump block3;

block3:
    v1.i256 = phi (0.i256 block0) (v2 block5);
    v3.i1 = gt v1 v0;
    br v3 block1 block4;

block4:
    v4.i256 = add v1 1.i256;
    jump block5;

block5:
    v2.i256 = add v4 0.i256;
    jump block3;

block1:
    return v1;
}
"#;

const HOT_LOOP_NONTERMINAL_EXIT_SRC: &str = r#"
target = "evm-ethereum-osaka"

func public %main(v0.i256) -> i256 {
block0:
    jump block3;

block3:
    v1.i256 = phi (0.i256 block0) (v2 block4);
    v3.i1 = gt v1 v0;
    br v3 block1 block4;

block4:
    v2.i256 = add v1 1.i256;
    jump block3;

block1:
    jump block2;

block2:
    return v1;
}
"#;

const HOT_LOOP_NONADJACENT_WINDOW_SRC: &str = r#"
target = "evm-ethereum-osaka"

func public %main(v0.i1, v1.i256) -> i256 {
block0:
    br v0 block2 block3;

block2:
    return 7.i256;

block3:
    v4.i256 = phi (0.i256 block0) (v5 block4);
    v6.i1 = gt v4 v1;
    br v6 block1 block4;

block4:
    v5.i256 = add v4 1.i256;
    jump block3;

block1:
    return v4;
}
"#;

const NON_LOOP_BRANCH_SRC: &str = r#"
target = "evm-ethereum-osaka"

func public %main(v0.i1) -> i256 {
block0:
    br v0 block1 block2;

block1:
    return 1.i256;

block2:
    return 2.i256;
}
"#;

const NON_LOOP_DIAMOND_SRC: &str = r#"
target = "evm-ethereum-osaka"

func public %main(v0.i1, v1.i256) -> i256 {
block0:
    br v0 block1 block2;

block1:
    v2.i256 = add v1 1.i256;
    jump block3;

block2:
    v3.i256 = add v1 2.i256;
    jump block3;

block3:
    v4.i256 = phi (v2 block1) (v3 block2);
    return v4;
}
"#;

fn emission_order_from_src(src: &str) -> Vec<u32> {
    let parsed = parse_module(src).expect("module parses");
    let func = find_func(&parsed.module, "main");
    parsed.module.func_store.view(func, |function| {
        evm_emission_block_order(function)
            .into_iter()
            .map(|block| block.0)
            .collect()
    })
}

fn rpo_from_src(src: &str) -> Vec<u32> {
    let parsed = parse_module(src).expect("module parses");
    let func = find_func(&parsed.module, "main");
    parsed.module.func_store.view(func, |function| {
        let mut cfg = ControlFlowGraph::new();
        cfg.compute(function);
        let mut dom = DomTree::new();
        dom.compute(&cfg);
        dom.rpo().iter().map(|block| block.0).collect()
    })
}

fn lower_single_func(src: &str, name: &str, backend: &EvmBackend) -> LoweredFunction<OpCode> {
    let parsed = parse_module(src).expect("module parses");
    let func = find_func(&parsed.module, name);
    let prepared = prepare_root(&parsed.module, backend, func).expect("prepare should succeed");
    backend
        .lower_function(&prepared, func)
        .expect("function lowers")
}

fn lowered_opcodes(src: &str) -> Vec<u8> {
    let lowered = lower_single_func(src, "main", &osaka_backend());
    lowered
        .block_order
        .iter()
        .flat_map(|&block| lowered.vcode.block_insns(block))
        .map(|inst| lowered.vcode.insts[inst] as u8)
        .collect()
}

/// An outer loop whose header enters a nested loop on its nonzero side and
/// skips it to the latch on its zero side, with the edges split as stackify
/// splits them: `block2` enters the nested loop, `block3` skips it.
const NESTED_LOOP_SKIP_SRC: &str = r#"
target = "evm-ethereum-osaka"

func public %main(v0.i256, v1.i256) -> i256 {
block0:
    jump block1;

block1:
    v2.i256 = phi (0.i256 block0) (v8 block8);
    v3.i1 = lt 0.i256 v1;
    br v3 block2 block3;

block2:
    jump block4;

block3:
    jump block6;

block4:
    v4.i256 = phi (0.i256 block2) (v5 block7);
    v5.i256 = add v4 1.i256;
    v6.i1 = lt v5 v1;
    br v6 block7 block5;

block7:
    jump block4;

block5:
    jump block6;

block6:
    v8.i256 = add v2 1.i256;
    v9.i1 = lt v8 v0;
    br v9 block8 block9;

block8:
    jump block1;

block9:
    return v8;
}
"#;

#[test]
fn emission_order_puts_nested_loop_skip_after_its_branch() {
    // In block order, the skip `block3` would stand between the nested
    // loop's exit `block5` and the latch `block6`.
    assert_eq!(
        rpo_from_src(NESTED_LOOP_SKIP_SRC),
        [0, 1, 2, 4, 5, 7, 3, 6, 8, 9]
    );
    assert_eq!(
        emission_order_from_src(NESTED_LOOP_SKIP_SRC),
        [0, 1, 3, 2, 4, 5, 6, 8, 9, 7]
    );
}

#[test]
fn emission_order_puts_exit_after_top_tested_header_of_nested_loop() {
    // A top-tested outer loop whose body `block2` enters the nested loop: the
    // exit `block9` follows the header, which enters its body on nonzero.
    let src = r#"
target = "evm-ethereum-osaka"

func public %main(v0.i256, v1.i256) -> i256 {
block0:
    jump block1;

block1:
    v2.i256 = phi (0.i256 block0) (v8 block6);
    v3.i1 = lt v2 v0;
    br v3 block2 block9;

block2:
    jump block4;

block4:
    v4.i256 = phi (0.i256 block2) (v5 block7);
    v5.i256 = add v4 1.i256;
    v6.i1 = lt v5 v1;
    br v6 block7 block5;

block7:
    jump block4;

block5:
    jump block6;

block6:
    v8.i256 = add v2 1.i256;
    jump block1;

block9:
    return v2;
}
"#;
    assert_eq!(rpo_from_src(src), [0, 1, 2, 4, 5, 6, 7, 9]);
    assert_eq!(emission_order_from_src(src), [0, 1, 9, 2, 4, 5, 6, 7]);
}

#[test]
fn emission_order_keeps_block_order_at_loop_header_without_nested_loop() {
    assert_eq!(
        emission_order_from_src(HOT_LOOP_LT_SRC),
        rpo_from_src(HOT_LOOP_LT_SRC)
    );
}

#[test]
fn emission_order_keeps_block_order_when_zero_side_enters_the_loop() {
    let src = NESTED_LOOP_SKIP_SRC.replace("br v3 block2 block3;", "br v3 block3 block2;");
    assert_eq!(emission_order_from_src(&src), rpo_from_src(&src));
}

/// The nested-loop shape of [`NESTED_LOOP_SKIP_SRC`] before edge splitting,
/// with the latch `block3` laid out after the nested loop `block2`. The guard
/// compares two values, so machine lowering keeps the nested loop on its
/// nonzero side.
const NESTED_LOOP_LATCH_AFTER_SRC: &str = r#"
target = "evm-ethereum-osaka"

func public %main(v0.i256, v1.i256) -> i256 {
block0:
    jump block1;

block1:
    v2.i256 = phi (0.i256 block0) (v8 block3);
    v3.i256 = phi (0.i256 block0) (v9 block3);
    v4.i1 = lt v2 v1;
    br v4 block2 block3;

block2:
    v5.i256 = phi (0.i256 block1) (v6 block2);
    v7.i256 = phi (v3 block1) (v10 block2);
    v6.i256 = add v5 1.i256;
    v10.i256 = add v7 v5;
    v11.i1 = lt v6 v1;
    br v11 block2 block3;

block3:
    v9.i256 = phi (v3 block1) (v10 block2);
    v8.i256 = add v2 1.i256;
    v12.i1 = lt v8 v0;
    br v12 block1 block4;

block4:
    return v9;
}
"#;

#[test]
fn nested_loop_emission_does_not_follow_ir_block_order() {
    // Machine blocks are numbered in IR layout order, so laying the latch out
    // before the nested loop renumbers every block after the header.
    let latch_first = NESTED_LOOP_LATCH_AFTER_SRC.replacen(
        "block2:\n    v5.i256",
        "block3:\n    v9.i256 = phi (v3 block1) (v10 block2);\n    v8.i256 = add v2 1.i256;\n    v12.i1 = lt v8 v0;\n    br v12 block1 block4;\n\nblock2:\n    v5.i256",
        1,
    );
    let latch_first = latch_first.replacen(
        "    br v11 block2 block3;\n\nblock3:\n    v9.i256 = phi (v3 block1) (v10 block2);\n    v8.i256 = add v2 1.i256;\n    v12.i1 = lt v8 v0;\n    br v12 block1 block4;\n",
        "    br v11 block2 block3;\n",
        1,
    );
    assert_ne!(latch_first, NESTED_LOOP_LATCH_AFTER_SRC);
    assert_eq!(
        lowered_opcodes(&latch_first),
        lowered_opcodes(NESTED_LOOP_LATCH_AFTER_SRC)
    );
}

#[test]
fn local_fallthrough_layout_rewrites_hot_loop_header_window() {
    let order =
        rewrite_local_fallthrough_order_from_src(HOT_LOOP_EXIT_LAYOUT_SRC, "main", &[0, 3, 1, 4]);

    assert_eq!(order, vec![0, 3, 4, 1]);
}

#[test]
fn local_fallthrough_layout_skips_lt_loop_headers() {
    let order = rewrite_local_fallthrough_order_from_src(HOT_LOOP_LT_SRC, "main", &[0, 3, 1, 4]);

    assert_eq!(order, vec![0, 3, 1, 4]);
}

#[test]
fn local_fallthrough_layout_rewrites_lt_loop_body_fallthrough() {
    let order = rewrite_local_fallthrough_order_from_src(HOT_LOOP_LT_SRC, "main", &[0, 3, 4, 1]);

    assert_eq!(order, vec![0, 3, 1, 4]);
}

#[test]
fn local_fallthrough_layout_rewrites_lt_multi_block_loop_body() {
    let order = rewrite_local_fallthrough_order_from_src(
        HOT_LOOP_LT_MULTI_BLOCK_BODY_SRC,
        "main",
        &[0, 3, 4, 6, 7, 5],
    );

    assert_eq!(order, vec![0, 3, 5, 4, 6, 7]);
}

#[test]
fn local_fallthrough_layout_skips_multi_pred_bodies() {
    let order = rewrite_local_fallthrough_order_from_src(
        HOT_LOOP_MULTI_PRED_BODY_SRC,
        "main",
        &[0, 2, 3, 1, 4],
    );

    assert_eq!(order, vec![0, 2, 3, 1, 4]);
}

#[test]
fn local_fallthrough_layout_skips_non_backedge_body_blocks() {
    let order =
        rewrite_local_fallthrough_order_from_src(HOT_LOOP_LATCH_SRC, "main", &[0, 3, 1, 4, 5]);

    assert_eq!(order, vec![0, 3, 1, 4, 5]);
}

#[test]
fn local_fallthrough_layout_rewrites_nonterminal_loop_exits() {
    let order = rewrite_local_fallthrough_order_from_src(
        HOT_LOOP_NONTERMINAL_EXIT_SRC,
        "main",
        &[0, 3, 1, 4, 2],
    );

    assert_eq!(order, vec![0, 3, 4, 1, 2]);
}

#[test]
fn local_fallthrough_layout_skips_nonadjacent_windows() {
    let order = rewrite_local_fallthrough_order_from_src(
        HOT_LOOP_NONADJACENT_WINDOW_SRC,
        "main",
        &[0, 3, 2, 1, 4],
    );

    assert_eq!(order, vec![0, 3, 2, 1, 4]);
}

#[test]
fn local_fallthrough_layout_skips_already_ideal_order() {
    let order =
        rewrite_local_fallthrough_order_from_src(HOT_LOOP_EXIT_LAYOUT_SRC, "main", &[0, 3, 4, 1]);

    assert_eq!(order, vec![0, 3, 4, 1]);
}

#[test]
fn local_fallthrough_layout_skips_non_loop_branches() {
    let order = rewrite_local_fallthrough_order_from_src(NON_LOOP_BRANCH_SRC, "main", &[0, 1, 2]);

    assert_eq!(order, vec![0, 1, 2]);
}

const BOTTOM_TESTED_LOOP_SRC: &str = r#"
target = "evm-ethereum-osaka"

func public %main(v0.i256, v1.i1) -> i256 {
block0:
    br v1 block4 block1;

block1:
    v2.i256 = phi (0.i256 block0) (v3 block2) (v3 block3);
    v3.i256 = add v2 1.i256;
    v4.i1 = lt v3 v0;
    br v4 block2 block5;

block2:
    jump block1;

block5:
    v5.i1 = eq v3 7.i256;
    br v5 block3 block4;

block3:
    jump block1;

block4:
    return v0;
}
"#;

#[test]
fn local_fallthrough_layout_places_back_edge_trampoline_before_header() {
    let order = rewrite_local_fallthrough_order_from_src(
        BOTTOM_TESTED_LOOP_SRC,
        "main",
        &[0, 1, 5, 4, 2, 3],
    );

    // Only one trampoline per header can fall through into it.
    assert_eq!(order, vec![0, 2, 1, 5, 4, 3]);
}

#[test]
fn local_fallthrough_layout_keeps_placed_back_edge_trampoline() {
    let order = rewrite_local_fallthrough_order_from_src(
        BOTTOM_TESTED_LOOP_SRC,
        "main",
        &[0, 3, 1, 5, 4, 2],
    );

    assert_eq!(order, vec![0, 3, 1, 5, 4, 2]);
}

#[test]
fn local_fallthrough_layout_keeps_back_edge_trampoline_off_first_block() {
    let order = rewrite_local_fallthrough_order_from_src(
        BOTTOM_TESTED_LOOP_SRC,
        "main",
        &[1, 5, 4, 0, 2, 3],
    );

    assert_eq!(order, vec![1, 5, 4, 0, 2, 3]);
}

#[test]
fn local_fallthrough_layout_keeps_back_edge_trampolines_for_size() {
    let order = rewrite_local_fallthrough_order_from_src_with_profile(
        BOTTOM_TESTED_LOOP_SRC,
        "main",
        &[0, 1, 5, 4, 2, 3],
        false,
    );

    assert_eq!(order, vec![0, 1, 5, 4, 2, 3]);
}

const SELF_LOOP_SRC: &str = r#"
target = "evm-ethereum-osaka"

func public %main(v0.i1) -> i256 {
block0:
    br v0 block1 block2;

block1:
    jump block1;

block2:
    return 0.i256;
}
"#;

#[test]
fn local_fallthrough_layout_keeps_infinite_self_loop() {
    let order = rewrite_local_fallthrough_order_from_src(SELF_LOOP_SRC, "main", &[0, 1, 2]);

    assert_eq!(order, vec![0, 1, 2]);
}

const LATCH_FALLS_INTO_TRAMPOLINE_SRC: &str = r#"
target = "evm-ethereum-osaka"

func public %main(v0.i256, v1.i1) -> i256 {
block0:
    br v1 block4 block1;

block1:
    v2.i256 = phi (0.i256 block0) (v3 block3);
    v3.i256 = add v2 1.i256;
    v4.i1 = gt v3 v0;
    br v4 block2 block3;

block3:
    jump block1;

block4:
    return 1.i256;

block2:
    return v3;
}
"#;

#[test]
fn local_fallthrough_layout_keeps_back_edge_trampoline_fallen_into() {
    let order = rewrite_local_fallthrough_order_from_src(
        LATCH_FALLS_INTO_TRAMPOLINE_SRC,
        "main",
        &[0, 1, 3, 4, 2],
    );

    assert_eq!(order, vec![0, 1, 3, 4, 2]);
}

#[test]
fn local_fallthrough_layout_moves_fallen_into_trampoline_when_other_target_follows() {
    let order = rewrite_local_fallthrough_order_from_src(
        LATCH_FALLS_INTO_TRAMPOLINE_SRC,
        "main",
        &[0, 1, 3, 2, 4],
    );

    assert_eq!(order, vec![0, 3, 1, 2, 4]);
}

const LATCH_STAYS_IN_LOOP_SRC: &str = r#"
target = "evm-ethereum-osaka"

func public %main(v0.i256, v1.i1, v2.i1) -> i256 {
block0:
    jump block1;

block1:
    v3.i256 = phi (0.i256 block0) (v4 block3) (v4 block5);
    v4.i256 = add v3 1.i256;
    br v1 block2 block4;

block2:
    br v2 block3 block5;

block3:
    jump block1;

block4:
    jump block5;

block5:
    v5.i1 = lt v4 v0;
    br v5 block1 block6;

block6:
    return v4;
}
"#;

#[test]
fn local_fallthrough_layout_keeps_trampoline_whose_branch_stays_in_loop() {
    // Moving block3 would leave block2's zero edge to block5, another path
    // around the loop, without its fallthrough.
    let order = rewrite_local_fallthrough_order_from_src(
        LATCH_STAYS_IN_LOOP_SRC,
        "main",
        &[0, 1, 2, 3, 4, 5, 6],
    );

    assert_eq!(order, vec![0, 1, 2, 3, 4, 5, 6]);
}

#[test]
fn local_fallthrough_layout_rewrites_non_loop_diamond() {
    let order = rewrite_local_fallthrough_order_from_src_with_profile(
        NON_LOOP_DIAMOND_SRC,
        "main",
        &[0, 1, 2, 3],
        false,
    );

    assert_eq!(order, vec![0, 2, 1, 3]);
}

#[test]
fn local_fallthrough_layout_skips_non_loop_diamond_for_speed() {
    let order =
        rewrite_local_fallthrough_order_from_src(NON_LOOP_DIAMOND_SRC, "main", &[0, 1, 2, 3]);

    assert_eq!(order, vec![0, 1, 2, 3]);
}

#[test]
fn fold_stack_actions_cancels_swap_self_inverse() {
    let actions = [Action::StackSwap(7), Action::StackSwap(7)];
    let folded = fold_stack_actions(&actions);
    assert!(folded.is_empty());
}

#[test]
fn fold_stack_actions_keeps_nonmatching_dup_swap() {
    let actions = [Action::StackDup(3), Action::StackSwap(3)];
    let folded = fold_stack_actions(&actions);
    assert_eq!(folded.as_slice(), actions.as_slice());
}

#[test]
fn fold_stack_actions_keeps_push_swap1_pop_replacement() {
    let actions = [
        Action::Push(Immediate::I8(7)),
        Action::StackSwap(1),
        Action::Pop,
    ];
    let folded = fold_stack_actions(&actions);
    assert_eq!(folded.as_slice(), actions.as_slice());
}

#[test]
fn fold_stack_actions_cancels_double_push_swap_pop_shuffle_noop() {
    let actions = [
        Action::StackSwap(3),
        Action::Push(Immediate::I1(false)),
        Action::Push(Immediate::I1(true)),
        Action::StackSwap(1),
        Action::StackSwap(2),
        Action::StackSwap(1),
        Action::Pop,
        Action::StackSwap(1),
        Action::Pop,
        Action::StackSwap(4),
    ];
    let folded = fold_stack_actions(&actions);
    assert_eq!(
        folded.as_slice(),
        [Action::StackSwap(3), Action::StackSwap(4)].as_slice()
    );
}

#[test]
fn prune_keeps_push_swap1_pop_replacement() {
    let mut vcode = VCode::<OpCode>::default();
    let block = BlockId(0);

    let push = vcode.add_inst_to_block(OpCode::PUSH1, None, block);
    vcode.inst_imm_bytes.insert((push, smallvec![7u8]));
    vcode.add_inst_to_block(OpCode::SWAP1, None, block);
    vcode.add_inst_to_block(OpCode::POP, None, block);

    prune_redundant_opcode_sequences(&mut vcode, &[block]);

    let ops: Vec<_> = vcode
        .block_insns(block)
        .map(|inst| vcode.insts[inst] as u8)
        .collect();
    assert_eq!(
        ops,
        vec![OpCode::PUSH1 as u8, OpCode::SWAP1 as u8, OpCode::POP as u8]
    );
}

#[test]
fn prune_removes_double_push_swap_pop_shuffle_noop() {
    let mut vcode = VCode::<OpCode>::default();
    let block = BlockId(0);

    let push_false = vcode.add_inst_to_block(OpCode::PUSH1, None, block);
    vcode.inst_imm_bytes.insert((push_false, smallvec![0u8]));
    let push_true = vcode.add_inst_to_block(OpCode::PUSH1, None, block);
    vcode.inst_imm_bytes.insert((push_true, smallvec![1u8]));
    vcode.add_inst_to_block(OpCode::SWAP1, None, block);
    vcode.add_inst_to_block(OpCode::SWAP2, None, block);
    vcode.add_inst_to_block(OpCode::SWAP1, None, block);
    vcode.add_inst_to_block(OpCode::POP, None, block);
    vcode.add_inst_to_block(OpCode::SWAP1, None, block);
    vcode.add_inst_to_block(OpCode::POP, None, block);

    prune_redundant_opcode_sequences(&mut vcode, &[block]);

    assert_eq!(vcode.block_insns(block).count(), 0);
}

#[test]
fn prune_removes_two_inst_stack_noops() {
    for (first, imm) in [(OpCode::DUP1, None), (OpCode::PUSH1, Some(7u8))] {
        let mut vcode = VCode::<OpCode>::default();
        let block = BlockId(0);

        let inst = vcode.add_inst_to_block(first, None, block);
        if let Some(byte) = imm {
            vcode.inst_imm_bytes.insert((inst, smallvec![byte]));
        }
        vcode.add_inst_to_block(OpCode::POP, None, block);

        prune_redundant_opcode_sequences(&mut vcode, &[block]);

        assert_eq!(vcode.block_insns(block).count(), 0);
    }

    let mut vcode = VCode::<OpCode>::default();
    let block = BlockId(0);
    vcode.add_inst_to_block(OpCode::SWAP1, None, block);
    vcode.add_inst_to_block(OpCode::SWAP1, None, block);

    prune_redundant_opcode_sequences(&mut vcode, &[block]);

    assert_eq!(vcode.block_insns(block).count(), 0);
}

#[test]
fn recursive_entry_lowering_uses_lazy_frame() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1, v1.i256) -> i256 {
block0:
    br v0 block1 block2;

block1:
    return 0.i256;

block2:
    v2.*i256 = alloca i256;
    mstore v2 v1 i256;
    v3.i256 = call %f 1.i1 v1;
    v4.i256 = mload v2 i256;
    v5.i256 = add v3 v4;
    return v5;
}
"#,
    )
    .unwrap();

    let f = find_func(&parsed.module, "f");
    let backend = osaka_backend();
    let prepared = backend
        .prepare_section(work_module_with_entry(&parsed.module, &[f], f))
        .expect("prepare should succeed");
    let function_plan = prepared.function_plan(f).expect("missing function plan");
    assert_eq!(
        function_plan.dyn_sp_plan.entry_init,
        Some(DynSpInitKind::Checked)
    );
    assert!(function_plan.dyn_sp_plan.entry_live_frame);
    assert!(function_plan.frame_summary.lowering.is_some());

    let lowered = backend
        .lower_function(&prepared, f)
        .expect("function lowers");
    let first_mem_op = first_memory_op(&lowered).expect("entry lowering should touch dyn_sp");

    assert_eq!(
        first_mem_op,
        OpCode::MLOAD as u8,
        "recursive lazy frame lowering must read dyn_sp before writing it"
    );
}

#[test]
fn lazy_frame_enters_after_values_combined_with_frame_addresses() {
    // The gas reading only offsets the frame address, so the frame must be
    // entered after it rather than before the read.
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1, v1.i256) -> i256 {
block0:
    v2.i256 = evm_gas;
    br v0 block1 block2;

block1:
    return v2;

block2:
    v3.*i256 = alloca i256;
    v4.i256 = ptr_to_int v3 i256;
    v5.i256 = add v4 v2;
    mstore v5 v1 i256;
    v6.i256 = call %f 1.i1 v1;
    v7.i256 = mload v5 i256;
    v8.i256 = add v6 v7;
    return v8;
}
"#,
    )
    .unwrap();

    let f = find_func(&parsed.module, "f");
    let backend = osaka_backend();
    let prepared = backend
        .prepare_section(work_module_with_entry(&parsed.module, &[f], f))
        .expect("prepare should succeed");
    let function_plan = prepared.function_plan(f).expect("missing function plan");
    assert!(function_plan.frame_summary.lowering.is_some());

    let lowered = backend
        .lower_function(&prepared, f)
        .expect("function lowers");
    let ops: Vec<(u8, &[u8])> = lowered
        .block_order
        .iter()
        .flat_map(|&block| lowered.vcode.block_insns(block))
        .map(|inst| {
            let imm = lowered.vcode.inst_imm_bytes.get(inst);
            (
                lowered.vcode.insts[inst] as u8,
                imm.map_or(&[][..], |(_, bytes)| bytes.as_slice()),
            )
        })
        .collect();
    let gas = ops
        .iter()
        .position(|&(op, _)| op == OpCode::GAS as u8)
        .expect("gas read");
    let enter = ops
        .windows(3)
        .position(|window| {
            window
                == [
                    (OpCode::PUSH1 as u8, &[DYN_SP_SLOT][..]),
                    (OpCode::MLOAD as u8, &[][..]),
                    (OpCode::DUP1 as u8, &[][..]),
                ]
        })
        .expect("frame entry");
    assert!(
        gas < enter,
        "frame entry at op {enter} precedes gas read at op {gas}"
    );
}

#[test]
fn nonrecursive_entry_lowering_skips_dyn_sp_init() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry() {
block0:
    evm_return 0.i8 0.i8;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#,
    )
    .unwrap();

    let entry = find_func(&parsed.module, "entry");
    let backend = osaka_backend();
    let prepared = backend
        .prepare_section(work_module_with_entry(&parsed.module, &[entry], entry))
        .expect("prepare should succeed");
    let function_plan = prepared
        .function_plan(entry)
        .expect("missing function plan");
    assert_eq!(function_plan.dyn_sp_plan.entry_init, None);
    assert!(function_plan.frame_summary.lowering.is_none());

    let lowered = backend
        .lower_function(&prepared, entry)
        .expect("function lowers");
    assert_eq!(
        first_memory_op(&lowered),
        None,
        "entry without dyn-sp init should not emit dyn-sp memory ops"
    );
}

#[test]
fn frameless_recursion_needs_no_dyn_sp() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func private %count(v0.i256) -> i256 {
block0:
    v1.i1 = is_zero v0;
    br v1 block1 block2;
block1:
    return 0.i256;
block2:
    v2.i256 = sub v0 1.i256;
    v3.i256 = call %count v2;
    v4.i256 = add v3 1.i256;
    return v4;
}

func public %entry() {
block0:
    v0.i256 = call %count 3.i256;
    v1.*i256 = evm_malloc 32.i256;
    mstore v1 v0 i256;
    v2.i256 = ptr_to_int v1 i256;
    evm_return v2 32.i256;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#,
    )
    .unwrap();

    let entry = find_func(&parsed.module, "entry");
    let count = find_func(&parsed.module, "count");
    let backend = osaka_backend();
    let prepared = backend
        .prepare_section(work_module_with_entry(
            &parsed.module,
            &[entry, count],
            entry,
        ))
        .expect("prepare should succeed");
    let count_plan = prepared
        .function_plan(count)
        .expect("missing function plan");
    assert!(count_plan.mem_plan.uses_dynamic_frame());
    assert!(!count_plan.mem_plan.has_dynamic_frame());
    for func in [entry, count] {
        let plan = prepared.function_plan(func).expect("missing function plan");
        assert_eq!(plan.dyn_sp_plan.entry_init, None);
        assert!(plan.dyn_sp_plan.frontier_init_calls.is_empty());
        assert!(plan.dyn_sp_plan.checked_frontier_init_calls.is_empty());
        let lowered = backend
            .lower_function(&prepared, func)
            .expect("function lowers");
        assert!(
            !contains_subsequence(
                &lowered_bytes(&lowered),
                &[OpCode::PUSH1 as u8, DYN_SP_SLOT, OpCode::MLOAD as u8]
            ),
            "no frame is ever pushed, so nothing reads the dynamic SP"
        );
    }
}

#[test]
fn recursive_entry_without_live_frame_initializes_dyn_sp_directly() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1) -> i256 {
block0:
    br v0 block1 block2;
 
block1:
    return 0.i256;
 
block2:
    v1.i256 = call %f 1.i1;
    v2.*i256 = alloca i256;
    mstore v2 5.i256 i256;
    v3.i256 = call %sink v2;
    v4.i256 = mload v2 i256;
    v5.i256 = add v1 v3;
    v6.i256 = add v5 v4;
    return v6;
}

func private %sink(v0.*i256) -> i256 {
block0:
    v1.i256 = mload v0 i256;
    return v1;
}

object @Contract {
  section runtime {
    entry %f;
  }
}
"#,
    )
    .unwrap();

    let f = find_func(&parsed.module, "f");
    let backend = osaka_backend();
    let prepared = backend
        .prepare_section(work_module_with_entry(&parsed.module, &[f], f))
        .expect("prepare should succeed");
    let function_plan = prepared.function_plan(f).expect("missing function plan");
    assert_eq!(
        function_plan.dyn_sp_plan.entry_init,
        Some(DynSpInitKind::Always)
    );
    assert!(!function_plan.dyn_sp_plan.entry_live_frame);
    assert!(function_plan.frame_summary.lowering.is_some());

    let lowered = backend
        .lower_function(&prepared, f)
        .expect("function lowers");
    let first_mem_op = first_memory_op(&lowered).expect("entry lowering should touch dyn_sp");
    assert_eq!(
        first_mem_op,
        OpCode::MSTORE as u8,
        "entry without live-frame reentry should initialize dyn_sp directly"
    );
}

#[test]
fn fixed_transient_malloc_keccak_lowers_to_machine_zero_buffer() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i256) -> i256 {
block0:
    v1.*i8 = evm_malloc 32.i256;
    v2.*i256 = bitcast v1 *i256;
    mstore v2 v0 i256;
    v3.i256 = evm_keccak256 v1 32.i256;
    return v3;
}
"#,
    )
    .unwrap();

    let entry = find_func(&parsed.module, "entry");
    let backend = osaka_backend();
    let prepared = backend
        .prepare_section(work_module_with_entry(&parsed.module, &[entry], entry))
        .expect("prepare should succeed");

    let dumped = prepared.module().func_store.view(entry, |function| {
        FuncWriter::new(entry, function).dump_string()
    });
    assert!(
        dumped.contains("evm_mstore 0.i256"),
        "fixed transient store should use address zero in machine IR:\n{dumped}"
    );
    assert!(
        dumped.contains("evm_keccak256 0.i256 32.i256"),
        "fixed transient keccak should use address zero in machine IR:\n{dumped}"
    );
    assert!(
        !dumped.contains("evm_malloc") && !dumped.contains("bitcast"),
        "machine IR should not retain malloc/cast operations:\n{dumped}"
    );

    let lowered = backend
        .lower_function(&prepared, entry)
        .expect("entry lowers");
    let bytes = lowered_bytes(&lowered);
    assert!(
        contains_subsequence(
            &bytes,
            &[
                OpCode::PUSH0 as u8,
                OpCode::MSTORE as u8,
                OpCode::PUSH1 as u8,
                0x20,
                OpCode::PUSH0 as u8,
                OpCode::KECCAK256 as u8,
            ],
        ),
        "expected PUSH0/MSTORE/PUSH1 0x20/PUSH0/KECCAK256 sequence, got {bytes:?}"
    );
    assert!(
        !contains_subsequence(&bytes, &[OpCode::SWAP1 as u8, OpCode::DUP2 as u8]),
        "fixed zero buffer should not lower through SWAP1 DUP2: {bytes:?}"
    );
}

#[test]
fn fixed_transient_malloc_return_lowers_to_machine_zero_buffer() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i256) {
block0:
    v1.*i8 = evm_malloc 32.i256;
    v2.*i256 = bitcast v1 *i256;
    mstore v2 v0 i256;
    evm_return v1 32.i256;
}
"#,
    )
    .unwrap();

    let entry = find_func(&parsed.module, "entry");
    let backend = osaka_backend();
    let prepared = backend
        .prepare_section(work_module_with_entry(&parsed.module, &[entry], entry))
        .expect("prepare should succeed");

    let dumped = prepared.module().func_store.view(entry, |function| {
        FuncWriter::new(entry, function).dump_string()
    });
    assert!(
        dumped.contains("evm_mstore 0.i256"),
        "fixed transient store should use address zero in machine IR:\n{dumped}"
    );
    assert!(
        dumped.contains("evm_return 0.i256 32.i256"),
        "fixed transient return should use address zero in machine IR:\n{dumped}"
    );
    assert!(
        !dumped.contains("evm_malloc") && !dumped.contains("bitcast"),
        "machine IR should not retain malloc/cast operations:\n{dumped}"
    );

    let lowered = backend
        .lower_function(&prepared, entry)
        .expect("entry lowers");
    let bytes = lowered_bytes(&lowered);
    assert!(
        contains_subsequence(
            &bytes,
            &[
                OpCode::PUSH0 as u8,
                OpCode::MSTORE as u8,
                OpCode::PUSH1 as u8,
                0x20,
                OpCode::PUSH0 as u8,
                OpCode::RETURN as u8,
            ],
        ),
        "expected PUSH0/MSTORE/PUSH1 0x20/PUSH0/RETURN sequence, got {bytes:?}"
    );
    assert!(
        !contains_subsequence(&bytes, &[OpCode::SWAP1 as u8, OpCode::DUP2 as u8]),
        "fixed zero buffer should not lower through SWAP1 DUP2: {bytes:?}"
    );
}

fn prepared_func_dump(src: &str, func_name: &str) -> String {
    let parsed = parse_module(src).expect("module parses");
    let funcs = parsed.module.funcs();
    let entry = find_func(&parsed.module, func_name);
    let backend = osaka_backend();
    let prepared = backend
        .prepare_section(work_module_with_entry(&parsed.module, &funcs, entry))
        .expect("prepare should succeed");

    prepared.module().func_store.view(entry, |function| {
        FuncWriter::new(entry, function).dump_string()
    })
}

#[test]
fn non_terminal_private_transient_malloc_lowers_to_static_slot_with_persistent_heap() {
    let dumped = prepared_func_dump(
        r#"
target = "evm-ethereum-osaka"

func private %mk(v0.i256) -> *i8 {
block0:
    v1.*i8 = evm_malloc 32.i256;
    v2.i256 = ptr_to_int v1 i256;
    mstore v2 v0 i256;
    return v1;
}

func public %entry(v0.i1, v1.i256) -> i256 {
block0:
    br v0 block1 block2;

block1:
    v2.*i8 = evm_malloc 64.i256;
    v3.i256 = ptr_to_int v2 i256;
    mstore v3 v1 i256;
    v4.i256 = add v3 32.i256;
    mstore v4 v1 i256;
    v5.i256 = evm_keccak256 v3 64.i256;
    return v5;

block2:
    v6.*i8 = call %mk v1;
    v7.i256 = ptr_to_int v6 i256;
    return v7;
}
"#,
        "entry",
    );

    assert!(
        dumped.contains("evm_keccak256"),
        "test should contain the private scratch consumer:\n{dumped}"
    );
    assert!(
        !dumped.contains("evm_mload 64.i256"),
        "private transient malloc should not read the heap free pointer:\n{dumped}"
    );
    assert!(
        !dumped.contains("evm_malloc") && !dumped.contains("ptr_to_int"),
        "machine IR should replace the malloc address with a static slot:\n{dumped}"
    );
}

#[test]
fn disjoint_private_transient_mallocs_pack_into_same_static_slot() {
    let dumped = prepared_func_dump(
        r#"
target = "evm-ethereum-osaka"

func private %mk(v0.i256) -> *i8 {
block0:
    v1.*i8 = evm_malloc 32.i256;
    v2.i256 = ptr_to_int v1 i256;
    mstore v2 v0 i256;
    return v1;
}

func public %entry(v0.i256) -> i256 {
block0:
    v1.*i8 = evm_malloc 64.i256;
    v2.i256 = ptr_to_int v1 i256;
    mstore v2 v0 i256;
    v3.i256 = evm_keccak256 v2 64.i256;
    v4.*i8 = evm_malloc 64.i256;
    v5.i256 = ptr_to_int v4 i256;
    mstore v5 v0 i256;
    v6.i256 = evm_keccak256 v5 64.i256;
    v7.i256 = add v3 v6;
    return v7;
}
"#,
        "entry",
    );

    let keccak_bases: Vec<_> = dumped
        .lines()
        .filter_map(|line| {
            line.split("evm_keccak256 ")
                .nth(1)
                .and_then(|tail| tail.split_whitespace().next())
        })
        .collect();
    assert_eq!(
        keccak_bases.len(),
        2,
        "test should contain two private scratch consumers:\n{dumped}"
    );
    assert_eq!(
        keccak_bases[0], keccak_bases[1],
        "disjoint private buffers should share the packed static slot:\n{dumped}"
    );
    assert!(
        !dumped.contains("evm_mload 64.i256"),
        "packed private buffers should not use transient heap bases:\n{dumped}"
    );
}

#[test]
fn precompile_results_keep_private_loop_buffers_transient_until_a_pointer_is_exposed() {
    for (exposure, expected_transient) in [
        ("", true),
        (
            "v20.*i8 = evm_malloc 32.i256;\n    v21.i256 = ptr_to_int v20 i256;\n    evm_sstore 0.i256 v21;",
            false,
        ),
    ] {
        // The call keeps unknown words a barrier for every earlier buffer, as in
        // a contract entry: only exposing a pointer makes the digests unknown.
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
func private %noop() {{
block0:
    return;
}}
func public %entry() {{
block0:
    call %noop;
    {exposure}
    v0.i256 = evm_calldata_load 0.i256;
    jump block1;
block1:
    v2.i256 = phi (0.i256 block0) (v13 block2);
    v3.i256 = phi (0.i256 block0) (v12 block2);
    v4.i1 = lt v2 v0;
    br v4 block2 block3;
block2:
    v9.*i8 = evm_malloc 64.i256;
    v10.i256 = ptr_to_int v9 i256;
    mstore v10 v3 i256;
    v11.i256 = add v10 32.i256;
    mstore v11 v2 i256;
    v14.i256 = evm_gas;
    v15.i256 = evm_static_call v14 2.i256 v10 64.i256 v10 32.i256;
    v12.i256 = mload v10 i256;
    v13.i256 = add v2 1.i256;
    jump block1;
block3:
    mstore 0.i256 v3 i256;
    evm_return 0.i256 32.i256;
}}
"#
        );
        let parsed = parse_module(&source).expect("loop parses");
        let entry = find_func(&parsed.module, "entry");
        let backend = osaka_backend();
        let digest_buffer = parsed.module.func_store.view(entry, |function| {
            function
                .layout
                .iter_all_insts()
                .find(|&inst| {
                    matches!(backend.isa.inst_set().resolve_inst(function.dfg.inst(inst)),
                        EvmInstKind::EvmMalloc(malloc)
                        if prepare::value_imm_u32(function, *malloc.size()) == Some(64))
                })
                .unwrap()
        });
        let placement = compute_test_memory_placement(&parsed.module, &backend, entry, &[]);
        assert_eq!(
            placement.funcs[&entry]
                .mem_plan
                .transient_mallocs
                .contains(&digest_buffer),
            expected_transient,
            "{exposure}"
        );
    }
}

#[test]
fn unknown_scalar_words_do_not_retain_private_loop_hash_buffers() {
    for (read, stored, expected_transient) in [
        ("v8.i256 = add v6 0.i256;", "v8", true),
        (
            "v14.i256 = shl 5.i256 v2;\n    v7.i256 = add v1 v14;\n    v8.i256 = mload v7 i256;",
            "v8",
            true,
        ),
        (
            "v7.*i256 = int_to_ptr v6 *i256;\n    v8.i256 = mload v7 i256;",
            "v8",
            false,
        ),
        (
            "v7.*[i256; 1] = int_to_ptr v1 *[i256; 1];\n    v14.*i256 = gep v7 0.i256 v6;\n    v8.i256 = mload v14 i256;",
            "v8",
            false,
        ),
        ("v8.i256 = evm_keccak256 v1 v6;", "v8", false),
        (
            "v7.i256 = add v2 96.i256;\n    v8.i256 = evm_mload v7;",
            "v8",
            false,
        ),
        (
            "v7.i256 = xor v6 1.i256;\n    v8.i256 = evm_mload v7;",
            "v8",
            false,
        ),
        ("v8.i256 = add v6 0.i256;", "v10", false),
    ] {
        // Storing a pointer exposes it to a reentrant frame, so the return
        // data copied into `v0` may hold pointers: its words are unknown.
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
func public %entry() {{
block0:
    v18.i256 = evm_return_data_size;
    v17.i256 = evm_udiv v18 32.i256;
    v19.i256 = mul v17 32.i256;
    v0.*i8 = evm_malloc v19;
    v1.i256 = ptr_to_int v0 i256;
    evm_sstore 0.i256 v1;
    evm_return_data_copy v1 0.i256 v19;
    jump block1;
block1:
    v2.i256 = phi (0.i256 block0) (v13 block2);
    v3.i256 = phi (0.i256 block0) (v12 block2);
    v4.i1 = lt v2 v17;
    br v4 block2 block3;
block2:
    v6.i256 = mload v1 i256;
    {read}
    v9.*i8 = evm_malloc 64.i256;
    v10.i256 = ptr_to_int v9 i256;
    mstore v10 {stored} i256;
    v11.i256 = add v10 32.i256;
    mstore v11 v3 i256;
    v12.i256 = evm_keccak256 v10 64.i256;
    v13.i256 = add v2 1.i256;
    jump block1;
block3:
    mstore 0.i256 v3 i256;
    evm_return 0.i256 32.i256;
}}
"#
        );
        let parsed = parse_module(&source).expect("loop parses");
        let entry = find_func(&parsed.module, "entry");
        let backend = osaka_backend();
        let hash_malloc = parsed.module.func_store.view(entry, |function| {
            function
                .layout
                .iter_all_insts()
                .find(|&inst| {
                    matches!(backend.isa.inst_set().resolve_inst(function.dfg.inst(inst)),
                        EvmInstKind::EvmMalloc(malloc)
                        if prepare::value_imm_u32(function, *malloc.size()) == Some(64))
                })
                .unwrap()
        });
        let placement = compute_test_memory_placement(&parsed.module, &backend, entry, &[]);
        assert_eq!(
            placement.funcs[&entry]
                .mem_plan
                .transient_mallocs
                .contains(&hash_malloc),
            expected_transient,
            "read={read}, stored={stored}"
        );
    }
}

#[test]
fn private_memzero_uses_fixed_buffer_only_with_bounded_accesses() {
    // The parameter keeps the entry's free pointer from being known fresh, so
    // only the fixed-buffer rule can turn the heap base into a constant.
    for (offset, len, fixed) in [(0, 64, true), (32, 32, true), (32, 64, false)] {
        let dumped = prepared_func_dump(
            &format!(
                r#"
target = "evm-ethereum-osaka"

func public %entry(v9.i256) -> i256 {{
block0:
    v0.*i8 = evm_malloc 64.i256;
    v1.i256 = ptr_to_int v0 i256;
    v2.i256 = add v1 {offset}.i256;
    memzero v2 {len}.i256;
    v3.i256 = evm_keccak256 v1 64.i256;
    return v3;
}}
"#
            ),
            "entry",
        );
        assert_eq!(
            !dumped.contains("evm_mload 64.i256"),
            fixed,
            "offset={offset}, len={len}:\n{dumped}"
        );
    }
}

#[test]
fn dynamic_private_buffers_require_matching_allocation_extents() {
    for (offset, len, fixed) in [(0, "v0", true), (1, "v0", false), (0, "v1", false)] {
        let dumped = prepared_func_dump(
            &format!(
                r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i256, v1.i256) -> i256 {{
block0:
    v2.*i8 = evm_malloc v0;
    v3.i256 = ptr_to_int v2 i256;
    v4.i256 = add v3 {offset}.i256;
    evm_calldata_copy v4 0.i256 {len};
    v5.i256 = evm_keccak256 v4 {len};
    return v5;
}}
"#
            ),
            "entry",
        );
        assert_eq!(
            !dumped.contains("evm_mload 64.i256"),
            fixed,
            "offset={offset}, len={len}:\n{dumped}"
        );
    }
}

#[test]
fn dynamic_private_transient_access_len_keeps_heap_base() {
    let dumped = prepared_func_dump(
        r#"
target = "evm-ethereum-osaka"

func private %mk(v0.i256) -> *i8 {
block0:
    v1.*i8 = evm_malloc 32.i256;
    v2.i256 = ptr_to_int v1 i256;
    mstore v2 v0 i256;
    return v1;
}

func public %entry(v0.i1, v1.i256, v2.i256) -> i256 {
block0:
    br v0 block1 block2;

block1:
    v3.*i8 = evm_malloc 64.i256;
    v4.i256 = ptr_to_int v3 i256;
    mstore v4 v2 i256;
    v5.i256 = evm_keccak256 v4 v1;
    return v5;

block2:
    v6.*i8 = call %mk v2;
    v7.i256 = ptr_to_int v6 i256;
    return v7;
}
"#,
        "entry",
    );

    assert!(
        dumped.contains("evm_mload 64.i256"),
        "dynamic private access length must retain the heap-derived base:\n{dumped}"
    );
}

#[test]
fn terminal_private_checked_malloc_lowers_to_fixed_buffer_with_persistent_heap() {
    let dumped = prepared_func_dump(
        r#"
target = "evm-ethereum-osaka"

func private %mk(v0.i256) -> *i8 {
block0:
    v1.*i8 = evm_malloc 32.i256;
    v2.i256 = ptr_to_int v1 i256;
    mstore v2 v0 i256;
    return v1;
}

func public %entry(v0.i1, v1.i256) {
block0:
    br v0 block1 block4;

block1:
    v2.*i8 = evm_malloc 64.i256;
    v3.i256 = ptr_to_int v2 i256;
    mstore v3 v1 i256;
    (v4.i256, v5.i1) = uaddo v3 32.i256;
    br v5 block2 block3;

block2:
    evm_revert 0.i256 0.i256;

block3:
    mstore v4 v1 i256;
    evm_return v3 64.i256;

block4:
    v6.*i8 = call %mk v1;
    v7.i256 = ptr_to_int v6 i256;
    evm_return v7 32.i256;
}
"#,
        "entry",
    );

    assert!(
        !dumped.contains("evm_mload 64.i256"),
        "terminal-private malloc should not lower through the heap free pointer:\n{dumped}"
    );
    assert!(
        !dumped.contains("uaddo") && !dumped.contains(" lt "),
        "fixed terminal buffer should fold checked address arithmetic:\n{dumped}"
    );
}

#[test]
fn terminal_private_malloc_keeps_heap_base_when_pointer_value_escapes_in_payload() {
    // The parameter keeps the entry's free pointer from being known fresh.
    let dumped = prepared_func_dump(
        r#"
target = "evm-ethereum-osaka"

func public %entry(v9.i256) {
block0:
    v0.*i8 = evm_malloc 32.i256;
    v1.i256 = ptr_to_int v0 i256;
    mstore v1 v1 i256;
    evm_return v1 32.i256;
}
"#,
        "entry",
    );

    assert!(
        dumped.contains("evm_mload 64.i256"),
        "malloc address stored into returned bytes must remain heap-based:\n{dumped}"
    );
}

#[test]
fn terminal_private_checked_malloc_keeps_heap_base_when_overflow_flag_escapes() {
    let dumped = prepared_func_dump(
        r#"
target = "evm-ethereum-osaka"

func private %mk(v0.i256) -> *i8 {
block0:
    v1.*i8 = evm_malloc 32.i256;
    v2.i256 = ptr_to_int v1 i256;
    mstore v2 v0 i256;
    return v1;
}

func public %entry(v0.i1, v1.i256) {
block0:
    br v0 block1 block2;

block1:
    v2.*i8 = evm_malloc 64.i256;
    v3.i256 = ptr_to_int v2 i256;
    (v4.i256, v5.i1) = uaddo v3 32.i256;
    v6.i256 = zext v5 i256;
    mstore v3 v6 i256;
    evm_return v3 32.i256;

block2:
    v7.*i8 = call %mk v1;
    v8.i256 = ptr_to_int v7 i256;
    evm_return v8 32.i256;
}
"#,
        "entry",
    );

    assert!(
        dumped.contains("evm_mload 64.i256"),
        "observable malloc-derived overflow flag must keep heap-based placement:\n{dumped}"
    );
}

#[test]
fn terminal_return_payload_write_does_not_reserve_arena_base() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func private %callee() -> i256 {
block0:
    v0.*i256 = alloca i256;
    mstore v0 3.i256 i256;
    v1.i256 = mload v0 i256;
    return v1;
}

func public %entry() {
block0:
    v0.i256 = call %callee;
    mstore 0.i32 v0 i256;
    evm_return 0.i8 32.i8;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#,
    )
    .unwrap();

    let funcs = parsed.module.funcs();
    let callee = find_func(&parsed.module, "callee");
    let entry = find_func(&parsed.module, "entry");
    let backend = osaka_backend();
    let prepared = backend
        .prepare_section(work_module_with_entry(&parsed.module, &funcs, entry))
        .expect("prepare should succeed");

    assert_eq!(prepared.section_plan().arena_base, 0);
    assert_eq!(
        prepared
            .function_plan(callee)
            .expect("missing callee plan")
            .mem_plan
            .scratch_words,
        1
    );
}

#[test]
fn terminal_return_payload_read_across_call_reserves_arena_base() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func private %callee() -> i256 {
block0:
    v0.*i256 = alloca i256;
    mstore v0 3.i256 i256;
    v1.i256 = mload v0 i256;
    return v1;
}

func public %entry() {
block0:
    mstore 0.i32 7.i256 i256;
    v0.i256 = call %callee;
    evm_return 0.i8 32.i8;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#,
    )
    .unwrap();

    let funcs = parsed.module.funcs();
    let entry = find_func(&parsed.module, "entry");
    let backend = osaka_backend();
    let prepared = backend
        .prepare_section(work_module_with_entry(&parsed.module, &funcs, entry))
        .expect("prepare should succeed");

    assert_eq!(prepared.section_plan().arena_base, 0x20);
}

fn prepare_section_error(src: &str) -> String {
    let parsed = parse_module(src).expect("module parses");
    let funcs = parsed.module.funcs();
    let entry = find_func(&parsed.module, "entry");
    osaka_backend()
        .prepare_section(work_module_with_entry(&parsed.module, &funcs, entry))
        .err()
        .expect("prepare should fail")
}

#[test]
fn fixed_start_dynamic_length_accesses_are_rejected() {
    let cases = [
        // A compiler-owned frame word at 0x200 is live across the copy.
        (
            r#"
target = "evm-ethereum-osaka"
type @Frame = {i256, i256, i256, i256, i256, i256, i256, i256, i256, i256, i256, i256};
func public %entry() {
block0:
    v0.*@Frame = alloca @Frame;
    v1.*i256 = gep v0 0.i256 11.i256;
    mstore v1 7.i256 i256;
    v2.i256 = evm_calldata_load 0.i32;
    evm_calldata_copy 512.i256 32.i256 v2;
    v3.i256 = mload v1 i256;
    mstore 0.i32 v3 i256;
    evm_return 0.i8 32.i8;
}
object @Contract { section runtime { entry %entry; } }
"#,
            "fixed address 0x200 in %entry has a dynamic length: `evm_calldata_copy 512.i256 32.i256 v2;`",
        ),
        // Heap memory sits above the arena, so no layout keeps it below the copy.
        (
            r#"
target = "evm-ethereum-osaka"
func public %entry() {
block0:
    v0.*i8 = evm_malloc 32.i256;
    v1.*i256 = bitcast v0 *i256;
    mstore v1 7.i256 i256;
    v2.i256 = evm_calldata_load 0.i32;
    evm_calldata_copy 160.i256 32.i256 v2;
    v3.i256 = mload v1 i256;
    mstore 0.i32 v3 i256;
    evm_return 0.i8 32.i8;
}
object @Contract { section runtime { entry %entry; } }
"#,
            "fixed address 0xa0 in %entry has a dynamic length",
        ),
        // The buffer outlives its writer, so any function running before the
        // reader could overwrite it.
        (
            r#"
target = "evm-ethereum-osaka"
func inline(never) private %writer(v0.i256) {
block0:
    evm_calldata_copy 512.i256 32.i256 v0;
    return;
}
func inline(never) private %reader(v0.i256) {
block0:
    evm_return 512.i256 v0;
}
func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i32;
    call %writer v0;
    call %reader v0;
    evm_stop;
}
object @Contract { section runtime { entry %entry; } }
"#,
            "fixed address 0x200 in %",
        ),
        // A payload that the preceding write does not produce reads unreserved memory.
        (
            r#"
target = "evm-ethereum-osaka"
func public %entry() {
block0:
    mstore 0.i32 7.i256 i256;
    v0.i256 = evm_calldata_load 0.i32;
    evm_return 0.i256 v0;
}
object @Contract { section runtime { entry %entry; } }
"#,
            "fixed address 0x0 in %entry has a dynamic length: `evm_return 0.i256 v0;`",
        ),
    ];

    for (src, expected) in cases {
        let err = prepare_section_error(src);
        assert!(err.contains(expected), "expected `{expected}` in: {err}");
    }
}

#[test]
fn dynamic_terminal_payload_write_does_not_reserve_arena_base() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func private %callee() -> i256 {
block0:
    v0.*i256 = alloca i256;
    mstore v0 3.i256 i256;
    v1.i256 = mload v0 i256;
    return v1;
}

func public %entry() {
block0:
    v0.i256 = call %callee;
    v1.i256 = evm_return_data_size;
    evm_return_data_copy 0.i256 0.i256 v1;
    evm_revert 0.i256 v1;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#,
    )
    .unwrap();

    let funcs = parsed.module.funcs();
    let callee = find_func(&parsed.module, "callee");
    let entry = find_func(&parsed.module, "entry");
    let prepared = osaka_backend()
        .prepare_section(work_module_with_entry(&parsed.module, &funcs, entry))
        .expect("prepare should succeed");

    assert_eq!(prepared.section_plan().arena_base, 0);
    assert_eq!(
        prepared
            .function_plan(callee)
            .expect("missing callee plan")
            .mem_plan
            .scratch_words,
        1
    );
}

#[test]
fn return_escape_clamp_uses_caller_transitive_clobber_bound() {
    let ctx = plan_test_ctx_from_src(
        r#"
target = "evm-ethereum-osaka"

func public %sum8(v0.i256, v1.i256, v2.i256, v3.i256, v4.i256, v5.i256, v6.i256, v7.i256) -> i256 {
block0:
    v8.i256 = add v0 v1;
    v9.i256 = add v2 v3;
    v10.i256 = add v4 v5;
    v11.i256 = add v6 v7;
    v12.i256 = add v8 v9;
    v13.i256 = add v10 v11;
    v14.i256 = add v12 v13;
    return v14;
}

func public %spill(v0.i256, v1.i256, v2.i256, v3.i256, v4.i256, v5.i256, v6.i256, v7.i256) -> i256 {
block1:
    v8.i256 = add v0 v1;
    v9.i256 = add v2 v3;
    v10.i256 = add v4 v5;
    v11.i256 = add v6 v7;
    v12.i256 = add v8 v9;
    v13.i256 = add v10 v11;
    v14.i256 = add v12 v13;
    jump block2;

block2:
    v15.i256 = phi (v14 block1) (v19 block2);
    v16.i256 = call %sum8 v0 v1 v2 v3 v4 v5 v6 v7;
    v17.i256 = call %sum8 v8 v9 v10 v11 v12 v13 v14 v15;
    v18.i256 = add v16 v17;
    v19.i256 = add v7 v18;
    v20.i1 = gt v19 1000.i256;
    br v20 block3 block2;

block3:
    return v18;
}

func public %mk() -> *i256 {
block0:
    v0.*i8 = evm_malloc 32.i256;
    v1.*i256 = bitcast v0 *i256;
    mstore v1 111.i256 i256;
    return v1;
}

func public %main(v0.i256, v1.i256, v2.i256, v3.i256, v4.i256, v5.i256, v6.i256, v7.i256) -> i256 {
block0:
    v8.*i256 = call %mk;
    v9.i256 = call %spill v0 v1 v2 v3 v4 v5 v6 v7;
    v10.i256 = mload v8 i256;
    v11.i256 = add v9 v10;
    return v11;
}
"#,
    );

    let mk = ctx.names["mk"];
    let main = ctx.names["main"];
    let schedule = crate::module_analysis::CallGraphSchedule::compute(&ctx.module, &ctx.funcs);
    let abs_clobber_words = compute_abs_clobber_words(&schedule, &ctx.plan);
    let clamp_words = compute_return_escape_caller_clamp_words(&schedule, &ctx.plan);

    assert_eq!(clamp_words[&mk], abs_clobber_words[&main]);
}

#[test]
fn return_escape_clamp_uses_reserved_static_chain_layout() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %reserve_anchor() {
block0:
    return;
}

func public %use(v0.*i256) -> i256 {
block0:
    v1.i256 = mload v0 i256;
    return v1;
}

func public %mk() -> *i256 {
block0:
    v0.*i8 = evm_malloc 32.i256;
    v1.*i256 = bitcast v0 *i256;
    mstore v1 111.i256 i256;
    return v1;
}

func public %decode() -> i256 {
block0:
    v0.*i256 = alloca i256;
    mstore v0 7.i256 i256;
    v1.i256 = call %use v0;
    return v1;
}

func public %main() -> i256 {
block0:
    v0.*i256 = call %mk;
    v1.i256 = call %decode;
    v2.i256 = mload v0 i256;
    v3.i256 = add v1 v2;
    return v3;
}
"#,
    )
    .expect("module parses");
    let funcs = parsed.module.funcs();
    let backend = osaka_backend();
    let ptr_escape = compute_ptr_escape_summaries(&parsed.module, &funcs, &backend.isa);

    let mut analyses = FxHashMap::default();
    for &func in &funcs {
        parsed.module.func_store.modify(func, |function| {
            analyses.insert(
                func,
                compute_test_pre_analysis(function, &parsed.module.ctx, &backend, &ptr_escape),
            );
        });
    }

    let mut names = FxHashMap::default();
    for &func in &funcs {
        let name = parsed
            .module
            .ctx
            .func_sig(func, |sig| sig.name().to_string());
        names.insert(name, func);
    }

    let reserve_words = FxHashMap::from_iter([(
        names["reserve_anchor"],
        BackendSpillReserve {
            scratch_words: 0,
            stable_words: 8,
        },
    )]);
    let schedule = crate::module_analysis::CallGraphSchedule::compute(&parsed.module, &funcs);
    let allocation_addrs = fixed_slots::allocation_addresses(
        &parsed.module,
        &funcs,
        names["main"],
        &[],
        &analyses,
        &backend.isa,
        &ptr_escape,
    );
    let fixed_reservations = prepare::scan_fixed_reservations(
        &parsed.module,
        &funcs,
        names["main"],
        &[],
        &backend,
        &allocation_addrs,
    )
    .expect("fixed reservations");
    let placement = machine::placement::compute_semantic_memory_placement(
        &parsed.module,
        machine::placement::MemoryPlacementSection {
            schedule: &schedule,
            fixed_reservations: &fixed_reservations,
            funcs: &funcs,
            entry: names["main"],
            includes: &[],
        },
        &analyses,
        &ptr_escape,
        &FxHashSet::default(),
        &backend,
        &BackendSpillPlan {
            reserves: reserve_words,
            malloc_bounds: FxHashMap::default(),
        },
    );

    let mk = names["mk"];
    let decode = names["decode"];
    let mk_plan = &placement.funcs[&mk].mem_plan;
    let decode_end_words = placement.funcs[&decode].mem_plan.abs_words_end();
    assert!(
        mk_plan.return_escape_caller_abs_words >= decode_end_words,
        "return-escaping malloc clamp must include the post-reserve sibling callee frame"
    );

    let malloc = parsed.module.func_store.view(mk, |function| {
        function
            .layout
            .iter_all_insts()
            .find(|&inst| {
                matches!(
                    backend.isa.inst_set().resolve_inst(function.dfg.inst(inst)),
                    EvmInstKind::EvmMalloc(_)
                )
            })
            .expect("mk has a malloc")
    });
    let min_base = match placement.funcs[&mk].malloc_placements[&malloc] {
        machine::placement::MallocPlacement::Heap { min_base, .. } => min_base,
        machine::placement::MallocPlacement::Fixed { base, .. } => base,
    };
    let min_base_words = min_base
        .checked_sub(mk_plan.arena_base)
        .expect("malloc min base below arena")
        / WORD_BYTES;
    assert!(
        min_base_words >= decode_end_words,
        "malloc min base must not overlap the sibling callee's reserved static frame"
    );
}

fn compute_test_memory_placement(
    module: &Module,
    backend: &EvmBackend,
    entry: FuncRef,
    includes: &[FuncRef],
) -> EvmMemoryPlacementPlan {
    let funcs = module.funcs();
    let ptr_escape = compute_ptr_escape_summaries(module, &funcs, &backend.isa);
    let mut analyses = FxHashMap::default();
    for &func in &funcs {
        module.func_store.modify(func, |function| {
            analyses.insert(
                func,
                compute_test_pre_analysis(function, &module.ctx, backend, &ptr_escape),
            );
        });
    }
    let schedule = CallGraphSchedule::compute(module, &funcs);
    let allocation_addrs = fixed_slots::allocation_addresses(
        module,
        &funcs,
        entry,
        includes,
        &analyses,
        &backend.isa,
        &ptr_escape,
    );
    let fixed_reservations = prepare::scan_fixed_reservations(
        module,
        &funcs,
        entry,
        includes,
        backend,
        &allocation_addrs,
    )
    .expect("fixed reservations");
    compute_semantic_memory_placement(
        module,
        MemoryPlacementSection {
            schedule: &schedule,
            fixed_reservations: &fixed_reservations,
            funcs: &funcs,
            entry,
            includes,
        },
        &analyses,
        &ptr_escape,
        &FxHashSet::default(),
        backend,
        &BackendSpillPlan::default(),
    )
}

#[test]
fn caller_free_ptr_floor_reaches_callee_malloc() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %clobber_then_read(v0.*i256) -> i256 {
block0:
    jump block1;
block1:
    v1.*i8 = evm_malloc 32.i256;
    v2.*i256 = bitcast v1 *i256;
    mstore v2 v2 i256;
    v3.i256 = mload v0 i256;
    return v3;
}

func public %main() -> i256 {
block0:
    v0.*i8 = evm_malloc 32.i256;
    v1.*i256 = bitcast v0 *i256;
    mstore v1 111.i256 i256;
    v2.i256 = call %clobber_then_read v1;
    return v2;
}

func public %entry() {
block0:
    v0.i256 = call %main;
    mstore 0.i32 v0 i256;
    evm_return 0.i8 32.i8;
}
"#,
    )
    .expect("module parses");
    let backend = osaka_backend();
    let clobber = find_func(&parsed.module, "clobber_then_read");
    let entry = find_func(&parsed.module, "entry");
    let placement = compute_test_memory_placement(&parsed.module, &backend, entry, &[]);
    let malloc = parsed.module.func_store.view(clobber, |function| {
        function
            .layout
            .iter_all_insts()
            .find(|&inst| {
                matches!(
                    backend.isa.inst_set().resolve_inst(function.dfg.inst(inst)),
                    EvmInstKind::EvmMalloc(_)
                )
            })
            .expect("clobber_then_read has a malloc")
    });
    assert_eq!(placement.global_dyn_base, 0x60);
    assert_eq!(
        placement.funcs[&clobber].free_ptr_floor_before_malloc[&malloc],
        Some(placement.global_dyn_base)
    );
}

#[test]
fn callee_malloc_exit_floor_reaches_later_callee() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %alloc() -> i256 {
block0:
    v0.*i8 = evm_malloc 32.i256;
    v1.i256 = ptr_to_int v0 i256;
    jump block1;
block1:
    return v1;
}

func public %scratch(v0.i256) -> i256 {
block0:
    v1.*i8 = evm_malloc 32.i256;
    v2.i256 = ptr_to_int v1 i256;
    mstore v2 v2 i256;
    return v0;
}

func public %entry() {
block0:
    v0.i256 = call %alloc;
    v1.i256 = call %scratch v0;
    mstore 0.i32 v1 i256;
    evm_return 0.i8 32.i8;
}
"#,
    )
    .expect("module parses");
    let backend = osaka_backend();
    let scratch = find_func(&parsed.module, "scratch");
    let entry = find_func(&parsed.module, "entry");
    let placement = compute_test_memory_placement(&parsed.module, &backend, entry, &[]);
    let malloc = parsed.module.func_store.view(scratch, |function| {
        function
            .layout
            .iter_all_insts()
            .find(|&inst| {
                matches!(
                    backend.isa.inst_set().resolve_inst(function.dfg.inst(inst)),
                    EvmInstKind::EvmMalloc(_)
                )
            })
            .expect("scratch has a malloc")
    });
    let min_base = match placement.funcs[&scratch].malloc_placements[&malloc] {
        machine::placement::MallocPlacement::Heap { min_base, .. } => min_base,
        machine::placement::MallocPlacement::Fixed { base, .. } => base,
    };
    assert_eq!(
        placement.funcs[&scratch].free_ptr_floor_before_malloc[&malloc],
        Some(min_base)
    );
}

#[test]
fn free_ptr_floor_meets_cfg_edges_and_initial_entry_state() {
    for (body, expected) in [
        (
            "block0:\n    evm_mstore 64.i256 512.i256;\n    jump block1;\nblock1:",
            Some(512),
        ),
        (
            "block0:\n    br v0 block1 block2;\nblock1:\n    evm_mstore 64.i256 512.i256;\n    jump block3;\nblock2:\n    evm_mstore 64.i256 768.i256;\n    jump block3;\nblock3:",
            Some(512),
        ),
        (
            "block0:\n    br v0 block1 block2;\nblock1:\n    evm_mstore 64.i256 512.i256;\n    jump block3;\nblock2:\n    evm_mstore 64.i256 v1;\n    jump block3;\nblock3:",
            None,
        ),
        (
            "block0:\n    evm_mstore 64.i256 512.i256;\n    jump block1;\nblock1:\n    call %clobber v1;",
            None,
        ),
        // A computed address never reaches the free-pointer slot.
        (
            "block0:\n    evm_mstore 64.i256 512.i256;\n    mstore v1 7.i256 i256;\n    jump block1;\nblock1:",
            Some(512),
        ),
        // `restore` hands back the free pointer it was called with.
        (
            "block0:\n    evm_mstore 64.i256 512.i256;\n    jump block1;\nblock1:\n    call %restore v1;",
            Some(512),
        ),
        // `abort_clobber` writes the slot only on a path that never returns.
        (
            "block0:\n    evm_mstore 64.i256 512.i256;\n    jump block1;\nblock1:\n    call %abort_clobber v0 v1;",
            Some(512),
        ),
        ("block0:", None),
    ] {
        let exit = if body == "block0:" {
            "br v0 block0 block1;\nblock1:\n    return v3;"
        } else {
            "return v3;"
        };
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
func private %probe(v0.i1, v1.i256) -> i256 {{
{body}
    v2.*i8 = evm_malloc 32.i256;
    v3.i256 = ptr_to_int v2 i256;
    {exit}
}}
func private %clobber(v0.i256) {{
block0:
    evm_mstore 64.i256 v0;
    return;
}}
func private %restore(v0.i256) {{
block0:
    v1.i256 = mload 64.i256 i256;
    v2.*i8 = evm_malloc 32.i256;
    v3.i256 = ptr_to_int v2 i256;
    mstore v3 v0 i256;
    mstore 64.i256 v1 i256;
    return;
}}
func private %abort_clobber(v0.i1, v1.i256) {{
block0:
    br v0 block1 block2;
block1:
    evm_mstore 64.i256 v1;
    evm_revert 0.i256 0.i256;
block2:
    return;
}}
func public %entry() {{
block0:
    v0.i256 = call %probe 0.i1 0.i256;
    evm_mstore 0.i256 v0;
    evm_return 0.i256 32.i256;
}}
"#
        );
        let module = parse_module(&source).expect("module parses").module;
        let backend = osaka_backend();
        let entry = find_func(&module, "entry");
        let probe = find_func(&module, "probe");
        let placement = compute_test_memory_placement(&module, &backend, entry, &[]);
        let floors: Vec<_> = placement.funcs[&probe]
            .free_ptr_floor_before_malloc
            .values()
            .copied()
            .collect();
        // The module shares the free pointer, which never drops below what
        // the section entry starts it at.
        let expected = expected.max(placement.section_entry_free_ptr);
        assert_eq!(floors, [expected], "{body}");
    }
}

#[test]
fn section_entry_initializes_free_ptr_only_when_unobserved_and_entered_once() {
    for (name, access, caller, included, initialized) in [
        ("plain", "", "", false, true),
        // A module that reads the slot by a literal address shares the free
        // pointer, which the entry then always initializes.
        (
            "slot_read",
            "v1.i256 = mload 64.i256 i256;\n    evm_sstore 0.i256 v1;",
            "",
            false,
            true,
        ),
        (
            "slot_read_loop_header",
            "v1.i256 = mload 64.i256 i256;\n    evm_sstore 0.i256 v1;\n    v2.i1 = eq v1 0.i256;\n    br v2 block0 block1;\nblock1:",
            "",
            false,
            true,
        ),
        (
            "msize",
            "v1.i256 = evm_msize;\n    evm_sstore 0.i256 v1;",
            "",
            false,
            false,
        ),
        // `%alt` calls the entry without forming a cycle, so the section has
        // no dynamic frame, yet the entry can run after an allocation.
        (
            "called",
            "",
            "func public %alt() {\nblock0:\n    call %entry;\n    evm_stop;\n}",
            false,
            false,
        ),
        // As an include root, the entry can be entered with a live heap.
        ("included", "", "", true, false),
        // A branch back to the entry block reruns the store after the first
        // pass has allocated.
        (
            "loop_header",
            "v1.i256 = evm_sload 0.i256;\n    evm_sstore 0.i256 1.i256;\n    v2.i1 = eq v1 0.i256;\n    br v2 block0 block1;\nblock1:",
            "",
            false,
            false,
        ),
    ] {
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
func private %probe() -> i256 {{
block0:
    v0.*i8 = evm_malloc 32.i256;
    v1.i256 = ptr_to_int v0 i256;
    return v1;
}}
func public %entry() {{
block0:
    v0.i256 = call %probe;
    {access}
    evm_mstore 0.i256 v0;
    evm_return 0.i256 32.i256;
}}
{caller}
"#
        );
        let module = parse_module(&source).expect("module parses").module;
        let backend = osaka_backend();
        let entry = find_func(&module, "entry");
        let probe = find_func(&module, "probe");
        let includes = if included { vec![entry] } else { Vec::new() };
        let placement = compute_test_memory_placement(&module, &backend, entry, &includes);
        let floors: Vec<_> = placement.funcs[&probe]
            .free_ptr_floor_before_malloc
            .values()
            .copied()
            .collect();
        assert_eq!(
            placement.section_entry_free_ptr.is_some(),
            initialized,
            "{name}"
        );
        assert_eq!(
            placement.section_entry_reentered,
            included || name.ends_with("loop_header") || name == "called",
            "{name}"
        );
        // The probe's malloc needs no clamp exactly when the entry stores the floor.
        assert_eq!(floors, [placement.section_entry_free_ptr], "{name}");
    }
}

#[test]
fn section_entry_malloc_base_is_constant_only_when_entered_once() {
    for (name, access, caller, included, exact) in [
        ("plain", "", "", false, true),
        // The slot read shares the free pointer, so the entry stores it and
        // the base is what it stores.
        (
            "slot_read",
            "v3.i256 = mload 64.i256 i256;\n    evm_sstore 0.i256 v3;",
            "",
            false,
            true,
        ),
        (
            "called",
            "",
            "func public %alt() {\nblock0:\n    call %entry;\n    evm_stop;\n}",
            false,
            false,
        ),
        ("included", "", "", true, false),
        (
            "loop_header",
            "v3.i256 = evm_sload 0.i256;\n    evm_sstore 0.i256 1.i256;\n    v4.i1 = eq v3 0.i256;\n    br v4 block0 block1;\nblock1:",
            "",
            false,
            false,
        ),
    ] {
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
func private %probe() -> i256 {{
block0:
    v0.*i8 = evm_malloc 32.i256;
    v1.i256 = ptr_to_int v0 i256;
    return v1;
}}
func public %entry() {{
block0:
    v0.*i8 = evm_malloc 32.i256;
    v1.i256 = ptr_to_int v0 i256;
    v2.i256 = call %probe;
    {access}
    evm_mstore 0.i256 v1;
    evm_mstore 32.i256 v2;
    evm_return 0.i256 64.i256;
}}
{caller}
"#
        );
        let module = parse_module(&source).expect("module parses").module;
        let backend = osaka_backend();
        let entry = find_func(&module, "entry");
        let includes = if included { vec![entry] } else { Vec::new() };
        let placement = compute_test_memory_placement(&module, &backend, entry, &includes);
        let [
            &MallocPlacement::Heap {
                min_base,
                exact_base,
                ..
            },
        ] = placement.funcs[&entry]
            .malloc_placements
            .values()
            .collect::<Vec<_>>()[..]
        else {
            panic!("{name}: expected one heap malloc in the entry");
        };
        let expected = exact.then(|| placement.section_entry_free_ptr.unwrap_or(min_base));
        assert_eq!(exact_base, expected, "{name}");
    }
}

#[test]
fn buffers_beside_exposed_callee_heap_objects_move_into_the_frame() {
    // `%entry` stores a heap object's address and contents where other frames
    // can read them. Neither can name `%entry`'s own buffer, which therefore
    // moves into the frame.
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x260
func private %allocate() -> i256 {
block0:
    v0.*i8 = evm_malloc 32.i256;
    v1.i256 = ptr_to_int v0 i256;
    return v1;
}
func public %entry() {
block0:
    v0.*i8 = evm_malloc 32.i256;
    v1.i256 = ptr_to_int v0 i256;
    mstore v1 7.i256 i256;
    v2.i256 = call %allocate;
    v3.i256 = mload v2 i256;
    v4.i256 = mload v1 i256;
    mstore 512.i256 v2 i256;
    mstore 544.i256 v3 i256;
    mstore 576.i256 v4 i256;
    evm_return 512.i256 96.i256;
}
"#,
    )
    .expect("module parses");
    let funcs = parsed.module.funcs();
    let entry = find_func(&parsed.module, "entry");
    for profile in [
        LateCleanupProfile::Off,
        LateCleanupProfile::Speed,
        LateCleanupProfile::Size,
    ] {
        let prepared = osaka_backend()
            .with_late_cleanup_profile(profile)
            .prepare_section(work_module_with_entry(&parsed.module, &funcs, entry))
            .expect("prepare should succeed");
        let plan = &prepared.function_plan(entry).expect("entry plan").mem_plan;
        assert_eq!(
            plan.stable_words, 1,
            "{profile:?}: buffer stays on the heap"
        );
    }
}

#[test]
fn heap_addresses_keep_the_arena_floor_only_with_integer_alternatives() {
    // Each `%entry` stores through `v9`, which names a heap object on some
    // path. The store may reach low memory the arena would otherwise use
    // exactly when another path makes `v9` an integer such as 96, whether
    // through a callee's returns, an SSA join or a memory join.
    let local_join = |join: &str| {
        format!(
            "br v1 block1 block2;\nblock1:\n    v2.*i8 = evm_malloc 32.i256;\n    v3.i256 = ptr_to_int v2 i256;\n    jump block3;\nblock2:\n    jump block3;\nblock3:\n    {join}.i256 = phi (v3 block1) (96.i256 block2);"
        )
    };
    for (name, body, floor) in [
        ("callee_heap", "v9.i256 = call %heap;".to_string(), false),
        (
            "callee_heap_offset",
            "v8.i256 = call %heap;\n    v9.i256 = add v8 32.i256;".to_string(),
            false,
        ),
        ("callee_split_returns", "v9.i256 = call %split v1;".to_string(), true),
        ("callee_joined_return", "v9.i256 = call %joined v1;".to_string(), true),
        ("local_join", local_join("v9"), true),
        (
            "local_join_offset",
            format!("{}\n    v9.i256 = add v8 32.i256;", local_join("v8")),
            true,
        ),
        (
            "memory_join",
            "v2.*i256 = alloca i256;\n    br v1 block1 block2;\nblock1:\n    v3.*i8 = evm_malloc 32.i256;\n    v4.i256 = ptr_to_int v3 i256;\n    mstore v2 v4 i256;\n    jump block3;\nblock2:\n    mstore v2 96.i256 i256;\n    jump block3;\nblock3:\n    v9.i256 = mload v2 i256;".to_string(),
            true,
        ),
    ] {
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
func private %heap() -> i256 {{
block0:
    v0.*i8 = evm_malloc 32.i256;
    v1.i256 = ptr_to_int v0 i256;
    return v1;
}}
func private %split(v0.i1) -> i256 {{
block0:
    br v0 block1 block2;
block1:
    v1.i256 = call %heap;
    return v1;
block2:
    return 96.i256;
}}
func private %joined(v0.i1) -> i256 {{
block0:
    br v0 block1 block2;
block1:
    v1.i256 = call %heap;
    jump block3;
block2:
    jump block3;
block3:
    v2.i256 = phi (v1 block1) (96.i256 block2);
    return v2;
}}
func public %entry() {{
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i1 = trunc v0 i1;
    {body}
    mstore v9 99.i256 i256;
    evm_return 0.i256 32.i256;
}}
"#
        );
        let module = parse_module(&source).expect("module parses").module;
        let funcs = module.funcs();
        let entry = find_func(&module, "entry");
        for profile in [
            LateCleanupProfile::Off,
            LateCleanupProfile::Speed,
            LateCleanupProfile::Size,
        ] {
            let prepared = osaka_backend()
                .with_late_cleanup_profile(profile)
                .prepare_section(work_module_with_entry(&module, &funcs, entry))
                .expect("prepare should succeed");
            assert_eq!(
                prepared.section_plan().arena_base >= STATIC_BASE,
                floor,
                "{name}, {profile:?}"
            );
        }
    }
}

#[test]
fn noreturn_call_skips_continuation_marker_and_preserve() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func private %abort() -> i256 {
block0:
    evm_revert 0.i256 0.i256;
}

func public %caller(v0.i256) -> i256 {
block0:
    v1.*i256 = alloca i256;
    mstore v1 v0 i256;
    v2.i256 = call %abort;
    v3.i256 = mload v1 i256;
    return v3;
}
"#,
    )
    .unwrap();

    func_behavior::analyze_module(&parsed.module);

    let funcs = parsed.module.funcs();
    let isa = Evm::new(TargetTriple {
        architecture: Architecture::Evm,
        vendor: Vendor::Ethereum,
        operating_system: OperatingSystem::Evm(EvmVersion::Osaka),
    });
    let ptr_escape = compute_ptr_escape_summaries(&parsed.module, &funcs, &isa);

    let mut names: FxHashMap<String, FuncRef> = FxHashMap::default();
    for &f in &funcs {
        let name = parsed.module.ctx.func_sig(f, |sig| sig.name().to_string());
        names.insert(name, f);
    }
    let caller = names["caller"];

    let backend = EvmBackend::new(isa);
    let mut pre_analyses: FxHashMap<FuncRef, memory_plan::FuncPreAnalysis> = FxHashMap::default();
    let mut stack_allocs: FxHashMap<FuncRef, StackifyAlloc> = FxHashMap::default();
    for &func in &funcs {
        parsed.module.func_store.modify(func, |function| {
            pre_analyses.insert(
                func,
                compute_test_pre_analysis(function, &parsed.module.ctx, &backend, &ptr_escape),
            );
            stack_allocs.insert(func, compute_test_stackify_alloc(function));
        });
    }

    let call_inst = parsed.module.func_store.view(caller, |function| {
        function
            .layout
            .iter_all_insts()
            .find_map(|inst| function.dfg.cast_call(inst).map(|_| inst))
            .expect("missing call inst")
    });

    let actions = stack_allocs
        .get(&caller)
        .expect("missing caller analysis")
        .pre_inst(call_inst);
    assert!(
        !actions
            .iter()
            .any(|a| matches!(a, Action::PushContinuationOffset)),
        "noreturn call should not materialize a local continuation: {actions:?}"
    );

    let plan = compute_semantic_program_memory_plan(
        &parsed.module,
        &crate::module_analysis::CallGraphSchedule::compute(&parsed.module, &funcs),
        &pre_analyses,
        &ptr_escape,
        &isa,
        &ArenaCostModel::default(),
    );
    assert!(
        !plan
            .funcs
            .get(&caller)
            .expect("missing caller plan")
            .call_preserve
            .contains_key(&call_inst),
        "noreturn call should not preserve caller scratch state"
    );
}

#[test]
fn prepare_section_handles_recursive_scratch_barriers_without_oscillation() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %f(v0.i256) -> i256 {
block0:
    v1.i1 = eq v0 0.i256;
    br v1 block1 block2;

block1:
    return 0.i256;

block2:
    v2.*i256 = alloca i256;
    mstore v2 v0 i256;
    v3.i256 = mload v2 i256;
    v4.i256 = add v3 1.i256;
    v5.i256 = add v3 2.i256;
    v6.i256 = add v3 3.i256;
    v7.i256 = add v3 4.i256;
    mstore v2 v7 i256;
    v8.i256 = sub v3 1.i256;
    v9.i256 = call %f v8;
    v10.i256 = mload v2 i256;
    v11.i256 = add v9 v10;
    v12.i256 = add v11 v4;
    v13.i256 = add v12 v5;
    v14.i256 = add v13 v6;
    return v14;
}

func public %entry() {
block0:
    v0.i256 = call %f 3.i256;
    mstore 0.i32 v0 i256;
    evm_return 0.i8 32.i8;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#,
    )
    .unwrap();

    let funcs = parsed.module.funcs();
    let mut names: FxHashMap<String, FuncRef> = FxHashMap::default();
    for &func in &funcs {
        let name = parsed
            .module
            .ctx
            .func_sig(func, |sig| sig.name().to_string());
        names.insert(name, func);
    }

    let backend = EvmBackend::new(Evm::new(TargetTriple {
        architecture: Architecture::Evm,
        vendor: Vendor::Ethereum,
        operating_system: OperatingSystem::Evm(EvmVersion::Osaka),
    }))
    .with_stackify_reach_depth(4);
    let prepared = backend
        .prepare_section(work_module_with_entry(
            &parsed.module,
            &funcs,
            names["entry"],
        ))
        .expect("prepare should succeed");
    assert!(
        !prepared
            .function_plan(names["f"])
            .expect("function plan for %f")
            .alloc
            .uses_scratch_spills(),
        "recursive caller should treat self-call as a scratch barrier"
    );
}

#[test]
fn prepare_section_scratch_analysis_is_deterministic_across_runs() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func private %helper(v0.i256) -> i256 {
block0:
    v1.i256 = add v0 5.i256;
    return v1;
}

func public %f(v0.i256) -> i256 {
block0:
    v1.i1 = eq v0 0.i256;
    br v1 block1 block2;

block1:
    return 0.i256;

block2:
    v2.*i256 = alloca i256;
    mstore v2 v0 i256;
    v3.i256 = mload v2 i256;
    v4.i256 = add v3 1.i256;
    v5.i256 = add v3 2.i256;
    v6.i256 = add v3 3.i256;
    v7.i256 = add v3 4.i256;
    mstore v2 v7 i256;
    v8.i256 = sub v3 1.i256;
    v9.i256 = call %f v8;
    v10.i256 = mload v2 i256;
    v11.i256 = add v9 v10;
    v12.i256 = add v11 v4;
    v13.i256 = add v12 v5;
    v14.i256 = add v13 v6;
    return v14;
}

func public %entry() {
block0:
    v0.i256 = call %helper 7.i256;
    v1.i256 = call %f v0;
    mstore 0.i32 v1 i256;
    evm_return 0.i8 32.i8;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#,
    )
    .unwrap();

    let funcs = parsed.module.funcs();
    let entry = find_func(&parsed.module, "entry");
    let recursive = find_func(&parsed.module, "f");
    let backend = EvmBackend::new(Evm::new(TargetTriple {
        architecture: Architecture::Evm,
        vendor: Vendor::Ethereum,
        operating_system: OperatingSystem::Evm(EvmVersion::Osaka),
    }))
    .with_stackify_reach_depth(4);

    let mut expected_func_order: Option<Vec<FuncRef>> = None;
    let mut expected_spill_summary: Option<Vec<(String, bool)>> = None;
    let mut expected_mem_plan: Option<String> = None;

    for _ in 0..8 {
        let prepared = backend
            .prepare_section(work_module_with_entry(&parsed.module, &funcs, entry))
            .expect("prepare should succeed");
        let func_order = prepared.funcs().to_vec();
        let spill_summary: Vec<_> = prepared
            .funcs()
            .iter()
            .copied()
            .map(|func| {
                (
                    prepared
                        .module()
                        .ctx
                        .func_sig(func, |sig| sig.name().to_string()),
                    prepared
                        .function_plan(func)
                        .expect("function plan should exist")
                        .alloc
                        .uses_scratch_spills(),
                )
            })
            .collect();
        let mem_plan = backend.snapshot_mem_plan_detail(&prepared);

        if let Some(expected) = &expected_func_order {
            assert_eq!(
                func_order.as_slice(),
                expected.as_slice(),
                "function order changed across runs"
            );
        } else {
            expected_func_order = Some(func_order);
        }
        if let Some(expected) = &expected_spill_summary {
            assert_eq!(
                spill_summary.as_slice(),
                expected.as_slice(),
                "scratch spill decisions changed across runs"
            );
        } else {
            expected_spill_summary = Some(spill_summary);
        }
        if let Some(expected) = &expected_mem_plan {
            assert_eq!(
                mem_plan.as_str(),
                expected.as_str(),
                "mem plan changed across runs"
            );
        } else {
            expected_mem_plan = Some(mem_plan);
        }
    }

    assert!(
        !expected_spill_summary
            .expect("spill summary should be recorded")
            .into_iter()
            .find(|(name, _)| name == "f")
            .expect("recursive function should be present")
            .1,
        "recursive caller should still avoid scratch spills"
    );
    assert!(
        !backend
            .prepare_section(work_module_with_entry(&parsed.module, &funcs, entry))
            .expect("prepare should succeed")
            .function_plan(recursive)
            .expect("function plan for %f")
            .alloc
            .uses_scratch_spills(),
        "recursive caller should treat self-call as a scratch barrier"
    );
}

#[test]
fn prepare_section_runs_late_dead_arg_elim_on_helpers() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func private %helper(v0.i256, v1.i256) -> i256 {
block0:
    v2.i256 = add v1 1.i256;
    return v2;
}

func public %entry(v0.i256) -> i256 {
block0:
    v1.i256 = call %helper 0.i256 v0;
    return v1;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#,
    )
    .unwrap();

    let funcs = parsed.module.funcs();
    let mut names: FxHashMap<String, FuncRef> = FxHashMap::default();
    for &func in &funcs {
        let name = parsed
            .module
            .ctx
            .func_sig(func, |sig| sig.name().to_string());
        names.insert(name, func);
    }

    let backend = EvmBackend::new(Evm::new(TargetTriple {
        architecture: Architecture::Evm,
        vendor: Vendor::Ethereum,
        operating_system: OperatingSystem::Evm(EvmVersion::Osaka),
    }))
    .with_late_cleanup_profile(LateCleanupProfile::Speed);
    let prepared = backend
        .prepare_section(work_module_with_entry(
            &parsed.module,
            &funcs,
            names["entry"],
        ))
        .expect("prepare should succeed");

    let helper_sig = prepared
        .module()
        .ctx
        .get_sig(names["helper"])
        .expect("helper signature should exist");
    assert_eq!(
        helper_sig.args().len(),
        1,
        "late cleanup should prune dead helper arg"
    );
    prepared
        .module()
        .func_store
        .view(names["entry"], |function| {
            let dumped = FuncWriter::new(names["entry"], function).dump_string();
            assert!(
                dumped.contains("v1.i256 = call %helper v0;"),
                "entry callsite should be rewritten after late dead-arg elim:\n{dumped}"
            );
        });
    let original_helper_sig = parsed
        .module
        .ctx
        .get_sig(names["helper"])
        .expect("original helper signature should exist");
    assert_eq!(
        original_helper_sig.args().len(),
        2,
        "prepare should not mutate the original module"
    );
}

#[test]
fn prepare_section_specializes_const_args_before_late_dead_arg_elim() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func private %helper(v0.i256, v1.i256) -> i256 {
block0:
    v2.i256 = add v0 v1;
    return v2;
}

func public %entry(v0.i256) -> i256 {
block0:
    v1.i256 = add 1.i256 2.i256;
    v2.i256 = call %helper v1 v0;
    v3.i256 = call %helper 3.i256 v2;
    return v3;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#,
    )
    .unwrap();

    let funcs = parsed.module.funcs();
    let mut names: FxHashMap<String, FuncRef> = FxHashMap::default();
    for &func in &funcs {
        let name = parsed
            .module
            .ctx
            .func_sig(func, |sig| sig.name().to_string());
        names.insert(name, func);
    }

    let backend = EvmBackend::new(Evm::new(TargetTriple {
        architecture: Architecture::Evm,
        vendor: Vendor::Ethereum,
        operating_system: OperatingSystem::Evm(EvmVersion::Osaka),
    }))
    .with_late_cleanup_profile(LateCleanupProfile::Speed);
    let prepared = backend
        .prepare_section(work_module_with_entry(
            &parsed.module,
            &funcs,
            names["entry"],
        ))
        .expect("prepare should succeed");

    let helper_sig = prepared
        .module()
        .ctx
        .get_sig(names["helper"])
        .expect("helper signature should exist");
    assert_eq!(
        helper_sig.args().len(),
        1,
        "const arg specialization should remove the helper arg"
    );
    prepared
        .module()
        .func_store
        .view(names["entry"], |function| {
            let dumped = FuncWriter::new(names["entry"], function).dump_string();
            assert!(
                !dumped.contains("call %helper 3.i256"),
                "entry callsites should drop the bound constant:\n{dumped}"
            );
        });
}

/// Prepares section `runtime` of `src` with entry `%entry` and the functions
/// `includes` under the Speed profile, and returns the number of parameters
/// `%helper` has after preparation.
fn helper_params_after_prepare(src: &str, includes: &[&str]) -> usize {
    let parsed = parse_module(src).unwrap();
    let includes: Vec<_> = includes
        .iter()
        .map(|name| find_func(&parsed.module, name))
        .collect();
    let prepared = osaka_backend()
        .with_late_cleanup_profile(LateCleanupProfile::Speed)
        .prepare_section(SectionWorkModule::from_roots(
            &parsed.module,
            find_func(&parsed.module, "entry"),
            &includes,
            &[],
        ))
        .expect("prepare should succeed");
    let helper = find_func(&parsed.module, "helper");
    prepared
        .module()
        .ctx
        .func_sig(helper, |sig| sig.args().len())
}

/// `%helper` is private, and both calls pass `5` first, but it is an include
/// of the section, so code outside the section may enter it.
#[test]
fn prepare_section_keeps_const_args_of_a_root() {
    let src = r#"
target = "evm-ethereum-osaka"
func inline(never) private %helper(v0.i256, v1.i256) -> i256 {
block0:
    v2.i256 = add v0 v1;
    v3.i256 = evm_sload v2;
    return v3;
}
func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = call %helper 5.i256 v0;
    v2.i256 = evm_calldata_load 32.i256;
    v3.i256 = call %helper 5.i256 v2;
    v4.i256 = add v1 v3;
    mstore 0.i256 v4 i256;
    evm_return 0.i256 32.i256;
}
"#;
    assert_eq!(helper_params_after_prepare(src, &["helper"]), 2);
    assert_eq!(helper_params_after_prepare(src, &[]), 1);
}

/// Taking the address of `%helper`, by `sym_addr` or `get_function_ptr`, keeps
/// its parameters. The addresses are stored: cleanup before the pass removes
/// an unused one, after which the calls are the only entries.
#[test]
fn prepare_section_keeps_const_args_of_an_addressed_function() {
    let src = |address: &str| {
        format!(
            r#"
target = "evm-ethereum-osaka"
func inline(never) private %helper(v0.i256, v1.i256) -> i256 {{
block0:
    v2.i256 = add v0 v1;
    v3.i256 = evm_sload v2;
    return v3;
}}
func public %entry() {{
block0:
    {address}
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = call %helper 5.i256 v0;
    v2.i256 = evm_calldata_load 32.i256;
    v3.i256 = call %helper 5.i256 v2;
    v4.i256 = add v1 v3;
    mstore 0.i256 v4 i256;
    evm_return 0.i256 32.i256;
}}
"#
        )
    };
    for address in [
        "v10.i256 = sym_addr %helper;\n    evm_sstore 0.i256 v10;",
        "v10.*(i256, i256) -> i256 = get_function_ptr %helper;\n    v11.i256 = ptr_to_int v10 i256;\n    evm_sstore 0.i256 v11;",
    ] {
        assert_eq!(
            helper_params_after_prepare(&src(address), &[]),
            2,
            "{address}"
        );
    }
}

/// Binding the one call's address `0` before memory planning makes the
/// keccak of `[0, v0)` in `%hash` a literal-address dynamic-length access,
/// which reservation rejects.
#[test]
fn prepare_section_rejects_specialized_literal_dynamic_length_access() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"
func inline(never) private %hash(v0.i256, v1.i256) -> i256 {
block0:
    mstore v0 7.i256 i256;
    v2.i256 = evm_keccak256 v0 v1;
    return v2;
}
func public %entry() {
block0:
    v100.i256 = evm_calldata_load 0.i256;
    v0.i256 = and v100 31.i256;
    v1.i256 = call %hash 0.i256 v0;
    mstore 0.i256 v1 i256;
    evm_return 0.i256 32.i256;
}
"#,
    )
    .unwrap();
    let err = osaka_backend()
        .with_late_cleanup_profile(LateCleanupProfile::Speed)
        .prepare_section(SectionWorkModule::from_roots(
            &parsed.module,
            find_func(&parsed.module, "entry"),
            &[],
            &[],
        ))
        .err()
        .expect("prepare should fail");
    assert!(
        err.contains("EVM memory access at fixed address 0x0 in %hash has a dynamic length"),
        "{err}"
    );
}

#[test]
fn prepare_section_prunes_dead_constref_specialization_original() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

type @Err = enum {
    #None,
    #Bad,
};

type @Result = { i1, @Err };

global private const [i256; 1] $values = [1];

func private %verify(v0.constref<[i256; 1]>) -> @Result {
block0:
    v1.@Err = enum.make @Err #Bad;
    v3.@Result = agg.make @Result 0.i1 v1;
    return v3;
}

func public %entry() -> i256 {
block0:
    v0.constref<[i256; 1]> = const.ref $values;
    v1.@Result = call %verify v0;
    v2.i1 = extract_value v1 0.i8;
    v3.@Err = extract_value v1 1.i8;
    enum.assert_variant v3 #Bad;
    return 1.i256;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#,
    )
    .unwrap();

    let funcs = parsed.module.funcs();
    let verify = find_func(&parsed.module, "verify");
    let entry = find_func(&parsed.module, "entry");
    let backend = osaka_backend().with_late_cleanup_profile(LateCleanupProfile::Speed);
    let prepared = backend
        .prepare_section(work_module_with_entry(&parsed.module, &funcs, entry))
        .expect("prepare should succeed");

    assert!(
        prepared.module().ctx.get_sig(verify).is_none(),
        "dead unspecialized original should be pruned"
    );
}

#[test]
fn prepare_section_keeps_live_unspecialized_constref_original() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

global private const [i256; 1] $values = [1];

func private %verify(v0.constref<[i256; 1]>) -> i256 {
block0:
    v1.constref<i256> = const.index v0 0.i8;
    v2.i256 = const.load v1;
    return v2;
}

func private %dispatch(v0.constref<[i256; 1]>) -> i256 {
block0:
    v1.i256 = call %verify v0;
    return v1;
}

func public %entry() -> i256 {
block0:
    v0.constref<[i256; 1]> = const.ref $values;
    v1.i256 = call %verify v0;
    v2.i256 = call %dispatch v0;
    v3.i256 = add v1 v2;
    return v3;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#,
    )
    .unwrap();

    let funcs = parsed.module.funcs();
    let verify = find_func(&parsed.module, "verify");
    let entry = find_func(&parsed.module, "entry");
    let backend = osaka_backend().with_late_cleanup_profile(LateCleanupProfile::Speed);
    let prepared = backend
        .prepare_section(work_module_with_entry(&parsed.module, &funcs, entry))
        .expect("prepare should succeed");
    let names: FxHashSet<_> = prepared
        .module()
        .funcs()
        .into_iter()
        .map(|func| {
            prepared
                .module()
                .ctx
                .func_sig(func, |sig| sig.name().to_string())
        })
        .collect();

    assert!(
        prepared.module().ctx.get_sig(verify).is_some(),
        "original should remain live through the specialized dispatch clone"
    );
    assert!(
        names
            .iter()
            .any(|name| name.starts_with("verify__constref")),
        "direct static call should still produce a specialized clone: {names:?}"
    );
}

#[test]
fn prepare_section_runs_raw_memory_cleanup_after_memory_legalize() {
    let mut parsed = parse_module(include_str!(
        "../../../test_files/evm/fresh_equivalent_out_param_scalarizes.sntn"
    ))
    .unwrap();
    Pipeline::speed().run(&mut parsed.module);

    let funcs = parsed.module.funcs();
    let off_backend = EvmBackend::new(Evm::new(TargetTriple {
        architecture: Architecture::Evm,
        vendor: Vendor::Ethereum,
        operating_system: OperatingSystem::Evm(EvmVersion::Osaka),
    }))
    .with_late_cleanup_profile(LateCleanupProfile::Off);
    let speed_backend = EvmBackend::new(Evm::new(TargetTriple {
        architecture: Architecture::Evm,
        vendor: Vendor::Ethereum,
        operating_system: OperatingSystem::Evm(EvmVersion::Osaka),
    }))
    .with_late_cleanup_profile(LateCleanupProfile::Speed);
    let entry = find_func(&parsed.module, "entry");
    let count_insts = |prepared: &EvmPreparedSection| {
        prepared.module().func_store.view(entry, |function| {
            function
                .layout
                .iter_block()
                .map(|block| function.layout.iter_inst(block).count())
                .sum::<usize>()
        })
    };
    let dump_entry = |prepared: &EvmPreparedSection| {
        prepared.module().func_store.view(entry, |function| {
            FuncWriter::new(entry, function).dump_string()
        })
    };
    let before = off_backend
        .prepare_section(work_module_with_entry(&parsed.module, &funcs, entry))
        .expect("prepare without optional cleanup should succeed");
    let after = speed_backend
        .prepare_section(work_module_with_entry(&parsed.module, &funcs, entry))
        .expect("prepare with optional cleanup should succeed");
    let before_dump = dump_entry(&before);
    let after_dump = dump_entry(&after);
    let before = count_insts(&before);
    let after = count_insts(&after);

    assert!(
        !before_dump.contains("obj."),
        "mandatory lowering must still remove object IR when optional cleanup is off:\n{before_dump}"
    );
    assert!(
        !after_dump.contains("obj."),
        "mandatory lowering must still remove object IR when optional cleanup is on:\n{after_dump}"
    );
    assert!(
        after <= before,
        "late raw-memory cleanup should not expand prepared machine IR (before={before}, after={after})"
    );
}

#[test]
fn prepare_section_places_zero_sized_callee_visible_alloca_without_cleanup() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

type @empty = {};
type @wrapper = {@empty};

func private %callee(v0.objref<@wrapper>) {
block0:
    return;
}

func public %entry() {
block0:
    v0.objref<@wrapper> = obj.alloc @wrapper;
    call %callee v0;
    evm_stop;
}
"#,
    )
    .unwrap();
    let funcs = parsed.module.funcs();
    let entry = find_func(&parsed.module, "entry");
    let prepared = osaka_backend()
        .with_late_cleanup_profile(LateCleanupProfile::Off)
        .prepare_section(work_module_with_entry(&parsed.module, &funcs, entry))
        .expect("zero-sized callee-visible alloca should lower without optional cleanup");
    let plan = prepared.function_plan(entry).expect("entry plan");

    assert_eq!(plan.mem_plan.scratch_words, 0);
    assert_eq!(plan.mem_plan.stable_words, 0);
    assert!(plan.mem_plan.alloca_loc.is_empty());
}

#[test]
fn lowering_elides_section_entry_jumpdest_for_noreturn_call() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func private %abort() {
block0:
    evm_revert 0.i256 0.i256;
}

func public %caller() {
block0:
    call %abort;
    unreachable;
}

object @Contract {
  section runtime {
    entry %caller;
  }
}
"#,
    )
    .unwrap();

    let funcs = parsed.module.funcs();
    let mut names: FxHashMap<String, FuncRef> = FxHashMap::default();
    for &f in &funcs {
        let name = parsed.module.ctx.func_sig(f, |sig| sig.name().to_string());
        names.insert(name, f);
    }

    let backend = EvmBackend::new(Evm::new(TargetTriple {
        architecture: Architecture::Evm,
        vendor: Vendor::Ethereum,
        operating_system: OperatingSystem::Evm(EvmVersion::Osaka),
    }));
    let prepared = backend
        .prepare_section(work_module_with_entry(
            &parsed.module,
            &funcs,
            names["caller"],
        ))
        .expect("prepare should succeed");
    let lowered = backend
        .lower_function(&prepared, names["caller"])
        .expect("caller lowers");

    assert_eq!(lowered.block_order.len(), 1, "expected single caller block");
    let block = lowered.block_order[0];
    let jumpdest_count = lowered
        .vcode
        .block_insns(block)
        .filter(|&inst| (lowered.vcode.insts[inst] as u8) == (OpCode::JUMPDEST as u8))
        .count();
    assert_eq!(
        jumpdest_count, 0,
        "section-entry caller should not need a JUMPDEST without incoming jumps"
    );

    let lowered_abort = backend
        .lower_function(&prepared, names["abort"])
        .expect("abort lowers");
    let abort_block = lowered_abort.block_order[0];
    let abort_jumpdest_count = lowered_abort
        .vcode
        .block_insns(abort_block)
        .filter(|&inst| (lowered_abort.vcode.insts[inst] as u8) == (OpCode::JUMPDEST as u8))
        .count();
    assert_eq!(
        abort_jumpdest_count, 1,
        "direct call target should still materialize an entry JUMPDEST"
    );
}

#[test]
fn lowering_materializes_jumpdest_for_nonfallthrough_block_target() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %main(v0.i1) -> i256 {
block0:
    br v0 block2 block1;

block1:
    return 1.i256;

block2:
    return 2.i256;
}

object @Contract {
  section runtime {
    entry %main;
  }
}
"#,
    )
    .unwrap();

    let func = parsed.module.funcs()[0];
    let backend = EvmBackend::new(Evm::new(TargetTriple {
        architecture: Architecture::Evm,
        vendor: Vendor::Ethereum,
        operating_system: OperatingSystem::Evm(EvmVersion::Osaka),
    }));
    let prepared = backend
        .prepare_section(work_module(&parsed.module, &[func]))
        .expect("prepare should succeed");
    let lowered = backend
        .lower_function(&prepared, func)
        .expect("main lowers");

    let block2 = lowered
        .block_order
        .iter()
        .copied()
        .find(|block| block.0 == 2)
        .expect("missing block2");
    assert!(
        lowered
            .vcode
            .block_insns(block2)
            .next()
            .is_some_and(|inst| { (lowered.vcode.insts[inst] as u8) == (OpCode::JUMPDEST as u8) }),
        "non-fallthrough branch target should start with JUMPDEST"
    );
}

#[test]
fn lowering_skips_trunc_mask_after_logical_shr() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = shr 224.i256 v0;
    v2.i32 = trunc v1 i32;
    v3.i1 = eq v2 305419896.i32;
    br v3 block1 block2;

block1:
    evm_return 0.i256 0.i256;

block2:
    evm_revert 0.i256 0.i256;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#,
    )
    .unwrap();

    let func = find_func(&parsed.module, "entry");
    let backend = EvmBackend::new(Evm::new(TargetTriple {
        architecture: Architecture::Evm,
        vendor: Vendor::Ethereum,
        operating_system: OperatingSystem::Evm(EvmVersion::Osaka),
    }));
    let prepared = backend
        .prepare_section(work_module(&parsed.module, &[func]))
        .expect("prepare should succeed");
    let lowered = backend
        .lower_function(&prepared, func)
        .expect("entry lowers");
    let ops: Vec<_> = lowered
        .block_order
        .iter()
        .flat_map(|&block| lowered.vcode.block_insns(block))
        .map(|inst| lowered.vcode.insts[inst] as u8)
        .collect();

    assert!(
        ops.contains(&(OpCode::SHR as u8)),
        "expected the calldata selector path to lower through SHR"
    );
    assert!(
        !ops.contains(&(OpCode::AND as u8)),
        "trunc after SHR should not materialize a redundant mask: {ops:?}"
    );
}

#[test]
fn materialize_jumpdests_uses_final_block_fixups() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %main() -> i256 {
block0:
    return 0.i256;

block1:
    return 1.i256;
}
"#,
    )
    .unwrap();

    let func = parsed.module.funcs()[0];
    parsed.module.func_store.view(func, |function| {
        let block_order: Vec<_> = function.layout.iter_block().collect();
        assert_eq!(block_order.len(), 2, "expected two blocks");

        let mut vcode = VCode::<OpCode>::default();
        let push = vcode.add_inst_to_block(OpCode::PUSH1, None, block_order[0]);
        let label = vcode.labels.push(Label::Block(block_order[1]));
        vcode.fixups.insert((push, VCodeFixup::Label(label)));
        vcode.add_inst_to_block(OpCode::JUMP, None, block_order[0]);
        vcode.add_inst_to_block(OpCode::STOP, None, block_order[1]);

        materialize_jumpdests(&mut vcode, function, &block_order, false);

        assert!(
            vcode
                .block_insns(block_order[1])
                .next()
                .is_some_and(|inst| (vcode.insts[inst] as u8) == (OpCode::JUMPDEST as u8)),
            "final block fixup should force a block-entry JUMPDEST"
        );
        assert!(
            vcode
                .block_insns(block_order[0])
                .next()
                .is_some_and(|inst| (vcode.insts[inst] as u8) != (OpCode::JUMPDEST as u8)),
            "entry block should remain unpadded without function-entry targeting"
        );
    });
}

#[test]
fn lowering_elides_pure_jump_alias_blocks() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %main(v0.i1) {
block0:
    br v0 block1 block2;

block1:
    jump block3;

block2:
    v1.i256 = add 1.i256 2.i256;
    jump block3;

block3:
    evm_revert 0.i256 0.i256;
}

object @Contract {
  section runtime {
    entry %main;
  }
}
"#,
    )
    .unwrap();

    let func = parsed.module.funcs()[0];
    let backend = EvmBackend::new(Evm::new(TargetTriple {
        architecture: Architecture::Evm,
        vendor: Vendor::Ethereum,
        operating_system: OperatingSystem::Evm(EvmVersion::Osaka),
    }));
    let prepared = backend
        .prepare_section(work_module(&parsed.module, &[func]))
        .expect("prepare should succeed");
    let lowered = backend
        .lower_function(&prepared, func)
        .expect("main lowers");

    assert!(
        lowered.block_order.iter().all(|block| block.0 != 1),
        "pure trampoline block should be omitted from final block order"
    );
    assert!(
        lowered
            .vcode
            .blocks
            .get(BlockId(1))
            .is_none_or(|block| block.is_empty()),
        "late alias block should not lower any instructions"
    );
    assert!(
        lowered.block_order.iter().all(|block| {
            let insts: Vec<_> = lowered.vcode.block_insns(*block).collect();
            !matches!(
                insts.as_slice(),
                [jumpdest, push, jump]
                    if (lowered.vcode.insts[*jumpdest] as u8) == (OpCode::JUMPDEST as u8)
                        && is_push_opcode(lowered.vcode.insts[*push])
                        && matches!(
                            lowered.vcode.fixups.get(*push),
                            Some((_, VCodeFixup::Label(_)))
                        )
                        && (lowered.vcode.insts[*jump] as u8) == (OpCode::JUMP as u8)
            )
        }),
        "late lowering should not leave pure jump trampoline blocks behind"
    );
}

#[test]
fn lowering_folds_branch_with_same_canonical_dest() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %main(v0.i1) {
block0:
    br v0 block1 block2;

block1:
    jump block3;

block2:
    jump block3;

block3:
    evm_revert 0.i256 0.i256;
}

object @Contract {
  section runtime {
    entry %main;
  }
}
"#,
    )
    .unwrap();

    let func = parsed.module.funcs()[0];
    let backend = EvmBackend::new(Evm::new(TargetTriple {
        architecture: Architecture::Evm,
        vendor: Vendor::Ethereum,
        operating_system: OperatingSystem::Evm(EvmVersion::Osaka),
    }));
    let prepared = backend
        .prepare_section(work_module(&parsed.module, &[func]))
        .expect("prepare should succeed");
    let lowered = backend
        .lower_function(&prepared, func)
        .expect("main lowers");
    let entry = lowered.block_order[0];
    let ops: Vec<_> = lowered
        .vcode
        .block_insns(entry)
        .map(|inst| lowered.vcode.insts[inst] as u8)
        .collect();

    assert!(
        !ops.contains(&(OpCode::JUMPI as u8)),
        "branch with one canonical destination should not lower to JUMPI: {ops:?}"
    );
}

#[test]
fn machine_pipeline_compiles_multiway_entry_self_loops() {
    // Regression for the `StackifyEdgeSplitter` pipeline gap: a multiway self-loop on the entry
    // block (`br v0 block0 block1`) is an in-cycle multiway edge that is *not* critical (block0's
    // only predecessor is itself), so plain critical-edge splitting leaves it intact. Stackify
    // then plans a branch edge back to the already-planned entry block, which trips the guard in
    // `on_branch_edge` (previously a debug assert / silent miscompile). The machine pipeline runs
    // `StackifyEdgeSplitter`, which splits the edge and makes the shape compile. The
    // all-duplicate form is canonicalized to a jump before edge classification.
    let sources = [
        (
            "mixed targets",
            r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1, v1.i256) {
block0:
    mstore v1 v1 i256;
    br v0 block0 block1;

block1:
    evm_return 0.i256 0.i256;
}

object @Contract {
  section runtime {
    entry %f;
  }
}
"#,
        ),
        (
            "duplicate targets",
            r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1, v1.i256) {
block0:
    mstore v1 v1 i256;
    br v0 block0 block0;
}

object @Contract {
  section runtime {
    entry %f;
  }
}
"#,
        ),
    ];
    let backend = osaka_backend();
    for (label, source) in sources {
        let parsed = parse_module(source).unwrap();
        let func = parsed.module.funcs()[0];
        let prepared = backend
            .prepare_section(work_module(&parsed.module, &[func]))
            .unwrap_or_else(|err| panic!("prepare should succeed for {label}: {err}"));

        backend
            .lower_function(&prepared, func)
            .unwrap_or_else(|err| panic!("lowering should succeed for {label}: {err}"));
    }
}

#[test]
fn prepared_section_is_reusable_across_lower_calls() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %main(v0.i256) -> i256 {
block0:
    v1.i256 = add v0 1.i256;
    return v1;
}

object @Contract {
  section runtime {
    entry %main;
  }
}
"#,
    )
    .unwrap();

    let func = parsed.module.funcs()[0];
    let backend = EvmBackend::new(Evm::new(TargetTriple {
        architecture: Architecture::Evm,
        vendor: Vendor::Ethereum,
        operating_system: OperatingSystem::Evm(EvmVersion::Osaka),
    }));
    let prepared = backend
        .prepare_section(work_module(&parsed.module, &[func]))
        .expect("prepare should succeed");
    assert!(
        prepared.function_plan(func).is_some(),
        "prepared section should retain the per-function lowering plan"
    );

    backend
        .lower_function(&prepared, func)
        .expect("first lower succeeds");

    backend
        .lower_function(&prepared, func)
        .expect("second lower succeeds");
}

#[test]
fn reprepare_after_module_mutation_updates_lowering() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %main() {
block0:
    evm_return 0.i256 0.i256;
}

object @Contract {
  section runtime {
    entry %main;
  }
}
"#,
    )
    .unwrap();

    let func = parsed.module.funcs()[0];
    let backend = EvmBackend::new(Evm::new(TargetTriple {
        architecture: Architecture::Evm,
        vendor: Vendor::Ethereum,
        operating_system: OperatingSystem::Evm(EvmVersion::Osaka),
    }));
    let _prepared = backend
        .prepare_section(work_module(&parsed.module, &[func]))
        .expect("initial prepare should succeed");

    parsed.module.func_store.modify(func, |function| {
        let block = function.layout.entry_block().expect("entry block exists");
        let term = function
            .layout
            .last_inst_of(block)
            .expect("entry block terminator exists");
        let (addr, len) = match backend.isa.inst_set().resolve_inst(function.dfg.inst(term)) {
            EvmInstKind::EvmReturn(ret) => (*ret.addr(), *ret.len()),
            _ => panic!("terminator should be evm_return"),
        };
        function.dfg.replace_inst(
            term,
            Box::new(sonatina_ir::inst::evm::EvmRevert::new(
                backend
                    .isa
                    .inst_set()
                    .has_evm_revert()
                    .expect("evm_revert supported"),
                addr,
                len,
            )),
        );
    });

    let prepared = backend
        .prepare_section(work_module(&parsed.module, &[func]))
        .expect("re-prepare after mutation should succeed");

    let lowered = backend
        .lower_function(&prepared, func)
        .expect("lower after mutation succeeds");
    assert!(
        lowered
            .vcode
            .insts
            .values()
            .any(|&op| (op as u8) == (OpCode::REVERT as u8)),
        "updated lowering should reflect the mutated terminator"
    );
    assert!(
        !lowered
            .vcode
            .insts
            .values()
            .any(|&op| (op as u8) == (OpCode::RETURN as u8)),
        "stale prepared lowering should not survive module mutation"
    );
}

#[test]
fn call_save_pre_tucks_saved_words_below_operands() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %caller(v0.i256, v1.i256) -> i256 {
block0:
    v2.*i256 = alloca i256;
    mstore v2 1.i256 i256;
    v3.i256 = mload v2 i256;
    v4.i256 = add v3 v0;
    mstore v2 v4 i256;
    v5.i256 = call %caller 11.i256 22.i256;
    v6.i256 = mload v2 i256;
    v7.i256 = add v5 v6;
    return v7;
}
"#,
    )
    .unwrap();

    let funcs = parsed.module.funcs();
    let isa = Evm::new(TargetTriple {
        architecture: Architecture::Evm,
        vendor: Vendor::Ethereum,
        operating_system: OperatingSystem::Evm(EvmVersion::Osaka),
    });
    let ptr_escape = compute_ptr_escape_summaries(&parsed.module, &funcs, &isa);

    let backend = EvmBackend::new(isa);
    let mut pre_analyses: FxHashMap<FuncRef, memory_plan::FuncPreAnalysis> = FxHashMap::default();
    let mut stack_allocs: FxHashMap<FuncRef, StackifyAlloc> = FxHashMap::default();
    for &func in &funcs {
        parsed.module.func_store.modify(func, |function| {
            pre_analyses.insert(
                func,
                compute_test_pre_analysis(function, &parsed.module.ctx, &backend, &ptr_escape),
            );
            stack_allocs.insert(func, compute_test_stackify_alloc(function));
        });
    }

    let cost_model = ArenaCostModel {
        w_save: 0,
        w_code: 0,
        ..ArenaCostModel::default()
    };
    let plan = compute_semantic_program_memory_plan(
        &parsed.module,
        &crate::module_analysis::CallGraphSchedule::compute(&parsed.module, &funcs),
        &pre_analyses,
        &ptr_escape,
        &isa,
        &cost_model,
    );

    let mut names: FxHashMap<String, FuncRef> = FxHashMap::default();
    for &f in &funcs {
        let name = parsed.module.ctx.func_sig(f, |sig| sig.name().to_string());
        names.insert(name, f);
    }
    let caller = names["caller"];

    let (call_inst, call_args): (InstId, SmallVec<[ValueId; 8]>) =
        parsed.module.func_store.view(caller, |function| {
            for block in function.layout.iter_block() {
                for inst in function.layout.iter_inst(block) {
                    let Some(call) = function.dfg.cast_call(inst) else {
                        continue;
                    };
                    return (inst, call.args().clone());
                }
            }
            panic!("missing call inst");
        });

    assert_eq!(call_args.len(), 2, "test expects a 2-arg call");

    let stack_alloc = stack_allocs
        .remove(&caller)
        .expect("missing caller analysis");
    let semantic_plan = plan.funcs.get(&caller).expect("missing caller plan");
    // These tests run on source IR with an identity inst mapping, so the
    // semantic call_preserve keys are already the "machine" keys.
    let mem_plan = memory_plan::MachineFuncPlan {
        arena_base: semantic_plan.arena_base,
        scratch_words: semantic_plan.scratch_words,
        stable_words: semantic_plan.stable_words,
        stable_mode: semantic_plan.stable_mode,
        entry_abs_words: semantic_plan.entry_abs_words,
        obj_loc: semantic_plan.obj_loc.clone(),
        alloca_loc: semantic_plan.alloca_loc.clone(),
        spill_obj: Default::default(),
        call_preserve: semantic_plan.call_preserve.clone(),
    };
    let alloc = FinalAlloc::new(stack_alloc, mem_plan);

    let save_plan = alloc
        .mem_plan
        .call_preserve
        .get(&call_inst)
        .expect("expected non-empty call preserve entry for call");
    let (shadow_obj, runs) = (&save_plan.shadow_obj, &save_plan.runs);
    assert!(!runs.is_empty(), "expected at least one saved run");

    let actions = alloc.pre_inst(call_inst);
    let cont_pos = actions
        .iter()
        .position(|a| matches!(a, Action::PushContinuationOffset))
        .expect("missing continuation marker");

    let expected_len = runs
        .iter()
        .map(|run| usize::try_from(run.len_words).expect("run length overflow"))
        .sum::<usize>()
        .checked_mul(2)
        .expect("expected injected length overflow");
    assert!(
        cont_pos >= expected_len,
        "expected injected actions immediately before continuation marker"
    );
    let injected = &actions[cont_pos - expected_len..cont_pos];
    let shadow_loc = alloc.obj_loc_for_id(*shadow_obj);
    let mut expected = Actions::new();
    for run in runs {
        for word in 0..run.len_words {
            expected
                .push(alloc.action_load_for_loc(ObjLoc::ScratchAbs(run.scratch_src_word), word));
            expected.push(
                alloc.action_store_for_loc(
                    shadow_loc,
                    run.shadow_dst_word
                        .checked_add(word)
                        .expect("shadow save offset overflow"),
                ),
            );
        }
    }
    assert_eq!(injected, expected.as_slice());
}

#[test]
fn call_save_post_preserves_two_results_above_saved_words() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %caller(v0.i256, v1.i256) -> (i256, i1) {
block0:
    v2.*i256 = alloca i256;
    mstore v2 1.i256 i256;
    v3.i256 = mload v2 i256;
    v4.i256 = add v3 v0;
    mstore v2 v4 i256;
    (v5.i256, v6.i1) = call %caller 11.i256 22.i256;
    v7.i256 = mload v2 i256;
    br v6 block1 block2;

block1:
    v8.i256 = add v5 v7;
    return (v8, v6);

block2:
    v9.i256 = add v7 1.i256;
    return (v9, v6);
}
"#,
    )
    .unwrap();

    let funcs = parsed.module.funcs();
    let isa = Evm::new(TargetTriple {
        architecture: Architecture::Evm,
        vendor: Vendor::Ethereum,
        operating_system: OperatingSystem::Evm(EvmVersion::Osaka),
    });
    let ptr_escape = compute_ptr_escape_summaries(&parsed.module, &funcs, &isa);

    let backend = EvmBackend::new(isa);
    let mut pre_analyses: FxHashMap<FuncRef, memory_plan::FuncPreAnalysis> = FxHashMap::default();
    let mut stack_allocs: FxHashMap<FuncRef, StackifyAlloc> = FxHashMap::default();
    for &func in &funcs {
        parsed.module.func_store.modify(func, |function| {
            pre_analyses.insert(
                func,
                compute_test_pre_analysis(function, &parsed.module.ctx, &backend, &ptr_escape),
            );
            stack_allocs.insert(func, compute_test_stackify_alloc(function));
        });
    }

    let cost_model = ArenaCostModel {
        w_save: 0,
        w_code: 0,
        ..ArenaCostModel::default()
    };
    let plan = compute_semantic_program_memory_plan(
        &parsed.module,
        &crate::module_analysis::CallGraphSchedule::compute(&parsed.module, &funcs),
        &pre_analyses,
        &ptr_escape,
        &isa,
        &cost_model,
    );

    let mut names: FxHashMap<String, FuncRef> = FxHashMap::default();
    for &f in &funcs {
        let name = parsed.module.ctx.func_sig(f, |sig| sig.name().to_string());
        names.insert(name, f);
    }
    let caller = names["caller"];

    let call_inst: InstId = parsed.module.func_store.view(caller, |function| {
        for block in function.layout.iter_block() {
            for inst in function.layout.iter_inst(block) {
                if function.dfg.call_info(inst).is_none() {
                    continue;
                }
                return inst;
            }
        }
        panic!("missing call inst");
    });

    let stack_alloc = stack_allocs
        .remove(&caller)
        .expect("missing caller analysis");
    let semantic_plan = plan.funcs.get(&caller).expect("missing caller plan");
    // These tests run on source IR with an identity inst mapping, so the
    // semantic call_preserve keys are already the "machine" keys.
    let mem_plan = memory_plan::MachineFuncPlan {
        arena_base: semantic_plan.arena_base,
        scratch_words: semantic_plan.scratch_words,
        stable_words: semantic_plan.stable_words,
        stable_mode: semantic_plan.stable_mode,
        entry_abs_words: semantic_plan.entry_abs_words,
        obj_loc: semantic_plan.obj_loc.clone(),
        alloca_loc: semantic_plan.alloca_loc.clone(),
        spill_obj: Default::default(),
        call_preserve: semantic_plan.call_preserve.clone(),
    };
    let alloc = FinalAlloc::new(stack_alloc, mem_plan);

    let save_plan = alloc
        .mem_plan
        .call_preserve
        .get(&call_inst)
        .expect("expected non-empty call preserve entry for call");
    assert_eq!(save_plan.result_count, 2);
    let (shadow_obj, runs) = (&save_plan.shadow_obj, &save_plan.runs);
    assert!(!runs.is_empty(), "expected at least one saved run");

    let actions = alloc.post_inst(call_inst);
    let mut expected = Actions::new();
    let shadow_loc = alloc.obj_loc_for_id(*shadow_obj);
    for run in runs.iter().rev() {
        for word in (0..run.len_words).rev() {
            expected.push(
                alloc.action_load_for_loc(
                    shadow_loc,
                    run.shadow_dst_word
                        .checked_add(word)
                        .expect("shadow restore offset overflow"),
                ),
            );
            expected
                .push(alloc.action_store_for_loc(ObjLoc::ScratchAbs(run.scratch_src_word), word));
        }
    }
    assert_eq!(
        actions.as_slice(),
        expected.as_slice(),
        "multi-result call preserve restore must copy saved scratch words back after post-actions"
    );
}

#[test]
fn prune_clears_ir_mapping_when_combining_different_attributions() {
    let mut vcode = VCode::<OpCode>::default();
    let block = BlockId(0);

    let push = vcode.add_inst_to_block(OpCode::PUSH1, Some(InstId(1)), block);
    vcode.inst_imm_bytes.insert((push, smallvec![0u8]));
    let eq = vcode.add_inst_to_block(OpCode::EQ, Some(InstId(2)), block);

    prune_redundant_opcode_sequences(&mut vcode, &[block]);

    assert_eq!(vcode.block_insns(block).collect::<Vec<_>>(), vec![eq]);
    assert_eq!(vcode.insts[eq] as u8, OpCode::ISZERO as u8);
    assert_eq!(vcode.inst_ir[eq].expand(), None);
}

#[test]
fn prune_preserves_ir_mapping_when_combining_the_same_attribution() {
    let mut vcode = VCode::<OpCode>::default();
    let block = BlockId(0);
    let owner = InstId(7);
    let push = vcode.add_inst_to_block(OpCode::PUSH1, Some(owner), block);
    vcode.inst_imm_bytes.insert((push, smallvec![0u8]));
    let eq = vcode.add_inst_to_block(OpCode::EQ, Some(owner), block);

    prune_redundant_opcode_sequences(&mut vcode, &[block]);

    assert_eq!(vcode.block_insns(block).collect::<Vec<_>>(), vec![eq]);
    assert_eq!(vcode.insts[eq] as u8, OpCode::ISZERO as u8);
    assert_eq!(vcode.inst_ir[eq].expand(), Some(owner));
}

#[test]
fn prune_preserves_surviving_owners_when_reordering_stack_operations() {
    let mut vcode = VCode::<OpCode>::default();
    let block = BlockId(0);
    let addr = vcode.add_inst_to_block(OpCode::PUSH1, Some(InstId(1)), block);
    vcode.inst_imm_bytes.insert((addr, smallvec![32u8]));
    let load = vcode.add_inst_to_block(OpCode::MLOAD, Some(InstId(2)), block);
    let imm = vcode.add_inst_to_block(OpCode::PUSH1, Some(InstId(3)), block);
    vcode.inst_imm_bytes.insert((imm, smallvec![5u8]));
    vcode.add_inst_to_block(OpCode::SWAP1, Some(InstId(4)), block);
    let sub = vcode.add_inst_to_block(OpCode::SUB, Some(InstId(5)), block);

    prune_redundant_opcode_sequences(&mut vcode, &[block]);

    assert_eq!(
        vcode.block_insns(block).collect::<Vec<_>>(),
        vec![imm, addr, load, sub]
    );
    for (inst, owner) in [(addr, 1), (load, 2), (imm, 3), (sub, 5)] {
        assert_eq!(vcode.inst_ir[inst].expand(), Some(InstId(owner)));
    }
}

#[test]
fn prune_removes_and_one_after_bool_producer() {
    let mut vcode = VCode::<OpCode>::default();
    let block = BlockId(0);

    vcode.add_inst_to_block(OpCode::LT, None, block);
    let push = vcode.add_inst_to_block(OpCode::PUSH1, None, block);
    vcode.inst_imm_bytes.insert((push, smallvec![1u8]));
    vcode.add_inst_to_block(OpCode::AND, None, block);

    prune_redundant_opcode_sequences(&mut vcode, &[block]);

    let ops: Vec<_> = vcode
        .block_insns(block)
        .map(|inst| vcode.insts[inst] as u8)
        .collect();
    assert_eq!(ops, vec![OpCode::LT as u8]);
}

#[test]
fn prune_keeps_and_mask_when_not_bool_producer() {
    let mut vcode = VCode::<OpCode>::default();
    let block = BlockId(0);

    vcode.add_inst_to_block(OpCode::ADD, None, block);
    let push = vcode.add_inst_to_block(OpCode::PUSH1, None, block);
    vcode.inst_imm_bytes.insert((push, smallvec![1u8]));
    vcode.add_inst_to_block(OpCode::AND, None, block);

    prune_redundant_opcode_sequences(&mut vcode, &[block]);

    let ops: Vec<_> = vcode
        .block_insns(block)
        .map(|inst| vcode.insts[inst] as u8)
        .collect();
    assert_eq!(
        ops,
        vec![OpCode::ADD as u8, OpCode::PUSH1 as u8, OpCode::AND as u8]
    );
}

#[test]
fn prune_keeps_and_mask_when_mask_not_one() {
    let mut vcode = VCode::<OpCode>::default();
    let block = BlockId(0);

    vcode.add_inst_to_block(OpCode::EQ, None, block);
    let push = vcode.add_inst_to_block(OpCode::PUSH1, None, block);
    vcode.inst_imm_bytes.insert((push, smallvec![3u8]));
    vcode.add_inst_to_block(OpCode::AND, None, block);

    prune_redundant_opcode_sequences(&mut vcode, &[block]);

    let ops: Vec<_> = vcode
        .block_insns(block)
        .map(|inst| vcode.insts[inst] as u8)
        .collect();
    assert_eq!(
        ops,
        vec![OpCode::EQ as u8, OpCode::PUSH1 as u8, OpCode::AND as u8]
    );
}

#[test]
fn prune_removes_iszero_iszero_before_labeled_jumpi() {
    let mut vcode = VCode::<OpCode>::default();
    let block = BlockId(0);

    vcode.add_inst_to_block(OpCode::ISZERO, None, block);
    vcode.add_inst_to_block(OpCode::ISZERO, None, block);
    let push = vcode.add_inst_to_block(OpCode::PUSH1, None, block);
    vcode.add_inst_to_block(OpCode::JUMPI, None, block);

    let label = vcode.labels.push(Label::Block(BlockId(1)));
    vcode.fixups.insert((push, VCodeFixup::Label(label)));

    prune_redundant_opcode_sequences(&mut vcode, &[block]);

    let ops: Vec<_> = vcode
        .block_insns(block)
        .map(|inst| vcode.insts[inst] as u8)
        .collect();
    assert_eq!(ops, vec![OpCode::PUSH1 as u8, OpCode::JUMPI as u8]);
}

#[test]
fn prune_keeps_iszero_iszero_before_non_labeled_jumpi() {
    let mut vcode = VCode::<OpCode>::default();
    let block = BlockId(0);

    vcode.add_inst_to_block(OpCode::ISZERO, None, block);
    vcode.add_inst_to_block(OpCode::ISZERO, None, block);
    let push = vcode.add_inst_to_block(OpCode::PUSH1, None, block);
    vcode.inst_imm_bytes.insert((push, smallvec![7u8]));
    vcode.add_inst_to_block(OpCode::JUMPI, None, block);

    prune_redundant_opcode_sequences(&mut vcode, &[block]);

    let ops: Vec<_> = vcode
        .block_insns(block)
        .map(|inst| vcode.insts[inst] as u8)
        .collect();
    assert_eq!(
        ops,
        vec![
            OpCode::ISZERO as u8,
            OpCode::ISZERO as u8,
            OpCode::PUSH1 as u8,
            OpCode::JUMPI as u8
        ]
    );
}

#[test]
fn exact_and_glue_lowering_have_distinct_pc_attribution() {
    let mut parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %runtime(v0.i256, v1.i256) {
block0:
    v2.i256 = add v0 v1;
    v3.i1 = le v2 v1;
    v4.i256 = zext v3 i256;
    v5.i256 = add v2 v4;
    mstore 0.i256 v5 i256;
    evm_return 0.i256 32.i256;
}

object @Contract {
  section runtime {
    entry %runtime;
  }
}
"#,
    )
    .expect("module parses");
    let runtime = find_func(&parsed.module, "runtime");

    parsed.module.func_store.modify(runtime, |function| {
        let insts: Vec<_> = function.layout.iter_all_insts().collect();
        let mut add_count = 0;
        let mut le_count = 0;
        for inst in insts {
            match function.dfg.inst(inst).as_text() {
                "add" if add_count == 0 => {
                    function.set_inst_frontend_origin(inst, Arc::from("frontend:add"));
                    add_count += 1;
                }
                "le" => {
                    function.set_inst_frontend_origin(inst, Arc::from("frontend:le"));
                    le_count += 1;
                }
                _ => {}
            }
        }
        assert_eq!(add_count, 1, "fixture should contain the exact add");
        assert_eq!(le_count, 1, "fixture should contain the glue comparison");
    });

    Pipeline::speed().run(&mut parsed.module);
    parsed.module.func_store.modify(runtime, |function| {
        let insts: Vec<_> = function.layout.iter_all_insts().collect();
        let mut stamped_add = false;
        let mut stamped_le = false;
        for inst in insts {
            match function.inst_frontend_origin(inst) {
                Some("frontend:add") => {
                    function.set_inst_provenance(inst, "post-opt:add".to_string());
                    stamped_add = true;
                }
                Some("frontend:le") => {
                    function.set_inst_provenance(inst, "post-opt:le".to_string());
                    stamped_le = true;
                }
                _ => {}
            }
        }
        assert!(stamped_add);
        assert!(stamped_le);
    });

    let backend = osaka_backend().with_late_cleanup_profile(LateCleanupProfile::Off);
    let prepared = backend
        .prepare_section(work_module_with_entry(&parsed.module, &[runtime], runtime))
        .expect("prepare should succeed");

    let (exact_machine_insts, glue_machine_insts) =
        prepared.module().func_store.view(runtime, |function| {
            let mut exact = FxHashSet::default();
            let mut glue = FxHashSet::default();
            for inst in function.layout.iter_all_insts() {
                match function.inst_frontend_origin(inst) {
                    Some("frontend:add") => {
                        assert_eq!(function.inst_provenance(inst), Some("post-opt:add"));
                        exact.insert(inst);
                    }
                    Some("frontend:le") => {
                        assert_eq!(
                            function.inst_provenance(inst),
                            None,
                            "one-to-many lowering glue must not inherit exact provenance"
                        );
                        glue.insert(inst);
                    }
                    _ => {}
                }
            }
            (exact, glue)
        });
    assert!(
        !exact_machine_insts.is_empty(),
        "exact add lowering should retain origin and provenance"
    );
    assert!(
        !glue_machine_insts.is_empty(),
        "comparison glue should retain only frontend origin"
    );

    let artifact = link_section(
        &backend,
        &prepared,
        &ObjectName("Contract".into()),
        &[],
        &[],
        &SectionName("runtime".into()),
        &CompileOptions {
            fixup_policy: PushWidthPolicy::Push4,
            emit_symtab: true,
            emit_observability: true,
            emit_lowering: false,
            ..CompileOptions::default()
        },
    )
    .expect("linking should succeed");
    let observability = artifact
        .observability
        .as_ref()
        .expect("runtime observability");

    let exact_ranges: Vec<_> = observability
        .pc_map
        .iter()
        .filter(|entry| {
            entry
                .attribution
                .machine_inst()
                .is_some_and(|inst| exact_machine_insts.contains(&inst.raw()))
        })
        .collect();
    assert!(!exact_ranges.is_empty());
    assert!(exact_ranges.iter().all(|entry| matches!(
        &entry.attribution,
        PcAttribution::Mapped {
            post_opt_provenance,
            ..
        } if post_opt_provenance == "post-opt:add"
    )));

    let glue_ranges: Vec<_> = observability
        .pc_map
        .iter()
        .filter(|entry| {
            entry
                .attribution
                .machine_inst()
                .is_some_and(|inst| glue_machine_insts.contains(&inst.raw()))
        })
        .collect();
    assert!(!glue_ranges.is_empty());
    assert!(glue_ranges.iter().all(|entry| matches!(
        &entry.attribution,
        PcAttribution::Unmapped {
            reason: UnmappedReason::MissingProvenance,
            ..
        }
    )));

    let exact_bytes: u32 = exact_ranges
        .iter()
        .map(|entry| entry.pc_end - entry.pc_start)
        .sum();
    let glue_bytes: u32 = glue_ranges
        .iter()
        .map(|entry| entry.pc_end - entry.pc_start)
        .sum();
    assert_eq!(observability.mapped_code_bytes, exact_bytes);
    assert!(glue_bytes > 0);
    assert!(
        observability.unmapped_reason_coverage.missing_provenance >= glue_bytes,
        "glue bytes must be counted under missing_provenance"
    );
    assert_eq!(
        observability.mapped_code_bytes + observability.unmapped_code_bytes,
        observability.code_bytes
    );
}

#[test]
fn link_section_resolves_sym_fixups_in_late_outlined_helper() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func private %a(v0.i1) {
block0:
    br v0 block1 block2;

block1:
    jump block3;

block2:
    evm_invalid;

block3:
    v1.i256 = sym_addr .;
    v2.i256 = sym_size .;
    mstore 0.i256 v1 i256;
    mstore 32.i256 v2 i256;
    evm_return 0.i256 64.i256;
}

func private %b(v0.i1) {
block0:
    br v0 block1 block2;

block1:
    jump block3;

block2:
    evm_invalid;

block3:
    v3.i256 = sym_addr .;
    v4.i256 = sym_size .;
    mstore 0.i256 v3 i256;
    mstore 32.i256 v4 i256;
    evm_return 0.i256 64.i256;
}

func public %main(v0.i1, v1.i1) {
block0:
    br v0 block1 block2;

block1:
    call %a v1;
    return;

block2:
    call %b v1;
    return;
}
"#,
    )
    .expect("module parses");
    let backend = osaka_backend().with_late_cleanup_profile(LateCleanupProfile::Speed);
    let entry = find_func(&parsed.module, "main");
    let prepared = backend
        .prepare_section(work_module_with_entry(&parsed.module, &[entry], entry))
        .expect("prepare should succeed");
    let mut lowered_funcs: Vec<_> = prepared
        .funcs()
        .iter()
        .map(|&func| {
            (
                func,
                backend
                    .lower_function(&prepared, func)
                    .expect("lowering should succeed"),
            )
        })
        .collect();
    let section_units = backend
        .post_lower_section(&prepared, &mut lowered_funcs)
        .expect("late outlining should succeed");

    assert_eq!(section_units.len(), 1, "expected one outlined helper");
    let helper_fixups: Vec<_> = section_units[0]
        .vcode
        .fixups
        .values()
        .filter_map(|(_, fixup)| match fixup {
            VCodeFixup::Sym(sym) => Some((sym.kind.clone(), sym.sym.clone())),
            VCodeFixup::Label(_) | VCodeFixup::JumpTable(_) => None,
        })
        .collect();
    assert!(
        helper_fixups.iter().any(
            |(kind, sym)| *kind == crate::machinst::vcode::SymFixupKind::Addr
                && *sym == sonatina_ir::inst::data::SymbolRef::CurrentSection
        ),
        "outlined helper must retain current-section address fixup: {helper_fixups:?}"
    );
    assert!(
        helper_fixups.iter().any(
            |(kind, sym)| *kind == crate::machinst::vcode::SymFixupKind::Size
                && *sym == sonatina_ir::inst::data::SymbolRef::CurrentSection
        ),
        "outlined helper must retain current-section size fixup: {helper_fixups:?}"
    );

    let artifact = link_section(
        &backend,
        &prepared,
        &sonatina_ir::object::ObjectName("test".into()),
        &[],
        &[],
        &SectionName("runtime".into()),
        &CompileOptions {
            fixup_policy: PushWidthPolicy::Push4,
            emit_symtab: true,
            ..CompileOptions::default()
        },
    )
    .expect("linking should resolve outlined helper symbol fixups");
    let current = artifact
        .symtab
        .get(&SymbolId::CurrentSection)
        .expect("current-section symbol missing");
    let offset = current.offset.to_be_bytes();
    let size = current.size.to_be_bytes();
    assert!(
        artifact
            .bytes
            .windows(offset.len())
            .any(|window| window == offset),
        "linked section must contain the resolved current-section address"
    );
    assert!(
        artifact
            .bytes
            .windows(size.len())
            .any(|window| window == size),
        "linked section must contain the resolved current-section size"
    );
}

#[test]
fn caller_spills_survive_transitive_scratch_arena_clobbers() {
    let fixture = include_str!("../../../test_files/evm/caller_spill_callee_scratch.sntn");
    for indirect in [false, true] {
        let source = if indirect {
            fixture.replace("call %clobber;", "call %bridge;").replace(
                "object @Contract",
                "func private %bridge() -> i256 {\nblock0:\n    v0.i256 = call %clobber;\n    return v0;\n}\n\nobject @Contract",
            )
        } else {
            fixture.to_owned()
        };
        let parsed = parse_module(&source).expect("module parses");
        let entry = find_func(&parsed.module, "entry");
        let clobber = find_func(&parsed.module, "clobber");
        let backend = osaka_backend().with_stackify_reach_depth(4);
        let prepared = backend
            .prepare_section(work_module_with_entry(
                &parsed.module,
                &parsed.module.funcs(),
                entry,
            ))
            .expect("prepare succeeds");
        let callee_plan = &prepared.function_plan(clobber).unwrap().mem_plan;
        let caller_plan = prepared.function_plan(entry).unwrap();
        assert_eq!(callee_plan.scratch_words, 8);
        assert!(callee_plan.arena_base >= 64);
        assert!(
            !prepared
                .function_plan(clobber)
                .unwrap()
                .alloc
                .uses_scratch_spills()
        );
        if indirect {
            let bridge = find_func(&parsed.module, "bridge");
            assert_eq!(
                prepared
                    .function_plan(bridge)
                    .unwrap()
                    .mem_plan
                    .scratch_words,
                0
            );
        }
        assert_eq!(caller_plan.mem_plan.stable_words, 4);
        for (_, object) in caller_plan.alloc.object_spills() {
            assert!(matches!(
                caller_plan.mem_plan.obj_loc[&object],
                memory_plan::ObjLoc::StableAbs(_)
            ));
        }
    }
}

#[test]
fn branch_exclusive_final_spills_do_not_raise_getter_heap_floor() {
    let parsed = parse_module(include_str!(
        "../../../test_files/evm/branch_exclusive_final_spills.sntn"
    ))
    .expect("module parses");
    let entry = find_func(&parsed.module, "entry");
    let backend = osaka_backend().with_stackify_reach_depth(4);
    let prepared = backend
        .prepare_section(work_module_with_entry(
            &parsed.module,
            &parsed.module.funcs(),
            entry,
        ))
        .expect("prepare succeeds");
    let plan = &prepared.function_plan(entry).unwrap().mem_plan;
    assert!(plan.spill_obj.values().any(Option::is_some));
    let spill_words: FxHashSet<_> = plan.spill_obj.values().flatten().collect();
    assert_eq!(
        usize::try_from(plan.stable_words).unwrap(),
        spill_words.len(),
        "terminal writes in the getter must not add padding to unrelated spills"
    );
    let getter_floor = plan.abs_addr_for_word(plan.entry_abs_words);
    prepared.module().func_store.view(entry, |function| {
        let return_buffers: Vec<_> = function
            .layout
            .iter_all_insts()
            .filter(|&inst| {
                matches!(
                    backend.isa.inst_set().resolve_inst(function.dfg.inst(inst)),
                    EvmInstKind::EvmReturn(_)
                )
            })
            .filter_map(|inst| {
                let pointer = function.dfg.inst(inst).collect_values()[0];
                prepare::value_imm_u32(function, pointer)
            })
            .filter(|&address| address != 0)
            .collect();
        assert_eq!(
            return_buffers,
            [getter_floor],
            "the getter cannot reach the other branch's spill accesses"
        );
    });
}

#[test]
fn removed_malloc_boundary_keeps_spills_separate_from_dead_objects() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"
func public %entry() {
block0:
    v0.*[i256; 8] = alloca [i256; 8];
    memzero v0 256.i256;
    v1.i256 = ptr_to_int v0 i256;
    v2.i256 = evm_keccak256 v1 256.i256;
    v3.*i8 = evm_malloc 32.i256;
    mstore v3 v2 i256;
    evm_return v3 32.i256;
}
"#,
    )
    .expect("module parses");
    let entry = find_func(&parsed.module, "entry");
    let backend = osaka_backend();
    let prepared = backend
        .prepare_section(work_module_with_entry(
            &parsed.module,
            &parsed.module.funcs(),
            entry,
        ))
        .expect("prepare succeeds");
    let plan = prepared.function_plan(entry).unwrap();
    assert!(plan.mem_plan.abs_words_end() > 0);
    assert!(plan.mem_plan.spill_obj.values().all(Option::is_none));
    assert!(!plan.alloc.uses_scratch_spills());
    parsed.module.func_store.view(entry, |source| {
        prepared.module().func_store.view(entry, |machine| {
            let bounds = compute_malloc_spill_bounds(
                source,
                machine,
                &FuncMachineMap::new(),
                &FinalAlloc::new(plan.alloc.clone(), plan.mem_plan.clone()),
                &backend.isa,
            );
            assert_eq!(bounds.len(), 1);
            assert_eq!(bounds.values().next(), Some(&0));
        });
    });
}

/// A parameter names an allocation only if no call passes the null pointer, which the callee may
/// convert to the integer 0.
#[test]
fn parameter_passed_the_null_pointer_names_no_allocation() {
    for (arg, names) in [("v0", true), ("v3", false)] {
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
func private %read(v0.*i256) -> i256 {{
block0:
    v1.i256 = ptr_to_int v0 i256;
    v2.i256 = mload v1 i256;
    return v2;
}}
func public %entry(v9.i1) -> i256 {{
block0:
    v0.*i256 = alloca i256;
    br v9 block1 block2;
block1:
    jump block2;
block2:
    v3.*i256 = phi (v0 block0) (zero.*i256 block1);
    v4.i256 = call %read {arg};
    return v4;
}}
"#
        );
        let parsed = parse_module(&source).expect("module parses");
        let module = &parsed.module;
        let backend = osaka_backend();
        let funcs = module.funcs();
        let named = |name: &str| {
            funcs
                .iter()
                .copied()
                .find(|&func| module.ctx.func_sig(func, |sig| sig.name() == name))
                .expect("function")
        };
        let ptr_escape = compute_ptr_escape_summaries(module, &funcs, &backend.isa);
        let mut analyses = FxHashMap::default();
        for &func in &funcs {
            module.func_store.modify(func, |function| {
                analyses.insert(
                    func,
                    compute_test_pre_analysis(function, &module.ctx, &backend, &ptr_escape),
                );
            });
        }
        let read = named("read");
        let addrs = fixed_slots::allocation_addresses(
            module,
            &funcs,
            named("entry"),
            &[],
            &analyses,
            &backend.isa,
            &ptr_escape,
        );
        let addr = parsed.debug.value(read, "v1").expect("v1");
        assert_eq!(addrs[&read].contains(addr), names, "{arg}");
    }
}

fn compile_and_run_runtime_revm(source: &str, calldata: &[u8]) -> (Vec<u8>, Vec<u8>, u64) {
    use revm::{
        Context, EvmContext, Handler,
        handler::register::EvmHandler,
        interpreter::{Host, InstructionResult, Interpreter},
        primitives::{
            AccountInfo, Address, Bytecode, Bytes, Env, ExecutionResult, OsakaSpec, Output,
            TransactTo, U256,
        },
    };

    let parsed = parse_module(source).expect("module parses");
    let backend = osaka_backend();
    let artifact = crate::object::compile_object(
        &parsed.module,
        &backend,
        "Contract",
        &CompileOptions::default(),
    )
    .expect("contract compiles");
    let recorded = crate::object::compile_object(
        &parsed.module,
        &backend,
        "Contract",
        &CompileOptions {
            emit_lowering: true,
            ..CompileOptions::default()
        },
    )
    .expect("contract compiles with lowering record");
    let runtime_bytes = artifact
        .sections
        .iter()
        .find(|(name, _)| name.0 == "runtime")
        .expect("missing runtime section")
        .1
        .bytes
        .clone();
    let recorded_bytes = &recorded
        .sections
        .iter()
        .find(|(name, _)| name.0 == "runtime")
        .expect("missing recorded runtime section")
        .1
        .bytes;
    assert_eq!(
        &runtime_bytes, recorded_bytes,
        "emit_lowering_record must produce byte-identical runtime bytecode"
    );

    fn clz<H: Host + ?Sized>(interpreter: &mut Interpreter, _: &mut H) {
        if !interpreter.gas.record_cost(5) {
            interpreter.instruction_result = InstructionResult::OutOfGas;
            return;
        }
        match interpreter.stack.pop() {
            Ok(word) => {
                let _ = interpreter.stack.push(U256::from(word.leading_zeros()));
            }
            Err(result) => interpreter.instruction_result = result,
        }
    }
    fn register<EXT, DB: revm::Database>(handler: &mut EvmHandler<'_, EXT, DB>) {
        handler
            .instruction_table
            .insert(super::opcode::OpCode::CLZ as u8, clz::<Context<EXT, DB>>);
    }

    struct NoopInspector;
    impl<DB: revm::Database> revm::Inspector<DB> for NoopInspector {}

    let mut db = revm::InMemoryDB::default();
    let revm_bytecode = Bytecode::new_raw(Bytes::copy_from_slice(&runtime_bytes));
    let contract = Address::repeat_byte(0x12);
    db.insert_account_info(
        contract,
        AccountInfo {
            balance: U256::ZERO,
            nonce: 0,
            code_hash: revm_bytecode.hash_slow(),
            code: Some(revm_bytecode),
        },
    );

    let mut env = Env::default();
    env.tx.clear();
    env.tx.transact_to = TransactTo::Call(contract);
    env.tx.data = Bytes::copy_from_slice(calldata);

    let mut handler = Handler::mainnet::<OsakaSpec>();
    handler.append_handler_register_plain(register);
    let context = Context::new(EvmContext::new_with_env(db, Box::new(env)), NoopInspector);
    let mut evm = revm::Evm::new(context, handler);
    let res = evm.transact_commit().expect("evm executes");
    match res {
        ExecutionResult::Success {
            output: Output::Call(out),
            gas_used,
            ..
        } => (runtime_bytes, out.to_vec(), gas_used),
        other => panic!("unexpected revm execution result: {other:?}"),
    }
}

#[test]
fn private_callee_i256_allocation_arg_keeps_arena_base_zero_and_places_hot_buffer_at_zero() {
    use revm::primitives::keccak256;

    let build_module = |large_size: u32, hot_size: u32, large_first: bool| {
        let large_tail = large_size - 32;
        let allocs = if large_first {
            format!(
                "    v0.*i8 = evm_malloc {large_size}.i256;\n\
                     v1.i256 = ptr_to_int v0 i256;\n\
                     v2.*i8 = evm_malloc {hot_size}.i256;\n\
                     v3.i256 = ptr_to_int v2 i256;"
            )
        } else {
            format!(
                "    v2.*i8 = evm_malloc {hot_size}.i256;\n\
                     v3.i256 = ptr_to_int v2 i256;\n\
                     v0.*i8 = evm_malloc {large_size}.i256;\n\
                     v1.i256 = ptr_to_int v0 i256;"
            )
        };
        format!(
            r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x40

func private %hash_both(v0.i256, v1.i256) -> i256 {{
block0:
    v2.i256 = add v0 {large_tail}.i256;
    mstore v2 33.i256 i256;
    v3.i256 = add v1 32.i256;
    mstore v3 1.i256 i256;
    v4.i256 = evm_keccak256 v1 {hot_size}.i256;
    v5.i256 = evm_keccak256 v0 {large_size}.i256;
    v6.i256 = xor v4 v5;
    return v6;
}}

func public %entry() {{
block0:
{allocs}
    evm_calldata_copy v1 1024.i256 {large_size}.i256;
    evm_calldata_copy v3 1024.i256 {hot_size}.i256;
    mstore v1 10.i256 i256;
    mstore v3 20.i256 i256;
    mstore v3 21.i256 i256;
    mstore v3 22.i256 i256;
    v4.i256 = evm_keccak256 v3 {hot_size}.i256;
    mstore v3 v4 i256;
    v5.i256 = call %hash_both v1 v3;
    v8.i256 = mload v3 i256;
    v9.i256 = xor v5 v8;
    v6.*i8 = evm_malloc 32.i256;
    v7.i256 = ptr_to_int v6 i256;
    mstore v7 v9 i256;
    evm_return v7 32.i256;
}}

object @Contract {{
    section runtime {{
        entry %entry;
    }}
}}
"#
        )
    };

    let expected_output = |large_size: u32, hot_size: u32| -> [u8; 32] {
        let mut hot = vec![0u8; hot_size as usize];
        hot[31] = 22;
        let first_hot_hash = keccak256(&hot);
        hot[0..32].copy_from_slice(first_hot_hash.as_slice());
        hot[63] = 1;
        let second_hot_hash = keccak256(&hot);

        let mut large = vec![0u8; large_size as usize];
        large[31] = 10;
        large[(large_size as usize) - 1] = 33;
        let large_hash = keccak256(&large);

        let mut out = [0u8; 32];
        for i in 0..32 {
            out[i] = second_hot_hash[i] ^ large_hash[i] ^ first_hot_hash[i];
        }
        out
    };

    let backend = osaka_backend();
    let mut xmss144_metrics = None;
    for (large_size, hot_size) in [
        (64u32, 64u32),
        (1024, 64),
        (1025, 64),
        (1088, 112),
        (1368, 154),
        (1894, 154),
    ] {
        for large_first in [true, false] {
            let source = build_module(large_size, hot_size, large_first);
            let parsed = parse_module(&source).expect("module parses");
            let entry = find_func(&parsed.module, "entry");
            let prepared = super::test_util::prepare_root(&parsed.module, &backend, entry)
                .expect("prepare succeeds");
            assert_eq!(
                prepared.section_plan().arena_base,
                0,
                "large={large_size} hot={hot_size} large_first={large_first}"
            );
            assert_eq!(prepared.section_plan().scratch_peak_words, 0);
            assert!(!prepared.section_plan().shares_free_ptr);
            assert!(
                prepared
                    .function_plan(entry)
                    .expect("entry plan")
                    .entry_free_ptr
                    .is_none(),
                "expected no heap free-pointer init for large={large_size} hot={hot_size}"
            );
            assert_eq!(
                prepared.section_plan().stable_chain_peak_words,
                hot_size.div_ceil(32) + large_size.div_ceil(32),
                "rounded stable word peak for large={large_size} hot={hot_size}"
            );
            let dumped = prepared
                .module()
                .func_store
                .view(entry, |func| FuncWriter::new(entry, func).dump_string());
            assert!(
                !dumped.contains("evm_malloc"),
                "expected no remaining heap mallocs:\n{dumped}"
            );
            assert!(
                dumped.contains(&format!("evm_keccak256 0.i256 {hot_size}.i256")),
                "expected hotter buffer at address 0 (large={large_size}, hot={hot_size}, large_first={large_first}):\n{dumped}"
            );

            let (runtime, out, gas) = compile_and_run_runtime_revm(&source, &[]);
            assert_eq!(
                out.as_slice(),
                &expected_output(large_size, hot_size),
                "revm hash mismatch for large={large_size} hot={hot_size} large_first={large_first}"
            );
            if large_size == 1368 && hot_size == 154 && large_first {
                xmss144_metrics = Some((runtime.len(), gas));
            }
        }
    }

    // Heap control: 2049 bytes exceeds MAX_STATIC_LOCAL_MALLOC_FUNC_BYTES and stays on heap.
    let heap_source = build_module(2049, 154, true);
    let heap_parsed = parse_module(&heap_source).expect("heap control parses");
    let heap_entry = find_func(&heap_parsed.module, "entry");
    let heap_prepared = super::test_util::prepare_root(&heap_parsed.module, &backend, heap_entry)
        .expect("heap control prepares");
    assert!(
        heap_prepared.section_plan().arena_base >= 0x60,
        "2049-byte buffer must stay on heap and reserve free pointer slot"
    );
    assert!(
        heap_prepared
            .function_plan(heap_entry)
            .expect("entry plan")
            .entry_free_ptr
            .is_some(),
        "heap control must initialize free pointer"
    );
    let (heap_runtime, heap_out, heap_gas) = compile_and_run_runtime_revm(&heap_source, &[]);
    assert_eq!(heap_out.as_slice(), &expected_output(2049, 154));

    let (promoted_bytes, promoted_gas) = xmss144_metrics.expect("recorded 1368+154 metrics");
    assert!(
        promoted_bytes < heap_runtime.len(),
        "promoted 1368-byte contract ({promoted_bytes} B) should be smaller than heap control ({} B)",
        heap_runtime.len()
    );
    assert!(
        promoted_gas < heap_gas,
        "promoted 1368-byte contract ({promoted_gas} gas) should cost less gas than heap control ({heap_gas} gas)"
    );
}

#[test]
fn hot_zero_word_alloca_keeps_arena_base_zero_under_spill_pressure() {
    use revm::primitives::{U256, keccak256};

    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x40

func public %entry() {
block0:
    v0.*i8 = evm_malloc 64.i256;
    v1.i256 = ptr_to_int v0 i256;
    v2.i256 = evm_calldata_load 0.i256;
    v3.i256 = evm_calldata_load 32.i256;
    v4.i256 = evm_calldata_load 64.i256;
    v5.i256 = evm_calldata_load 96.i256;
    v6.i256 = evm_calldata_load 128.i256;
    v7.i256 = evm_calldata_load 160.i256;
    v8.i256 = evm_calldata_load 192.i256;
    v9.i256 = evm_calldata_load 224.i256;
    v10.i256 = evm_calldata_load 256.i256;
    v11.i256 = evm_calldata_load 288.i256;
    v12.i256 = evm_calldata_load 320.i256;
    v13.i256 = evm_calldata_load 352.i256;
    v14.i256 = evm_calldata_load 384.i256;
    v15.i256 = evm_calldata_load 416.i256;
    v16.i256 = evm_calldata_load 448.i256;
    v17.i256 = evm_calldata_load 480.i256;
    v18.i256 = evm_calldata_load 512.i256;
    v19.i256 = evm_calldata_load 544.i256;
    mstore v1 v2 i256;
    v20.i256 = evm_keccak256 v1 64.i256;
    mstore v1 v20 i256;
    v21.i256 = evm_keccak256 v1 64.i256;
    mstore v1 v21 i256;
    v22.i256 = evm_keccak256 v1 64.i256;
    mstore v1 v22 i256;
    v23.i256 = evm_keccak256 v1 64.i256;
    mstore v1 v23 i256;
    v24.i256 = evm_keccak256 v1 64.i256;
    mstore v1 v24 i256;
    v25.i256 = evm_keccak256 v1 64.i256;
    mstore v1 v25 i256;
    v26.i256 = evm_keccak256 v1 64.i256;
    mstore v1 v26 i256;
    v27.i256 = evm_keccak256 v1 64.i256;
    mstore v1 v27 i256;
    v28.i256 = evm_keccak256 v1 64.i256;
    mstore v1 v28 i256;
    v29.i256 = evm_keccak256 v1 64.i256;
    mstore v1 v29 i256;
    v30.i256 = evm_keccak256 v1 64.i256;
    mstore v1 v30 i256;
    v31.i256 = evm_keccak256 v1 64.i256;
    v32.i256 = add v31 v2;
    v33.i256 = add v32 v3;
    v34.i256 = add v33 v4;
    v35.i256 = add v34 v5;
    v36.i256 = add v35 v6;
    v37.i256 = add v36 v7;
    v38.i256 = add v37 v8;
    v39.i256 = add v38 v9;
    v40.i256 = add v39 v10;
    v41.i256 = add v40 v11;
    v42.i256 = add v41 v12;
    v43.i256 = add v42 v13;
    v44.i256 = add v43 v14;
    v45.i256 = add v44 v15;
    v46.i256 = add v45 v16;
    v47.i256 = add v46 v17;
    v48.i256 = add v47 v18;
    v49.i256 = add v48 v19;
    mstore v1 v49 i256;
    evm_return v1 32.i256;
}
"#,
    )
    .expect("module parses");
    let backend = osaka_backend();
    let entry = find_func(&parsed.module, "entry");
    let prepared =
        super::test_util::prepare_root(&parsed.module, &backend, entry).expect("prepare succeeds");
    assert_eq!(prepared.section_plan().arena_base, 0);
    let dumped = prepared
        .module()
        .func_store
        .view(entry, |func| FuncWriter::new(entry, func).dump_string());
    assert!(
        dumped.contains("evm_keccak256 0.i256 64.i256"),
        "expected hot buffer to stay at address 0 despite spill pressure:\n{dumped}"
    );

    // Same spill pressure with a promoted 1368-byte buffer passed to a private callee
    // and both buffers kept live across the call and forced spills.
    let wots_spill_source = r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x40

func private %fill_wots(v0.i256, v1.i256) -> i256 {
block0:
    mstore v0 v1 i256;
    v2.i256 = add v0 1336.i256;
    mstore v2 99.i256 i256;
    v3.i256 = evm_keccak256 v0 1368.i256;
    return v3;
}

func public %entry() {
block0:
    v100.*i8 = evm_malloc 1368.i256;
    v101.i256 = ptr_to_int v100 i256;
    v0.*i8 = evm_malloc 154.i256;
    v1.i256 = ptr_to_int v0 i256;
    evm_calldata_copy v101 1024.i256 1368.i256;
    evm_calldata_copy v1 1024.i256 154.i256;
    v2.i256 = evm_calldata_load 0.i256;
    v3.i256 = evm_calldata_load 32.i256;
    v4.i256 = evm_calldata_load 64.i256;
    v5.i256 = evm_calldata_load 96.i256;
    v6.i256 = evm_calldata_load 128.i256;
    v7.i256 = evm_calldata_load 160.i256;
    v8.i256 = evm_calldata_load 192.i256;
    v9.i256 = evm_calldata_load 224.i256;
    v10.i256 = evm_calldata_load 256.i256;
    v11.i256 = evm_calldata_load 288.i256;
    v12.i256 = evm_calldata_load 320.i256;
    v13.i256 = evm_calldata_load 352.i256;
    v14.i256 = evm_calldata_load 384.i256;
    v15.i256 = evm_calldata_load 416.i256;
    v16.i256 = evm_calldata_load 448.i256;
    v17.i256 = evm_calldata_load 480.i256;
    v18.i256 = evm_calldata_load 512.i256;
    v19.i256 = evm_calldata_load 544.i256;
    mstore v1 v2 i256;
    v20.i256 = evm_keccak256 v1 154.i256;
    mstore v1 v20 i256;
    v21.i256 = evm_keccak256 v1 154.i256;
    mstore v1 v21 i256;
    v22.i256 = evm_keccak256 v1 154.i256;
    mstore v1 v22 i256;
    v23.i256 = evm_keccak256 v1 154.i256;
    mstore v1 v23 i256;
    v24.i256 = evm_keccak256 v1 154.i256;
    mstore v1 v24 i256;
    v25.i256 = evm_keccak256 v1 154.i256;
    mstore v1 v25 i256;
    v26.i256 = evm_keccak256 v1 154.i256;
    mstore v1 v26 i256;
    v27.i256 = evm_keccak256 v1 154.i256;
    mstore v1 v27 i256;
    v28.i256 = evm_keccak256 v1 154.i256;
    mstore v1 v28 i256;
    v29.i256 = evm_keccak256 v1 154.i256;
    mstore v1 v29 i256;
    v30.i256 = evm_keccak256 v1 154.i256;
    mstore v1 v30 i256;
    v31.i256 = evm_keccak256 v1 154.i256;
    v102.i256 = call %fill_wots v101 v31;
    v103.i256 = mload v1 i256;
    v104.i256 = add v101 1336.i256;
    v105.i256 = mload v104 i256;
    v32.i256 = add v102 v2;
    v33.i256 = add v32 v3;
    v34.i256 = add v33 v4;
    v35.i256 = add v34 v5;
    v36.i256 = add v35 v6;
    v37.i256 = add v36 v7;
    v38.i256 = add v37 v8;
    v39.i256 = add v38 v9;
    v40.i256 = add v39 v10;
    v41.i256 = add v40 v11;
    v42.i256 = add v41 v12;
    v43.i256 = add v42 v13;
    v44.i256 = add v43 v14;
    v45.i256 = add v44 v15;
    v46.i256 = add v45 v16;
    v47.i256 = add v46 v17;
    v48.i256 = add v47 v18;
    v49.i256 = add v48 v19;
    v50.i256 = xor v49 v103;
    v51.i256 = add v50 v105;
    v52.*i8 = evm_malloc 32.i256;
    v53.i256 = ptr_to_int v52 i256;
    mstore v53 v51 i256;
    evm_return v53 32.i256;
}

object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;
    let wots_parsed = parse_module(wots_spill_source).expect("wots spill module parses");
    let wots_entry = find_func(&wots_parsed.module, "entry");
    let wots_prepared = super::test_util::prepare_root(&wots_parsed.module, &backend, wots_entry)
        .expect("wots spill prepare succeeds");
    assert_eq!(wots_prepared.section_plan().arena_base, 0);
    assert!(!wots_prepared.section_plan().shares_free_ptr);
    assert!(
        wots_prepared
            .function_plan(wots_entry)
            .expect("entry plan")
            .entry_free_ptr
            .is_none()
    );
    let wots_dumped = wots_prepared.module().func_store.view(wots_entry, |func| {
        FuncWriter::new(wots_entry, func).dump_string()
    });
    assert!(
        wots_dumped.contains("evm_keccak256 0.i256 154.i256"),
        "expected hot 154-byte buffer at address 0 under spill pressure with 1368-byte callee buffer:\n{wots_dumped}"
    );

    let mut calldata = vec![0u8; 18 * 32];
    let mut sum = U256::ZERO;
    for i in 0..18usize {
        let word = U256::from((i + 1) as u64 * 17);
        calldata[i * 32..(i + 1) * 32].copy_from_slice(&word.to_be_bytes::<32>());
        sum = sum.wrapping_add(word);
    }
    let mut hot = vec![0u8; 154];
    hot[0..32].copy_from_slice(&calldata[0..32]);
    let mut last_stored = [0u8; 32];
    let mut h = [0u8; 32];
    for step in 0..12 {
        h = keccak256(&hot).0;
        if step < 11 {
            hot[0..32].copy_from_slice(&h);
            last_stored = h;
        }
    }
    let mut wots = vec![0u8; 1368];
    wots[0..32].copy_from_slice(&h);
    wots[1367] = 99;
    let wots_hash = U256::from_be_bytes(keccak256(&wots).0);
    let expected = (wots_hash.wrapping_add(sum) ^ U256::from_be_bytes(last_stored))
        .wrapping_add(U256::from(99u64));

    let (_, out, _) = compile_and_run_runtime_revm(wots_spill_source, &calldata);
    assert_eq!(out.as_slice(), &expected.to_be_bytes::<32>());
}

#[test]
fn oversized_local_malloc_safety_and_budget_controls() {
    use revm::primitives::{U256, keccak256};

    let backend = osaka_backend();

    // 1. Real fixed write at 0x00 prevents arena_base == 0 even when the 1368-byte buffer promotes.
    let fixed_write_source = r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x40

func public %entry() {
block0:
    mstore 0.i256 4660.i256 i256;
    v0.*i8 = evm_malloc 1368.i256;
    v1.i256 = ptr_to_int v0 i256;
    evm_calldata_copy v1 1024.i256 1368.i256;
    mstore v1 7.i256 i256;
    v2.i256 = add v1 1336.i256;
    mstore v2 9.i256 i256;
    v3.i256 = evm_keccak256 v1 1368.i256;
    v4.i256 = mload 0.i256 i256;
    v5.i256 = add v3 v4;
    v6.*i8 = evm_malloc 32.i256;
    v7.i256 = ptr_to_int v6 i256;
    mstore v7 v5 i256;
    evm_return v7 32.i256;
}

object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;
    let parsed = parse_module(fixed_write_source).expect("parses");
    let entry = find_func(&parsed.module, "entry");
    let prepared = super::test_util::prepare_root(&parsed.module, &backend, entry).expect("prep");
    assert!(
        prepared.section_plan().arena_base >= 0x20,
        "real fixed write at 0x00 must keep arena_base >= 0x20"
    );
    assert!(
        prepared
            .function_plan(entry)
            .expect("entry plan")
            .entry_free_ptr
            .is_none(),
        "promoted 1368-byte buffer needs no heap"
    );
    let mut expected_buf = vec![0u8; 1368];
    expected_buf[31] = 7;
    expected_buf[1367] = 9;
    let expected =
        U256::from_be_bytes(keccak256(&expected_buf).0).wrapping_add(U256::from(4660u64));
    let (_, out, _) = compile_and_run_runtime_revm(fixed_write_source, &[]);
    assert_eq!(out.as_slice(), &expected.to_be_bytes::<32>());

    // 2a. MSIZE in the section keeps a 1368-byte callee-passed buffer on the heap.
    let msize_source = r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x40

func private %fill(v0.i256) {
block0:
    mstore v0 7.i256 i256;
    v1.i256 = add v0 1336.i256;
    mstore v1 9.i256 i256;
    return;
}

func private %mem_len() -> i256 {
block0:
    v0.i256 = evm_msize;
    return v0;
}

func public %entry() {
block0:
    v0.*i8 = evm_malloc 1368.i256;
    v1.i256 = ptr_to_int v0 i256;
    call %fill v1;
    v2.i256 = evm_keccak256 v1 1368.i256;
    v3.i256 = call %mem_len;
    v4.i256 = xor v2 v3;
    v5.*i8 = evm_malloc 32.i256;
    v6.i256 = ptr_to_int v5 i256;
    mstore v6 v4 i256;
    evm_return v6 32.i256;
}

object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;
    let parsed = parse_module(msize_source).expect("parses");
    let entry = find_func(&parsed.module, "entry");
    let prepared = super::test_util::prepare_root(&parsed.module, &backend, entry).expect("prep");
    assert!(
        prepared.section_plan().arena_base >= 0x60,
        "section touching MSIZE must keep 1368-byte callee buffer on heap (arena_base=0x{:x})",
        prepared.section_plan().arena_base
    );
    assert_eq!(
        prepared.section_plan().stable_chain_peak_words,
        0,
        "section touching MSIZE must not promote 1368-byte buffer into static arena"
    );
    let (_, out, _) = compile_and_run_runtime_revm(msize_source, &[]);
    assert_eq!(out.len(), 32);

    // 2b. Literal free-pointer read (`mload 0x40`) keeps 1368-byte callee buffer on heap
    // and marks the section as sharing the free pointer.
    let shared_fp_source = r#"
target = "evm-ethereum-osaka"

func private %fill(v0.i256) {
block0:
    mstore v0 7.i256 i256;
    v1.i256 = add v0 1336.i256;
    mstore v1 9.i256 i256;
    return;
}

func private %peek_fp() -> i256 {
block0:
    v0.i256 = mload 64.i256 i256;
    return v0;
}

func public %entry() {
block0:
    v0.*i8 = evm_malloc 1368.i256;
    v1.i256 = ptr_to_int v0 i256;
    call %fill v1;
    v2.i256 = evm_keccak256 v1 1368.i256;
    v3.i256 = call %peek_fp;
    v4.i256 = xor v2 v3;
    v5.*i8 = evm_malloc 32.i256;
    v6.i256 = ptr_to_int v5 i256;
    mstore v6 v4 i256;
    evm_return v6 32.i256;
}

object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;
    let parsed = parse_module(shared_fp_source).expect("parses");
    let entry = find_func(&parsed.module, "entry");
    let prepared = super::test_util::prepare_root(&parsed.module, &backend, entry).expect("prep");
    assert!(prepared.section_plan().arena_base >= 0x60);
    assert!(prepared.section_plan().shares_free_ptr);
    assert!(
        prepared
            .function_plan(entry)
            .expect("entry plan")
            .entry_free_ptr
            .is_some(),
        "section reading 0x40 must keep 1368-byte buffer on heap and initialize free pointer"
    );
    let (_, out, _) = compile_and_run_runtime_revm(shared_fp_source, &[]);
    assert_eq!(out.len(), 32);

    // 3. One out-of-bounds callee access (1337 + 32 > 1368) keeps 1368-byte buffer on heap.
    let oob_callee_source = r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x40

func private %write_oob(v0.i256) {
block0:
    mstore v0 7.i256 i256;
    v1.i256 = add v0 1337.i256;
    mstore v1 9.i256 i256;
    return;
}

func public %entry() {
block0:
    v0.*i8 = evm_malloc 1368.i256;
    v1.i256 = ptr_to_int v0 i256;
    call %write_oob v1;
    v2.i256 = evm_keccak256 v1 1368.i256;
    v3.*i8 = evm_malloc 32.i256;
    v4.i256 = ptr_to_int v3 i256;
    mstore v4 v2 i256;
    evm_return v4 32.i256;
}

object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;
    let parsed = parse_module(oob_callee_source).expect("parses");
    let entry = find_func(&parsed.module, "entry");
    let prepared = super::test_util::prepare_root(&parsed.module, &backend, entry).expect("prep");
    assert!(prepared.section_plan().arena_base >= 0x60);
    assert!(
        prepared
            .function_plan(entry)
            .expect("entry plan")
            .entry_free_ptr
            .is_some(),
        "callee with one OOB access must keep 1368-byte buffer on heap"
    );
    let (_, out, _) = compile_and_run_runtime_revm(oob_callee_source, &[]);
    assert_eq!(out.len(), 32);

    // 4. Mixed arguments: private callee invoked with both a 1368-byte buffer and a fixed address.
    let mixed_args_source = r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x40

func private %stamp(v0.i256, v1.i256) {
block0:
    mstore v0 v1 i256;
    return;
}

func public %entry() {
block0:
    v0.*i8 = evm_malloc 1368.i256;
    v1.i256 = ptr_to_int v0 i256;
    evm_calldata_copy v1 1024.i256 1368.i256;
    call %stamp v1 11.i256;
    call %stamp 32.i256 22.i256;
    v2.i256 = evm_keccak256 v1 1368.i256;
    v3.i256 = mload 32.i256 i256;
    v4.i256 = add v2 v3;
    v5.*i8 = evm_malloc 32.i256;
    v6.i256 = ptr_to_int v5 i256;
    mstore v6 v4 i256;
    evm_return v6 32.i256;
}

object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;
    let parsed = parse_module(mixed_args_source).expect("parses");
    let entry = find_func(&parsed.module, "entry");
    let prepared = super::test_util::prepare_root(&parsed.module, &backend, entry).expect("prep");
    assert!(
        prepared.section_plan().arena_base >= 0x40,
        "callee called with fixed address 0x20 must protect fixed region"
    );
    let mut mixed_buf = vec![0u8; 1368];
    mixed_buf[31] = 11;
    let expected_mixed =
        U256::from_be_bytes(keccak256(&mixed_buf).0).wrapping_add(U256::from(22u64));
    let (_, out, _) = compile_and_run_runtime_revm(mixed_args_source, &[]);
    assert_eq!(out.as_slice(), &expected_mixed.to_be_bytes::<32>());

    // 5. Direct terminal payload of 1368 bytes stays on terminal fixed-buffer path.
    let terminal_source = r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x40

func public %entry() {
block0:
    v0.*i8 = evm_malloc 1368.i256;
    v1.i256 = ptr_to_int v0 i256;
    evm_calldata_copy v1 1024.i256 1368.i256;
    mstore v1 55.i256 i256;
    v2.i256 = add v1 1336.i256;
    mstore v2 66.i256 i256;
    evm_return v1 1368.i256;
}

object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;
    let parsed = parse_module(terminal_source).expect("parses");
    let entry = find_func(&parsed.module, "entry");
    let prepared = super::test_util::prepare_root(&parsed.module, &backend, entry).expect("prep");
    assert_eq!(prepared.section_plan().arena_base, 0);
    assert!(
        prepared
            .function_plan(entry)
            .expect("entry plan")
            .entry_free_ptr
            .is_none()
    );
    let (_, out, _) = compile_and_run_runtime_revm(terminal_source, &[]);
    let mut expected_term = vec![0u8; 1368];
    expected_term[31] = 55;
    expected_term[1367] = 66;
    assert_eq!(out, expected_term);

    // 6. Cold large sibling: hot path hashes 64-byte buffer at 0x00 without expanding to 1368 bytes.
    let cold_large_source = r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x40

func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.*i8 = evm_malloc 64.i256;
    v2.i256 = ptr_to_int v1 i256;
    evm_calldata_copy v2 1024.i256 64.i256;
    mstore v2 v0 i256;
    v3.i256 = evm_keccak256 v2 64.i256;
    mstore v2 v3 i256;
    v4.i256 = evm_keccak256 v2 64.i256;
    mstore v2 v4 i256;
    v5.i256 = evm_keccak256 v2 64.i256;
    v6.i1 = is_zero v0;
    br v6 block1 block2;

block1:
    v7.*i8 = evm_malloc 32.i256;
    v8.i256 = ptr_to_int v7 i256;
    mstore v8 v5 i256;
    evm_return v8 32.i256;

block2:
    v9.*i8 = evm_malloc 1368.i256;
    v10.i256 = ptr_to_int v9 i256;
    evm_calldata_copy v10 1024.i256 1368.i256;
    mstore v10 v5 i256;
    v11.i256 = add v10 1336.i256;
    mstore v11 88.i256 i256;
    v12.i256 = evm_keccak256 v10 1368.i256;
    v13.*i8 = evm_malloc 32.i256;
    v14.i256 = ptr_to_int v13 i256;
    mstore v14 v12 i256;
    evm_return v14 32.i256;
}

object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;
    let parsed = parse_module(cold_large_source).expect("parses");
    let entry = find_func(&parsed.module, "entry");
    let prepared = super::test_util::prepare_root(&parsed.module, &backend, entry).expect("prep");
    let dumped = prepared
        .module()
        .func_store
        .view(entry, |func| FuncWriter::new(entry, func).dump_string());
    assert!(
        dumped.contains("evm_keccak256 0.i256 64.i256")
            || dumped.contains("evm_keccak256 96.i256 64.i256"),
        "hot 64-byte buffer must remain in fixed low memory:\n{dumped}"
    );
    // Hot path (calldata = 0)
    let mut hot64 = [0u8; 64];
    let h1 = keccak256(hot64);
    hot64[0..32].copy_from_slice(h1.as_slice());
    let h2 = keccak256(hot64);
    hot64[0..32].copy_from_slice(h2.as_slice());
    let h3 = keccak256(hot64);
    let (_, hot_out, hot_gas) = compile_and_run_runtime_revm(cold_large_source, &[0u8; 32]);
    assert_eq!(hot_out.as_slice(), h3.as_slice());

    // Cold path (calldata = 1)
    let mut cd1 = [0u8; 32];
    cd1[31] = 1;
    let mut hot64_c = [0u8; 64];
    hot64_c[31] = 1;
    let c1 = keccak256(hot64_c);
    hot64_c[0..32].copy_from_slice(c1.as_slice());
    let c2 = keccak256(hot64_c);
    hot64_c[0..32].copy_from_slice(c2.as_slice());
    let c3 = keccak256(hot64_c);
    let mut cold_buf = vec![0u8; 1368];
    cold_buf[0..32].copy_from_slice(c3.as_slice());
    cold_buf[1367] = 88;
    let (_, cold_out, cold_gas) = compile_and_run_runtime_revm(cold_large_source, &cd1);
    assert_eq!(cold_out.as_slice(), keccak256(&cold_buf).as_slice());
    assert!(
        hot_gas < cold_gas,
        "untaken cold 1368-byte branch must not pay cold expansion gas on hot path (hot={hot_gas}, cold={cold_gas})"
    );

    // 6b. Hot-arm gas with a cold oversized (> 1024 B) sibling must match an
    //     unpromoted control (2049 B) and never pay 64-word memory expansion.
    let hot_dynamic_with_cold = |cold_size: u32| -> String {
        format!(
            r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0

func public %entry() {{
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i1 = is_zero v0;
    br v1 block1 block2;
block1:
    v2.i256 = evm_calldata_load 32.i256;
    v3.i256 = and v2 255.i256;
    v4.i256 = add v3 32.i256;
    v5.*i8 = evm_malloc v4;
    v6.i256 = ptr_to_int v5 i256;
    evm_calldata_copy v6 0.i256 v4;
    evm_return v6 v4;
block2:
    v7.*i8 = evm_malloc {cold_size}.i256;
    v8.i256 = ptr_to_int v7 i256;
    evm_calldata_copy v8 0.i256 {cold_size}.i256;
    v9.i256 = evm_keccak256 v8 {cold_size}.i256;
    v10.*i8 = evm_malloc 32.i256;
    v11.i256 = ptr_to_int v10 i256;
    mstore v11 v9 i256;
    evm_return v11 32.i256;
}}

object @Contract {{
    section runtime {{
        entry %entry;
    }}
}}
"#
        )
    };
    let mut hot_cd = vec![0u8; 64];
    let (_, ctrl_out, ctrl_gas) =
        compile_and_run_runtime_revm(&hot_dynamic_with_cold(2049), &hot_cd);
    for cold_size in [1025u32, 1368, 2048] {
        let (_, out, gas) =
            compile_and_run_runtime_revm(&hot_dynamic_with_cold(cold_size), &hot_cd);
        assert_eq!(
            out, ctrl_out,
            "hot output mismatch for cold_size={cold_size}"
        );
        assert_eq!(
            gas, ctrl_gas,
            "cold {cold_size}-byte sibling must not inflate hot-arm gas over unpromoted control"
        );
    }
    hot_cd[31] = 1;
    let (_, cold2048_out, _) = compile_and_run_runtime_revm(&hot_dynamic_with_cold(2048), &hot_cd);
    let mut expected_2048 = vec![0u8; 2048];
    expected_2048[0..64].copy_from_slice(&hot_cd);
    assert_eq!(
        cold2048_out.as_slice(),
        keccak256(&expected_2048).as_slice()
    );

    // 7. Combined budget exhaustion end-to-end: earlier 1500-byte callee buffer + two later
    //    800-byte buffers -> both 800-byte buffers promote (50 stable words), 1500-byte stays heap.
    let budget_source = r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x40

func private %touch(v0.i256, v1.i256) {
block0:
    mstore v0 v1 i256;
    return;
}

func public %entry() {
block0:
    v0.*i8 = evm_malloc 1500.i256;
    v1.i256 = ptr_to_int v0 i256;
    v2.*i8 = evm_malloc 800.i256;
    v3.i256 = ptr_to_int v2 i256;
    v4.*i8 = evm_malloc 800.i256;
    v5.i256 = ptr_to_int v4 i256;
    evm_calldata_copy v1 1024.i256 1500.i256;
    evm_calldata_copy v3 1024.i256 800.i256;
    evm_calldata_copy v5 1024.i256 800.i256;
    call %touch v1 1.i256;
    call %touch v3 2.i256;
    call %touch v5 3.i256;
    v6.i256 = evm_keccak256 v1 1500.i256;
    v7.i256 = evm_keccak256 v3 800.i256;
    v8.i256 = evm_keccak256 v5 800.i256;
    v9.i256 = xor v6 v7;
    v10.i256 = xor v9 v8;
    v11.*i8 = evm_malloc 32.i256;
    v12.i256 = ptr_to_int v11 i256;
    mstore v12 v10 i256;
    evm_return v12 32.i256;
}

object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;
    let parsed = parse_module(budget_source).expect("parses");
    let entry = find_func(&parsed.module, "entry");
    let prepared = super::test_util::prepare_root(&parsed.module, &backend, entry).expect("prep");
    assert!(prepared.section_plan().arena_base >= 0x60);
    assert_eq!(
        prepared.section_plan().stable_chain_peak_words,
        800u32.div_ceil(32) * 2,
        "two 800-byte buffers should win Tier 1 (50 words) while earlier 1500-byte stays heap"
    );
    let mut b1500 = vec![0u8; 1500];
    b1500[31] = 1;
    let mut b800_a = vec![0u8; 800];
    b800_a[31] = 2;
    let mut b800_b = vec![0u8; 800];
    b800_b[31] = 3;
    let h1500 = keccak256(&b1500);
    let h800_a = keccak256(&b800_a);
    let h800_b = keccak256(&b800_b);
    let mut expected_budget = [0u8; 32];
    for i in 0..32 {
        expected_budget[i] = h1500[i] ^ h800_a[i] ^ h800_b[i];
    }
    let (_, out, _) = compile_and_run_runtime_revm(budget_source, &[]);
    assert_eq!(out.as_slice(), &expected_budget);
}

#[test]
fn pointer_difference_does_not_count_as_allocation_address() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func private %read_word(v0.i256) -> i256 {
block0:
    v1.i256 = evm_mload v0;
    return v1;
}

func public %entry() -> i256 {
block0:
    v0.*i256 = alloca i256;
    v1.i256 = ptr_to_int v0 i256;
    v2.i256 = sub v1 v1;
    v3.i256 = call %read_word v2;
    return v3;
}
"#,
    )
    .expect("module parses");
    let backend = osaka_backend();
    let module = &parsed.module;
    let funcs = module.funcs();
    let ptr_escape = compute_ptr_escape_summaries(module, &funcs, &backend.isa);
    let mut analyses = FxHashMap::default();
    for &func in &funcs {
        module.func_store.modify(func, |function| {
            analyses.insert(
                func,
                compute_test_pre_analysis(function, &module.ctx, &backend, &ptr_escape),
            );
        });
    }
    let entry = find_func(module, "entry");
    let read_word = find_func(module, "read_word");
    let addrs = fixed_slots::allocation_addresses(
        module,
        &funcs,
        entry,
        &[],
        &analyses,
        &backend.isa,
        &ptr_escape,
    );
    let arg = parsed.debug.value(read_word, "v0").expect("v0");
    assert!(
        !addrs[&read_word].contains(arg),
        "pointer difference `p - p` (= 0) must not count as an allocation address"
    );
}

#[test]
fn private_callee_non_pointer_int_arg_preserves_allocation_addrs_and_rejects_phi_mix() {
    let source = r#"
target = "evm-ethereum-osaka"

func private %good(v0.*i8, v1.i256) -> i256 {
block0:
    v2.i256 = ptr_to_int v0 i256;
    v3.i256 = and v1 1.i256;
    v4.i256 = mul v3 18.i256;
    v5.i256 = add v2 v4;
    evm_mstore v5 7.i256;
    v6.i256 = evm_mload v5;
    return v6;
}

func private %mixed(v0.*i8, v1.i256, v2.i1) -> i256 {
block0:
    v3.i256 = ptr_to_int v0 i256;
    br v2 block1 block2;
block1:
    jump block3;
block2:
    jump block3;
block3:
    v4.i256 = phi (v3 block1) (v1 block2);
    evm_mstore v4 9.i256;
    return v4;
}

func public %entry() -> i256 {
block0:
    v0.*[i256; 4] = alloca [i256; 4];
    v1.*i8 = bitcast v0 *i8;
    v2.i256 = evm_calldata_load 0.i256;
    v3.i1 = is_zero v2;
    v4.i256 = call %good v1 v2;
    v5.i256 = call %mixed v1 v2 v3;
    v6.i256 = add v4 v5;
    return v6;
}
"#;
    let parsed = parse_module(source).expect("module parses");
    let module = &parsed.module;
    let backend = osaka_backend();
    let funcs = module.funcs();
    let named = |name: &str| {
        funcs
            .iter()
            .copied()
            .find(|&func| module.ctx.func_sig(func, |sig| sig.name() == name))
            .expect("function")
    };
    let ptr_escape = compute_ptr_escape_summaries(module, &funcs, &backend.isa);
    let mut analyses = FxHashMap::default();
    for &func in &funcs {
        module.func_store.modify(func, |function| {
            analyses.insert(
                func,
                compute_test_pre_analysis(function, &module.ctx, &backend, &ptr_escape),
            );
        });
    }
    let addrs = fixed_slots::allocation_addresses(
        module,
        &funcs,
        named("entry"),
        &[],
        &analyses,
        &backend.isa,
        &ptr_escape,
    );
    let good = named("good");
    let good_addr = parsed.debug.value(good, "v5").expect("v5");
    assert!(
        addrs[&good].contains(good_addr),
        "work + offset(int_arg) should still name the allocation when int_arg never carries a pointer"
    );

    let mixed = named("mixed");
    let mixed_phi = parsed.debug.value(mixed, "v4").expect("v4");
    assert!(
        !addrs[&mixed].contains(mixed_phi),
        "phi(work, int_arg) may hold raw int_arg and must NOT be marked as an allocation address"
    );
}

#[test]
fn private_malloc_bounded_dynamic_offset_promotes_in_bounds_and_rejects_oob() {
    let in_bounds = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry() -> i256 {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.*i8 = evm_malloc 112.i256;
    v2.i256 = ptr_to_int v1 i256;
    v3.i256 = and v0 1.i256;
    v4.i256 = mul v3 18.i256;
    v5.i256 = add 40.i256 v4;
    v6.i256 = add v2 v5;
    evm_mstore v6 42.i256;
    v7.i256 = sub 98.i256 v5;
    v8.i256 = add v2 v7;
    evm_calldata_copy v8 32.i256 18.i256;
    v9.i256 = evm_keccak256 v2 76.i256;
    return v9;
}
"#,
    )
    .expect("in_bounds parses");

    let backend = osaka_backend();
    let entry = find_func(&in_bounds.module, "entry");
    let funcs = in_bounds.module.funcs();
    let ptr_escape = compute_ptr_escape_summaries(&in_bounds.module, &funcs, &backend.isa);
    assert!(
        super::promote_local_mallocs(&in_bounds.module, &funcs, &backend, &ptr_escape),
        "bounded dynamic-offset malloc should promote to local alloca"
    );
    let dumped = in_bounds
        .module
        .func_store
        .view(entry, |f| FuncWriter::new(entry, f).dump_string());
    assert!(
        !dumped.contains("evm_malloc"),
        "expected in-bounds dynamic-offset malloc to promote:\n{dumped}"
    );

    // Same pattern with a 72-byte allocation (`max_offset 58 + 32 = 90 > 72`) must NOT promote.
    let oob = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry() -> i256 {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.*i8 = evm_malloc 72.i256;
    v2.i256 = ptr_to_int v1 i256;
    v3.i256 = and v0 1.i256;
    v4.i256 = mul v3 18.i256;
    v5.i256 = add 40.i256 v4;
    v6.i256 = add v2 v5;
    evm_mstore v6 42.i256;
    v7.i256 = evm_keccak256 v2 72.i256;
    return v7;
}
"#,
    )
    .expect("oob parses");
    let oob_funcs = oob.module.funcs();
    let oob_escape = compute_ptr_escape_summaries(&oob.module, &oob_funcs, &backend.isa);
    assert!(
        !super::promote_local_mallocs(&oob.module, &oob_funcs, &backend, &oob_escape),
        "out-of-bounds dynamic offset (58 + 32 > 72) must not promote to local alloca"
    );
}

#[test]
fn private_malloc_u32_range_rejects_narrow_wrapping_add() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i8) -> i256 {
block0:
    v1.*i8 = evm_malloc 64.i256;
    v2.i256 = ptr_to_int v1 i256;
    v3.i8 = and v0 1.i8;
    v4.i8 = add v3 252.i8;
    v5.i8 = add v4 126.i8;
    v6.i256 = zext v5 i256;
    v7.i256 = sub v6 378.i256;
    v8.i256 = add v2 v7;
    evm_mstore v8 42.i256;
    v9.i256 = evm_keccak256 v2 64.i256;
    return v9;
}
"#,
    )
    .expect("parses");

    let backend = osaka_backend();
    let funcs = parsed.module.funcs();
    let ptr_escape = compute_ptr_escape_summaries(&parsed.module, &funcs, &backend.isa);
    assert!(
        !super::promote_local_mallocs(&parsed.module, &funcs, &backend, &ptr_escape),
        "wrapping i8 addition must not be treated as [378, 379] to prove sub underflow-free"
    );
}

#[test]
fn private_malloc_u32_range_memoizes_shared_ssa_dag() {
    use std::fmt::Write as _;

    let mut ir = String::from(
        "target = \"evm-ethereum-osaka\"\n\n\
         func public %entry() -> i256 {\n\
         block0:\n\
             v0.i256 = evm_calldata_load 0.i256;\n\
             v1.*i8 = evm_malloc 256.i256;\n\
             v2.i256 = ptr_to_int v1 i256;\n\
             v3.i256 = and v0 255.i256;\n",
    );
    let mut cur = 3usize;
    for step in 0..32usize {
        let sq = 10 + 2 * step;
        let masked = 11 + 2 * step;
        writeln!(ir, "    v{sq}.i256 = mul v{cur} v{cur};").unwrap();
        writeln!(ir, "    v{masked}.i256 = and v{sq} 255.i256;").unwrap();
        cur = masked;
    }
    writeln!(
        ir,
        "    v100.i256 = add v2 v{cur};\n\
             evm_mstore8 v100 7.i256;\n\
             v101.i256 = evm_keccak256 v2 256.i256;\n\
             return v101;\n\
         }}\n"
    )
    .unwrap();

    let parsed = parse_module(&ir).expect("parses");
    let backend = osaka_backend();
    let funcs = parsed.module.funcs();
    let ptr_escape = compute_ptr_escape_summaries(&parsed.module, &funcs, &backend.isa);
    assert!(
        super::promote_local_mallocs(&parsed.module, &funcs, &backend, &ptr_escape),
        "32-level shared SSA DAG offset in [0, 255] should promote in linear time"
    );
}

#[test]
fn private_malloc_derived_offset_range_memoizes_pointer_phi_diamonds() {
    use std::fmt::Write as _;

    let mut ir = String::from(
        "target = \"evm-ethereum-osaka\"\n\n\
         func public %entry() -> i256 {\n\
         block0:\n\
             v0.i256 = evm_calldata_load 0.i256;\n\
             v1.*i8 = evm_malloc 256.i256;\n\
             v2.i256 = ptr_to_int v1 i256;\n\
             v3.i256 = and v0 1.i256;\n\
             v4.i256 = add v2 v3;\n\
             jump block1;\n",
    );
    let mut cur_ptr = 4usize;
    let mut next_v = 10usize;
    let diamonds = 28usize;
    for i in 0..diamonds {
        let head = 1 + 3 * i;
        let step_blk = head + 1;
        let join_blk = head + 2;
        let next_head = join_blk + 1;
        let cond = next_v;
        let bumped = next_v + 1;
        let merged = next_v + 2;
        next_v += 3;
        writeln!(
            ir,
            "block{head}:\n\
                 v{cond}.i1 = is_zero v0;\n\
                 br v{cond} block{step_blk} block{join_blk};\n\
             block{step_blk}:\n\
                 v{bumped}.i256 = add v{cur_ptr} 1.i256;\n\
                 jump block{join_blk};\n\
             block{join_blk}:\n\
                 v{merged}.i256 = phi (v{cur_ptr} block{head}) (v{bumped} block{step_blk});\n\
                 jump block{next_head};"
        )
        .unwrap();
        cur_ptr = merged;
    }
    let final_blk = 1 + 3 * diamonds;
    writeln!(
        ir,
        "block{final_blk}:\n\
             evm_mstore8 v{cur_ptr} 7.i256;\n\
             v{next_v}.i256 = evm_keccak256 v2 256.i256;\n\
             return v{next_v};\n\
         }}\n"
    )
    .unwrap();

    let parsed = parse_module(&ir).expect("parses");
    let backend = osaka_backend();
    let funcs = parsed.module.funcs();
    let ptr_escape = compute_ptr_escape_summaries(&parsed.module, &funcs, &backend.isa);
    assert!(
        super::promote_local_mallocs(&parsed.module, &funcs, &backend, &ptr_escape),
        "28-diamond derived-pointer phi DAG with offset in [0, 29] should promote in linear time"
    );
}

#[test]
fn private_malloc_deep_scalar_range_chain_does_not_overflow_stack() {
    use std::fmt::Write as _;

    let mut ir = String::from(
        "target = \"evm-ethereum-osaka\"\n\n\
         func public %entry() -> i256 {\n\
         block0:\n\
             v0.i256 = evm_calldata_load 0.i256;\n\
             v1.*i8 = evm_malloc 256.i256;\n\
             v2.i256 = ptr_to_int v1 i256;\n\
             v3.i256 = and v0 255.i256;\n",
    );
    let mut cur = 3usize;
    let mut next_v = 4usize;
    // 2,000 chained `(x * x) & 255` steps would overflow a small thread stack
    // without a recursion-depth cap.
    for _ in 0..2000 {
        let sq = next_v;
        let masked = next_v + 1;
        next_v += 2;
        writeln!(
            ir,
            "    v{sq}.i256 = mul v{cur} v{cur};\n\
                 v{masked}.i256 = and v{sq} 255.i256;"
        )
        .unwrap();
        cur = masked;
    }
    let addr = next_v;
    let hash = next_v + 1;
    writeln!(
        ir,
        "    v{addr}.i256 = add v2 v{cur};\n\
             evm_mstore8 v{addr} 7.i256;\n\
             v{hash}.i256 = evm_keccak256 v2 256.i256;\n\
             return v{hash};\n\
         }}\n"
    )
    .unwrap();

    // Run on a 1 MiB stack to prove recursion stays strictly bounded.
    std::thread::Builder::new()
        .stack_size(1024 * 1024)
        .spawn(move || {
            let parsed = parse_module(&ir).expect("parses");
            let backend = osaka_backend();
            let funcs = parsed.module.funcs();
            let ptr_escape = compute_ptr_escape_summaries(&parsed.module, &funcs, &backend.isa);
            assert!(
                super::promote_local_mallocs(&parsed.module, &funcs, &backend, &ptr_escape),
                "deep masked scalar chain should remain bounded and still promote via outer `& 255`"
            );
        })
        .expect("spawn")
        .join()
        .expect("must not overflow stack");
}

#[test]
fn frame_transaction_instructions_push_operands_top_of_stack_last() {
    const PUSH0: u8 = OpCode::PUSH0 as u8;
    const PUSH1: u8 = OpCode::PUSH1 as u8;
    const TXPARAM_SIG_HASH: u8 = 0x08;
    const APPROVE_EXECUTION_AND_PAYMENT: u8 = 0x03;

    let backend = bogota_backend();
    for (name, body, expected, terminates) in [
        (
            "tx_param",
            "v0.i256 = evm_tx_param 8.i256;\n evm_sstore 1.i256 v0;\n evm_stop;",
            &[PUSH1, TXPARAM_SIG_HASH, OpCode::TXPARAM as u8][..],
            false,
        ),
        (
            "frame_data_load",
            "v0.i256 = evm_frame_data_load 7.i256 9.i256;\n evm_sstore 1.i256 v0;\n evm_stop;",
            &[PUSH1, 0x09, PUSH1, 0x07, OpCode::FRAMEDATALOAD as u8][..],
            false,
        ),
        (
            "frame_data_copy",
            "evm_frame_data_copy 17.i256 34.i256 51.i256 68.i256;\n evm_stop;",
            &[
                PUSH1,
                0x44,
                PUSH1,
                0x33,
                PUSH1,
                0x22,
                PUSH1,
                0x11,
                OpCode::FRAMEDATACOPY as u8,
            ][..],
            false,
        ),
        (
            "frame_param",
            "v0.i256 = evm_frame_param 3.i256 5.i256;\n evm_sstore 1.i256 v0;\n evm_stop;",
            &[PUSH1, 0x05, PUSH1, 0x03, OpCode::FRAMEPARAM as u8][..],
            false,
        ),
        (
            "has_claim",
            "v0.i256 = evm_has_claim 17.i256 34.i256 51.i256;\n evm_sstore 1.i256 v0;\n evm_stop;",
            &[
                PUSH1,
                0x33,
                PUSH1,
                0x22,
                PUSH1,
                0x11,
                OpCode::HASCLAIM as u8,
            ][..],
            false,
        ),
        (
            "approve",
            "evm_approve 0.i256 32.i256 3.i256;",
            &[
                PUSH1,
                APPROVE_EXECUTION_AND_PAYMENT,
                PUSH1,
                WORD_BYTES as u8,
                PUSH0,
                OpCode::APPROVE as u8,
            ][..],
            true,
        ),
    ] {
        let source = format!(
            "target = \"evm-ethereum-bogota\"\n\nfunc public %entry() {{\nblock0:\n{body}\n}}\n"
        );
        let bytes = lowered_bytes(&lower_single_func(&source, "entry", &backend));
        assert!(
            contains_subsequence(&bytes, expected),
            "{name}: expected {expected:02x?} in {bytes:02x?}"
        );
        if terminates {
            assert_eq!(
                bytes.last(),
                expected.last(),
                "nothing follows {name}: {bytes:02x?}"
            );
        }
    }
}

#[test]
fn frame_transaction_narrow_results_mask_only_the_full_word() {
    let source = r#"
target = "evm-ethereum-bogota"

func public %entry() {
    block0:
        v0.i8 = evm_tx_param 8.i256;
        v1.i256 = zext v0 i256;
        evm_sstore 0.i256 v1;
        v2.i8 = evm_has_claim 17.i256 34.i256 51.i256;
        v3.i256 = zext v2 i256;
        evm_sstore 1.i256 v3;
        evm_stop;
}
"#;
    let lowered = lower_single_func(source, "entry", &bogota_backend());
    let opcodes: Vec<_> = lowered
        .block_order
        .iter()
        .flat_map(|&block| lowered.vcode.block_insns(block))
        .map(|inst| lowered.vcode.insts[inst])
        .filter(|op| {
            matches!(
                op,
                OpCode::TXPARAM | OpCode::HASCLAIM | OpCode::AND | OpCode::SSTORE
            )
        })
        .map(|op| op as u8)
        .collect();
    assert_eq!(
        opcodes,
        [
            OpCode::TXPARAM,
            OpCode::AND,
            OpCode::SSTORE,
            OpCode::HASCLAIM,
            OpCode::SSTORE,
        ]
        .map(|op| op as u8)
    );
}
