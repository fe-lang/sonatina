//! Value labels and operand stack records, driven as an external front end drives them: through
//! `EvmCompile`, `EvmBackend` and the observability data.
//!
//! One test follows labels from the IR through the optimization and lowering of a small function,
//! and one checks the exported records of it. The corpus tests compile every fixture of
//! `test_files/evm` and show three things. First, that attaching labels, and attaching labels and
//! capturing stack plans, change neither the section bytes nor the PC map, at every optimization
//! level. Second, that records are exported at every level: every section that has a function
//! unit has records. Third, that the compiler could confirm its own capture for every
//! function at every level (`unconfirmed_blocks` is 0): the derivation of the records replays the
//! code as lowered and checks that the allocator's stack agrees with it at every instruction
//! boundary. The corpus runs through `EvmCompile`, and a second family runs the fixtures that set
//! a stack reach through a backend with that reach. The comparison with executed code is in
//! `tests/evm.rs`.

use dir_test::{Fixture, dir_test};

use sonatina_codegen::{
    Compile, EvmCompile, EvmCompiler, OptLevel,
    isa::evm::{
        EvmBackend, ImmediateMaterializationMode, LateCleanupProfile, opcode::OpCode,
        stack_plan::StackEntry,
    },
    machinst::lower::SectionWorkModule,
    object::{
        CompileOptions, ObjectArtifact, SectionArtifact, SectionObservability, compile_all_objects,
    },
    stackalloc::StackifySearchProfile,
};
use sonatina_ir::{Module, ValueId, ValueLabel, isa::evm::Evm, module::FuncRef};
use sonatina_parser::parse_module;
use sonatina_triple::{Architecture, EvmVersion, OperatingSystem, TargetTriple, Vendor};

// The fixtures' `evm.config` directives. The module is shared with `tests/evm.rs`, which uses all
// of it.
#[allow(dead_code)]
#[path = "evm_directives/mod.rs"]
mod evm_directives;

/// `%combine` computes `(a + b) * (a + b)` with two separate additions. The additions are equal
/// values, so the machine passes keep one of them, and the labels of both must end up on it.
const COMBINE: &str = r#"
target = "evm-ethereum-osaka"

func private %combine(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = add v0 v1;
        v3.i256 = add v0 v1;
        v4.i256 = mul v2 v3;
        return v4;
}

func public %runtime() {
    block0:
        v0.i256 = evm_calldata_load 0.i32;
        v1.i256 = evm_calldata_load 32.i32;
        v2.i256 = call %combine v0 v1;
        mstore 0.i256 v2 i256;
        evm_return 0.i256 32.i256;
}

object @Contract {
  section runtime {
    entry %runtime;
  }
}
"#;

// ---- helpers -------------------------------------------------------------

fn osaka() -> TargetTriple {
    TargetTriple::new(
        Architecture::Evm,
        Vendor::Ethereum,
        OperatingSystem::Evm(EvmVersion::Osaka),
    )
}

/// The backend that `EvmCompile` builds at `opt`, with trace capture as asked.
fn backend_at(opt: OptLevel, capture: bool) -> EvmBackend {
    let (late_cleanup, search, immediates) = match opt {
        OptLevel::O0 => (
            LateCleanupProfile::Off,
            StackifySearchProfile::Fast,
            ImmediateMaterializationMode::Gas,
        ),
        OptLevel::O1 => (
            LateCleanupProfile::Speed,
            StackifySearchProfile::GreedyWide,
            ImmediateMaterializationMode::Gas,
        ),
        OptLevel::Os => (
            LateCleanupProfile::Size,
            StackifySearchProfile::Exact,
            ImmediateMaterializationMode::Size,
        ),
        OptLevel::O2 => (
            LateCleanupProfile::Speed,
            StackifySearchProfile::Exact,
            ImmediateMaterializationMode::Balanced,
        ),
    };
    EvmBackend::new(Evm::new(osaka()))
        .with_late_cleanup_profile(late_cleanup)
        .with_stackify_search_profile(search)
        .with_immediate_materialization_mode(immediates)
        .with_stackify_trace_capture(capture)
}

fn o0_backend(capture: bool) -> EvmBackend {
    backend_at(OptLevel::O0, capture)
}

/// Fixtures that are meant to fail compiling say so with an `evm.error` directive. Any other
/// fixture that fails is a failure of the test, not something to skip.
fn assert_expected_error(name: &str, source: &str, error: &str) {
    assert!(
        source.contains("evm.error"),
        "{name}: fails to compile without an `evm.error` directive: {error}"
    );
}

fn func_named(module: &Module, name: &str) -> FuncRef {
    module
        .funcs()
        .into_iter()
        .find(|&func| module.ctx.func_sig(func, |sig| sig.name() == name))
        .unwrap_or_else(|| panic!("function `{name}` not found"))
}

/// Gives every value of every function the label `function * 100000 + value`.
fn label_every_value(module: &Module) {
    for func in module.funcs() {
        module.func_store.modify(func, |function| {
            let values: Vec<ValueId> = function.dfg.value_ids().collect();
            for value in values {
                function
                    .dfg
                    .add_value_label(value, ValueLabel(func.as_u32() * 100_000 + value.as_u32()));
            }
        });
    }
}

fn compile(module: Module, opt: OptLevel, plans: bool) -> Result<Vec<ObjectArtifact>, String> {
    EvmCompile::new(module)
        .with_opt_level(opt)
        .with_observability(true)
        .with_stack_plans(plans)
        .compile()
        .map_err(|errors| format!("{errors:?}"))
}

fn section_artifact<'a>(artifacts: &'a [ObjectArtifact], name: &str) -> &'a SectionArtifact {
    artifacts[0]
        .sections
        .iter()
        .find(|(section, _)| section.0.as_str() == name)
        .map(|(_, artifact)| artifact)
        .expect("section artifact")
}

fn section_obs<'a>(artifacts: &'a [ObjectArtifact], name: &str) -> &'a SectionObservability {
    section_artifact(artifacts, name)
        .observability
        .as_ref()
        .expect("section observability")
}

// ---- labels survive the pipeline -------------------------------------------

/// Labels attached to the source function of `COMBINE`, by source value.
const LABEL_A: ValueLabel = ValueLabel(10);
const LABEL_B: ValueLabel = ValueLabel(11);
const LABEL_SUM: ValueLabel = ValueLabel(12);
const LABEL_SUM_AGAIN: ValueLabel = ValueLabel(13);
const LABEL_PRODUCT: ValueLabel = ValueLabel(14);

/// Parses `COMBINE` and labels the values of `%combine`: the two arguments, the two equal sums and
/// the product.
fn labelled_combine() -> Module {
    let parsed = parse_module(COMBINE).expect("fixture parses");
    let module = parsed.module;
    let combine = func_named(&module, "combine");
    module.func_store.modify(combine, |function| {
        let args = function.arg_values.clone();
        let results: Vec<ValueId> = function
            .dfg
            .value_ids()
            .filter(|&value| function.dfg.value_inst(value).is_some())
            .collect();
        assert_eq!((args.len(), results.len()), (2, 3));
        for (value, label) in args.into_iter().chain(results).zip([
            LABEL_A,
            LABEL_B,
            LABEL_SUM,
            LABEL_SUM_AGAIN,
            LABEL_PRODUCT,
        ]) {
            function.dfg.add_value_label(value, label);
        }
    });
    module
}

#[test]
fn labels_survive_machine_lowering_and_merge_when_equal_values_are_merged() {
    let module = labelled_combine();
    let runtime = func_named(&module, "runtime");
    let combine = func_named(&module, "combine");
    let prepared = o0_backend(false)
        .prepare_section(SectionWorkModule::from_roots(
            &module,
            runtime,
            &[combine],
            &[],
        ))
        .expect("section prepares");

    let machine_labels: Vec<Vec<ValueLabel>> =
        prepared.module().func_store.view(combine, |function| {
            function
                .dfg
                .value_ids()
                .map(|value| function.dfg.value_labels(value).to_vec())
                .filter(|labels| !labels.is_empty())
                .collect()
        });

    // The arguments and the product keep their labels. The two additions compute one value, which
    // the machine passes keep once, so the survivor carries the labels of both.
    assert!(
        machine_labels.contains(&vec![LABEL_A]),
        "{machine_labels:?}"
    );
    assert!(
        machine_labels.contains(&vec![LABEL_B]),
        "{machine_labels:?}"
    );
    assert!(
        machine_labels.contains(&vec![LABEL_SUM, LABEL_SUM_AGAIN]),
        "{machine_labels:?}"
    );
    assert!(
        machine_labels.contains(&vec![LABEL_PRODUCT]),
        "{machine_labels:?}"
    );
    assert_eq!(machine_labels.len(), 4, "{machine_labels:?}");

    // Functions that were never labelled stay free of labels.
    let unlabelled = prepared.module().func_store.view(runtime, |function| {
        function
            .dfg
            .value_ids()
            .all(|value| function.dfg.value_labels(value).is_empty())
    });
    assert!(unlabelled);
}

// ---- the exported plan ---------------------------------------------------

/// The program counter of the first opcode of the machine instruction whose first opcode in
/// `func_name` that is `opcode` belongs to: the lowest `pc_start` attributed to that instruction.
fn first_pc_of_inst_emitting(
    obs: &SectionObservability,
    bytes: &[u8],
    func_name: &str,
    opcode: OpCode,
) -> u32 {
    let (unit, inst) = obs
        .pc_map
        .iter()
        .filter(|entry| entry.func_name == func_name)
        .filter(|entry| bytes[entry.pc_start as usize] == opcode as u8)
        .find_map(|entry| Some((entry.unit.clone(), entry.attribution.machine_inst()?)))
        .unwrap_or_else(|| panic!("no instruction of `{func_name}` emits {opcode:?}"));
    obs.pc_map
        .iter()
        .filter(|entry| entry.unit == unit && entry.attribution.machine_inst() == Some(inst))
        .map(|entry| entry.pc_start)
        .min()
        .expect("the instruction has opcodes")
}

fn value_labels(entry: &StackEntry) -> &[ValueLabel] {
    match entry {
        StackEntry::Value(value) => &value.labels,
        other => panic!("expected a value, found {other:?}"),
    }
}

#[test]
fn exported_plan_shows_labelled_values_at_the_planned_positions() {
    let artifacts = compile(labelled_combine(), OptLevel::O0, true).expect("compiles");
    let section = section_artifact(&artifacts, "runtime");
    let obs = section.observability.as_ref().expect("observability");
    assert_eq!(obs.schema_version, "0.4.0");

    // The stack before the first opcode of an instruction is `stack_before` at its first
    // program counter.
    let stack_at = |opcode: OpCode, func_name: &str| {
        let pc = first_pc_of_inst_emitting(obs, &section.bytes, func_name, opcode);
        section.stack_before(pc).expect("a stack").stack
    };

    // `add` reads both arguments from the top of the stack, above the return address.
    let stack = stack_at(OpCode::ADD, "combine");
    assert_eq!(stack.len(), 3);
    assert_eq!(value_labels(&stack[0]), &[LABEL_A]);
    assert_eq!(value_labels(&stack[1]), &[LABEL_B]);
    assert_eq!(stack[2], StackEntry::ReturnAddress);

    // The merged sum is the only value below the return address when `mul` starts, and it
    // carries the labels of both source additions. The arguments are gone: no label, no position.
    let stack = stack_at(OpCode::MUL, "combine");
    assert_eq!(stack.len(), 2);
    assert_eq!(value_labels(&stack[0]), &[LABEL_SUM, LABEL_SUM_AGAIN]);
    assert_eq!(stack[1], StackEntry::ReturnAddress);
    let StackEntry::Value(sum) = &stack[0] else {
        unreachable!()
    };
    assert!(!sum.dead && !sum.constant);

    // The return reads the product, which has its own label.
    let stack = stack_at(OpCode::JUMP, "combine");
    assert_eq!(value_labels(&stack[0]), &[LABEL_PRODUCT]);

    // Values of an unlabelled function carry no labels, and no stack is stated for a program
    // counter that is not the start of an opcode.
    let stack = stack_at(OpCode::MSTORE, "runtime");
    assert!(stack.iter().all(|entry| match entry {
        StackEntry::Value(_) => value_labels(entry).is_empty(),
        _ => true,
    }));
    assert!(section.stack_before(section.bytes.len() as u32).is_none());
    let push_with_immediate = obs
        .pc_map
        .iter()
        .find(|entry| entry.pc_end - entry.pc_start > 1)
        .expect("a push with an immediate");
    assert!(section.stack_before(push_with_immediate.pc_start).is_some());
    assert!(
        section
            .stack_before(push_with_immediate.pc_start + 1)
            .is_none()
    );

    // The renderings carry the plan.
    let text = obs.to_text();
    assert!(text.contains("stack_plan func=combine stacks="), "{text}");
    assert!(text.contains(" unconfirmed_blocks=0\n"), "{text}");
    assert!(text.contains("@12@13, <RET>]"), "{text}");
    assert!(!text.contains("spill"), "{text}");
    let json = obs.to_json();
    assert!(json.contains("\"stack_plans\":[{"), "{json}");
    assert!(json.contains("\"unconfirmed_blocks\":0,"), "{json}");
    assert!(json.contains("\"labels\":[12,13]"), "{json}");
    assert!(!json.contains("spill"), "{json}");
}

#[test]
fn plans_are_absent_unless_requested() {
    let off = compile(labelled_combine(), OptLevel::O0, false).expect("compiles");
    let obs = section_obs(&off, "runtime");
    assert!(obs.stack_plans.is_empty());
    assert!(!obs.to_text().contains("stack_plan"));
    assert!(obs.to_json().contains("\"stack_plans\":[]"));
}

// ---- byte identity over the corpus ---------------------------------------

/// Checks that brackets and braces of `json` nest and close outside strings, and that no comma
/// dangles. The crate has no JSON parser to check more.
fn assert_json_nests(name: &str, json: &str) {
    let mut open = Vec::new();
    let mut in_string = false;
    let mut escaped = false;
    for (idx, ch) in json.char_indices() {
        if in_string {
            match (escaped, ch) {
                (true, _) => escaped = false,
                (false, '\\') => escaped = true,
                (false, '"') => in_string = false,
                _ => {}
            }
            continue;
        }
        match ch {
            '"' => in_string = true,
            '{' | '[' => open.push(ch),
            '}' => assert_eq!(open.pop(), Some('{'), "{name}: unbalanced `}}` at {idx}"),
            ']' => assert_eq!(open.pop(), Some('['), "{name}: unbalanced `]` at {idx}"),
            ',' => {
                let next = json[idx + 1..].chars().next();
                assert!(
                    next.is_some_and(|next| !matches!(next, ',' | ']' | '}')),
                    "{name}: dangling comma at {idx}"
                );
            }
            _ => {}
        }
    }
    assert!(open.is_empty() && !in_string, "{name}: JSON does not close");
}

/// What the plans of a compilation hold.
#[derive(Default)]
struct PlanTotals {
    /// Function plans, over all sections.
    functions: usize,
    /// Records, over all function plans.
    records: usize,
}

/// Asserts that `other` has the bytes, the PC map and the byte totals of `plain`, and that every
/// function plan of `other` has no unconfirmed block.
fn assert_same_code(
    name: &str,
    what: &str,
    plain: &[ObjectArtifact],
    other: &[ObjectArtifact],
) -> PlanTotals {
    assert_eq!(plain.len(), other.len(), "{name}: {what}");
    let mut totals = PlanTotals::default();
    for (plain, other) in plain.iter().zip(other) {
        assert_eq!(plain.object, other.object, "{name}: {what}");
        assert_eq!(plain.sections.len(), other.sections.len(), "{name}: {what}");
        for ((plain_name, plain), (other_name, other)) in plain.sections.iter().zip(&other.sections)
        {
            assert_eq!(plain_name, other_name, "{name}: {what}");
            assert_eq!(
                plain.bytes, other.bytes,
                "{name}: {what}: bytes of {plain_name:?}"
            );
            let plain = plain.observability.as_ref().expect("observability");
            let other = other.observability.as_ref().expect("observability");
            assert_eq!(
                plain.pc_map, other.pc_map,
                "{name}: {what}: PC map of {plain_name:?}"
            );
            assert_eq!(
                (plain.code_bytes, plain.data_bytes, plain.embed_bytes),
                (other.code_bytes, other.data_bytes, other.embed_bytes),
                "{name}: {what}"
            );
            assert_eq!(
                (plain.mapped_code_bytes, plain.unmapped_code_bytes),
                (other.mapped_code_bytes, other.unmapped_code_bytes),
                "{name}: {what}"
            );
            assert!(
                plain.stack_plans.is_empty(),
                "{name}: plans were not requested"
            );
            for function in &other.stack_plans {
                assert_eq!(
                    function.plan.unconfirmed_blocks, 0,
                    "{name}: {what}: the compiler could not confirm its stack allocation of `{}`",
                    function.func_name
                );
                totals.functions += 1;
                totals.records += function.plan.stacks.len();
            }
        }
    }
    totals
}

/// How a fixture is compiled.
#[derive(Clone, Copy, Debug)]
enum Path {
    /// Through `EvmCompile` at the level.
    Public,
    /// With the backend of `backend_at` at the level and this stack reach, through
    /// `compile_all_objects`: the way `tests/evm.rs` compiles a fixture that sets `stack_reach`.
    FixtureReach(u8),
}

fn compile_by(
    module: Module,
    opt: OptLevel,
    plans: bool,
    path: Path,
) -> Result<Vec<ObjectArtifact>, String> {
    match path {
        Path::Public => compile(module, opt, plans),
        Path::FixtureReach(reach) => {
            let backend = backend_at(opt, plans).with_stackify_reach_depth(reach);
            let opts = CompileOptions {
                emit_observability: true,
                ..Default::default()
            };
            compile_all_objects(&module, &backend, &opts).map_err(|errors| format!("{errors:?}"))
        }
    }
}

/// Compiles `source` three times: with no labels and no plans, with every value labelled and no
/// plans, and with every value labelled and plans on. Section bytes and PC maps of the second
/// and the third must equal the first, so labels alone and labels with plans are each shown not
/// to change generated code. With plans off no record may appear. With them on, every function
/// has a plan whose capture the compiler could confirm, and every section that has a function unit
/// has records, at every level (see `StackPlan`).
/// Returns whether the fixture compiled.
fn assert_byte_identity(name: &str, source: &str, opt: OptLevel, path: Path) -> bool {
    let parsed = parse_module(source).unwrap_or_else(|error| panic!("{name}: {error:?}"));
    let plain = match compile_by(parsed.module, opt, false, path) {
        Ok(plain) => plain,
        Err(error) => {
            assert_expected_error(name, source, &error);
            return false;
        }
    };

    let labelled_module = parse_module(source).expect("parses again").module;
    label_every_value(&labelled_module);
    let labelled = compile_by(labelled_module, opt, false, path)
        .unwrap_or_else(|error| panic!("{name}: fails with labels only: {error}"));
    let unplanned = assert_same_code(name, "labels, plans off", &plain, &labelled);
    assert_eq!(
        (unplanned.functions, unplanned.records),
        (0, 0),
        "{name}: records were not requested"
    );

    let planned_module = parse_module(source).expect("parses again").module;
    label_every_value(&planned_module);
    let planned = compile_by(planned_module, opt, true, path)
        .unwrap_or_else(|error| panic!("{name}: fails with labels and plans: {error}"));
    let totals = assert_same_code(name, "labels, plans on", &plain, &planned);
    // The comparison is not vacuous: every function has a plan at every level, and the third
    // compile did export records.
    assert!(totals.functions > 0, "{name}: no function plan at {opt:?}");
    assert!(
        totals.records > 0,
        "{name}: no record was exported at {opt:?}"
    );
    for artifact in &planned {
        for section in artifact.sections.values() {
            let obs = section.observability.as_ref().expect("observability");
            // Every section that has a function unit has records.
            if obs
                .pc_map
                .iter()
                .any(|entry| entry.unit.function().is_some())
            {
                assert!(
                    obs.stack_plans
                        .iter()
                        .any(|function| !function.plan.stacks.is_empty()),
                    "{name}: a section with a function unit has no record at {opt:?}"
                );
            }
            assert_json_nests(name, &obs.to_json());
        }
    }
    true
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm",
    glob: "*.sntn"
)]
fn labels_and_plans_keep_bytes_and_pc_map_at_o0(fixture: Fixture<&str>) {
    assert_byte_identity(
        fixture.path(),
        fixture.content(),
        OptLevel::O0,
        Path::Public,
    );
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm",
    glob: "*.sntn"
)]
fn labels_and_plans_keep_bytes_and_pc_map_at_o1(fixture: Fixture<&str>) {
    assert_byte_identity(
        fixture.path(),
        fixture.content(),
        OptLevel::O1,
        Path::Public,
    );
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm",
    glob: "*.sntn"
)]
fn labels_and_plans_keep_bytes_and_pc_map_at_os(fixture: Fixture<&str>) {
    assert_byte_identity(
        fixture.path(),
        fixture.content(),
        OptLevel::Os,
        Path::Public,
    );
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm",
    glob: "*.sntn"
)]
fn labels_and_plans_keep_bytes_and_pc_map_at_o2(fixture: Fixture<&str>) {
    assert_byte_identity(
        fixture.path(),
        fixture.content(),
        OptLevel::O2,
        Path::Public,
    );
}

// ---- the fixtures that set a stack reach -----------------------------------

/// The stack reach that the fixture's `evm.config` directive sets, if it sets one. A small reach
/// makes the allocator spill, which puts the frame entry and the spill reloads into the code of the
/// blocks.
fn fixture_reach(name: &str, source: &str) -> Option<u8> {
    let parsed = parse_module(source).unwrap_or_else(|error| panic!("{name}: {error:?}"));
    evm_directives::parse_evm_config(&parsed.debug.module_comments)
        .unwrap_or_else(|error| panic!("{name}: {error}"))
        .stack_reach
}

/// `assert_byte_identity` through a backend with the fixture's own stack reach. Fixtures that do
/// not set one are covered by the families above.
fn assert_byte_identity_with_fixture_reach(name: &str, source: &str, opt: OptLevel) {
    if let Some(reach) = fixture_reach(name, source) {
        assert_byte_identity(name, source, opt, Path::FixtureReach(reach));
    }
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm",
    glob: "*.sntn"
)]
fn labels_and_plans_keep_bytes_and_pc_map_with_fixture_reach_at_o0(fixture: Fixture<&str>) {
    assert_byte_identity_with_fixture_reach(fixture.path(), fixture.content(), OptLevel::O0);
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm",
    glob: "*.sntn"
)]
fn labels_and_plans_keep_bytes_and_pc_map_with_fixture_reach_at_o1(fixture: Fixture<&str>) {
    assert_byte_identity_with_fixture_reach(fixture.path(), fixture.content(), OptLevel::O1);
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm",
    glob: "*.sntn"
)]
fn labels_and_plans_keep_bytes_and_pc_map_with_fixture_reach_at_os(fixture: Fixture<&str>) {
    assert_byte_identity_with_fixture_reach(fixture.path(), fixture.content(), OptLevel::Os);
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm",
    glob: "*.sntn"
)]
fn labels_and_plans_keep_bytes_and_pc_map_with_fixture_reach_at_o2(fixture: Fixture<&str>) {
    assert_byte_identity_with_fixture_reach(fixture.path(), fixture.content(), OptLevel::O2);
}

/// The frame entry of `%rec` in `dyn_frame_prologue_arg_spill.sntn`, at the fixture's stack reach,
/// computes a `max` in the prefix of a block with a branch around a swap, which leaves two
/// words joined at a `JUMPDEST`. A jump can bring that `JUMPDEST` a stack that the opcodes before
/// it do not show, so it has a record of its own, and the stack before the opcode after it follows
/// from that record.
#[test]
fn a_join_jumpdest_has_its_own_record_and_stack_before_starts_there() {
    use sonatina_codegen::object::PcMapUnit;

    let name = "dyn_frame_prologue_arg_spill.sntn";
    let source = include_str!("../test_files/evm/dyn_frame_prologue_arg_spill.sntn");
    let reach = fixture_reach(name, source).expect("the fixture sets a stack reach");
    assert_eq!(reach, 4);

    let parsed = parse_module(source).expect("fixture parses");
    let artifacts =
        compile_by(parsed.module, OptLevel::O0, true, Path::FixtureReach(reach)).expect("compiles");

    let jumpdest = OpCode::JUMPDEST as u8;
    let mut known = 0;
    for artifact in &artifacts {
        for section in artifact.sections.values() {
            let obs = section.observability.as_ref().expect("observability");
            for entry in &obs.pc_map {
                let PcMapUnit::Function(_) = &entry.unit else {
                    continue;
                };
                if section.bytes[entry.pc_start as usize] != jumpdest {
                    continue;
                }
                let Some((_, record)) = obs.stack_record(entry.pc_start) else {
                    continue;
                };
                known += 1;
                let here = section.stack_before(entry.pc_start).expect("a stack");
                assert_eq!(here.stack, record.stack, "{name}: pc {}", entry.pc_start);
                // A `JUMPDEST` changes nothing, and the opcode after it starts its own record.
                let after = section
                    .stack_before(entry.pc_end)
                    .expect("a stack after the JUMPDEST");
                assert_eq!(after.stack, record.stack, "{name}: pc {}", entry.pc_end);
            }
        }
    }
    assert!(known > 0, "{name}: no JUMPDEST has a record");
}

// ---- a block with one predecessor and a phi ------------------------------

/// `%f` has a block with one predecessor and a phi. The allocator plans such a block by giving
/// its first instruction an entry shuffle, which would make that instruction's record differ
/// from the stack that the planner continues from.
const SINGLE_PREDECESSOR_PHI: &str = r#"
target = "evm-ethereum-osaka"

func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = add v0 v1;
        jump block1;
    block1:
        v3.i256 = phi (v1 block0);
        v4.i256 = sub v3 v2;
        return v4;
}

func public %runtime() {
    block0:
        v0.i256 = evm_calldata_load 0.i32;
        v1.i256 = evm_calldata_load 32.i32;
        v2.i256 = call %f v0 v1;
        mstore 0.i256 v2 i256;
        evm_return 0.i256 32.i256;
}

object @Contract {
  section runtime {
    entry %runtime;
  }
}
"#;

/// The machine pipeline removes the phi of a one-predecessor block before planning, at every
/// level, so no function that `EvmCompile` plans has an entry shuffle at a block start. The
/// shuffle is reachable only by planning a function directly, which a test in the allocator does.
#[test]
fn a_phi_in_a_block_with_one_predecessor_is_removed_before_planning() {
    for opt in [OptLevel::O0, OptLevel::O1, OptLevel::Os, OptLevel::O2] {
        let parsed = parse_module(SINGLE_PREDECESSOR_PHI).expect("fixture parses");
        let has_phi = |module: &Module| {
            module.funcs().into_iter().any(|func| {
                module.func_store.view(func, |function| {
                    function.layout.iter_block().any(|block| {
                        function
                            .layout
                            .iter_inst(block)
                            .any(|inst| function.dfg.is_phi(inst))
                    })
                })
            })
        };
        assert!(has_phi(&parsed.module), "the input has the phi");

        let mut compile = Compile::new(parsed.module, EvmCompiler::default()).with_opt_level(opt);
        let module = compile.optimize();
        let runtime = func_named(module, "runtime");
        let others: Vec<FuncRef> = module
            .funcs()
            .into_iter()
            .filter(|&func| func != runtime)
            .filter(|&func| {
                module
                    .ctx
                    .func_sig(func, |sig| sig.linkage().has_definition())
            })
            .collect();
        let prepared = backend_at(opt, true)
            .prepare_section(SectionWorkModule::from_roots(module, runtime, &others, &[]))
            .expect("section prepares");

        for &func in prepared.funcs() {
            let trace = prepared.stackify_trace(func).expect("trace was captured");
            assert!(!trace.contains("prologue:"), "{opt:?}: {trace}");
            assert!(!has_phi(prepared.module()), "{opt:?}: a phi was planned");
        }
    }
}
