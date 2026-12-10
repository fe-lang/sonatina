use sonatina_codegen::{
    EvmCompile, EvmCompiler, OptLevel,
    backend::{Backend, BackendOptions},
    isa::evm::{EvmBackend, LateCleanupProfile},
    machinst::lower::SectionWorkModule,
    object::{CompileOptions, ObjectCompileError, compile_all_objects, compile_object},
    optim::Pipeline,
};
use sonatina_ir::{Module, isa::evm::Evm};
use sonatina_parser::parse_module;
use sonatina_triple::{EvmVersion, OperatingSystem};

const INSTRUCTIONS: &[(&str, &str)] = &[
    ("evm_approve", "evm_approve 0.i256 0.i256 3.i256;"),
    (
        "evm_tx_param",
        "v0.i256 = evm_tx_param 0.i256;\n    evm_stop;",
    ),
    (
        "evm_frame_data_load",
        "v0.i256 = evm_frame_data_load 0.i256 1.i256;\n    evm_stop;",
    ),
    (
        "evm_frame_data_copy",
        "evm_frame_data_copy 0.i256 0.i256 0.i256 1.i256;\n    evm_stop;",
    ),
    (
        "evm_frame_param",
        "v0.i256 = evm_frame_param 1.i256 4.i256;\n    evm_stop;",
    ),
    (
        "evm_has_claim",
        "v0.i256 = evm_has_claim 0.i256 0.i256 0.i256;\n    evm_stop;",
    ),
    ("evm_set_self_delegate", "evm_set_self_delegate 1.i256;"),
    (
        "evm_tx_trace",
        "v0.i256 = evm_tx_trace 17.i256 1.i256;\n    evm_stop;",
    ),
    (
        "evm_event_data_copy",
        "evm_event_data_copy 1.i256 0.i256 2.i256 0.i256;\n    evm_stop;",
    ),
    (
        "evm_set_code_from",
        "v0.i256 = evm_set_code_from 1.i256;\n    evm_stop;",
    ),
];

fn source(fork: EvmVersion, body: &str) -> String {
    format!(
        r#"
target = "evm-ethereum-{fork}"

func public %entry() {{
block0:
    {body}
}}

object @Contract {{
    section runtime {{
        entry %entry;
    }}
}}
"#
    )
}

fn parse(source: &str) -> Module {
    parse_module(source).expect("fixture parses").module
}

fn assert_fork_error<T>(result: Result<T, Vec<ObjectCompileError>>, fork: EvmVersion, inst: &str) {
    let Err(errors) = result else {
        panic!("{inst} unexpectedly compiled for {fork}");
    };
    let [ObjectCompileError::UnsupportedTarget { target, message }] = errors.as_slice() else {
        panic!("{inst} on {fork}: unexpected errors {errors:?}");
    };
    assert_eq!(target.operating_system, OperatingSystem::Evm(fork));
    assert!(
        message.contains(inst) && message.contains("bogota"),
        "{message}"
    );
}

#[test]
fn module_rejects_both_meanings_of_opcode_a7_across_objects() {
    let input = r#"
target = "evm-ethereum-bogota"

func public %delegate() {
block0:
    evm_set_self_delegate 1.i256;
}

func public %copy_code() {
block0:
    v0.i256 = evm_set_code_from 2.i256;
    evm_stop;
}

object @Contract {
    section runtime {
        entry %delegate;
    }
}

object @CopyCode {
    section runtime {
        entry %copy_code;
    }
}
"#;
    let module = parse(input);
    let backend = EvmBackend::new(Evm::new(module.ctx.triple));
    let opts = CompileOptions::default();

    let all = compile_all_objects(&module, &backend, &opts);
    let one = compile_object(&module, &backend, "Contract", &opts);
    let optimized = EvmCompile::new(parse(input))
        .with_opt_level(OptLevel::O2)
        .compile();
    for result in [all.map(|_| ()), one.map(|_| ()), optimized.map(|_| ())] {
        let errors = result.expect_err("the module uses both meanings of opcode 0xa7");
        let [ObjectCompileError::UnsupportedTarget { message, .. }] = errors.as_slice() else {
            panic!("unexpected errors {errors:?}");
        };
        for required in ["evm_set_self_delegate", "evm_set_code_from", "0xa7"] {
            assert!(message.contains(required), "{message}");
        }
    }
}

#[test]
fn frame_instructions_require_bogota_at_o0_and_o2() {
    for fork in [EvmVersion::Osaka, EvmVersion::Amsterdam] {
        for &(inst, body) in INSTRUCTIONS {
            for opt_level in [OptLevel::O0, OptLevel::O2] {
                let module = parse(&source(fork, body));
                assert_fork_error(
                    EvmCompile::new(module).with_opt_level(opt_level).compile(),
                    fork,
                    inst,
                );
            }
        }
    }
}

#[test]
fn frame_instruction_removed_by_optimization_still_requires_bogota() {
    let source = source(
        EvmVersion::Osaka,
        "br 0.i1 block1 block2;
block1:
    v0.i256 = evm_tx_param 0.i256;
    evm_stop;
block2:
    evm_stop;",
    );
    for opt_level in [OptLevel::O0, OptLevel::O2] {
        let mut compile = EvmCompile::new(parse(&source)).with_opt_level(opt_level);
        compile.optimize();
        assert_fork_error(compile.compile(), EvmVersion::Osaka, "evm_tx_param");
    }
}

#[test]
fn unused_function_outside_every_section_does_not_require_bogota() {
    let source = source(EvmVersion::Osaka, "evm_stop;").replace(
        "object @Contract {",
        r#"
func private %unreferenced() {
block0:
    v0.i256 = evm_tx_param 0.i256;
    evm_stop;
}

object @Contract {"#,
    );
    for opt_level in [OptLevel::O0, OptLevel::O2] {
        EvmCompile::new(parse(&source))
            .with_opt_level(opt_level)
            .compile()
            .expect("only the entry function is emitted");
    }
}

#[test]
fn direct_evm_compiler_requires_bogota() {
    let fork = EvmVersion::Osaka;
    let module = parse(&source(fork, INSTRUCTIONS[1].1));
    assert_fork_error(
        EvmCompiler::default().compile_module(&module, &BackendOptions::default()),
        fork,
        INSTRUCTIONS[1].0,
    );
}

#[test]
fn object_compilation_requires_bogota() {
    let options = CompileOptions::default();
    let mut accepted = Vec::new();
    for fork in [EvmVersion::Osaka, EvmVersion::Amsterdam] {
        for &(inst, body) in INSTRUCTIONS {
            let module = parse(&source(fork, body));
            for profile in [LateCleanupProfile::Off, LateCleanupProfile::Speed] {
                let backend =
                    EvmBackend::new(Evm::new(module.ctx.triple)).with_late_cleanup_profile(profile);
                for (api, result) in [
                    (
                        "compile_object",
                        compile_object(&module, &backend, "Contract", &options).map(|_| ()),
                    ),
                    (
                        "compile_all_objects",
                        compile_all_objects(&module, &backend, &options).map(|_| ()),
                    ),
                ] {
                    if result.is_ok() {
                        accepted.push((api, fork, profile, inst));
                    } else {
                        assert_fork_error(result, fork, inst);
                    }
                }
            }
        }
    }
    assert!(accepted.is_empty(), "unexpected success: {accepted:?}");
}

#[test]
fn direct_section_preparation_requires_bogota() {
    let mut accepted = Vec::new();
    for fork in [EvmVersion::Osaka, EvmVersion::Amsterdam] {
        for &(inst, body) in INSTRUCTIONS {
            let module = parse(&source(fork, body));
            for profile in [LateCleanupProfile::Off, LateCleanupProfile::Speed] {
                let backend =
                    EvmBackend::new(Evm::new(module.ctx.triple)).with_late_cleanup_profile(profile);
                let work = SectionWorkModule::from_roots(&module, module.funcs()[0], &[], &[]);
                match backend.prepare_section(work) {
                    Ok(_) => accepted.push((fork, profile, inst)),
                    Err(error) => {
                        assert!(error.contains(inst) && error.contains("bogota"), "{error}")
                    }
                }
            }
        }
    }
    assert!(accepted.is_empty(), "unexpected success: {accepted:?}");
}

#[test]
fn evm_backend_requires_matching_targets() {
    let bogota = parse(&source(EvmVersion::Bogota, "evm_stop;"));
    let osaka = parse(&source(EvmVersion::Osaka, "evm_stop;"));
    let osaka_backend = EvmBackend::new(Evm::new(osaka.ctx.triple));
    let bogota_backend = EvmBackend::new(Evm::new(bogota.ctx.triple));
    let options = CompileOptions::default();
    for (module, matching, mismatching, backend_target) in [
        (&bogota, &bogota_backend, &osaka_backend, osaka.ctx.triple),
        (&osaka, &osaka_backend, &bogota_backend, bogota.ctx.triple),
    ] {
        let expected = format!(
            "EVM backend targets {backend_target}, but the module targets {}",
            module.ctx.triple
        );
        let entry = module.funcs()[0];
        let work = || SectionWorkModule::from_roots(module, entry, &[], &[]);
        let prepared = matching.prepare_section(work()).expect("matching target");
        let lowered = matching
            .lower_function(&prepared, entry)
            .expect("matching target");

        assert_eq!(
            mismatching.prepare_section(work()).err().as_deref(),
            Some(expected.as_str())
        );
        for errors in [
            compile_object(module, mismatching, "Contract", &options)
                .expect_err("mismatched target"),
            compile_all_objects(module, mismatching, &options).expect_err("mismatched target"),
        ] {
            let [ObjectCompileError::UnsupportedTarget { target, message }] = errors.as_slice()
            else {
                panic!("expected a target mismatch, got {errors:?}");
            };
            assert_eq!(*target, backend_target);
            assert_eq!(*message, expected);
        }
        assert_eq!(
            mismatching
                .lower_function(&prepared, entry)
                .err()
                .as_deref(),
            Some(expected.as_str()),
        );
        assert_eq!(
            mismatching
                .post_lower_section(&prepared, &mut vec![(entry, lowered)])
                .err()
                .as_deref(),
            Some(expected.as_str()),
        );
    }
}

#[test]
fn bit_scan_folds_on_osaka_and_later() {
    let fixture = include_str!("../test_files/evm/msb_search.sntn");
    for (fork, expected) in [
        (EvmVersion::Cancun, false),
        (EvmVersion::Osaka, true),
        (EvmVersion::Amsterdam, true),
        (EvmVersion::Bogota, true),
    ] {
        let source = fixture.replace("evm-ethereum-osaka", &format!("evm-ethereum-{fork}"));
        let mut module = parse(&source);
        Pipeline::speed().run(&mut module);
        let has_clz = module.funcs().into_iter().any(|func| {
            module.func_store.view(func, |function| {
                function.layout.iter_all_insts().any(|inst| {
                    function
                        .dfg
                        .downcast::<&sonatina_ir::inst::logic::Clz>(inst)
                        .is_some()
                })
            })
        });
        assert_eq!(has_clz, expected, "whether the MSB search folds on {fork}");
    }
}
