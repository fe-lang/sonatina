mod alias_execution;
mod evm_bounded_loop;
mod evm_directives;
mod evm_geas;
// The lowering-record integration target also uses the assembler helper.
#[path = "evm_geas/layout.rs"]
mod evm_geas_layout;
mod evm_ordered_store_pair;
mod evm_switch;
mod stack_plan_execution;
mod zero_values;

use dir_test::{Fixture, dir_test};

use hex::ToHex;
use revm::{
    Context, EvmContext, Handler,
    handler::register::EvmHandler,
    inspector_handle_register,
    interpreter::{Host, InstructionResult, Interpreter},
    primitives::{
        AccountInfo, Address, Bytecode, Bytes, Env, ExecutionResult, HaltReason, OsakaSpec, Output,
        TransactTo, U256, keccak256,
    },
};

use sonatina_codegen::{
    Compile,
    compile::{EvmCompiler, OptLevel},
    isa::evm::{
        EvmBackend, ImmediateMaterializationMode, LateCleanupProfile, PushWidthPolicy,
        opcode::OpCode,
    },
    machinst::{
        lower::{LoweredFunction, SectionCodeUnit, SectionWorkModule},
        vcode::{Label, VCodeFixup, section_code_unit_label_name},
    },
    object::{CompileOptions, compile_all_objects, compile_object},
    optim::{
        dead_func::{collect_object_roots, run_dead_func_elim},
        pipeline::Pipeline,
    },
    stackalloc::StackifySearchProfile,
    transform::aggregate::{ObjectArgPromotion, fold_fresh_aggregates, is_fresh_insert},
};
use sonatina_ir::{
    BlockId, U256 as IrU256,
    ir_writer::{FuncWriteCtx, FunctionSignature, IrWrite, ModuleWriter},
    isa::evm::Evm,
    module::{InlineHint, Module},
};
use sonatina_parser::{ParsedModule, parse_module};
use sonatina_triple::{Architecture, OperatingSystem, Vendor};
use sonatina_verifier::{VerificationLevel, VerifierConfig, verify_module, verify_module_or_panic};
use std::{
    collections::HashMap,
    fmt,
    io::{Write, stderr},
};

use evm_directives::{EvmCase, EvmExpect, EvmOptPipeline};

fn fmt_stackify_trace(trace: &str) -> String {
    let mut out = String::new();
    for line in trace.lines() {
        if line == "STACKIFY" || line == "trace:" {
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

// XXX copied from fe test-utils
#[macro_export]
macro_rules! snap_test {
    ($value:expr, $fixture_path: expr) => {
        let mut settings = insta::Settings::new();
        let fixture_path = ::std::path::Path::new($fixture_path);
        let fixture_dir = fixture_path.parent().unwrap();
        let fixture_name = fixture_path.file_stem().unwrap().to_str().unwrap();

        settings.set_snapshot_path(fixture_dir);
        settings.set_input_file($fixture_path);
        settings.set_prepend_module_to_snapshot(false);
        settings.bind(|| {
            insta::_macro_support::assert_snapshot(
                (insta::_macro_support::AutoName, $value.as_str()).into(),
                std::path::Path::new(env!("CARGO_MANIFEST_DIR")),
                fixture_name,
                module_path!(),
                file!(),
                line!(),
                stringify!($value),
            )
            .unwrap()
        })
    };

    ($value:expr, $fixture_path: expr, $suffix:expr) => {
        let mut settings = insta::Settings::new();
        let fixture_path = ::std::path::Path::new($fixture_path);
        let fixture_dir = fixture_path.parent().unwrap();
        let fixture_name = fixture_path.file_stem().unwrap().to_str().unwrap();
        let suffix: &str = $suffix;
        let name = format!("{fixture_name}.{suffix}");

        settings.set_snapshot_path(fixture_dir);
        settings.set_input_file($fixture_path);
        settings.set_prepend_module_to_snapshot(false);
        settings.bind(|| {
            insta::_macro_support::assert_snapshot(
                (name, $value.as_str()).into(),
                std::path::Path::new(env!("CARGO_MANIFEST_DIR")),
                fixture_name,
                module_path!(),
                file!(),
                line!(),
                stringify!($value),
            )
            .unwrap()
        })
    };
}

fn parse_sona(content: &str) -> ParsedModule {
    match parse_module(content) {
        Ok(module) => module,
        Err(errs) => {
            let mut w = stderr();
            for err in errs {
                err.print(&mut w, "[test]", content, true).unwrap();
            }
            panic!("Failed to parse test file. See errors above.")
        }
    }
}

/// Where generated test entries store their results: above the backend
/// slots, in a fixed region the module declares (`docs/memory.md`, E2).
const PAYLOAD: usize = 0xa0;

#[test]
fn object_alias_execution_matrix_at_all_optimization_levels() {
    for (body, cases, expected_calls, expect_promotion) in [
        (alias_execution::SOURCE, alias_execution::CASES, 3, false),
        (
            alias_execution::CAPTURE_SOURCE,
            &[
                ("captured_alias", 22),
                ("recovered_holder", 22),
                ("copied_holder", 22),
                ("picked_write", 22),
                ("picked_read", 33),
                ("wrapped", 22),
                ("picked_snapshot", 7),
                ("recovered_slot", 14),
                ("stored_into_result", 12),
                ("stashed_payload", 22),
                ("wrapped_pair", 8),
                ("published_result", 22),
                ("linked_result", 22),
                ("forwarded_result", 22),
                ("stack_leaked_result", 22),
                ("linked_then_filled", 22),
                ("returned_then_filled", 22),
                ("copied_then_cleared", 22),
                ("copied_arg_then_cleared", 22),
                ("copied_empty_then_filled", 22),
                ("copied_picked_then_cleared", 22),
                ("indexed_result", 22),
                ("borrowed_indexed_result", 22),
            ][..],
            0,
            false,
        ),
        (
            alias_execution::DISJOINT_SOURCE,
            &[("disjoint_only", 11)][..],
            1,
            true,
        ),
    ] {
        let size = cases.len() * 32;
        let limit = PAYLOAD + size;
        let mut source = format!(
            "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = {limit}\n{body}\nfunc public %entry() {{\nblock0:\n"
        );
        let mut stores = String::new();
        for (index, &(name, _)) in cases.iter().enumerate() {
            let result = index * 2;
            let extended = result + 1;
            let offset = PAYLOAD + index * 32;
            source.push_str(&format!(
                "v{result}.i64 = call %{name};\nv{extended}.i256 = zext v{result} i256;\n"
            ));
            stores.push_str(&format!("mstore {offset}.i256 v{extended} i256;\n"));
        }
        // Store after the last call, above the backend slots, in the fixed
        // region the module declares for the results.
        source.push_str(&stores);
        source.push_str(&format!("evm_return {PAYLOAD}.i256 {size}.i256;\n}}\nobject @Contract {{ section runtime {{ entry %entry; }} }}\n"));
        let config = VerifierConfig::for_level(VerificationLevel::Full);
        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let module = parse_sona(&source).module;
            let report = verify_module(&module, &config);
            assert!(report.is_ok(), "{report}");
            let mut compiler = Compile::new(module, EvmCompiler::default()).with_opt_level(level);
            let module = compiler.optimize();
            let report = verify_module(module, &config);
            assert!(report.is_ok(), "{level:?}: {report}");
            let text = ModuleWriter::new(module).dump_string();
            assert_eq!(
                text.matches("call %read_after_write").count(),
                expected_calls,
                "{text}"
            );
            if expect_promotion && level != OptLevel::O0 {
                assert!(
                    text.find("obj.load").unwrap() < text.find("obj.store").unwrap(),
                    "{text}"
                );
            }
            let artifacts = compiler.compile().expect("alias matrix should compile");
            let runtime = artifacts[0]
                .sections
                .iter()
                .find(|(name, _)| name.0 == "runtime")
                .unwrap();
            let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
            let result = harness.call(&[]);
            let ExecutionResult::Success {
                output: Output::Call(actual),
                ..
            } = result
            else {
                panic!("{level:?}: {result:?}");
            };
            assert_eq!(actual.len(), size);
            for (bytes, &(name, expected)) in actual.as_chunks::<32>().0.iter().zip(cases) {
                assert_eq!(
                    *bytes,
                    IrU256::from(expected as u64).to_big_endian(),
                    "{level:?}: {name}"
                );
            }
        }
    }
}

#[test]
fn zero_values_run_at_all_levels() {
    assert_i64_cases(zero_values::ZERO_SOURCE, zero_values::ZERO_CASES);
    // A dynamic index, which only EVM takes.
    assert_i64_cases(
        r#"func inline(never) private %read_zero_array(v0.i64) -> i64 {
block0:
    v1.i64 = extract_value zero.[i64; 4] v0;
    return v1;
}

func public %dynamic_index() -> i64 {
block0:
    v0.i64 = call %read_zero_array 2.i64;
    v1.i64 = add v0 12.i64;
    return v1;
}
"#,
        &[("dynamic_index", 12)],
    );
}

#[test]
fn narrow_zero_compares_at_its_width() {
    // Legalized, `zero.i8` is the same word as `zero.i256`, but the signed
    // compare must still read it as an `i8`: 0 > -1 is true, 0 > 255 is false.
    assert_i64_cases(
        r#"func public %compare_narrow_zero() -> i64 {
block0:
    v0.i256 = evm_calldata_size;
    v1.i256 = sub v0 1.i256;
    v2.i256 = add zero.i256 v1;
    v3.i8 = trunc v2 i8;
    v4.i1 = sgt zero.i8 v3;
    v5.i1 = gt zero.i8 v3;
    v6.i64 = zext v4 i64;
    v7.i64 = zext v5 i64;
    v8.i64 = shl 1.i64 v7;
    v9.i64 = or v6 v8;
    return v9;
}
"#,
        &[("compare_narrow_zero", 1)],
    );
}

#[test]
fn enum_tag_dispatch_runs_at_all_cleanup_profiles() {
    // Enum lowering turns `0.enumtag(@R)` into the `0.i1` that block8 already
    // holds. If the dispatch key stays a second `0.i1` value, GVN finds no
    // key congruent to the `Ok` tag it infers in block4 and drops block6.
    // The IR pipeline would fold the dispatch, so only the backend runs.
    let source = r#"
target = "evm-ethereum-osaka"

type @R = enum {
    #Ok(i256),
    #Err(i256),
};

func public %f(v0.i256) -> i256 {
block0:
    v1.i1 = lt v0 10.i256;
    br v1 block1 block2;

block1:
    v2.@R = enum.make @R #Ok v0;
    jump block3;

block2:
    v3.@R = enum.make @R #Err v0;
    jump block3;

block3:
    v4.@R = phi (v2 block1) (v3 block2);
    v5.i1 = enum.is_variant v4 #Ok;
    br v5 block4 block5;

block4:
    v6.enumtag(@R) = enum.tag v4;
    br_table v6 (0.enumtag(@R) block6) (1.enumtag(@R) block7);

block5:
    jump block8;

block6:
    jump block8;

block7:
    jump block8;

block8:
    v7.i256 = phi (2.i256 block5) (0.i256 block6) (1.i256 block7);
    v8.i1 = phi (1.i1 block5) (0.i1 block6) (1.i1 block7);
    v9.i256 = zext v8 i256;
    v10.i256 = add v7 v9;
    return v10;
}

func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = call %f v0;
    mstore 0.i256 v1 i256;
    evm_return 0.i256 32.i256;
}

object @Contract { section runtime { entry %entry; } }
"#;
    for profile in [
        LateCleanupProfile::Off,
        LateCleanupProfile::Speed,
        LateCleanupProfile::Size,
    ] {
        let mut harness = EvmHarness::runtime_with_profile(source, profile);
        for (input, expected) in [(5u8, 0u8), (15, 3)] {
            let result = harness.call(&IrU256::from(input).to_big_endian());
            let ExecutionResult::Success {
                output: Output::Call(actual),
                ..
            } = result
            else {
                panic!("{profile:?}, f({input}): {result:?}");
            };
            assert_eq!(
                actual.as_ref(),
                IrU256::from(expected).to_big_endian(),
                "{profile:?}, f({input})"
            );
        }
    }
}

#[test]
fn fresh_aggregate_routes_run_and_fold_at_all_levels() {
    assert_i64_cases(alias_execution::FRESH_SOURCE, alias_execution::FRESH_CASES);
    // The optimized module, folded once more: what the final IR starts from.
    let source = format!(
        "target = \"evm-ethereum-osaka\"\n{}",
        alias_execution::FRESH_SOURCE
    );
    for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2, OptLevel::Os] {
        let mut compiler =
            Compile::new(parse_sona(&source).module, EvmCompiler::default()).with_opt_level(level);
        let module = compiler.optimize();
        fold_fresh_aggregates(module);
        for func in module.funcs() {
            module.func_store.view(func, |function| {
                for inst in function.layout.iter_all_insts() {
                    assert!(!is_fresh_insert(function, inst), "{level:?}: {inst:?}");
                }
            });
        }
    }
}

/// Compiles `body`, a module without an entry, with an entry that returns the
/// `i64` result of each case in turn, and checks the results at every
/// optimization level.
fn assert_i64_cases(body: &str, cases: &[(&str, i64)]) {
    let size = cases.len() * 32;
    let limit = PAYLOAD + size;
    let mut source = format!(
        "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = {limit}\n{body}\nfunc public %entry() {{\nblock0:\n"
    );
    let mut stores = String::new();
    for (index, &(name, _)) in cases.iter().enumerate() {
        let result = index * 2;
        let extended = result + 1;
        let offset = PAYLOAD + index * 32;
        source.push_str(&format!(
            "v{result}.i64 = call %{name};\nv{extended}.i256 = zext v{result} i256;\n"
        ));
        stores.push_str(&format!("mstore {offset}.i256 v{extended} i256;\n"));
    }
    // Store after the last call, above the backend slots, in the fixed region
    // the module declares for the results.
    source.push_str(&stores);
    source.push_str(&format!(
        "evm_return {PAYLOAD}.i256 {size}.i256;\n}}\nobject @Contract {{ section runtime {{ entry %entry; }} }}\n"
    ));
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2, OptLevel::Os] {
        let module = parse_sona(&source).module;
        let report = verify_module(&module, &config);
        assert!(report.is_ok(), "{report}");
        let mut compiler = Compile::new(module, EvmCompiler::default()).with_opt_level(level);
        let report = verify_module(compiler.optimize(), &config);
        assert!(report.is_ok(), "{level:?}: {report}");
        let artifacts = compiler
            .compile()
            .unwrap_or_else(|err| panic!("{level:?}: {err:?}"));
        let runtime = artifacts[0]
            .sections
            .iter()
            .find(|(name, _)| name.0 == "runtime")
            .unwrap();
        let result = EvmHarness::from_runtime(&runtime.1.bytes).call(&[]);
        let ExecutionResult::Success {
            output: Output::Call(actual),
            ..
        } = result
        else {
            panic!("{level:?}: {result:?}");
        };
        assert_eq!(actual.len(), size);
        for (bytes, &(name, expected)) in actual.as_chunks::<32>().0.iter().zip(cases) {
            assert_eq!(
                *bytes,
                IrU256::from(expected as u64).to_big_endian(),
                "{level:?}: {name}"
            );
        }
    }
}

#[test]
fn enum_payload_words_execute_at_all_optimization_levels() {
    assert_i64_cases(
        include_str!("fixtures/enum_payload_words.sntn"),
        &[
            ("point_object", 100_042),
            ("narrow_overwrite", 100_300),
            ("flag_retag", 1001),
            ("mixed_phi_sum", 700_042_541_001),
            ("mixed_through_memory", 5442),
            ("nested_object", 7_709_635_023),
            ("array_payload", 41_128),
            ("ref_or_num_words", 42_054_243),
            ("big_by_value", 424_233),
            ("many_enum_args", 426_504),
            ("list_sum", 123),
            ("zero_sized_field", 78),
            ("holder_fields", 200_908),
            ("swapped_fields", 5604),
            ("retargeted_shared", 28),
            ("nested_nodes", 42_048_115),
            ("straddling_fields", 404_207_033),
        ],
    );
}

#[test]
fn spilled_phi_cycle_wider_than_the_evm_stack_at_every_search_profile() {
    // Every iteration rotates 1,100 loop-carried lanes left by one, so the backedge is a single
    // copy cycle wider than the 1,024-word EVM stack. The caller keeps `v1` live below the
    // callee's return address.
    const LANES: usize = 1100;
    let mut source = String::from(
        "target = \"evm-ethereum-osaka\"\nfunc private %rotate(v0.i256) -> i256 {\nblock0:\n    jump block1;\nblock1:\n",
    );
    for lane in 1..=LANES {
        let next = lane % LANES + 1;
        source.push_str(&format!(
            "    v{lane}.i256 = phi ({lane}.i256 block0) (v{next} block2);\n"
        ));
    }
    let counter = LANES + 1;
    let next_counter = LANES + 2;
    let cond = LANES + 3;
    source.push_str(&format!(
        r#"    v{counter}.i256 = phi (0.i256 block0) (v{next_counter} block2);
    v{cond}.i1 = lt v{counter} v0;
    br v{cond} block2 block3;
block2:
    v{next_counter}.i256 = add v{counter} 1.i256;
    jump block1;
block3:
    return v{LANES};
}}
func public %entry() {{
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = add v0 1000000.i256;
    v2.i256 = call %rotate v0;
    v3.i256 = add v2 v1;
    mstore 0.i256 v3 i256;
    evm_return 0.i256 32.i256;
}}
object @Contract {{ section runtime {{ entry %entry; }} }}
"#
    ));

    let parsed = parse_sona(&source);
    verify_module_or_panic(
        &parsed.module,
        &VerifierConfig::for_level(VerificationLevel::Full),
    );
    for profile in [
        StackifySearchProfile::Fast,
        StackifySearchProfile::GreedyWide,
        StackifySearchProfile::Exact,
    ] {
        let backend = EvmBackend::new(Evm::new(parsed.module.ctx.triple))
            .with_stackify_search_profile(profile);
        let artifact = compile_object(
            &parsed.module,
            &backend,
            "Contract",
            &CompileOptions::default(),
        )
        .unwrap();
        let runtime = artifact
            .sections
            .iter()
            .find(|(name, _)| name.0 == "runtime")
            .unwrap();
        let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
        for (iterations, last_lane) in [(0, LANES), (1, 1), (3, 3)] {
            let result = harness.call(&IrU256::from(iterations as u64).to_big_endian());
            let ExecutionResult::Success {
                output: Output::Call(actual),
                ..
            } = result
            else {
                panic!("{profile:?}, iterations={iterations}: {result:?}");
            };
            let expected = IrU256::from((last_lane + iterations + 1_000_000) as u64);
            assert_eq!(
                actual.as_ref(),
                expected.to_big_endian(),
                "{profile:?}, iterations={iterations}"
            );
        }
    }
}

#[test]
fn code_word_loads_preserve_memory_and_zero_pad_code_tails() {
    let source = r#"
target = "evm-ethereum-osaka"
global private const [i8; 3] $payload = [17, 34, 51];

func private %read(v0.i256) -> i256 {
block0:
    v1.i256 = evm_code_load v0;
    return v1;
}

func public %entry() {
block0:
    mstore 96.i256 99.i256 i256;
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = sym_addr $payload;
    v2.i256 = add v0 v1;
    v3.i256 = call %read v2;
    v4.i256 = evm_code_load -1.i256;
    v5.i256 = mload 96.i256 i256;
    mstore 0.i256 v3 i256;
    mstore 32.i256 v5 i256;
    mstore 64.i256 v4 i256;
    evm_return 0.i256 96.i256;
}

object @Contract {
    section runtime {
        entry %entry;
        data $payload;
    }
}
"#;
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2, OptLevel::Os] {
        let module = parse_sona(source).module;
        verify_module_or_panic(&module, &config);
        let mut compiler = Compile::new(module, EvmCompiler::default()).with_opt_level(level);
        verify_module_or_panic(compiler.optimize(), &config);
        let artifacts = compiler.compile().expect("code loads should compile");
        let runtime = artifacts[0]
            .sections
            .iter()
            .find(|(name, _)| name.0 == "runtime")
            .unwrap();
        let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
        for offset in [0, 1, 2, 3, 32] {
            let result = harness.call(&IrU256::from(offset as u64).to_big_endian());
            let ExecutionResult::Success {
                output: Output::Call(actual),
                ..
            } = result
            else {
                panic!("{level:?}, offset={offset}: {result:?}");
            };
            let mut expected = [0; 96];
            let tail = [17, 34, 51].get(offset..).unwrap_or_default();
            expected[..tail.len()].copy_from_slice(tail);
            expected[63] = 99;
            assert_eq!(actual.as_ref(), expected, "{level:?}, offset={offset}");
        }
    }
}

#[test]
fn dynamic_private_buffer_extents_preserve_bytes_at_all_optimization_levels() {
    let source = r#"
target = "evm-ethereum-osaka"
func public %entry() {
block0:
    v0.i256 = evm_calldata_size;
    v1.*i8 = evm_malloc v0;
    v2.i256 = ptr_to_int v1 i256;
    evm_calldata_copy v2 0.i256 v0;
    v3.i256 = evm_keccak256 v2 v0;
    memzero v2 v0;
    v4.i256 = evm_keccak256 v2 v0;
    mstore 0.i256 v3 i256;
    mstore 32.i256 v4 i256;
    evm_return 0.i256 64.i256;
}
object @Contract { section runtime { entry %entry; } }
"#;
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    for (source, echo) in [
        (source, false),
        (
            include_str!("../test_files/evm/dynamic_terminal_payload_return_data.sntn"),
            true,
        ),
    ] {
        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2, OptLevel::Os] {
            let module = parse_sona(source).module;
            verify_module_or_panic(&module, &config);
            let mut compiler = Compile::new(module, EvmCompiler::default()).with_opt_level(level);
            verify_module_or_panic(compiler.optimize(), &config);
            let artifacts = compiler.compile().expect("dynamic buffer should compile");
            let runtime = artifacts[0]
                .sections
                .iter()
                .find(|(name, _)| name.0 == "runtime")
                .unwrap();
            let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
            for len in [0, 1, 31, 32, 33, 63, 64, 65, 96, 257] {
                let calldata: Vec<_> = (0..len).map(|index| (index % 251) as u8).collect();
                let expected = if echo {
                    calldata.clone()
                } else {
                    [keccak256(&calldata), keccak256(vec![0; len])]
                        .into_iter()
                        .flat_map(|hash| hash.0)
                        .collect()
                };
                let result = harness.call(&calldata);
                let ExecutionResult::Success {
                    output: Output::Call(actual),
                    ..
                } = result
                else {
                    panic!("{level:?}, len={len}, echo={echo}: {result:?}");
                };
                assert_eq!(
                    actual.as_ref(),
                    expected,
                    "{level:?}, len={len}, echo={echo}"
                );
            }
        }
    }
}

#[test]
fn private_scalar_loop_hash_preserves_data_at_all_optimization_levels() {
    let source = include_str!("fixtures/private_scalar_loop_hash.sntn");
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2, OptLevel::Os] {
        let module = parse_sona(source).module;
        verify_module_or_panic(&module, &config);
        let mut compiler = Compile::new(module, EvmCompiler::default()).with_opt_level(level);
        verify_module_or_panic(compiler.optimize(), &config);
        let artifacts = compiler.compile().expect("scalar loop should compile");
        let runtime = artifacts[0]
            .sections
            .iter()
            .find(|(name, _)| name.0 == "runtime")
            .unwrap();
        let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
        for len in [0_usize, 1, 2, 8, 16, 32, 64] {
            for pointer_shaped in [false, true] {
                let calldata: Vec<_> = (0..len)
                    .flat_map(|index| {
                        if pointer_shaped {
                            IrU256::from(96 + 32 * index).to_big_endian()
                        } else {
                            keccak256(index.to_be_bytes()).0
                        }
                    })
                    .collect();
                let expected = calldata
                    .as_chunks::<32>()
                    .0
                    .iter()
                    .fold([0; 32], |hash, word| {
                        keccak256([word.as_slice(), &hash].concat()).0
                    });
                let result = harness.call(&calldata);
                let ExecutionResult::Success {
                    output: Output::Call(actual),
                    ..
                } = result
                else {
                    panic!("{level:?}, len={len}, pointer_shaped={pointer_shaped}: {result:?}");
                };
                assert_eq!(
                    actual.as_ref(),
                    expected,
                    "{level:?}, len={len}, pointer_shaped={pointer_shaped}"
                );
            }
        }
    }
}

#[test]
fn loaded_argument_return_preserves_local_lifetime() {
    let cases = [
        (
            "direct",
            include_str!("fixtures/loaded_argument_return.sntn"),
        ),
        (
            "typed",
            include_str!("fixtures/loaded_argument_return_typed.sntn"),
        ),
        (
            "encoded_arg",
            include_str!("fixtures/loaded_argument_return_encoded_arg.sntn"),
        ),
        (
            "wrapper",
            include_str!("fixtures/loaded_argument_return_wrapper.sntn"),
        ),
        (
            "nested",
            include_str!("fixtures/loaded_argument_return_nested.sntn"),
        ),
        (
            "copy",
            include_str!("fixtures/loaded_argument_return_copy.sntn"),
        ),
        (
            "outparam",
            include_str!("fixtures/loaded_argument_return_outparam.sntn"),
        ),
        (
            "nested_outparam",
            include_str!("fixtures/loaded_argument_return_nested_outparam.sntn"),
        ),
        (
            "recursive",
            include_str!("fixtures/loaded_argument_return_recursive.sntn"),
        ),
        (
            "cycle",
            include_str!("fixtures/loaded_argument_return_cycle.sntn"),
        ),
        (
            "offset",
            include_str!("fixtures/loaded_argument_return_offset.sntn"),
        ),
        (
            "offset_outparam",
            include_str!("fixtures/loaded_argument_return_offset_outparam.sntn"),
        ),
        (
            "offset_wrapper",
            include_str!("fixtures/loaded_argument_return_offset_wrapper.sntn"),
        ),
        (
            "raw_load",
            include_str!("fixtures/loaded_argument_return_raw_load.sntn"),
        ),
        (
            "raw_store",
            include_str!("fixtures/loaded_argument_return_raw_store.sntn"),
        ),
        (
            "raw_both",
            include_str!("fixtures/loaded_argument_return_raw_both.sntn"),
        ),
        (
            "heap_roundtrip",
            include_str!("fixtures/loaded_argument_return_heap_roundtrip.sntn"),
        ),
        (
            "external_roundtrip",
            include_str!("fixtures/loaded_argument_return_external_roundtrip.sntn"),
        ),
        (
            "external_heap",
            include_str!("fixtures/loaded_argument_return_external_heap.sntn"),
        ),
        (
            "heap_children",
            include_str!("fixtures/loaded_argument_return_heap_children.sntn"),
        ),
        (
            "local_children",
            include_str!("fixtures/loaded_argument_return_local_children.sntn"),
        ),
        (
            "mixed_heap",
            include_str!("fixtures/loaded_argument_return_mixed_heap.sntn"),
        ),
        (
            "mixed_heap_phi",
            include_str!("fixtures/loaded_argument_return_mixed_heap_phi.sntn"),
        ),
        (
            "wide",
            include_str!("fixtures/loaded_argument_return_wide.sntn"),
        ),
        (
            "wide_copy",
            include_str!("fixtures/loaded_argument_return_wide_copy.sntn"),
        ),
    ];
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    for (case, source) in cases {
        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2, OptLevel::Os] {
            eprintln!("loaded return: {case}, {level:?}");
            let module = parse_sona(source).module;
            verify_module_or_panic(&module, &config);
            let mut compiler = Compile::new(module, EvmCompiler::default()).with_opt_level(level);
            verify_module_or_panic(compiler.optimize(), &config);
            let artifacts = compiler.compile().expect("loaded return program compiles");
            let runtime = artifacts[0]
                .sections
                .iter()
                .find(|(name, _)| name.0 == "runtime")
                .unwrap();
            let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
            let result = harness.call(&[]);
            let ExecutionResult::Success {
                output: Output::Call(actual),
                ..
            } = result
            else {
                panic!("{case}, {level:?}: {result:?}");
            };
            let expected = [IrU256::from(42), IrU256::from(99)]
                .into_iter()
                .flat_map(|word| word.to_big_endian())
                .collect::<Vec<_>>();
            assert_eq!(actual.as_ref(), expected, "{case}, {level:?}");
        }
    }
}

#[test]
fn callee_heap_returns_preserve_heap_and_borrowed_values_across_calls() {
    let source = r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x140
func inline(never) private %allocate(v0.i256) -> i256 {
block0:
    v1.*i256 = evm_malloc 32.i256;
    mstore v1 v0 i256;
    v2.i256 = ptr_to_int v1 i256;
    return v2;
}
func inline(never) private %forward(v0.i256) -> i256 {
block0:
    v1.i256 = call %allocate v0;
    return v1;
}
func inline(never) private %choose(v0.*i256, v1.i256, v2.i1) -> i256 {
block0:
    br v2 block1 block2;
block1:
    v3.i256 = call %forward v1;
    return v3;
block2:
    v4.i256 = ptr_to_int v0 i256;
    return v4;
}
func inline(never) private %touch(v0.*i256) -> i256 {
block0:
    v1.i256 = mload v0 i256;
    return v1;
}
func inline(never) private %clobber(v0.i256) -> i256 {
block0:
    v1.*[i256; 8] = alloca [i256; 8];
    v2.*i256 = bitcast v1 *i256;
    mstore v2 v0 i256;
    v3.i256 = call %touch v2;
    v4.i256 = call %allocate v3;
    v5.i256 = mload v4 i256;
    return v5;
}
func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    v2.i1 = eq v1 1.i256;
    v3.*[i256; 4] = alloca [i256; 4];
    v4.*i256 = bitcast v3 *i256;
    mstore v4 17.i256 i256;
    v5.i256 = call %touch v4;
    v6.*i256 = alloca i256;
    v7.i256 = xor v0 255.i256;
    mstore v6 v7 i256;
    v8.i256 = call %choose v6 v0 v2;
    v9.*i256 = alloca i256;
    mstore v9 v8 i256;
    v10.i256 = call %clobber 99.i256;
    v11.i256 = call %touch v9;
    v12.i256 = mload v11 i256;
    v13.i256 = call %forward 101.i256;
    v14.i256 = mload v13 i256;
    v15.i256 = mload v11 i256;
    mstore 160.i256 v5 i256;
    mstore 192.i256 v10 i256;
    mstore 224.i256 v12 i256;
    mstore 256.i256 v14 i256;
    mstore 288.i256 v15 i256;
    evm_return 160.i256 160.i256;
}
object @Contract { section runtime { entry %entry; } }
"#;
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2, OptLevel::Os] {
        let module = parse_sona(source).module;
        verify_module_or_panic(&module, &config);
        let mut compiler = Compile::new(module, EvmCompiler::default()).with_opt_level(level);
        verify_module_or_panic(compiler.optimize(), &config);
        let artifacts = compiler.compile().expect("heap-return program compiles");
        let runtime = artifacts[0]
            .sections
            .iter()
            .find(|(name, _)| name.0 == "runtime")
            .unwrap();
        let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
        for seed in [
            IrU256::zero(),
            IrU256::from(19),
            IrU256::one() << 255,
            IrU256::MAX,
        ] {
            for flag in [0u64, 1] {
                let mut input = seed.to_big_endian().to_vec();
                input.extend_from_slice(&IrU256::from(flag).to_big_endian());
                let result = harness.call(&input);
                let ExecutionResult::Success {
                    output: Output::Call(actual),
                    ..
                } = result
                else {
                    panic!("{level:?}, {seed}, {flag}: {result:?}");
                };
                let value = if flag == 1 {
                    seed
                } else {
                    seed ^ IrU256::from(255)
                };
                let expected = [
                    IrU256::from(17),
                    IrU256::from(99),
                    value,
                    IrU256::from(101),
                    value,
                ]
                .into_iter()
                .flat_map(|value| value.to_big_endian())
                .collect::<Vec<_>>();
                assert_eq!(actual.as_ref(), expected, "{level:?}, {seed}, {flag}");
            }
        }
    }
}

#[test]
fn stores_through_heap_or_integer_addresses_keep_frame_memory() {
    // `v4` is a heap address or an integer where the arena would put the
    // entry's frame slot if it started low: 96, above the free-pointer slot,
    // when the section has heap mallocs, and 0 otherwise. The arena must stay
    // above that integer, or the store clobbers the slot. `black_box` keeps
    // cleanup from forwarding the slot's value to its load.
    let make = "func inline(never) private %make(v0.i256) -> i256 {\nblock0:\n    v1.i1 = ne v0 0.i256;\n    br v1 block1 block2;\nblock1:\n    v2.*i8 = evm_malloc 32.i256;\n    v3.i256 = ptr_to_int v2 i256;\n    return v3;\nblock2:\n    return 96.i256;\n}";
    let local = "v6.i1 = ne v3 0.i256;\n    br v6 block1 block2;\nblock1:\n    v7.*i8 = evm_malloc 32.i256;\n    v8.i256 = ptr_to_int v7 i256;\n    jump block3;\nblock2:\n    jump block3;\nblock3:\n    v4.i256 = phi (v8 block1) (0.i256 block2);";
    for (name, functions, address) in [
        ("callee", make, "v4.i256 = call %make v3;"),
        ("local", "", local),
    ] {
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
{functions}
func public %entry() {{
block0:
    v0.*i256 = alloca i256;
    v1.i256 = ptr_to_int v0 i256;
    v2.i256 = black_box v1;
    mstore v2 7.i256 i256;
    v3.i256 = evm_calldata_load 0.i256;
    {address}
    mstore v4 99.i256 i256;
    v5.i256 = mload v2 i256;
    mstore 0.i256 v5 i256;
    evm_return 0.i256 32.i256;
}}
object @Contract {{ section runtime {{ entry %entry; }} }}
"#
        );
        for profile in [
            LateCleanupProfile::Off,
            LateCleanupProfile::Speed,
            LateCleanupProfile::Size,
        ] {
            let mut harness = EvmHarness::runtime_with_profile(&source, profile);
            for heap in [0u8, 1] {
                let result = harness.call(&IrU256::from(heap).to_big_endian());
                let ExecutionResult::Success {
                    output: Output::Call(actual),
                    ..
                } = result
                else {
                    panic!("{name}, {profile:?}, heap={heap}: {result:?}");
                };
                assert_eq!(
                    actual.as_ref(),
                    IrU256::from(7).to_big_endian(),
                    "{name}, {profile:?}, heap={heap}"
                );
            }
        }
    }
}

#[test]
fn frame_buffers_stay_live_across_heap_allocating_calls() {
    // `%entry`'s buffer moves into the frame and stays live across the second
    // allocating call. The heap objects the calls return keep their contents,
    // and their encoded addresses show the allocator advancing past the first.
    let source = r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x2a0
func inline(never) private %allocate(v0.i256) -> i256 {
block0:
    v1.*i8 = evm_malloc 32.i256;
    v2.i256 = ptr_to_int v1 i256;
    mstore v2 v0 i256;
    return v2;
}
func public %entry() {
block0:
    v0.i256 = call %allocate 11.i256;
    v1.*i8 = evm_malloc 32.i256;
    v2.i256 = ptr_to_int v1 i256;
    mstore v2 7.i256 i256;
    v3.i256 = call %allocate 13.i256;
    v4.i256 = mload v2 i256;
    v5.i256 = mload v0 i256;
    v6.i256 = mload v3 i256;
    mstore 512.i256 v4 i256;
    mstore 544.i256 v5 i256;
    mstore 576.i256 v6 i256;
    mstore 608.i256 v0 i256;
    mstore 640.i256 v3 i256;
    evm_return 512.i256 160.i256;
}
object @Contract { section runtime { entry %entry; } }
"#;
    for profile in [
        LateCleanupProfile::Off,
        LateCleanupProfile::Speed,
        LateCleanupProfile::Size,
    ] {
        let result = EvmHarness::runtime_with_profile(source, profile).call(&[]);
        let ExecutionResult::Success {
            output: Output::Call(actual),
            ..
        } = result
        else {
            panic!("{profile:?}: {result:?}");
        };
        let words: Vec<_> = actual.chunks(32).map(IrU256::from_big_endian).collect();
        assert_eq!(words[..3], [7, 11, 13].map(IrU256::from), "{profile:?}");
        assert!(
            words[4] >= words[3] + IrU256::from(32),
            "{profile:?}: {words:?}"
        );
    }
}

#[test]
fn terminal_payload_bases_preserve_overlaps_and_values() {
    let offsets = [-4i64, 0, 4, 36, 32, 64, 96, 128];
    let patterns = [0x31u8, 0x42, 0x53, 0x64, 0x75, 0x86, 0x97, 0xa8];
    // The store at `base - 4` overlaps the start of the payload without being
    // part of it, so it must lie in the module's fixed region off the backend
    // slots: in `[0, 0x40)` or `[0x60, 0x80)` in a module that declares no
    // limit, inside the declared region otherwise.
    for (bases, header) in [
        (&[4u64, 100][..], ""),
        (&[257, 1024, 8192][..], "evm_fixed_memory_limit = 0x2100\n"),
    ] {
        let bases: Vec<_> = bases.iter().map(|&base| IrU256::from(base)).collect();
        for terminal in ["evm_return", "evm_revert"] {
            let mut functions = String::new();
            let mut expected = Vec::new();
            for (idx, base) in bases.iter().enumerate() {
                let mut body = String::new();
                let mut output = vec![0u8; 160];
                for (store, (&offset, &pattern)) in offsets.iter().zip(&patterns).enumerate() {
                    let address = if offset < 0 {
                        base.overflowing_sub(IrU256::from(offset.unsigned_abs())).0
                    } else {
                        base.overflowing_add(IrU256::from(offset as u64)).0
                    };
                    // Three independently varying words plus the address exercise
                    // the complete four-parameter budget, interspersed with literals.
                    let byte = if [1, 3, 5].contains(&store) {
                        pattern.wrapping_add(idx as u8)
                    } else {
                        pattern
                    };
                    let word = IrU256::from_big_endian(&[byte; 32]);
                    body.push_str(&format!("evm_mstore {address}.i256 {word}.i256;\n"));
                    for (at, value) in output.iter_mut().enumerate() {
                        if (offset..offset + 32).contains(&(at as i64)) {
                            *value = byte;
                        }
                    }
                }
                body.push_str(&format!("{terminal} {base}.i256 160.i256;"));
                for function in [idx, idx + bases.len()] {
                    functions.push_str(&format!(
                        "func inline(never) private %payload{function}() {{\nblock0:\n{body}\n}}\n"
                    ));
                }
                expected.push(output);
            }
            // Duplicate each payload in separate functions so exact outlining first
            // creates helpers, and the base-sharing path must rewrite those helpers.
            expected.extend_from_within(..);
            let arms = expected.iter().enumerate().map(|(idx, _)| {
            let next = idx + 1;
            format!("block{idx}:\nv{next}.i1 = eq v0 {idx}.i256;\nbr v{next} block{} block{next};\n", idx + expected.len() + 1)
        }).collect::<String>();
            let dispatch = expected
                .iter()
                .enumerate()
                .map(|(idx, _)| {
                    let block = idx + expected.len() + 1;
                    format!("block{block}:\ncall %payload{idx};\nevm_revert 0.i256 0.i256;\n")
                })
                .collect::<String>();
            let source = format!(
                r#"target = "evm-ethereum-osaka"
{header}{functions}
func public %entry() {{
block100:
v0.i256 = evm_calldata_load 0.i256;
jump block0;
{arms}
block{}:
evm_revert 0.i256 0.i256;
{dispatch}
}}
object @Contract {{ section runtime {{ entry %entry; }} }}
"#,
                expected.len()
            );
            for profile in [
                LateCleanupProfile::Off,
                LateCleanupProfile::Speed,
                LateCleanupProfile::Size,
            ] {
                let parsed = parse_sona(&source);
                let backend = EvmBackend::new(Evm::new(parsed.module.ctx.triple))
                    .with_late_cleanup_profile(profile);
                let entry = *parsed.debug.func_order.last().unwrap();
                let prepared = backend
                    .prepare_section(SectionWorkModule::from_roots(
                        &parsed.module,
                        entry,
                        &[],
                        &[],
                    ))
                    .unwrap();
                let mut lowered = prepared
                    .funcs()
                    .iter()
                    .map(|&func| (func, backend.lower_function(&prepared, func).unwrap()))
                    .collect();
                let units = backend.post_lower_section(&prepared, &mut lowered).unwrap();
                let shared_payload = units.iter().any(|unit| {
                    unit.block_order.iter().any(|&block| {
                        let ops = unit
                            .vcode
                            .block_insns(block)
                            .map(|inst| unit.vcode.insts[inst] as u8)
                            .collect::<Vec<_>>();
                        ops.len() >= 2
                            && ops[ops.len() - 2] == OpCode::SWAP1 as u8
                            && ops.contains(&(OpCode::MSTORE as u8))
                    })
                });
                assert_eq!(
                    shared_payload,
                    profile == LateCleanupProfile::Size
                        || profile == LateCleanupProfile::Speed && terminal == "evm_revert",
                    "sharing must actually fire under the intended {profile:?} {terminal} policy"
                );
                let artifact = compile_object(
                    &parsed.module,
                    &backend,
                    "Contract",
                    &CompileOptions::default(),
                )
                .unwrap();
                let runtime = artifact
                    .sections
                    .iter()
                    .find(|(name, _)| name.0 == "runtime")
                    .unwrap();
                let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
                for (idx, output) in expected.iter().enumerate() {
                    let result = harness.call(&IrU256::from(idx).to_big_endian());
                    let actual = match result {
                        ExecutionResult::Success {
                            output: Output::Call(actual),
                            ..
                        } if terminal == "evm_return" => actual,
                        ExecutionResult::Revert { output: actual, .. }
                            if terminal == "evm_revert" =>
                        {
                            actual
                        }
                        _ => panic!("{profile:?} {terminal} case {idx}: {result:?}"),
                    };
                    assert_eq!(actual.as_ref(), output, "{profile:?} {terminal} case {idx}");
                }
            }
        }
    }
}

#[test]
fn machine_snapshot_copies_preserve_dynamic_aliases_and_wrapping_failures() {
    for (words, interleaved) in [(2, false), (6, false), (18, false), (6, true)] {
        let offsets: Vec<_> = (0..words * 32).step_by(32).collect();
        let mut body = String::new();
        let mut stores = String::new();
        for (word, offset) in offsets.iter().enumerate() {
            let addr = word * 3 + 3;
            let value = addr + 1;
            let dest = addr + 2;
            body.push_str(&format!(
                "v{addr}.i256 = add v2 {offset}.i256;\nv{value}.i256 = evm_mload v{addr};\n"
            ));
            let store =
                format!("v{dest}.i256 = add v1 {offset}.i256;\nevm_mstore v{dest} v{value};\n");
            if interleaved {
                body.push_str(&store);
            } else {
                stores.push_str(&store);
            }
        }
        body.push_str(&stores);
        let source = format!(
            r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x900
func public %entry() {{
block0:
    evm_calldata_copy 256.i256 64.i256 2048.i256;
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    v2.i256 = sub v0 64.i256;
    {body}
    evm_return 256.i256 2048.i256;
}}
object @Contract {{ section runtime {{ entry %entry; }} }}
"#
        );
        for profile in [
            LateCleanupProfile::Off,
            LateCleanupProfile::Speed,
            LateCleanupProfile::Size,
        ] {
            let parsed = parse_sona(&source);
            let backend = EvmBackend::new(Evm::new(parsed.module.ctx.triple))
                .with_late_cleanup_profile(profile);
            let artifact = compile_object(
                &parsed.module,
                &backend,
                "Contract",
                &CompileOptions::default(),
            )
            .expect("dynamic word copies should compile");
            let runtime = artifact
                .sections
                .iter()
                .find(|(name, _)| name.0 == "runtime")
                .unwrap();
            let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
            for (src, dst) in [
                (256, 1536),
                (1024, 256),
                (512, 512),
                (512, 513),
                (513, 512),
                (512, 544),
                (544, 512),
            ] {
                for seed in [0u8, 1, 127, 255] {
                    let data: Vec<_> = (0..2048)
                        .map(|i| seed.wrapping_add((i * 37) as u8))
                        .collect();
                    let mut expected = data.clone();
                    let (src, dst) = (src - 256, dst - 256);
                    if interleaved {
                        for &offset in &offsets {
                            let loaded = expected[src + offset..src + offset + 32].to_vec();
                            expected[dst + offset..dst + offset + 32].copy_from_slice(&loaded);
                        }
                    } else {
                        let loaded = expected[src..src + words * 32].to_vec();
                        expected[dst..dst + words * 32].copy_from_slice(&loaded);
                    }
                    let mut calldata = IrU256::from(src + 256 + 64).to_big_endian().to_vec();
                    calldata.extend_from_slice(&IrU256::from(dst + 256).to_big_endian());
                    calldata.extend_from_slice(&data);
                    let result = harness.call(&calldata);
                    let ExecutionResult::Success {
                        output: Output::Call(actual),
                        ..
                    } = result
                    else {
                        panic!(
                            "src={src}, dst={dst}, words={words}, interleaved={interleaved}, profile={profile:?}: {result:?}"
                        );
                    };
                    assert_eq!(
                        actual.as_ref(),
                        expected,
                        "src={src}, dst={dst}, words={words}, interleaved={interleaved}, profile={profile:?}"
                    );
                }
            }
            for (src, dst) in [
                (IrU256::zero(), IrU256::from(512)),
                (IrU256::from(63), IrU256::from(512)),
                (IrU256::from(576), IrU256::MAX - IrU256::from(31)),
                (IrU256::from(576), IrU256::one() << 255),
            ] {
                let calldata = [src.to_big_endian(), dst.to_big_endian()].concat();
                assert!(
                    matches!(harness.call(&calldata), ExecutionResult::Halt { .. }),
                    "wrapping or unpayable memory range must halt"
                );
            }
        }
    }
}

#[test]
fn machine_copies_preserve_words_guards_and_overlap_semantics() {
    for (src, dst, words, interleaved) in [
        (256, 1024, 18, false),
        (257, 1025, 6, true),
        (256, 288, 6, true),
        (288, 256, 6, false),
    ] {
        let len = words * 32;
        let offsets: Vec<_> = (0..len).step_by(32).collect();
        let mut body = String::new();
        let mut stores = String::new();
        for (word, offset) in offsets.iter().enumerate() {
            let source = src + offset;
            let dest = dst + offset;
            body.push_str(&format!("v{word}.i256 = evm_mload {source}.i256;\n"));
            let store = format!("evm_mstore {dest}.i256 v{word};\n");
            if interleaved {
                body.push_str(&store);
            } else {
                stores.push_str(&store);
            }
        }
        body.push_str(&stores);
        let before = dst - 32;
        let after = dst + len;
        let return_len = len + 64;
        let source = format!(
            r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x800
func public %entry() {{
block0:
    evm_calldata_copy {src}.i256 0.i256 {len}.i256;
    evm_mstore {before}.i256 123.i256;
    evm_mstore {after}.i256 456.i256;
    {body}
    evm_return {before}.i256 {return_len}.i256;
}}
object @Contract {{ section runtime {{ entry %entry; }} }}
"#
        );
        for profile in [
            LateCleanupProfile::Off,
            LateCleanupProfile::Speed,
            LateCleanupProfile::Size,
        ] {
            let parsed = parse_sona(&source);
            let backend = EvmBackend::new(Evm::new(parsed.module.ctx.triple))
                .with_late_cleanup_profile(profile);
            let artifact = compile_object(
                &parsed.module,
                &backend,
                "Contract",
                &CompileOptions::default(),
            )
            .expect("word copies should compile");
            let runtime = artifact
                .sections
                .iter()
                .find(|(name, _)| name.0 == "runtime")
                .unwrap();
            let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
            for seed in [0u8, 1, 127, 255] {
                let calldata: Vec<_> = (0..len)
                    .map(|i| seed.wrapping_add((i * 37) as u8))
                    .collect();
                let mut memory = vec![0; (src + len).max(after + 32)];
                memory[src..src + len].copy_from_slice(&calldata);
                memory[before..dst].copy_from_slice(&IrU256::from(123).to_big_endian());
                memory[after..after + 32].copy_from_slice(&IrU256::from(456).to_big_endian());
                if interleaved {
                    for offset in &offsets {
                        let loaded = memory[src + offset..src + offset + 32].to_vec();
                        memory[dst + offset..dst + offset + 32].copy_from_slice(&loaded);
                    }
                } else {
                    let loaded = memory[src..src + len].to_vec();
                    memory[dst..after].copy_from_slice(&loaded);
                }
                let result = harness.call(&calldata);
                let ExecutionResult::Success {
                    output: Output::Call(actual),
                    ..
                } = result
                else {
                    panic!("src={src}, dst={dst}, words={words}, profile={profile:?}: {result:?}");
                };
                assert_eq!(
                    actual.as_ref(),
                    &memory[before..after + 32],
                    "src={src}, dst={dst}, words={words}, profile={profile:?}"
                );
            }
        }
    }
}

#[test]
fn private_return_lanes_preserve_values_storage_and_reverts() {
    let source = r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x140
func private %mixed(v0.i256, v1.i256) -> (i256, i256, i256, i256) {
block0:
    evm_sstore 0.i256 v0;
    v2.i256 = xor v0 v1;
    v3.i256 = add v0 v1;
    return (v1, v2, v3, v0);
}
func private %effects_only(v0.i256, v1.i256) -> i256 {
block0:
    v2.i1 = is_zero v1;
    br v2 block1 block2;
block1:
    evm_mstore 0.i256 v0;
    evm_revert 0.i256 32.i256;
block2:
    evm_sstore 1.i256 v1;
    return v0;
}
func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    (v2.i256, v3.i256, v4.i256, v5.i256) = call %mixed v0 v1;
    v6.i256 = call %effects_only v0 v1;
    v7.i256 = evm_sload 0.i256;
    v8.i256 = evm_sload 1.i256;
    evm_mstore 160.i256 v2;
    evm_mstore 192.i256 v3;
    evm_mstore 224.i256 v5;
    evm_mstore 256.i256 v7;
    evm_mstore 288.i256 v8;
    evm_return 160.i256 160.i256;
}
object @Contract { section runtime { entry %entry; } }
"#;
    let pairs = [
        (IrU256::zero(), IrU256::one()),
        (IrU256::one(), IrU256::zero()),
        (IrU256::MAX, IrU256::one()),
        (IrU256::one() << 255, IrU256::MAX),
        (IrU256::MAX, IrU256::MAX),
        (IrU256::zero(), IrU256::zero()),
        (IrU256::MAX, IrU256::zero()),
        (IrU256::one(), IrU256::one() << 128),
    ];
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2, OptLevel::Os] {
        let module = parse_sona(source).module;
        verify_module_or_panic(&module, &config);
        for func in module.funcs() {
            if module.ctx.func_sig(func, |sig| sig.linkage().is_private()) {
                module.ctx.set_inline_hint(func, InlineHint::Never);
            }
        }
        let mut compiler = Compile::new(module, EvmCompiler::default()).with_opt_level(level);
        verify_module_or_panic(compiler.optimize(), &config);
        let artifacts = compiler
            .compile()
            .expect("private return lanes should compile");
        let runtime = artifacts[0]
            .sections
            .iter()
            .find(|(name, _)| name.0 == "runtime")
            .unwrap();
        let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
        for (lhs, rhs) in pairs {
            let calldata = [lhs.to_big_endian(), rhs.to_big_endian()].concat();
            let result = harness.call(&calldata);
            if rhs.is_zero() {
                let ExecutionResult::Revert { output, .. } = result else {
                    panic!("{level:?}, lhs={lhs}, rhs={rhs}: {result:?}");
                };
                assert_eq!(output.as_ref(), lhs.to_big_endian());
            } else {
                let ExecutionResult::Success {
                    output: Output::Call(output),
                    ..
                } = result
                else {
                    panic!("{level:?}, lhs={lhs}, rhs={rhs}: {result:?}");
                };
                let expected = [rhs, lhs ^ rhs, lhs, lhs, rhs]
                    .into_iter()
                    .flat_map(|word| word.to_big_endian())
                    .collect::<Vec<_>>();
                assert_eq!(output.as_ref(), expected, "{level:?}, lhs={lhs}, rhs={rhs}");
            }
        }
    }
}

#[test]
fn guarded_subtraction_preserves_values_and_overflow_at_all_optimization_levels() {
    let source = r#"
target = "evm-ethereum-osaka"
func private %subtract(v0.i256, v1.i256) -> (i256, i1) {
block0:
    v2.i1 = lt v0 v1;
    br v2 block1 block2;
block1:
    (v3.i256, v4.i1) = usubo v0 v1;
    return (v3, v4);
block2:
    (v5.i256, v6.i1) = usubo v0 v1;
    return (v5, v6);
}
func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    (v2.i256, v3.i1) = call %subtract v0 v1;
    v4.i256 = zext v3 i256;
    evm_mstore 0.i256 v2;
    evm_mstore 32.i256 v4;
    evm_return 0.i256 64.i256;
}
object @Contract { section runtime { entry %entry; } }
"#;
    let words = [
        IrU256::zero(),
        IrU256::one(),
        IrU256::from(255),
        IrU256::one() << 128,
        (IrU256::one() << 255) - IrU256::one(),
        IrU256::one() << 255,
        IrU256::MAX - IrU256::one(),
        IrU256::MAX,
    ];
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2, OptLevel::Os] {
        let module = parse_sona(source).module;
        verify_module_or_panic(&module, &config);
        let subtract = module
            .funcs()
            .into_iter()
            .find(|&func| module.ctx.func_sig(func, |sig| sig.name() == "subtract"))
            .unwrap();
        module.ctx.set_inline_hint(subtract, InlineHint::Never);
        let mut compiler = Compile::new(module, EvmCompiler::default()).with_opt_level(level);
        verify_module_or_panic(compiler.optimize(), &config);
        let artifacts = compiler
            .compile()
            .expect("guarded subtraction should compile");
        let runtime = artifacts[0]
            .sections
            .iter()
            .find(|(name, _)| name.0 == "runtime")
            .unwrap();
        let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
        for lhs in words {
            for rhs in words {
                let calldata = [lhs.to_big_endian(), rhs.to_big_endian()].concat();
                let (difference, overflow) = lhs.overflowing_sub(rhs);
                let expected = [
                    difference.to_big_endian(),
                    IrU256::from(u8::from(overflow)).to_big_endian(),
                ]
                .concat();
                let result = harness.call(&calldata);
                let ExecutionResult::Success {
                    output: Output::Call(actual),
                    ..
                } = result
                else {
                    panic!("{level:?}, lhs={lhs}, rhs={rhs}: {result:?}");
                };
                assert_eq!(actual.as_ref(), expected, "{level:?}, lhs={lhs}, rhs={rhs}");
            }
        }
    }
}

#[test]
fn empty_mcopy_preserves_operand_effects_without_touching_memory() {
    let source = r#"
target = "evm-ethereum-osaka"
func private %address(v0.i256) -> i256 {
block0:
    evm_sstore 7.i256 99.i256;
    return v0;
}
func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    v2.i256 = call %address v0;
    evm_mcopy v2 v1 0.i256;
    v3.i256 = evm_sload 7.i256;
    evm_mstore 0.i256 v3;
    evm_return 0.i256 32.i256;
}
object @Contract { section runtime { entry %entry; } }
"#;
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2, OptLevel::Os] {
        let module = parse_sona(source).module;
        verify_module_or_panic(&module, &config);
        let mut compiler = Compile::new(module, EvmCompiler::default()).with_opt_level(level);
        verify_module_or_panic(compiler.optimize(), &config);
        let artifacts = compiler.compile().expect("empty copies should compile");
        let runtime = artifacts[0]
            .sections
            .iter()
            .find(|(name, _)| name.0 == "runtime")
            .unwrap();
        for dest in [IrU256::zero(), IrU256::one() << 255, IrU256::MAX] {
            for addr in [IrU256::zero(), IrU256::one() << 255, IrU256::MAX] {
                // Each call starts with fresh storage, so a prior case cannot
                // hide removal of the operand-producing call's storage write.
                let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
                let calldata = [dest.to_big_endian(), addr.to_big_endian()].concat();
                let result = harness.call(&calldata);
                let ExecutionResult::Success {
                    output: Output::Call(actual),
                    ..
                } = result
                else {
                    panic!("{level:?}, dest={dest}, addr={addr}: {result:?}");
                };
                assert_eq!(actual.as_ref(), IrU256::from(99).to_big_endian());
            }
        }
    }
}

#[test]
fn terminal_word_buffers_preserve_return_and_revert_payloads() {
    let source = r#"
target = "evm-ethereum-osaka"

func private %read(v0.*i256) -> i256 {
block0:
    v1.i256 = mload v0 i256;
    return v1;
}

func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    mstore 0.i256 v1 i256;
    v2.*i256 = alloca i256;
    mstore v2 v0 i256;
    v3.i256 = call %read v2;
    v4.*i8 = evm_malloc 32.i256;
    v5.i256 = ptr_to_int v4 i256;
    v6.i256 = mload 0.i256 i256;
    v7.i256 = xor v6 v3;
    v8.i1 = eq v0 0.i256;
    br v8 block1 block2;
block1:
    mstore v5 v7 i256;
    evm_return v5 32.i256;
block2:
    mstore v5 v7 i256;
    evm_revert v5 32.i256;
}

object @Contract { section runtime { entry %entry; } }
"#;
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2, OptLevel::Os] {
        let module = parse_sona(source).module;
        verify_module_or_panic(&module, &config);
        let read = module
            .funcs()
            .into_iter()
            .find(|&func| module.ctx.func_sig(func, |sig| sig.name() == "read"))
            .unwrap();
        module.ctx.set_inline_hint(read, InlineHint::Never);
        let compiler = Compile::new(module, EvmCompiler::default()).with_opt_level(level);
        let artifacts = compiler.compile().expect("terminal buffers should compile");
        let runtime = artifacts[0]
            .sections
            .iter()
            .find(|(name, _)| name.0 == "runtime")
            .unwrap();
        let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
        for mode in [0u64, 1] {
            for word in [
                IrU256::zero(),
                IrU256::one(),
                IrU256::MAX,
                IrU256::one() << 255,
            ] {
                let mut calldata = IrU256::from(mode).to_big_endian().to_vec();
                calldata.extend_from_slice(&word.to_big_endian());
                let result = harness.call(&calldata);
                let actual = match result {
                    ExecutionResult::Success {
                        output: Output::Call(bytes),
                        ..
                    } if mode == 0 => bytes,
                    ExecutionResult::Revert { output, .. } if mode == 1 => output,
                    _ => panic!("{level:?}, mode={mode}: {result:?}"),
                };
                assert_eq!(actual.as_ref(), (word ^ IrU256::from(mode)).to_big_endian());
            }
        }
    }
}

#[test]
fn nested_const_indices_execute_at_all_optimization_levels() {
    assert_const_data_cases(
        include_str!("../test_files/const_data/nested_indices.sntn"),
        &[
            ("static_index", false, [11, 11]),
            ("dynamic_index", true, [42, 11]),
            ("affine_index", true, [42, 11]),
            ("reordered_blocks", true, [42, 11]),
            ("nested_rows", true, [162, 161]),
            ("init_pair", true, [99, 42]),
            ("static_init_pair", false, [99, 99]),
            ("load_escaped_index", true, [42, 11]),
        ],
    );
}

#[test]
fn aggregate_const_loads_execute_at_all_optimization_levels() {
    assert_const_data_cases(
        include_str!("../test_files/const_data/aggregate_loads.sntn"),
        &[
            ("store_whole", true, [6, 7]),
            ("store_row", true, [12, 22]),
            ("store_zeros", true, [0, 5]),
            ("value_phi", true, [20, 23]),
            ("by_value", true, [23, 43]),
            ("returned", true, [11, 21]),
            ("struct_field", true, [300, 301]),
            ("struct_store", true, [100, 200]),
        ],
    );
}

/// Calls each named function, with the calldata index when it takes one, and
/// checks its result for indices 0 and 1 at every optimization level.
fn assert_const_data_cases(functions: &str, cases: &[(&str, bool, [u64; 2])]) {
    let size = cases.len() * 32;
    let limit = PAYLOAD + size;
    // The target line is matched without its line ending: the file may be checked out with CRLF.
    let target = "target = \"evm-ethereum-osaka\"";
    let mut source = functions.replacen(
        target,
        &format!("{target}\nevm_fixed_memory_limit = {limit}"),
        1,
    );
    source.push_str("\nfunc public %entry() {\nblock0:\nv0.i256 = evm_calldata_load 0.i256;\n");
    for (index, (name, takes_index, _)) in cases.iter().enumerate() {
        let result = index + 1;
        let offset = PAYLOAD + index * 32;
        let args = if *takes_index { " v0" } else { "" };
        source.push_str(&format!(
            "v{result}.i256 = call %{name}{args};\nmstore {offset}.i256 v{result} i256;\n"
        ));
    }
    source.push_str(&format!("evm_return {PAYLOAD}.i256 {size}.i256;\n}}\nobject @Contract {{ section runtime {{ entry %entry; }} }}\n"));
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
        let module = parse_sona(&source).module;
        verify_module_or_panic(&module, &config);
        let mut compiler = Compile::new(module, EvmCompiler::default()).with_opt_level(level);
        verify_module_or_panic(compiler.optimize(), &config);
        let artifacts = compiler.compile().expect("const data cases should compile");
        let runtime = artifacts[0]
            .sections
            .iter()
            .find(|(name, _)| name.0 == "runtime")
            .unwrap();
        let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
        for input in [0, 1] {
            let result = harness.call(&IrU256::from(input).to_big_endian());
            let ExecutionResult::Success {
                output: Output::Call(actual),
                ..
            } = result
            else {
                panic!("{level:?}, input={input}: {result:?}");
            };
            assert_eq!(actual.len(), size);
            for (bytes, (name, _, expected)) in actual.as_chunks::<32>().0.iter().zip(cases) {
                assert_eq!(
                    *bytes,
                    IrU256::from(expected[input]).to_big_endian(),
                    "{level:?}, input={input}, {name}"
                );
            }
        }
    }
}

#[test]
fn evm_exp_wraps_to_declared_width() {
    for bits in [1, 8, 16, 32, 64, 128, 256] {
        let operation = if bits == 256 {
            "v5.i256 = evm_exp v0 v1;".to_string()
        } else {
            format!(
                "v2.i{bits} = trunc v0 i{bits};
                 v3.i{bits} = trunc v1 i{bits};
                 v4.i{bits} = evm_exp v2 v3;
                 v5.i256 = zext v4 i256;"
            )
        };
        let source = format!(
            r#"
target = "evm-ethereum-osaka"

func public %entry() {{
    block0:
        v0.i256 = evm_calldata_load 0.i256;
        v1.i256 = evm_calldata_load 32.i256;
        {operation}
        mstore 0.i256 v5 i256;
        evm_return 0.i256 32.i256;
}}

object @Contract {{
    section runtime {{
        entry %entry;
    }}
}}
"#
        );
        let mask = IrU256::MAX >> (256 - bits);
        let cases = [
            (IrU256::zero(), IrU256::zero()),
            (2.into(), bits.into()),
            (3.into(), 5.into()),
            (200.into(), IrU256::one()),
            (mask, mask),
            (mask, mask - IrU256::one()),
            (2.into(), mask),
        ];
        for optimized in [false, true] {
            let mut parsed = parse_sona(&source);
            if optimized {
                Pipeline::speed().run(&mut parsed.module);
            }
            let backend = EvmBackend::new(Evm::new(parsed.module.ctx.triple))
                .with_late_cleanup_profile(if optimized {
                    LateCleanupProfile::Speed
                } else {
                    LateCleanupProfile::Off
                });
            let artifact = compile_object(
                &parsed.module,
                &backend,
                "Contract",
                &CompileOptions::default(),
            )
            .expect("exponentiation should compile");
            let runtime = artifact
                .sections
                .iter()
                .find(|(name, _)| name.0 == "runtime")
                .expect("missing runtime section");
            let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
            for (base, exponent) in cases {
                let calldata = [base.to_big_endian(), exponent.to_big_endian()].concat();
                let expected = (base & mask).overflowing_pow(exponent & mask).0 & mask;
                let result = harness.call(&calldata);
                let ExecutionResult::Success {
                    output: Output::Call(actual),
                    ..
                } = result
                else {
                    panic!("i{bits}, optimized={optimized}: {result:?}");
                };
                assert_eq!(
                    actual.as_ref(),
                    expected.to_big_endian(),
                    "i{bits}, optimized={optimized}, base={base}, exponent={exponent}"
                );
            }
        }
    }
}

#[test]
fn bswap_reverses_the_bytes_of_each_width() {
    let counting = IrU256::from_big_endian(&std::array::from_fn::<u8, 32, _>(|i| i as u8 + 1));
    for bits in [8, 16, 32, 64, 128, 256] {
        let operation = if bits == 256 {
            "v3.i256 = bswap v0;".to_string()
        } else {
            format!(
                "v1.i{bits} = trunc v0 i{bits};
                 v2.i{bits} = bswap v1;
                 v3.i256 = zext v2 i256;"
            )
        };
        let source = format!(
            r#"
target = "evm-ethereum-osaka"

func public %entry() {{
    block0:
        v0.i256 = evm_calldata_load 0.i256;
        {operation}
        mstore 0.i256 v3 i256;
        evm_return 0.i256 32.i256;
}}

object @Contract {{
    section runtime {{
        entry %entry;
    }}
}}
"#
        );
        let mask = IrU256::MAX >> (256 - bits);
        let inputs = [
            IrU256::zero(),
            IrU256::one(),
            0x80.into(),
            counting,
            IrU256::one() << 255,
            IrU256::MAX,
        ];
        for optimized in [false, true] {
            let mut parsed = parse_sona(&source);
            if optimized {
                Pipeline::speed().run(&mut parsed.module);
            }
            let backend = EvmBackend::new(Evm::new(parsed.module.ctx.triple))
                .with_late_cleanup_profile(if optimized {
                    LateCleanupProfile::Speed
                } else {
                    LateCleanupProfile::Off
                });
            let artifact = compile_object(
                &parsed.module,
                &backend,
                "Contract",
                &CompileOptions::default(),
            )
            .expect("byte swap should compile");
            let runtime = artifact
                .sections
                .iter()
                .find(|(name, _)| name.0 == "runtime")
                .expect("missing runtime section");
            let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
            for input in inputs {
                let mut expected = (input & mask).to_big_endian();
                expected[32 - bits / 8..].reverse();
                let result = harness.call(&input.to_big_endian());
                let ExecutionResult::Success {
                    output: Output::Call(actual),
                    ..
                } = result
                else {
                    panic!("i{bits}, optimized={optimized}: {result:?}");
                };
                assert_eq!(
                    actual.as_ref(),
                    expected,
                    "i{bits}, optimized={optimized}, input={input:#x}"
                );
            }
        }
    }
}

#[test]
fn selects_choose_at_each_width() {
    for bits in [1, 8, 64, 128, 256] {
        let operation = if bits == 256 {
            "v6.i256 = select v3 v1 v2;".to_string()
        } else {
            format!(
                "v4.i{bits} = trunc v1 i{bits};
                 v5.i{bits} = trunc v2 i{bits};
                 v7.i{bits} = select v3 v4 v5;
                 v6.i256 = zext v7 i256;"
            )
        };
        let source = format!(
            r#"
target = "evm-ethereum-osaka"

func public %entry() {{
    block0:
        v0.i256 = evm_calldata_load 0.i256;
        v1.i256 = evm_calldata_load 32.i256;
        v2.i256 = evm_calldata_load 64.i256;
        v3.i1 = trunc v0 i1;
        {operation}
        mstore 0.i256 v6 i256;
        evm_return 0.i256 32.i256;
}}

object @Contract {{
    section runtime {{
        entry %entry;
    }}
}}
"#
        );
        let mask = IrU256::MAX >> (256 - bits);
        let pairs = [
            (IrU256::zero(), IrU256::MAX),
            (IrU256::MAX, IrU256::one()),
            (IrU256::from(0x1234_5678u64) << 120, IrU256::from(77u64)),
        ];
        for optimized in [false, true] {
            let mut parsed = parse_sona(&source);
            if optimized {
                Pipeline::speed().run(&mut parsed.module);
            }
            let backend = EvmBackend::new(Evm::new(parsed.module.ctx.triple))
                .with_late_cleanup_profile(if optimized {
                    LateCleanupProfile::Speed
                } else {
                    LateCleanupProfile::Off
                });
            let artifact = compile_object(
                &parsed.module,
                &backend,
                "Contract",
                &CompileOptions::default(),
            )
            .expect("selects should compile");
            let runtime = artifact
                .sections
                .iter()
                .find(|(name, _)| name.0 == "runtime")
                .expect("missing runtime section");
            let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
            for (a, b) in pairs {
                for cond in [0u64, 1, 2, 3] {
                    let input = [
                        IrU256::from(cond).to_big_endian(),
                        a.to_big_endian(),
                        b.to_big_endian(),
                    ]
                    .concat();
                    let chosen = if cond & 1 == 1 { a } else { b };
                    let result = harness.call(&input);
                    let ExecutionResult::Success {
                        output: Output::Call(actual),
                        ..
                    } = result
                    else {
                        panic!("i{bits}, optimized={optimized}: {result:?}");
                    };
                    assert_eq!(
                        actual.as_ref(),
                        (chosen & mask).to_big_endian(),
                        "i{bits}, optimized={optimized}, cond={cond}, a={a:#x}, b={b:#x}"
                    );
                }
            }
        }
    }
}

/// `v1 ^ ((v0 ^ v1) & mask)` is the address of `a` or of `b`, and only a load
/// through `int_to_ptr` reads it; every bit of it is read.
#[test]
fn masked_address_words_choose_their_allocation() {
    let source = r#"
target = "evm-ethereum-osaka"

func public %entry() {
    block0:
        v0.i256 = evm_calldata_load 0.i256;
        v1.i256 = evm_calldata_load 32.i256;
        v2.i256 = evm_calldata_load 64.i256;
        v3.*i256 = alloca i256;
        v4.*i256 = alloca i256;
        mstore v3 v1 i256;
        mstore v4 v2 i256;
        v5.i256 = ptr_to_int v3 i256;
        v6.i256 = ptr_to_int v4 i256;
        v7.i256 = xor v5 v6;
        v8.i256 = and v7 v0;
        v9.i256 = xor v6 v8;
        v10.*i256 = int_to_ptr v9 *i256;
        v11.i256 = mload v10 i256;
        mstore 0.i256 v11 i256;
        evm_return 0.i256 32.i256;
}

object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;
    let (a, b) = (IrU256::from(0x1111u64), IrU256::from(0x2222u64));
    for (optimize_ir, profile) in [
        (false, LateCleanupProfile::Off),
        (true, LateCleanupProfile::Off),
        (false, LateCleanupProfile::Speed),
        (true, LateCleanupProfile::Speed),
    ] {
        let mut parsed = parse_sona(source);
        if optimize_ir {
            Pipeline::speed().run(&mut parsed.module);
        }
        let backend =
            EvmBackend::new(Evm::new(parsed.module.ctx.triple)).with_late_cleanup_profile(profile);
        let artifact = compile_object(
            &parsed.module,
            &backend,
            "Contract",
            &CompileOptions::default(),
        )
        .expect("masked addresses should compile");
        let runtime = artifact
            .sections
            .iter()
            .find(|(name, _)| name.0 == "runtime")
            .expect("missing runtime section");
        let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
        for (mask, chosen) in [(IrU256::zero(), b), (IrU256::MAX, a)] {
            let input = [mask, a, b].map(|word| word.to_big_endian()).concat();
            let result = harness.call(&input);
            let ExecutionResult::Success {
                output: Output::Call(actual),
                ..
            } = result
            else {
                panic!("optimize_ir={optimize_ir}, {profile:?}: {result:?}");
            };
            assert_eq!(
                actual.as_ref(),
                chosen.to_big_endian(),
                "optimize_ir={optimize_ir}, {profile:?}, mask={mask:#x}"
            );
        }
    }
}

/// A `select` of two allocations' addresses, as pointers or as words, reads the one it
/// chooses. Both stay live through the selected pointer, so the allocation made after
/// the `select` takes neither's memory.
#[test]
fn pointer_selects_choose_their_allocation() {
    let allocas = "v10.*i256 = alloca i256;
        v11.*i256 = alloca i256;";
    let mallocs = "v10.*i256 = evm_malloc 32.i256;
        v11.*i256 = evm_malloc 32.i256;";
    let pointers = "v12.*i256 = select v3 v10 v11;";
    let words = "v13.i256 = ptr_to_int v10 i256;
        v14.i256 = ptr_to_int v11 i256;
        v15.i256 = select v3 v13 v14;
        v12.*i256 = int_to_ptr v15 *i256;";
    let (a, b) = (IrU256::from(0x1111u64), IrU256::from(0x2222u64));
    for (allocations, choose) in [(allocas, pointers), (mallocs, pointers), (allocas, words)] {
        let source = format!(
            r#"
target = "evm-ethereum-osaka"

func public %entry() {{
    block0:
        v0.i256 = evm_calldata_load 0.i256;
        v1.i256 = evm_calldata_load 32.i256;
        v2.i256 = evm_calldata_load 64.i256;
        v3.i1 = trunc v0 i1;
        {allocations}
        mstore v10 v1 i256;
        mstore v11 v2 i256;
        {choose}
        v16.*i256 = alloca i256;
        mstore v16 13107.i256 i256;
        v9.i256 = mload v12 i256;
        v17.i256 = mload v16 i256;
        v18.i256 = add v9 v17;
        mstore 0.i256 v18 i256;
        evm_return 0.i256 32.i256;
}}

object @Contract {{
    section runtime {{
        entry %entry;
    }}
}}
"#
        );
        for (optimize_ir, profile) in [
            (false, LateCleanupProfile::Off),
            (true, LateCleanupProfile::Off),
            (false, LateCleanupProfile::Speed),
            (true, LateCleanupProfile::Speed),
        ] {
            let mut parsed = parse_sona(&source);
            if optimize_ir {
                Pipeline::speed().run(&mut parsed.module);
            }
            let backend = EvmBackend::new(Evm::new(parsed.module.ctx.triple))
                .with_late_cleanup_profile(profile);
            let artifact = compile_object(
                &parsed.module,
                &backend,
                "Contract",
                &CompileOptions::default(),
            )
            .expect("pointer selects should compile");
            let runtime = artifact
                .sections
                .iter()
                .find(|(name, _)| name.0 == "runtime")
                .expect("missing runtime section");
            let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
            for (cond, chosen) in [(0u64, b), (1, a)] {
                let input = [IrU256::from(cond), a, b]
                    .map(|word| word.to_big_endian())
                    .concat();
                let result = harness.call(&input);
                let ExecutionResult::Success {
                    output: Output::Call(actual),
                    ..
                } = result
                else {
                    panic!("{choose}, optimize_ir={optimize_ir}, {profile:?}: {result:?}");
                };
                assert_eq!(
                    actual.as_ref(),
                    (chosen + IrU256::from(0x3333u64)).to_big_endian(),
                    "{allocations} {choose}, optimize_ir={optimize_ir}, {profile:?}, cond={cond}"
                );
            }
        }
    }
}

#[test]
fn bit_counts_count_zeros_at_each_width() {
    let counting = IrU256::from_big_endian(&std::array::from_fn::<u8, 32, _>(|i| i as u8 + 1));
    for bits in [1, 8, 16, 32, 64, 128, 256] {
        let operation = if bits == 256 {
            "v3.i256 = clz v0;
             v5.i256 = ctz v0;"
                .to_string()
        } else {
            format!(
                "v1.i{bits} = trunc v0 i{bits};
                 v2.i{bits} = clz v1;
                 v3.i256 = zext v2 i256;
                 v4.i{bits} = ctz v1;
                 v5.i256 = zext v4 i256;"
            )
        };
        let source = format!(
            r#"
target = "evm-ethereum-osaka"

func public %entry() {{
    block0:
        v0.i256 = evm_calldata_load 0.i256;
        {operation}
        mstore 0.i256 v3 i256;
        mstore 32.i256 v5 i256;
        evm_return 0.i256 64.i256;
}}

object @Contract {{
    section runtime {{
        entry %entry;
    }}
}}
"#
        );
        let mask = IrU256::MAX >> (256 - bits);
        let inputs = [
            IrU256::zero(),
            IrU256::one(),
            0x80.into(),
            0x100.into(),
            counting,
            IrU256::one() << (bits - 1),
            IrU256::one() << 100,
            IrU256::one() << 255,
            mask,
            IrU256::MAX,
        ];
        for optimized in [false, true] {
            let mut parsed = parse_sona(&source);
            if optimized {
                Pipeline::speed().run(&mut parsed.module);
            }
            let backend = EvmBackend::new(Evm::new(parsed.module.ctx.triple))
                .with_late_cleanup_profile(if optimized {
                    LateCleanupProfile::Speed
                } else {
                    LateCleanupProfile::Off
                });
            let artifact = compile_object(
                &parsed.module,
                &backend,
                "Contract",
                &CompileOptions::default(),
            )
            .expect("bit counts should compile");
            let runtime = artifact
                .sections
                .iter()
                .find(|(name, _)| name.0 == "runtime")
                .expect("missing runtime section");
            let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
            for input in inputs {
                let value = input & mask;
                let leading = value.leading_zeros() - (256 - bits);
                let trailing = value.trailing_zeros().min(bits);
                let expected = [
                    IrU256::from(leading).to_big_endian(),
                    IrU256::from(trailing).to_big_endian(),
                ]
                .concat();
                let result = harness.call(&input.to_big_endian());
                let ExecutionResult::Success {
                    output: Output::Call(actual),
                    ..
                } = result
                else {
                    panic!("i{bits}, optimized={optimized}: {result:?}");
                };
                assert_eq!(
                    actual.as_ref(),
                    expected,
                    "i{bits}, optimized={optimized}, input={input:#x}"
                );
            }
        }
    }
}

fn run_opt_pipeline(module: &mut Module, opt_pipeline: EvmOptPipeline) {
    match opt_pipeline {
        EvmOptPipeline::O0 => {}
        EvmOptPipeline::O1 => Pipeline::speed().run(module),
        EvmOptPipeline::Os => Pipeline::size().run(module),
        EvmOptPipeline::O2 => Pipeline::speed().run(module),
    }
}

fn prune_unreachable_funcs_for_optimized_evm_snapshots(
    module: &mut Module,
    opt_pipeline: EvmOptPipeline,
) {
    if opt_pipeline != EvmOptPipeline::O0 {
        let roots = collect_object_roots(module);
        run_dead_func_elim(module, &roots, Default::default());
    }
}

/// The Osaka backend with the profiles of `opt_pipeline`.
fn evm_test_backend(opt_pipeline: EvmOptPipeline, stackify_reach_depth: u8) -> EvmBackend {
    EvmBackend::new(Evm::new(sonatina_triple::TargetTriple {
        architecture: Architecture::Evm,
        vendor: Vendor::Ethereum,
        operating_system: OperatingSystem::Evm(sonatina_triple::EvmVersion::Osaka),
    }))
    .with_stackify_reach_depth(stackify_reach_depth)
    .with_late_cleanup_profile(match opt_pipeline {
        EvmOptPipeline::O0 => LateCleanupProfile::Off,
        EvmOptPipeline::O1 | EvmOptPipeline::O2 => LateCleanupProfile::Speed,
        EvmOptPipeline::Os => LateCleanupProfile::Size,
    })
    .with_stackify_search_profile(match opt_pipeline {
        EvmOptPipeline::O0 => StackifySearchProfile::Fast,
        EvmOptPipeline::O1 => StackifySearchProfile::GreedyWide,
        EvmOptPipeline::Os | EvmOptPipeline::O2 => StackifySearchProfile::Exact,
    })
    .with_immediate_materialization_mode(match opt_pipeline {
        EvmOptPipeline::Os => ImmediateMaterializationMode::Size,
        EvmOptPipeline::O0 | EvmOptPipeline::O1 | EvmOptPipeline::O2 => {
            ImmediateMaterializationMode::Balanced
        }
    })
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm",
    glob: "*.sntn"
)]
fn test_evm(fixture: Fixture<&str>) {
    let mut parsed = parse_sona(fixture.content());
    let verifier_cfg = VerifierConfig::for_level(VerificationLevel::Full);
    verify_module_or_panic(&parsed.module, &verifier_cfg);
    let cfg = evm_directives::parse_evm_config(&parsed.debug.module_comments)
        .unwrap_or_else(|e| panic!("{}: {e}", fixture.path()));
    let stackify_reach_depth = cfg.stack_reach.unwrap_or(16);
    let emit_vcode = cfg.vcode.unwrap_or(false);
    let emit_bytecode_hex = cfg.bytecode_hex.unwrap_or(false);
    let emit_stackify_trace = cfg.stackify_trace.unwrap_or(false);
    let emit_evm_trace = cfg.evm_trace.unwrap_or(false);
    let emit_observability = cfg.emit_observability.unwrap_or(false);
    let emit_mem_plan_detail = cfg.mem_plan_detail.unwrap_or(false);
    let opt_pipeline = cfg.opt.unwrap_or(EvmOptPipeline::O0);

    let cases = evm_directives::parse_evm_cases(&parsed.debug.module_comments)
        .unwrap_or_else(|e| panic!("{}: {e}", fixture.path()));
    let expected_error = evm_directives::parse_evm_error(&parsed.debug.module_comments)
        .unwrap_or_else(|e| panic!("{}: {e}", fixture.path()));
    assert!(
        expected_error.is_none() || cases.is_empty(),
        "{}: a fixture that expects `evm.error` runs no `evm.case`",
        fixture.path()
    );

    run_opt_pipeline(&mut parsed.module, opt_pipeline);
    prune_unreachable_funcs_for_optimized_evm_snapshots(&mut parsed.module, opt_pipeline);
    verify_module_or_panic(&parsed.module, &verifier_cfg);
    let opt_ir_snapshot = (opt_pipeline != EvmOptPipeline::O0).then(|| {
        let mut writer = ModuleWriter::with_debug_provider(&parsed.module, &parsed.debug);
        writer.dump_string()
    });

    let func_order: Vec<_> = parsed
        .debug
        .func_order
        .iter()
        .copied()
        .filter(|func_ref| {
            parsed.module.ctx.declared_funcs.contains_key(func_ref)
                && parsed
                    .module
                    .ctx
                    .func_sig(*func_ref, |sig| sig.linkage().has_definition())
        })
        .collect();

    let backend = evm_test_backend(opt_pipeline, stackify_reach_depth)
        .with_stackify_trace_capture(emit_stackify_trace);

    let reachable = sonatina_codegen::machinst::lower::build_section_membership(
        &parsed.module,
        func_order[0],
        &[],
        &[],
    );
    let mut extra_includes: Vec<_> = parsed
        .module
        .objects
        .values()
        .flat_map(|obj| obj.sections.iter())
        .flat_map(|sec| sec.directives.iter())
        .filter_map(|dir| match dir {
            sonatina_ir::object::Directive::Include(f) => Some(*f),
            _ => None,
        })
        .filter(|f| *f != func_order[0] && func_order.contains(f))
        .collect();
    for &f in &func_order[1..] {
        if !reachable.funcs.contains(&f) && !extra_includes.contains(&f) {
            extra_includes.push(f);
        }
    }

    let prepared = backend.prepare_section(SectionWorkModule::from_module_subset(
        &parsed.module,
        &func_order,
        func_order[0],
        &extra_includes,
        &[],
    ));
    if let Some(expected) = expected_error {
        let Err(err) = prepared else {
            panic!(
                "{}: compiled, expected an error containing `{expected}`",
                fixture.path()
            );
        };
        assert!(
            err.contains(&expected),
            "{}: expected an error containing `{expected}`, got `{err}`",
            fixture.path()
        );
        return;
    }
    let prepared = prepared.unwrap();

    let mem_plan = if emit_mem_plan_detail {
        backend.snapshot_mem_plan_detail(&prepared)
    } else {
        backend.snapshot_mem_plan(&prepared)
    };
    let (mem_plan_header, mem_plan_funcs) = parse_mem_plan_summary(&mem_plan);

    let mut lowered_funcs: Vec<_> = prepared
        .funcs()
        .iter()
        .copied()
        .map(|func| {
            backend
                .lower_function(&prepared, func)
                .map(|lowered| (func, lowered))
                .unwrap()
        })
        .collect();
    let synthetic_units = backend
        .post_lower_section(&prepared, &mut lowered_funcs)
        .unwrap();

    let mut func_stats: Vec<FuncStats> = Vec::new();
    let mut stackify_out = Vec::new();
    let mut lowered_out = Vec::new();

    for (fref, lowered) in &lowered_funcs {
        let vcode_ops = lowered.vcode.insts.len();
        let vcode_fixups = lowered.vcode.fixups.len();
        let vcode_imm_bytes = lowered.vcode.inst_imm_bytes.len();

        let name = prepared
            .module()
            .ctx
            .func_sig(*fref, |sig| sig.name().to_string());

        let mem = mem_plan_funcs
            .get(&name)
            .cloned()
            .unwrap_or_else(|| format!("<missing mem plan entry for {name}>"));

        let (ir_blocks, ir_insts) = prepared.module().func_store.view(*fref, |function| {
            if emit_stackify_trace || emit_vcode {
                let ctx = FuncWriteCtx::with_debug_provider(function, *fref, &parsed.debug);

                if emit_stackify_trace {
                    let stackify = prepared
                        .stackify_trace(*fref)
                        .unwrap_or_else(|| panic!("missing stackify trace for {name}"));
                    write!(&mut stackify_out, "// ").unwrap();
                    FunctionSignature.write(&mut stackify_out, &ctx).unwrap();
                    writeln!(&mut stackify_out).unwrap();
                    write!(&mut stackify_out, "{}", fmt_stackify_trace(stackify)).unwrap();
                    writeln!(&mut stackify_out).unwrap();
                }

                if emit_vcode {
                    write_vcode_in_emitted_order(lowered, &mut lowered_out, &ctx);
                    writeln!(&mut lowered_out).unwrap();
                }
            }

            let ir_blocks = function.layout.iter_block().count();
            let mut ir_insts: usize = 0;
            for block in function.layout.iter_block() {
                ir_insts += function.layout.iter_inst(block).count();
            }
            (ir_blocks, ir_insts)
        });

        func_stats.push(FuncStats {
            name,
            mem,
            ir_blocks,
            ir_insts,
            vcode_ops,
            vcode_fixups,
            vcode_imm_bytes,
        });
    }

    let opts = CompileOptions {
        fixup_policy: PushWidthPolicy::MinimalRelax,
        emit_symtab: false,
        emit_observability,
        emit_lowering: false,
        emit_geas: evm_geas::binary().is_some(),
        verifier_cfg: VerifierConfig::for_level(VerificationLevel::Fast),
    };

    let artifacts = compile_all_objects(&parsed.module, &backend, &opts)
        .unwrap_or_else(|errs| panic!("{}: object compile failed: {errs:?}", fixture.path()));
    evm_geas::check_artifacts(fixture.path(), &artifacts);

    let mut out = Vec::new();
    let opt_pipeline_suffix = if opt_pipeline == EvmOptPipeline::O0 {
        String::new()
    } else {
        format!(" opt={}", opt_pipeline.as_label())
    };
    let mem_plan_detail_suffix = if emit_mem_plan_detail {
        " mem_plan_detail=true"
    } else {
        ""
    };
    writeln!(
        &mut out,
        "evm.config: stack_reach={stackify_reach_depth} vcode={emit_vcode} bytecode_hex={emit_bytecode_hex} stackify_trace={emit_stackify_trace} evm_trace={emit_evm_trace} emit_observability={emit_observability}{opt_pipeline_suffix}{mem_plan_detail_suffix}",
    )
    .unwrap();
    writeln!(&mut out).unwrap();

    for artifact in &artifacts {
        writeln!(&mut out, "object: {}", artifact.object.0.as_str()).unwrap();
        let mut total_bytes: usize = 0;
        for (name, section) in &artifact.sections {
            let size = section.bytes.len();
            total_bytes += size;
            writeln!(&mut out, "  section {}: {} bytes", name.0.as_str(), size).unwrap();
        }
        writeln!(&mut out, "  total: {total_bytes} bytes").unwrap();
        writeln!(&mut out).unwrap();
    }

    let artifact = artifacts
        .iter()
        .find(|artifact| artifact.object.0.as_str() == "Contract")
        .unwrap_or_else(|| panic!("{}: missing `Contract` object", fixture.path()));

    writeln!(&mut out, "functions:").unwrap();
    if let Some(header) = mem_plan_header {
        writeln!(&mut out, "  mem: {header}").unwrap();
    }
    for stat in &func_stats {
        writeln!(
            &mut out,
            "  {}: ir_blocks={} ir_insts={} vcode_ops={} fixups={} imm_bytes={}",
            stat.name,
            stat.ir_blocks,
            stat.ir_insts,
            stat.vcode_ops,
            stat.vcode_fixups,
            stat.vcode_imm_bytes
        )
        .unwrap();
        writeln!(&mut out, "    mem: {}", stat.mem).unwrap();
    }
    if emit_mem_plan_detail {
        writeln!(&mut out, "\nmem plan detail:").unwrap();
        writeln!(&mut out, "{mem_plan}").unwrap();
    }
    writeln!(&mut out).unwrap();

    if emit_observability && let Some(observability) = artifact.observability() {
        writeln!(&mut out, "--------------- OBSERVABILITY ---------------\n").unwrap();
        writeln!(&mut out, "{}", observability.to_text()).unwrap();
    }

    let init = artifact
        .sections
        .iter()
        .find(|(name, _)| name.0.as_str() == "init")
        .map(|(_, s)| s.bytes.clone());
    let runtime = artifact
        .sections
        .iter()
        .find(|(name, _)| name.0.as_str() == "runtime")
        .map(|(_, s)| s.bytes.clone())
        .unwrap_or_else(|| panic!("{}: missing `runtime` section", fixture.path()));

    let mut deploy_res_dbg: Option<String> = None;
    let mut deploy_trace: Option<String> = None;
    let mut first_call_res_dbg: Option<String> = None;
    let mut first_call_trace: Option<String> = None;

    let mut harness = if let Some(init) = init {
        let (res, trace, harness) = EvmHarness::deploy_with_optional_trace(&init, emit_evm_trace);
        if let Some(trace) = trace {
            deploy_res_dbg = Some(format!("{res:?}"));
            deploy_trace = Some(trace);
        }
        writeln!(&mut out, "evm:").unwrap();
        writeln!(&mut out, "  deploy: {}", summarize_execution_result(&res)).unwrap();
        match res {
            ExecutionResult::Success { .. } => {}
            _ => panic!("{}: deployment failed: {res:?}", fixture.path()),
        }
        harness
    } else {
        writeln!(&mut out, "evm:").unwrap();
        EvmHarness::from_runtime(&runtime)
    };

    if cases.is_empty() {
        writeln!(&mut out, "  <no evm.case directives>").unwrap();
    }

    for (idx, case) in cases.iter().enumerate() {
        let (res, trace) =
            harness.call_with_optional_trace(&case.calldata, emit_evm_trace && idx == 0);
        if let Some(trace) = trace {
            first_call_res_dbg = Some(format!("{res:?}"));
            first_call_trace = Some(trace);
        }
        assert_case(case, &res, fixture.path());
        let tx_gas = initial_tx_gas_for_call(&case.calldata);
        let runtime_gas = execution_gas_used(&res).saturating_sub(tx_gas);
        writeln!(
            &mut out,
            "  case {}: calldata_len={} {} tx_gas={} runtime_gas={}",
            case.name,
            case.calldata.len(),
            summarize_execution_result(&res),
            tx_gas,
            runtime_gas,
        )
        .unwrap();
    }

    if emit_stackify_trace || emit_vcode || emit_bytecode_hex {
        writeln!(&mut out, "\n\n--------------- DEBUG ---------------\n").unwrap();

        out.append(&mut stackify_out);
        out.append(&mut lowered_out);
        if emit_vcode {
            for unit in &synthetic_units {
                write_synthetic_section_unit(unit, &mut out);
                writeln!(&mut out).unwrap();
            }
        }

        if emit_bytecode_hex {
            writeln!(&mut out, "\n\n--------------- BYTECODE ---------------\n").unwrap();
            for (name, section) in &artifact.sections {
                writeln!(&mut out, "// section {}", name.0.as_str()).unwrap();
                let hex = section.bytes.encode_hex::<String>();
                writeln!(&mut out, "0x{hex}\n").unwrap();
            }
        }
    }

    if emit_evm_trace {
        writeln!(&mut out, "\n\n--------------- EVM TRACE ---------------\n").unwrap();
        if let Some(res) = deploy_res_dbg {
            writeln!(&mut out, "\n{res}").unwrap();
        }
        if let Some(trace) = deploy_trace {
            writeln!(&mut out, "\n{trace}").unwrap();
        }
        if let Some(res) = first_call_res_dbg {
            writeln!(&mut out, "\n{res}").unwrap();
        }
        if let Some(trace) = first_call_trace {
            writeln!(&mut out, "\n{trace}").unwrap();
        }
    }

    snap_test!(String::from_utf8(out).unwrap(), fixture.path());
    if let Some(opt_ir_snapshot) = opt_ir_snapshot {
        snap_test!(opt_ir_snapshot, fixture.path(), "opt_ir");
    }
}

fn write_vcode_in_emitted_order<Op: std::fmt::Debug>(
    lowered: &LoweredFunction<Op>,
    out: &mut Vec<u8>,
    ctx: &FuncWriteCtx<'_>,
) {
    lowered
        .vcode
        .write_with_block_order(out, ctx, &lowered.block_order)
        .unwrap();
}

fn write_synthetic_section_unit<Op: fmt::Debug>(unit: &SectionCodeUnit<Op>, out: &mut Vec<u8>) {
    writeln!(out, "// synthetic section unit").unwrap();
    writeln!(out, "{}:", unit.name).unwrap();
    for &block in &unit.block_order {
        let block_insts: Vec<_> = unit.vcode.block_insns(block).collect();
        if block_insts.is_empty() {
            continue;
        }
        writeln!(out, "  block{}:", block.0).unwrap();
        for (idx, insn) in block_insts.iter().copied().enumerate() {
            write!(out, "    {:?}", unit.vcode.insts[insn]).unwrap();
            if let Some((_, bytes)) = unit.vcode.inst_imm_bytes.get(insn) {
                let mut be = [0; 32];
                be[32 - bytes.len()..].copy_from_slice(bytes);
                let imm = IrU256::from_big_endian(&be);
                write!(out, " 0x{imm:x} ({imm})").unwrap();
            } else if let Some((_, fixup)) = unit.vcode.fixups.get(insn)
                && let VCodeFixup::Label(label) = fixup
            {
                match unit.vcode.labels[*label] {
                    Label::Block(BlockId(n)) => write!(out, " block{n}").unwrap(),
                    Label::Insn(target_insn) => {
                        let pos = block_insts
                            .iter()
                            .position(|i| *i == target_insn)
                            .expect("Label::Insn must be in same synthetic block");
                        let offset = pos as i32 - idx as i32;
                        write!(out, " `pc + ({offset})`").unwrap();
                    }
                    Label::Function(func) => write!(out, " {func:?}").unwrap(),
                    Label::SectionCodeUnit(unit) => {
                        write!(out, " {}", section_code_unit_label_name(unit)).unwrap()
                    }
                }
            }
            writeln!(out).unwrap();
        }
    }
}

fn assert_case(case: &EvmCase, res: &ExecutionResult, fixture_path: &str) {
    match (&case.expect, res) {
        (EvmExpect::Return(expected), ExecutionResult::Success { output, .. }) => {
            let Output::Call(actual) = output else {
                panic!(
                    "{fixture_path}: evm.case `{}` expected call return, got {res:?}",
                    case.name
                );
            };

            if actual.as_ref() != expected.as_slice() {
                let expected_hex = hex::encode(expected);
                let actual_hex = hex::encode(actual.as_ref());
                panic!(
                    "{fixture_path}: evm.case `{}` return mismatch: expected 0x{expected_hex}, got 0x{actual_hex} ({res:?})",
                    case.name
                );
            }
        }
        (EvmExpect::Revert(expected), ExecutionResult::Revert { output, .. }) => {
            if output.as_ref() != expected.as_slice() {
                let expected_hex = hex::encode(expected);
                let actual_hex = hex::encode(output.as_ref());
                panic!(
                    "{fixture_path}: evm.case `{}` revert mismatch: expected 0x{expected_hex}, got 0x{actual_hex} ({res:?})",
                    case.name
                );
            }
        }
        _ => {
            panic!(
                "{fixture_path}: evm.case `{}` unexpected result: expected {:?}, got {res:?}",
                case.name, case.expect
            );
        }
    }
}

struct EvmHarness {
    db: revm::InMemoryDB,
    contract: Address,
}

impl EvmHarness {
    fn from_runtime(bytecode: &[u8]) -> Self {
        let mut db = revm::InMemoryDB::default();
        let revm_bytecode = Bytecode::new_raw(Bytes::copy_from_slice(bytecode));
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

        Self { db, contract }
    }

    /// The `Contract` runtime of `source`, compiled under `profile` without
    /// the IR optimization pipeline.
    fn runtime_with_profile(source: &str, profile: LateCleanupProfile) -> Self {
        let parsed = parse_sona(source);
        let backend =
            EvmBackend::new(Evm::new(parsed.module.ctx.triple)).with_late_cleanup_profile(profile);
        let artifact = compile_object(
            &parsed.module,
            &backend,
            "Contract",
            &CompileOptions::default(),
        )
        .expect("contract compiles");
        let runtime = artifact
            .sections
            .iter()
            .find(|(name, _)| name.0 == "runtime")
            .expect("missing runtime section");
        Self::from_runtime(&runtime.1.bytes)
    }

    fn deploy(init_code: &[u8]) -> (ExecutionResult, Self) {
        let mut env = Env::default();
        env.tx.clear();
        env.tx.transact_to = TransactTo::Create;
        env.tx.data = Bytes::copy_from_slice(init_code);

        let (res, db) = Self::run_tx(revm::InMemoryDB::default(), env);
        let deployed = match &res {
            ExecutionResult::Success {
                output: Output::Create(_, Some(addr)),
                ..
            } => *addr,
            _ => panic!("unexpected deployment result: {res:?}"),
        };

        (
            res,
            Self {
                db,
                contract: deployed,
            },
        )
    }

    fn deploy_with_trace(init_code: &[u8]) -> (ExecutionResult, String, Self) {
        let mut env = Env::default();
        env.tx.clear();
        env.tx.transact_to = TransactTo::Create;
        env.tx.data = Bytes::copy_from_slice(init_code);

        let (res, trace, db) = Self::run_tx_with_trace(revm::InMemoryDB::default(), env);
        let deployed = match &res {
            ExecutionResult::Success {
                output: Output::Create(_, Some(addr)),
                ..
            } => *addr,
            _ => panic!("unexpected deployment result: {res:?}"),
        };

        (
            res,
            trace,
            Self {
                db,
                contract: deployed,
            },
        )
    }

    fn deploy_with_optional_trace(
        init_code: &[u8],
        emit_trace: bool,
    ) -> (ExecutionResult, Option<String>, Self) {
        if emit_trace {
            let (res, trace, harness) = Self::deploy_with_trace(init_code);
            (res, Some(trace), harness)
        } else {
            let (res, harness) = Self::deploy(init_code);
            (res, None, harness)
        }
    }

    fn call(&mut self, calldata: &[u8]) -> ExecutionResult {
        let mut env = Env::default();
        env.tx.clear();
        env.tx.transact_to = TransactTo::Call(self.contract);
        env.tx.data = Bytes::copy_from_slice(calldata);

        let db = std::mem::take(&mut self.db);
        let (res, db) = Self::run_tx(db, env);
        self.db = db;
        res
    }

    fn call_with_trace(&mut self, calldata: &[u8]) -> (ExecutionResult, String) {
        let mut env = Env::default();
        env.tx.clear();
        env.tx.transact_to = TransactTo::Call(self.contract);
        env.tx.data = Bytes::copy_from_slice(calldata);

        let db = std::mem::take(&mut self.db);
        let (res, trace, db) = Self::run_tx_with_trace(db, env);
        self.db = db;
        (res, trace)
    }

    fn call_with_optional_trace(
        &mut self,
        calldata: &[u8],
        emit_trace: bool,
    ) -> (ExecutionResult, Option<String>) {
        if emit_trace {
            let (res, trace) = self.call_with_trace(calldata);
            (res, Some(trace))
        } else {
            (self.call(calldata), None)
        }
    }

    /// Runs a deployment of `init_code` with `inspector` attached and returns the inspector.
    fn deploy_with_inspector<I: revm::Inspector<revm::InMemoryDB>>(
        init_code: &[u8],
        inspector: I,
    ) -> (ExecutionResult, I, Self) {
        let mut env = Env::default();
        env.tx.clear();
        env.tx.transact_to = TransactTo::Create;
        env.tx.data = Bytes::copy_from_slice(init_code);

        let (res, inspector, db) =
            Self::run_tx_with_inspector(revm::InMemoryDB::default(), env, inspector);
        let deployed = match &res {
            ExecutionResult::Success {
                output: Output::Create(_, Some(addr)),
                ..
            } => *addr,
            _ => panic!("unexpected deployment result: {res:?}"),
        };

        (
            res,
            inspector,
            Self {
                db,
                contract: deployed,
            },
        )
    }

    /// Runs a call with `inspector` attached and returns the inspector.
    fn call_with_inspector<I: revm::Inspector<revm::InMemoryDB>>(
        &mut self,
        calldata: &[u8],
        inspector: I,
    ) -> (ExecutionResult, I) {
        let mut env = Env::default();
        env.tx.clear();
        env.tx.transact_to = TransactTo::Call(self.contract);
        env.tx.data = Bytes::copy_from_slice(calldata);

        let db = std::mem::take(&mut self.db);
        let (res, inspector, db) = Self::run_tx_with_inspector(db, env, inspector);
        self.db = db;
        (res, inspector)
    }

    /// Osaka's handler, with the `CLZ` opcode (EIP-7939), which revm 18
    /// predates.
    fn osaka_handler<'a, EXT, DB: revm::Database>() -> EvmHandler<'a, EXT, DB> {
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
                .insert(OpCode::CLZ as u8, clz::<Context<EXT, DB>>);
        }

        let mut handler = Handler::mainnet::<OsakaSpec>();
        handler.append_handler_register_plain(register);
        handler
    }

    fn run_tx(mut db: revm::InMemoryDB, env: Env) -> (ExecutionResult, revm::InMemoryDB) {
        struct NoopInspector;
        impl<DB: revm::Database> revm::Inspector<DB> for NoopInspector {}

        let context = Context::new(EvmContext::new_with_env(db, Box::new(env)), NoopInspector);
        let mut evm = revm::Evm::new(context, Self::osaka_handler());

        let res = evm.transact_commit();
        db = std::mem::take(&mut evm.context.evm.inner.db);

        match res {
            Ok(r) => (r, db),
            Err(e) => panic!("evm failure: {e}"),
        }
    }

    fn run_tx_with_inspector<I: revm::Inspector<revm::InMemoryDB>>(
        mut db: revm::InMemoryDB,
        env: Env,
        inspector: I,
    ) -> (ExecutionResult, I, revm::InMemoryDB) {
        let context = Context::new(EvmContext::new_with_env(db, Box::new(env)), inspector);

        let mut evm = revm::Evm::new(context, Self::osaka_handler());
        evm = evm
            .modify()
            .append_handler_register(inspector_handle_register)
            .build();

        let res = evm.transact_commit();
        db = std::mem::take(&mut evm.context.evm.inner.db);
        let inspector = evm.context.external;

        match res {
            Ok(r) => (r, inspector, db),
            Err(e) => panic!("evm failure: {e}"),
        }
    }

    fn run_tx_with_trace(
        mut db: revm::InMemoryDB,
        env: Env,
    ) -> (ExecutionResult, String, revm::InMemoryDB) {
        let context = Context::new(
            EvmContext::new_with_env(db, Box::new(env)),
            TestInspector::new(vec![]),
        );

        let mut evm = revm::Evm::new(context, Self::osaka_handler());
        evm = evm
            .modify()
            .append_handler_register(inspector_handle_register)
            .build();

        let res = evm.transact_commit();
        let trace = String::from_utf8(evm.context.external.w).unwrap();
        db = std::mem::take(&mut evm.context.evm.inner.db);

        match res {
            Ok(r) => (r, trace, db),
            Err(e) => panic!("evm failure: {e}"),
        }
    }
}

struct TestInspector<W: Write> {
    w: W,
}

impl<W: Write> TestInspector<W> {
    fn new(w: W) -> TestInspector<W> {
        Self { w }
    }
}

impl<W: Write, DB: revm::Database> revm::Inspector<DB> for TestInspector<W> {
    fn initialize_interp(&mut self, _interp: &mut Interpreter, _context: &mut EvmContext<DB>) {
        writeln!(
            self.w,
            "{:>6}  {:<17} input (stack grows to the right)",
            "pc", "opcode"
        )
        .unwrap();
    }

    fn step(&mut self, interp: &mut Interpreter, _context: &mut EvmContext<DB>) {
        // xxx tentatively writing input stack; clean up
        let pc = interp.program_counter();

        let op = interp.current_opcode();
        let code = unsafe { std::mem::transmute::<u8, revm::interpreter::OpCode>(op) };

        let stack = interp.stack().data();

        write!(
            self.w,
            "{:>6}  {:0>2}  {:<12}  ",
            pc,
            format!("{op:x}"),
            code.info().name(),
        )
        .unwrap();
        let imm_size = code.info().immediate_size() as usize;
        if imm_size > 0 {
            let imm_bytes = interp.bytecode.slice((pc + 1)..(pc + 1 + imm_size));
            writeln!(self.w, "{}  {}", imm_bytes, fmt_evm_stack(stack)).unwrap();
        } else {
            writeln!(self.w, "{}", fmt_evm_stack(stack)).unwrap();
        }
    }

    fn step_end(&mut self, _interp: &mut Interpreter, _context: &mut EvmContext<DB>) {
        // NOTE: annoying revm behavior: `interp.current_opcode()` now returns the next opcode.
    }
}

fn fmt_evm_stack(stack: &[U256]) -> String {
    const SHOW: usize = 6;

    fn fmt_u256(v: &U256) -> String {
        format!("{v:#x}")
    }

    let len = stack.len();
    if len == 0 {
        return "[]".to_string();
    }

    if len <= SHOW {
        let elems: Vec<String> = stack.iter().map(fmt_u256).collect();
        return format!("[{}]", elems.join(", "));
    }

    let head: Vec<String> = stack.iter().take(2).map(fmt_u256).collect();
    let tail: Vec<String> = stack.iter().skip(len - 3).map(fmt_u256).collect();
    format!("[{}, …, {}] (len={len})", head.join(", "), tail.join(", "))
}

struct FuncStats {
    name: String,
    mem: String,
    ir_blocks: usize,
    ir_insts: usize,
    vcode_ops: usize,
    vcode_fixups: usize,
    vcode_imm_bytes: usize,
}

fn parse_mem_plan_summary(mem_plan: &str) -> (Option<String>, HashMap<String, String>) {
    let mut header: Option<String> = None;
    let mut funcs: HashMap<String, String> = HashMap::new();

    for line in mem_plan.lines() {
        let Some(rest) = line.strip_prefix("evm mem plan: ") else {
            continue;
        };
        if rest.starts_with("global_dyn_base=") {
            header = Some(rest.to_string());
            continue;
        }

        let Some((name, details)) = rest.split_once(' ') else {
            continue;
        };
        funcs.insert(name.to_string(), details.to_string());
    }

    (header, funcs)
}

fn summarize_execution_result(res: &ExecutionResult) -> String {
    match res {
        ExecutionResult::Success {
            reason,
            gas_used,
            gas_refunded,
            logs,
            output,
        } => format!(
            "success reason={reason:?} gas_used={gas_used} gas_refunded={gas_refunded} logs={} output={}",
            logs.len(),
            summarize_output(output),
        ),
        ExecutionResult::Revert { gas_used, output } => {
            format!("revert gas_used={gas_used} output_len={}", output.len())
        }
        ExecutionResult::Halt { reason, gas_used } => {
            format!("halt reason={reason:?} gas_used={gas_used}")
        }
    }
}

fn execution_gas_used(res: &ExecutionResult) -> u64 {
    match res {
        ExecutionResult::Success { gas_used, .. }
        | ExecutionResult::Revert { gas_used, .. }
        | ExecutionResult::Halt { gas_used, .. } => *gas_used,
    }
}

fn initial_tx_gas_for_call(calldata: &[u8]) -> u64 {
    let mut env = Env::default();
    env.tx.clear();
    env.tx.transact_to = TransactTo::Call(Address::ZERO);
    env.tx.data = Bytes::copy_from_slice(calldata);

    revm::handler::mainnet::validate_initial_tx_gas::<OsakaSpec, revm::InMemoryDB>(&env)
        .unwrap_or_else(|err| {
            panic!("failed to compute initial tx gas for evm.case calldata: {err}")
        })
}

fn summarize_output(output: &Output) -> String {
    match output {
        Output::Call(bytes) => format!("call len={}", bytes.len()),
        Output::Create(bytes, addr) => match addr {
            Some(addr) => format!("create len={} addr={addr:?}", bytes.len()),
            None => format!("create len={} addr=<none>", bytes.len()),
        },
    }
}

#[test]
fn promoted_aggregate_fields_preserve_snapshots_of_larger_objects() {
    let source = r#"
target = "evm-ethereum-osaka"
type @Pair = { i256, [i256; 1] };
type @Large = { [i256; 12], @Pair };
func inline(never) private %snapshot(v0.objref<@Large>, v1.objref<i256>) -> @Pair {
block0:
    v2.objref<@Pair> = obj.proj v0 1.i8;
    v3.@Pair = obj.load v2;
    obj.store v1 22.i256;
    return v3;
}
func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    v2.objref<@Large> = obj.alloc @Large;
    v3.objref<i256> = obj.proj v2 1.i8 0.i8;
    v4.objref<[i256; 1]> = obj.proj v2 1.i8 1.i8;
    v5.objref<i256> = obj.index v4 0.i8;
    obj.store v3 v0;
    obj.store v5 v1;
    v6.@Pair = call %snapshot v2 v3;
    v7.i256 = extract_value v6 0.i8;
    v8.[i256; 1] = extract_value v6 1.i8;
    v9.i256 = extract_value v8 0.i8;
    v10.i256 = obj.load v3;
    evm_mstore 0.i256 v7;
    evm_mstore 32.i256 v9;
    evm_mstore 64.i256 v10;
    evm_return 0.i256 96.i256;
}
object @Contract { section runtime { entry %entry; } }
"#;
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2, OptLevel::Os] {
        let module = parse_sona(source).module;
        verify_module_or_panic(&module, &config);
        assert_eq!(ObjectArgPromotion::default().run(&module).promoted_args, 1);
        verify_module_or_panic(&module, &config);
        let mut compiler = Compile::new(module, EvmCompiler::default()).with_opt_level(level);
        verify_module_or_panic(compiler.optimize(), &config);
        let artifacts = compiler.compile().expect("aggregate fields should compile");
        let runtime = artifacts[0]
            .sections
            .iter()
            .find(|(name, _)| name.0 == "runtime")
            .unwrap();
        let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
        for (lhs, rhs) in [
            (IrU256::zero(), IrU256::one()),
            (IrU256::MAX, IrU256::one()),
            (IrU256::one() << 255, IrU256::MAX),
        ] {
            let result = harness.call(&[lhs.to_big_endian(), rhs.to_big_endian()].concat());
            let ExecutionResult::Success {
                output: Output::Call(output),
                ..
            } = result
            else {
                panic!("{level:?}, lhs={lhs}, rhs={rhs}: {result:?}");
            };
            let expected = [lhs, rhs, IrU256::from(22)]
                .into_iter()
                .flat_map(|word| word.to_big_endian())
                .collect::<Vec<_>>();
            assert_eq!(output.as_ref(), expected, "{level:?}");
        }
    }
}

#[test]
fn promoted_view_fields_read_after_branches_and_other_writes() {
    let source = r#"
target = "evm-ethereum-osaka"
type @Pair = { i256, i256 };
func inline(never) private %pick(noalias readonly v0.objref<@Pair>, v1.objref<i256>, v2.i256) -> i256 {
block0:
    obj.store v1 22.i256;
    v3.i1 = eq v2 0.i256;
    br v3 block1 block2;
block1:
    v4.objref<i256> = obj.proj v0 0.i8;
    v5.i256 = obj.load v4;
    return v5;
block2:
    v6.objref<i256> = obj.proj v0 1.i8;
    v7.i256 = obj.load v6;
    v8.i256 = obj.load v1;
    v9.i256 = add v7 v8;
    return v9;
}
func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    v2.i256 = evm_calldata_load 64.i256;
    v3.objref<@Pair> = obj.alloc @Pair;
    v4.objref<i256> = obj.proj v3 0.i8;
    obj.store v4 v0;
    v5.objref<i256> = obj.proj v3 1.i8;
    obj.store v5 v1;
    v6.objref<i256> = obj.alloc i256;
    obj.store v6 11.i256;
    v7.i256 = call %pick v3 v6 v2;
    v8.i256 = obj.load v6;
    evm_mstore 0.i256 v7;
    evm_mstore 32.i256 v8;
    evm_return 0.i256 64.i256;
}
object @Contract { section runtime { entry %entry; } }
"#;
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2, OptLevel::Os] {
        let module = parse_sona(source).module;
        verify_module_or_panic(&module, &config);
        assert_eq!(ObjectArgPromotion::default().run(&module).promoted_args, 1);
        verify_module_or_panic(&module, &config);
        let mut compiler = Compile::new(module, EvmCompiler::default()).with_opt_level(level);
        verify_module_or_panic(compiler.optimize(), &config);
        let artifacts = compiler.compile().expect("view fields should compile");
        let runtime = artifacts[0]
            .sections
            .iter()
            .find(|(name, _)| name.0 == "runtime")
            .unwrap();
        let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
        for (first, second, selector) in [
            (IrU256::from(5), IrU256::from(7), IrU256::zero()),
            (IrU256::from(5), IrU256::from(7), IrU256::one()),
            (IrU256::MAX, IrU256::one() << 255, IrU256::MAX),
        ] {
            let result = harness.call(
                &[
                    first.to_big_endian(),
                    second.to_big_endian(),
                    selector.to_big_endian(),
                ]
                .concat(),
            );
            let ExecutionResult::Success {
                output: Output::Call(output),
                ..
            } = result
            else {
                panic!("{level:?}, selector={selector}: {result:?}");
            };
            let picked = if selector.is_zero() {
                first
            } else {
                second.overflowing_add(IrU256::from(22)).0
            };
            let expected = [picked, IrU256::from(22)]
                .into_iter()
                .flat_map(|word| word.to_big_endian())
                .collect::<Vec<_>>();
            assert_eq!(output.as_ref(), expected, "{level:?}, selector={selector}");
        }
    }
}

#[test]
fn entry_backedges_preserve_first_invocation_branch() {
    let source = r#"
target = "evm-ethereum-osaka"
func inline(never) private %allocate(v0.i1) -> i256 {
block0:
    v1.*i8 = evm_malloc 32.i256;
    v2.i256 = ptr_to_int v1 i256;
    br v0 block0 block1;
block1:
    return v2;
}
func public %entry() {
block0:
    PRELUDE
    v0.i256 = evm_calldata_load 0.i256;
    v1.i1 = trunc v0 i1;
    v2.i256 = call %allocate v1;
    v3.i1 = lt v2 96.i256;
    v4.i256 = zext v3 i256;
    evm_mstore 0.i256 v4;
    evm_return 0.i256 32.i256;
}
object @Contract { section runtime { entry %entry; } }
"#;
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    for indirect in [false, true] {
        for loop_on_true in [false, true] {
            let latch = if indirect { "block2" } else { "block0" };
            let branch = if loop_on_true {
                format!("br v0 {latch} block1;")
            } else {
                format!("br v0 block1 {latch};")
            };
            let mut source = source.replace("br v0 block0 block1;", &branch);
            if indirect {
                source = source.replace(
                    "    return v2;",
                    "    return v2;\nblock2:\n    jump block0;",
                );
            }
            // `evm_msize` keeps the entry from starting the free pointer. With
            // the first prelude the first invocation of `%allocate` finds it
            // at zero and its floor unknown; with the second, a persistent
            // malloc has moved it, and the floor there is known.
            for (level, prelude) in [OptLevel::O0, OptLevel::O1, OptLevel::O2, OptLevel::Os]
                .into_iter()
                .flat_map(|level| {
                    [
                        "v8.i256 = evm_msize;\n    evm_sstore 0.i256 v8;",
                        "v8.i256 = evm_msize;\n    evm_sstore 0.i256 v8;\n    v9.*i8 = evm_malloc 448.i256;\n    v10.i256 = ptr_to_int v9 i256;\n    evm_mstore 0.i256 v10;",
                    ]
                    .map(|prelude| (level, prelude))
                })
            {
                let source = source.replace("PRELUDE", prelude);
                let module = parse_sona(&source).module;
                verify_module_or_panic(&module, &config);
                let mut compiler =
                    Compile::new(module, EvmCompiler::default()).with_opt_level(level);
                verify_module_or_panic(compiler.optimize(), &config);
                let artifacts = compiler.compile().expect("entry loop should compile");
                let runtime = artifacts[0]
                    .sections
                    .iter()
                    .find(|(name, _)| name.0 == "runtime")
                    .unwrap();
                for condition in [false, true] {
                    let harness = EvmHarness::from_runtime(&runtime.1.bytes);
                    let mut env = Env::default();
                    env.tx.clear();
                    env.tx.transact_to = TransactTo::Call(harness.contract);
                    env.tx.gas_limit = 100_000;
                    env.tx.data = IrU256::from(u8::from(condition))
                        .to_big_endian()
                        .to_vec()
                        .into();
                    let (result, _) = EvmHarness::run_tx(harness.db, env);
                    if condition == loop_on_true {
                        assert!(
                            matches!(
                                result,
                                ExecutionResult::Halt {
                                    reason: HaltReason::OutOfGas(_),
                                    ..
                                }
                            ),
                            "{level:?}, indirect={indirect}, loop_on_true={loop_on_true}: {result:?}"
                        );
                    } else {
                        let ExecutionResult::Success {
                            output: Output::Call(output),
                            ..
                        } = result
                        else {
                            panic!(
                                "{level:?}, indirect={indirect}, loop_on_true={loop_on_true}: {result:?}"
                            );
                        };
                        assert_eq!(output.as_ref(), [0; 32]);
                    }
                }
            }
        }
    }
}

/// `v4` takes `v3` on the back edge from `block5`, so the loop returns `v3`: 10 through `block1`,
/// 20 through `block2`. CFG cleanup must not forward the bridge `block3` past that use.
#[test]
fn bridge_phi_used_on_back_edge_runs_at_all_levels() {
    let body = r#"
func public %entry() {
    block0:
        v0.i256 = evm_calldata_load 0.i256;
        v9.i1 = ne v0 0.i256;
        br v9 block1 block2;
    block1:
        evm_sstore 0.i256 1.i256;
        jump block3;
    block2:
        evm_sstore 0.i256 2.i256;
        jump block3;
    block3:
        v3.i256 = phi (10.i256 block1) (20.i256 block2);
        jump block4;
    block4:
        v4.i256 = phi (0.i256 block3) (v3 block5);
        v5.i1 = eq v4 0.i256;
        br v5 block5 block6;
    block5:
        jump block4;
    block6:
        mstore 0.i256 v4 i256;
        evm_return 0.i256 32.i256;
}
"#;
    for (input, expected) in [(1, 10u64), (0, 20)] {
        for (level, result) in word_results_at_all_levels(body, &calldata_words(&[input])) {
            assert_eq!(
                result,
                Ok(IrU256::from(expected)),
                "{level:?}, input={input}"
            );
        }
    }
}

#[test]
fn section_entry_loop_header_keeps_earlier_heap_allocations() {
    // The section entry's first block is a loop header. The first pass keeps
    // its allocation alive through address 0, so a free-pointer store at the
    // top of that block would give the second pass's allocation its address.
    let source = r#"
target = "evm-ethereum-osaka"
func public %entry() {
block0:
    v0.i256 = evm_sload 0.i256;
    v1.*i8 = evm_malloc 32.i256;
    v2.i256 = ptr_to_int v1 i256;
    v3.i1 = eq v0 0.i256;
    br v3 block1 block2;
block1:
    mstore v2 7.i256 i256;
    mstore 0.i256 v2 i256;
    evm_sstore 0.i256 1.i256;
    jump block0;
block2:
    mstore v2 99.i256 i256;
    v4.i256 = mload 0.i256 i256;
    v5.i256 = mload v4 i256;
    mstore 0.i256 v5 i256;
    evm_return 0.i256 32.i256;
}
object @Contract { section runtime { entry %entry; } }
"#;
    for profile in [
        LateCleanupProfile::Off,
        LateCleanupProfile::Speed,
        LateCleanupProfile::Size,
    ] {
        let result = EvmHarness::runtime_with_profile(source, profile).call(&[]);
        let ExecutionResult::Success {
            output: Output::Call(actual),
            ..
        } = result
        else {
            panic!("{profile:?}: {result:?}");
        };
        assert_eq!(
            actual.as_ref(),
            IrU256::from(7).to_big_endian(),
            "{profile:?}"
        );
    }
}

#[test]
fn object_argument_promotion_preserves_repeated_loop_reads() {
    let source = r#"
target = "evm-ethereum-osaka"
type @Pair = { i256, i256 };
func inline(never) private %read_loop(v0.objref<@Pair>, v1.objref<i256>, v2.objref<i1>) -> i256 {
block0:
    jump block1;
block1:
    v3.objref<i256> = obj.proj v0 0.i8;
    v4.i256 = obj.load v3;
    v5.i1 = obj.load v2;
    br v5 block3 block2;
block2:
    obj.store v1 22.i256;
    obj.store v2 1.i1;
    jump block1;
block3:
    return v4;
}
func public %entry() {
block0:
    v0.objref<@Pair> = obj.alloc @Pair;
    v1.objref<i256> = obj.proj v0 0.i8;
    v2.objref<i256> = obj.proj v0 1.i8;
    obj.store v1 11.i256;
    obj.store v2 33.i256;
    v4.objref<i1> = obj.alloc i1;
    obj.store v4 0.i1;
    v3.i256 = call %read_loop v0 v1 v4;
    evm_mstore 0.i256 v3;
    evm_return 0.i256 32.i256;
}
object @Contract { section runtime { entry %entry; } }
"#;
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    for aliased in [true, false] {
        let source = if aliased {
            source.to_owned()
        } else {
            source.replace("call %read_loop v0 v1", "call %read_loop v0 v2")
        };
        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2, OptLevel::Os] {
            let module = parse_sona(&source).module;
            verify_module_or_panic(&module, &config);
            ObjectArgPromotion::default().run(&module);
            verify_module_or_panic(&module, &config);
            let mut compiler = Compile::new(module, EvmCompiler::default()).with_opt_level(level);
            verify_module_or_panic(compiler.optimize(), &config);
            let artifacts = compiler.compile().expect("loop reads should compile");
            let runtime = artifacts[0]
                .sections
                .iter()
                .find(|(name, _)| name.0 == "runtime")
                .unwrap();
            let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
            let result = harness.call(&[]);
            let ExecutionResult::Success {
                output: Output::Call(output),
                ..
            } = result
            else {
                panic!("{level:?}, aliased={aliased}: {result:?}");
            };
            let expected = IrU256::from(if aliased { 22 } else { 11 });
            assert_eq!(
                output.as_ref(),
                expected.to_big_endian(),
                "{level:?}, aliased={aliased}"
            );
        }
    }
}

#[test]
fn promoted_object_arguments_preserve_alias_snapshots_and_reverts() {
    let source = r#"
target = "evm-ethereum-osaka"
type @Pair = { i256, i256 };
func inline(never) private %snapshot(v0.objref<@Pair>, v1.objref<i256>) -> i256 {
block0:
    v2.objref<i256> = obj.proj v0 0.i8;
    v3.i256 = obj.load v2;
    v4.objref<i256> = obj.proj v0 1.i8;
    v5.i256 = obj.load v4;
    v6.i1 = is_zero v5;
    br v6 block1 block2;
block1:
    evm_mstore 0.i256 v3;
    evm_revert 0.i256 32.i256;
block2:
    obj.store v1 22.i256;
    v7.i256 = xor v3 v5;
    evm_sstore 0.i256 v7;
    return v7;
}
func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    v2.objref<@Pair> = obj.alloc @Pair;
    v3.objref<i256> = obj.proj v2 0.i8;
    v4.objref<i256> = obj.proj v2 1.i8;
    obj.store v3 v0;
    obj.store v4 v1;
    v5.objref<i256> = obj.alloc i256;
    obj.store v5 33.i256;
    v6.i256 = call %snapshot v2 v3;
    v7.i256 = obj.load v3;
    v8.i256 = evm_sload 0.i256;
    evm_mstore 0.i256 v6;
    evm_mstore 32.i256 v7;
    evm_mstore 64.i256 v8;
    evm_return 0.i256 96.i256;
}
object @Contract { section runtime { entry %entry; } }
"#;
    let pairs = [
        (IrU256::zero(), IrU256::one()),
        (IrU256::MAX, IrU256::one()),
        (IrU256::one() << 255, IrU256::MAX),
        (IrU256::one(), IrU256::zero()),
        (IrU256::MAX, IrU256::zero()),
    ];
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    for aliased in [true, false] {
        let source = if aliased {
            source.to_owned()
        } else {
            source.replace("call %snapshot v2 v3", "call %snapshot v2 v5")
        };
        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2, OptLevel::Os] {
            let module = parse_sona(&source).module;
            verify_module_or_panic(&module, &config);
            assert_eq!(ObjectArgPromotion::default().run(&module).promoted_args, 1);
            verify_module_or_panic(&module, &config);
            let mut compiler = Compile::new(module, EvmCompiler::default()).with_opt_level(level);
            verify_module_or_panic(compiler.optimize(), &config);
            let artifacts = compiler
                .compile()
                .expect("promoted object args should compile");
            let runtime = artifacts[0]
                .sections
                .iter()
                .find(|(name, _)| name.0 == "runtime")
                .unwrap();
            let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
            for (lhs, rhs) in pairs {
                let result = harness.call(&[lhs.to_big_endian(), rhs.to_big_endian()].concat());
                if rhs.is_zero() {
                    let ExecutionResult::Revert { output, .. } = result else {
                        panic!("{level:?}, aliased={aliased}, lhs={lhs}, rhs={rhs}: {result:?}");
                    };
                    assert_eq!(output.as_ref(), lhs.to_big_endian());
                } else {
                    let ExecutionResult::Success {
                        output: Output::Call(output),
                        ..
                    } = result
                    else {
                        panic!("{level:?}, aliased={aliased}, lhs={lhs}, rhs={rhs}: {result:?}");
                    };
                    let after = if aliased { IrU256::from(22) } else { lhs };
                    let expected = [lhs ^ rhs, after, lhs ^ rhs]
                        .into_iter()
                        .flat_map(|word| word.to_big_endian())
                        .collect::<Vec<_>>();
                    assert_eq!(output.as_ref(), expected, "{level:?}, aliased={aliased}");
                }
            }
        }
    }
}

#[test]
fn promoted_object_arguments_keep_materialized_pointees_alive() {
    let source = r#"
target = "evm-ethereum-osaka"
type @Pair = { i256, i256 };
func inline(never) private %read(v0.objref<@Pair>) -> i256 {
block0:
    v1.objref<i256> = obj.proj v0 0.i8;
    v2.i256 = obj.load v1;
    v3.objref<i256> = obj.proj v0 1.i8;
    v4.i256 = obj.load v3;
    v5.i256 = add v2 32.i256;
    v6.i256 = evm_mload v5;
    v7.i256 = add v6 v4;
    return v7;
}
func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.objref<@Pair> = obj.alloc @Pair;
    v2.objref<i256> = obj.proj v1 0.i8;
    v3.objref<i256> = obj.proj v1 1.i8;
    obj.store v2 0.i256;
    obj.store v3 v0;
    v4.*@Pair = obj.materialize.stack v1;
    v5.i256 = ptr_to_int v4 i256;
    obj.store v2 v5;
    v6.i256 = call %read v1;
    evm_mstore 0.i256 v6;
    evm_return 0.i256 32.i256;
}
object @Contract { section runtime { entry %entry; } }
"#;
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    for promote in [false, true] {
        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2, OptLevel::Os] {
            let module = parse_sona(source).module;
            verify_module_or_panic(&module, &config);
            if promote {
                assert_eq!(ObjectArgPromotion::default().run(&module).promoted_args, 1);
                verify_module_or_panic(&module, &config);
            }
            let mut compiler = Compile::new(module, EvmCompiler::default()).with_opt_level(level);
            verify_module_or_panic(compiler.optimize(), &config);
            let artifacts = compiler
                .compile()
                .expect("materialized object args should compile");
            let runtime = artifacts[0]
                .sections
                .iter()
                .find(|(name, _)| name.0 == "runtime")
                .unwrap();
            let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
            for input in [IrU256::zero(), IrU256::from(17), IrU256::MAX] {
                let result = harness.call(&input.to_big_endian());
                let ExecutionResult::Success {
                    output: Output::Call(output),
                    ..
                } = result
                else {
                    panic!("{level:?}, promote={promote}, input={input}: {result:?}");
                };
                assert_eq!(
                    output.as_ref(),
                    input.overflowing_mul(IrU256::from(2)).0.to_big_endian(),
                    "{level:?}, promote={promote}, input={input}"
                );
            }
        }
    }
}

#[test]
fn memory_planning_at_all_optimization_levels() {
    for (name, source) in [
        (
            "rematerialization",
            include_str!("../test_files/evm/calldata_rematerialization.sntn"),
        ),
        (
            "branch storage",
            include_str!("../test_files/evm/branch_exclusive_unknown_storage.sntn"),
        ),
        (
            "branch spills",
            include_str!("../test_files/evm/branch_exclusive_final_spills.sntn"),
        ),
        (
            "heap across spill loop",
            include_str!("../test_files/evm/heap_live_across_final_spill_loop.sntn"),
        ),
        (
            "black_box addresses",
            include_str!("../test_files/evm/black_box_pointer_provenance.sntn"),
        ),
        (
            "derived frame addresses",
            include_str!("../test_files/evm/dyn_frame_derived_addresses.sntn"),
        ),
    ] {
        assert_evm_cases_at_all_optimization_levels(name, source);
    }
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm_execution",
    glob: "*.sntn"
)]
fn test_evm_execution(fixture: Fixture<&str>) {
    assert_evm_cases_at_all_optimization_levels(fixture.path(), fixture.content());
}

/// Runs each fixture's cases at every optimization level with its
/// `stack_reach`, so that values spill around its fixed-address accesses
/// (`docs/memory.md`, E2).
#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm_fixed_region",
    glob: "*.sntn"
)]
fn test_evm_fixed_region(fixture: Fixture<&str>) {
    let verifier_cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let opts = CompileOptions {
        fixup_policy: PushWidthPolicy::MinimalRelax,
        emit_symtab: false,
        emit_observability: false,
        emit_lowering: false,
        emit_geas: evm_geas::binary().is_some(),
        verifier_cfg: VerifierConfig::for_level(VerificationLevel::Fast),
    };
    for opt_pipeline in [
        EvmOptPipeline::O0,
        EvmOptPipeline::O1,
        EvmOptPipeline::Os,
        EvmOptPipeline::O2,
    ] {
        let name = format!("{} O{}", fixture.path(), opt_pipeline.as_label());
        let mut parsed = parse_sona(fixture.content());
        verify_module_or_panic(&parsed.module, &verifier_cfg);
        let comments = &parsed.debug.module_comments;
        let stack_reach = evm_directives::parse_evm_config(comments)
            .unwrap()
            .stack_reach
            .unwrap_or(16);
        let cases = evm_directives::parse_evm_cases(comments).unwrap();
        assert!(!cases.is_empty(), "{name}: missing evm.case directives");
        run_opt_pipeline(&mut parsed.module, opt_pipeline);
        prune_unreachable_funcs_for_optimized_evm_snapshots(&mut parsed.module, opt_pipeline);
        let backend = evm_test_backend(opt_pipeline, stack_reach);
        let artifacts = compile_all_objects(&parsed.module, &backend, &opts)
            .unwrap_or_else(|errs| panic!("{name}: {errs:?}"));
        evm_geas::check_artifacts(&name, &artifacts);
        let runtime = artifacts[0]
            .sections
            .iter()
            .find(|(name, _)| name.0 == "runtime")
            .unwrap();
        for case in &cases {
            let result = EvmHarness::from_runtime(&runtime.1.bytes).call(&case.calldata);
            assert_case(case, &result, &name);
        }
    }
}

/// Init and runtime code run separately, so each section that shares the free
/// pointer starts it itself: each reads a heap start, not zero, first thing.
#[test]
fn evm_each_section_sharing_the_free_pointer_initializes_it() {
    let source = r#"
target = "evm-ethereum-osaka"

func public %init() {
    block0:
        v0.i256 = evm_mload 64.i256;
        evm_mstore 0.i256 v0;
        evm_return 0.i256 32.i256;
}

func public %entry() {
    block0:
        v0.i256 = evm_mload 64.i256;
        evm_mstore 0.i256 v0;
        evm_return 0.i256 32.i256;
}

object @Contract {
  section init {
    entry %init;
  }
  section runtime {
    entry %entry;
  }
}
"#;
    let opts = CompileOptions {
        fixup_policy: PushWidthPolicy::MinimalRelax,
        emit_symtab: false,
        emit_observability: false,
        emit_lowering: false,
        emit_geas: false,
        verifier_cfg: VerifierConfig::for_level(VerificationLevel::Fast),
    };
    for opt_pipeline in [EvmOptPipeline::O0, EvmOptPipeline::O1] {
        let parsed = parse_sona(source);
        let artifacts =
            compile_all_objects(&parsed.module, &evm_test_backend(opt_pipeline, 16), &opts)
                .unwrap_or_else(|errs| panic!("{errs:?}"));
        for (name, section) in &artifacts[0].sections {
            let ExecutionResult::Success {
                output: Output::Call(output),
                ..
            } = EvmHarness::from_runtime(&section.bytes).call(&[])
            else {
                panic!(
                    "{}: section {} did not return",
                    opt_pipeline.as_label(),
                    name.0
                );
            };
            assert!(
                IrU256::from_big_endian(output.as_ref()) >= IrU256::from(0x60),
                "{}: section {} read free pointer {output}",
                opt_pipeline.as_label(),
                name.0
            );
        }
    }
}

/// Frames store the free pointer only in a section that shares it: a module
/// that declares a fixed limit keeps frames that leave `0x40` alone.
#[test]
fn evm_frames_store_the_free_pointer_only_where_it_is_shared() {
    let opts = CompileOptions {
        fixup_policy: PushWidthPolicy::MinimalRelax,
        emit_symtab: false,
        emit_observability: false,
        emit_lowering: false,
        emit_geas: false,
        verifier_cfg: VerifierConfig::for_level(VerificationLevel::Fast),
    };
    for (header, read, shares) in [
        ("evm_fixed_memory_limit = 0", "", false),
        (
            "",
            "v3.i256 = evm_mload 64.i256;\n    evm_sstore 0.i256 v3;",
            true,
        ),
    ] {
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
{header}

func inline(never) private %rec(v0.i256, v9.i256) -> i256 {{
block0:
    v1.*[i256; 2] = alloca [i256; 2];
    v2.*i256 = gep v1 0.i256 v9;
    mstore v2 v0 i256;
    v3.i1 = is_zero v0;
    br v3 block2 block1;
block1:
    v4.i256 = sub v0 1.i256;
    v5.i256 = call %rec v4 v9;
    jump block2;
block2:
    v6.i256 = mload v2 i256;
    return v6;
}}

func public %entry() {{
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    {read}
    v2.i256 = call %rec v0 v1;
    v4.*i256 = alloca i256;
    mstore v4 v2 i256;
    v5.i256 = ptr_to_int v4 i256;
    evm_return v5 32.i256;
}}

object @Contract {{
  section runtime {{
    entry %entry;
  }}
}}
"#
        );
        for opt_pipeline in [EvmOptPipeline::O0, EvmOptPipeline::O1] {
            let mut parsed = parse_sona(&source);
            run_opt_pipeline(&mut parsed.module, opt_pipeline);
            let artifacts =
                compile_all_objects(&parsed.module, &evm_test_backend(opt_pipeline, 16), &opts)
                    .unwrap_or_else(|errs| panic!("{errs:?}"));
            let code = &artifacts[0].sections[0].bytes;
            // `DUP1 PUSH1 0x40 MSTORE` at frame entry, `SUB PUSH1 0x40 MSTORE`
            // at its exit.
            for sequence in [[0x80, 0x60, 0x40, 0x52], [0x03, 0x60, 0x40, 0x52]] {
                assert_eq!(
                    code.windows(4).any(|window| window == sequence),
                    shares,
                    "{header:?} {}: {sequence:02x?}",
                    opt_pipeline.as_label()
                );
            }
        }
    }
}

fn assert_evm_cases_at_all_optimization_levels(name: &str, source: &str) {
    for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2, OptLevel::Os] {
        let parsed = parse_sona(source);
        let cases = evm_directives::parse_evm_cases(&parsed.debug.module_comments).unwrap();
        assert!(!cases.is_empty(), "{name}: missing evm.case directives");
        let backend = EvmCompiler::default().with_geas(evm_geas::binary().is_some());
        let compiler = Compile::new(parsed.module, backend).with_opt_level(level);
        let artifacts = compiler
            .compile()
            .unwrap_or_else(|errors| panic!("{name} {level:?}: {errors:?}"));
        evm_geas::check_artifacts(&format!("{name} {level:?}"), &artifacts);
        let runtime = artifacts[0]
            .sections
            .iter()
            .find(|(name, _)| name.0 == "runtime")
            .unwrap();
        for case in cases {
            let mut harness = EvmHarness::from_runtime(&runtime.1.bytes);
            let result = harness.call(&case.calldata);
            assert_case(&case, &result, &format!("{name} {level:?}"));
        }
    }
}

#[test]
fn evm_mload_bytes_and_return_code_at_all_levels() {
    let source = r#"
target = "evm-ethereum-osaka"

func public %init() {
    block0:
        v0.i256 = sym_addr &runtime;
        v1.i256 = sym_size &runtime;
        evm_return_code v0 v1;
}

func public %entry() {
    block0:
        v0.i256 = evm_calldata_load 0.i256;
        v1.i256 = evm_calldata_load 32.i256;
        v2.*i256 = alloca i256;
        mstore v2 0x112233445566778899aabbccddeeff00102030405060708090a0b0c0d0e0f001.i256 i256;
        v3.i256 = ptr_to_int v2 i256;
        v4.i1 = eq v0 0.i256;
        br v4 block1 block2;

    block1:
        v10.i256 = evm_mload_bytes v3 0.i256;
        v11.i256 = evm_mload_bytes v3 1.i256;
        v12.i256 = evm_mload_bytes v3 4.i256;
        v13.i256 = evm_mload_bytes v3 32.i256;
        v14.i256 = add v10 v11;
        v15.i256 = add v14 v12;
        v16.i256 = xor v15 v13;
        mstore 0.i256 v16 i256;
        evm_return 0.i256 32.i256;

    block2:
        v20.i1 = eq v0 1.i256;
        br v20 block3 block4;

    block3:
        v21.i256 = evm_mload_bytes v3 v1;
        mstore 0.i256 v21 i256;
        evm_return 0.i256 32.i256;

    block4:
        # Zero-length read with a huge unmapped address must return 0 without reading memory.
        v30.i256 = evm_mload_bytes 0xdeadbeefdeadbeef.i256 v1;
        mstore 0.i256 v30 i256;
        evm_return 0.i256 32.i256;
}

object @Contract {
    section init {
        entry %init;
        embed .runtime as &runtime;
    }
    section runtime {
        entry %entry;
    }
}
"#;
    let word = IrU256::from_str_radix(
        "112233445566778899aabbccddeeff00102030405060708090a0b0c0d0e0f001",
        16,
    )
    .unwrap();
    let expected_const = (IrU256::from(0x11u64) + IrU256::from(0x11223344u64)) ^ word;

    let encode_pair = |a: u64, b: u64| {
        let mut data = Vec::with_capacity(64);
        data.extend_from_slice(&IrU256::from(a).to_big_endian());
        data.extend_from_slice(&IrU256::from(b).to_big_endian());
        data
    };

    for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2, OptLevel::Os] {
        let artifacts = Compile::new(parse_sona(source).module, EvmCompiler::default())
            .with_opt_level(level)
            .compile()
            .unwrap_or_else(|errors| panic!("{level:?}: {errors:?}"));
        let init_bytes = &artifacts[0]
            .sections
            .iter()
            .find(|(name, _)| name.0 == "init")
            .unwrap()
            .1
            .bytes;
        let runtime_bytes = &artifacts[0]
            .sections
            .iter()
            .find(|(name, _)| name.0 == "runtime")
            .unwrap()
            .1
            .bytes;

        // Deploy via `evm_return_code` and verify deployed runtime matches `runtime` section.
        let (deploy_res, mut harness) = EvmHarness::deploy(init_bytes);
        let ExecutionResult::Success {
            output: Output::Create(deployed, _),
            ..
        } = deploy_res
        else {
            panic!("{level:?}: evm_return_code deploy failed: {deploy_res:?}");
        };
        assert_eq!(
            deployed.as_ref(),
            runtime_bytes.as_slice(),
            "{level:?}: evm_return_code deploy"
        );
        for (label, calldata, expected) in [
            ("const", encode_pair(0, 0), expected_const),
            ("dyn_0", encode_pair(1, 0), IrU256::zero()),
            ("dyn_1", encode_pair(1, 1), IrU256::from(0x11u64)),
            ("dyn_4", encode_pair(1, 4), IrU256::from(0x11223344u64)),
            ("dyn_32", encode_pair(1, 32), word),
            ("dyn_zero_huge_addr", encode_pair(2, 0), IrU256::zero()),
        ] {
            let result = harness.call(&calldata);
            let ExecutionResult::Success {
                output: Output::Call(output),
                ..
            } = result
            else {
                panic!("{level:?} {label}: {result:?}");
            };
            assert_eq!(
                output.as_ref(),
                expected.to_big_endian(),
                "{level:?} {label}"
            );
        }
    }
}

/// Runs `entry` of `body` on `calldata` at every optimization level and returns each level's
/// 32-byte result, or its compile or execution failure.
fn word_results_at_all_levels(
    body: &str,
    calldata: &[u8],
) -> Vec<(OptLevel, Result<IrU256, String>)> {
    let source = format!(
        "target = \"evm-ethereum-osaka\"\n{body}\nobject @Contract {{ section runtime {{ entry %entry; }} }}\n"
    );
    [OptLevel::O0, OptLevel::O1, OptLevel::O2, OptLevel::Os]
        .into_iter()
        .map(|level| {
            let compiler = Compile::new(parse_sona(&source).module, EvmCompiler::default())
                .with_opt_level(level);
            let result = compiler
                .compile()
                .map_err(|err| format!("{err:?}"))
                .and_then(|artifacts| {
                    let runtime = artifacts[0]
                        .sections
                        .iter()
                        .find(|(name, _)| name.0 == "runtime")
                        .unwrap();
                    match EvmHarness::from_runtime(&runtime.1.bytes).call(calldata) {
                        ExecutionResult::Success {
                            output: Output::Call(actual),
                            ..
                        } => Ok(IrU256::from_big_endian(&actual)),
                        result => Err(format!("{result:?}")),
                    }
                });
            (level, result)
        })
        .collect()
}

fn calldata_words(words: &[u64]) -> Vec<u8> {
    words
        .iter()
        .flat_map(|&word| IrU256::from(word).to_big_endian())
        .collect()
}

/// `lt (and y 15) (or z 16)` is always true, so `eq` of it with true is true and the result is
/// `x & 255`: `0xff` for `x = 0x1ff`. On machine IR the compare is a word, whose true is 1.
#[test]
fn decided_word_compare_keeps_mask_at_all_levels() {
    let body = r#"
func public %entry() {
    block0:
        v0.i256 = evm_calldata_load 0.i256;
        v1.i256 = evm_calldata_load 32.i256;
        v2.i256 = evm_calldata_load 64.i256;
        v3.i256 = and v0 15.i256;
        v4.i256 = or v1 16.i256;
        v5.i1 = lt v3 v4;
        v6.i1 = eq v5 1.i1;
        v7.i256 = zext v6 i256;
        v8.i256 = mul v7 v2;
        v9.i256 = and v8 255.i256;
        mstore 0.i256 v9 i256;
        evm_return 0.i256 32.i256;
}
"#;
    let results = word_results_at_all_levels(body, &calldata_words(&[0, 0, 0x1ff]));
    for (level, result) in results {
        assert_eq!(result, Ok(IrU256::from(0xffu64)), "{level:?}");
    }
}

/// `not (zext (is_zero (lt a b)))` is never zero, so the branch always takes `block1`, which
/// returns `zext (lt a b) - 1`: `2**256 - 1` for `a = 5, b = 3`. The machine round's GVN must not
/// peel the word `not` and assume `lt a b` is 1 there.
#[test]
fn word_not_branch_keeps_compare_at_all_levels() {
    let body = r#"
func public %entry() {
    block0:
        v0.i256 = evm_calldata_load 0.i256;
        v1.i256 = evm_calldata_load 32.i256;
        v2.i1 = lt v0 v1;
        v3.i1 = is_zero v2;
        v4.i256 = zext v3 i256;
        v5.i256 = not v4;
        v6.i1 = ne v5 0.i256;
        br v6 block1 block2;

    block1:
        v7.i256 = zext v2 i256;
        v8.i256 = sub v7 1.i256;
        mstore 0.i256 v8 i256;
        evm_return 0.i256 32.i256;

    block2:
        mstore 0.i256 7.i256 i256;
        evm_return 0.i256 32.i256;
}
"#;
    let results = word_results_at_all_levels(body, &calldata_words(&[5, 3]));
    for (level, result) in results {
        assert_eq!(result, Ok(IrU256::MAX), "{level:?}");
    }
}

/// `block3` and `block4` both have predecessors `block1` and `block2`, so their phis are equal,
/// and so are the `add`s of them. Each `add` must resolve to a phi in its own block.
#[test]
fn sibling_phi_adds_run_at_all_levels() {
    let body = r#"
func public %entry() {
    block0:
        v0.i256 = evm_calldata_load 0.i256;
        v1.i256 = evm_calldata_load 32.i256;
        v2.i256 = evm_calldata_load 64.i256;
        v3.i256 = evm_calldata_load 96.i256;
        v4.i256 = evm_calldata_load 128.i256;
        v5.i1 = ne v0 0.i256;
        br v5 block1 block2;

    block1:
        v6.i256 = add v3 1.i256;
        mstore 32.i256 v6 i256;
        v7.i1 = ne v1 0.i256;
        br v7 block3 block4;

    block2:
        v8.i256 = add v4 1.i256;
        mstore 32.i256 v8 i256;
        v9.i1 = ne v2 0.i256;
        br v9 block3 block4;

    block3:
        v10.i256 = phi (v3 block1) (v4 block2);
        v11.i256 = add v10 1.i256;
        mstore 0.i256 v11 i256;
        evm_return 0.i256 32.i256;

    block4:
        v12.i256 = phi (v3 block1) (v4 block2);
        v13.i256 = add v12 1.i256;
        mstore 0.i256 v13 i256;
        evm_return 0.i256 32.i256;
}
"#;
    // block0 -> block1 -> block4 returns `v3 + 1`.
    let results = word_results_at_all_levels(body, &calldata_words(&[1, 0, 0, 10, 20]));
    for (level, result) in results {
        assert_eq!(result, Ok(IrU256::from(11u64)), "{level:?}");
    }
}

/// `v8` is `v1 + 1` on both edges into `block3`, where only `v9`, defined after the store of
/// `v8`, has that value. GVN must not replace `v8` with `v9`.
#[test]
fn value_phi_of_later_value_keeps_store_at_all_levels() {
    let body = r#"
func public %entry() {
    block0:
        v0.i256 = evm_calldata_load 0.i256;
        v1.i256 = evm_calldata_load 32.i256;
        v10.i1 = ne v0 0.i256;
        br v10 block1 block2;

    block1:
        v2.i256 = add v1 1.i256;
        v3.i256 = add v2 2.i256;
        jump block3;

    block2:
        v4.i256 = add v1 1.i256;
        v5.i256 = add v4 3.i256;
        jump block3;

    block3:
        v6.i256 = phi (v3 block1) (v5 block2);
        v7.i256 = phi (2.i256 block1) (3.i256 block2);
        v8.i256 = sub v6 v7;
        mstore 0.i256 v8 i256;
        v9.i256 = add v1 1.i256;
        mstore 32.i256 v9 i256;
        evm_return 0.i256 32.i256;
}
"#;
    let results = word_results_at_all_levels(body, &calldata_words(&[1, 41]));
    for (level, result) in results {
        assert_eq!(result, Ok(IrU256::from(42u64)), "{level:?}");
    }
}

/// `signextend 31 5` extends from bit 255, which leaves every word unchanged.
#[test]
fn signextend_from_top_byte_folds_at_all_levels() {
    let body = r#"
func public %entry() {
    block0:
        v0.i256 = evm_signextend 31.i256 5.i256;
        mstore 0.i256 v0 i256;
        evm_return 0.i256 32.i256;
}
"#;
    let results = word_results_at_all_levels(body, &[]);
    for (level, result) in results {
        assert_eq!(result, Ok(IrU256::from(5u64)), "{level:?}");
    }
}

/// No constant-address write here reserves memory, so nothing kept allocations off address 0:
/// the `alloca` landed there and its pointer tested null.
#[test]
fn alloca_pointer_is_not_null_at_all_levels() {
    let body = r#"
func public %entry() {
    block0:
        v0.*i256 = alloca i256;
        v1.i256 = ptr_to_int v0 i256;
        v2.i1 = is_zero v1;
        br v2 block1 block2;

    block1:
        mstore 0.i256 1.i256 i256;
        evm_revert 0.i256 32.i256;

    block2:
        evm_return 0.i256 0.i256;
}
"#;
    let results = word_results_at_all_levels(body, &[]);
    for (level, result) in results {
        assert_eq!(result, Ok(IrU256::zero()), "{level:?}");
    }
}

/// As above, with the `alloca` stored through and returned, so that it stays at every level.
#[test]
fn stored_alloca_pointer_is_not_null_at_all_levels() {
    let body = r#"
func public %entry() {
    block0:
        v0.*i256 = alloca i256;
        v1.i256 = ptr_to_int v0 i256;
        mstore v1 7.i256 i256;
        v2.i1 = is_zero v1;
        br v2 block1 block2;

    block1:
        mstore 0.i256 1.i256 i256;
        evm_revert 0.i256 32.i256;

    block2:
        evm_return v1 32.i256;
}
"#;
    let results = word_results_at_all_levels(body, &[]);
    for (level, result) in results {
        assert_eq!(result, Ok(IrU256::from(7u64)), "{level:?}");
    }
}

/// The sum of a malloc's pointer and `2**256 - 1` carries, since no allocation is at address 0.
/// The malloc is placed at a fixed address, and the carry is decided from it.
#[test]
fn malloc_pointer_plus_max_carries_at_all_levels() {
    let body = r#"
func public %entry() {
    block0:
        v0.*i8 = evm_malloc 32.i256;
        v1.i256 = ptr_to_int v0 i256;
        (v2.i256, v3.i1) = uaddo v1 -1.i256;
        br v3 block2 block1;

    block1:
        mstore 0.i256 1.i256 i256;
        evm_revert 0.i256 32.i256;

    block2:
        evm_return 0.i256 0.i256;
}
"#;
    let results = word_results_at_all_levels(body, &[]);
    for (level, result) in results {
        assert_eq!(result, Ok(IrU256::zero()), "{level:?}");
    }
}

/// As above, with the null test in a callee the pointer is passed to.
#[test]
fn alloca_pointer_passed_to_a_callee_is_not_null_at_all_levels() {
    let body = r#"
func private %is_null(v0.*i256) -> i1 {
    block0:
        v1.i256 = ptr_to_int v0 i256;
        v2.i1 = is_zero v1;
        return v2;
}

func public %entry() {
    block0:
        v0.*i256 = alloca i256;
        v1.i1 = call %is_null v0;
        br v1 block1 block2;

    block1:
        mstore 0.i256 1.i256 i256;
        evm_revert 0.i256 32.i256;

    block2:
        evm_return 0.i256 0.i256;
}
"#;
    let results = word_results_at_all_levels(body, &[]);
    for (level, result) in results {
        assert_eq!(result, Ok(IrU256::zero()), "{level:?}");
    }
}

/// A phi of an `alloca` and the null pointer is null only on the null path.
#[test]
fn phi_of_alloca_and_null_is_null_only_on_null_path_at_all_levels() {
    let body = r#"
func public %entry() {
    block0:
        v0.i256 = evm_calldata_load 0.i256;
        v1.i1 = is_zero v0;
        br v1 block1 block2;

    block1:
        v2.*i256 = alloca i256;
        jump block3;

    block2:
        jump block3;

    block3:
        v3.*i256 = phi (v2 block1) (zero.*i256 block2);
        v4.i256 = ptr_to_int v3 i256;
        v5.i1 = is_zero v4;
        v6.i256 = zext v5 i256;
        mstore 0.i256 v6 i256;
        evm_return 0.i256 32.i256;
}
"#;
    for (word, expected) in [(0, 0u64), (1, 1)] {
        for (level, result) in word_results_at_all_levels(body, &calldata_words(&[word])) {
            assert_eq!(result, Ok(IrU256::from(expected)), "{level:?} {word}");
        }
    }
}

/// A zero-sized `alloca` is placed at the arena base, which is above address 0 too.
#[test]
fn zero_sized_alloca_pointer_is_not_null_at_all_levels() {
    let body = r#"
type @empty = {};

func public %entry() {
    block0:
        v0.*@empty = alloca @empty;
        v1.i256 = ptr_to_int v0 i256;
        v2.i1 = is_zero v1;
        v3.i256 = zext v2 i256;
        mstore 0.i256 v3 i256;
        evm_return 0.i256 32.i256;
}
"#;
    for (level, result) in word_results_at_all_levels(body, &[]) {
        assert_eq!(result, Ok(IrU256::zero()), "{level:?}");
    }
}

/// `entry` loads through a phi of an `alloca`'s address and the word `raw` makes, plus `offset`.
/// With calldata 1 it takes the word's path, whose access lies in the fixed scratch region below
/// the allocations and reads 0; with calldata 0 it reads the `alloca`'s 42.
fn raw_word_or_alloca_address(raw: &str, offset: u64) -> String {
    format!(
        r#"
func public %entry() {{
    block0:
        v0.*i256 = alloca i256;
        mstore v0 42.i256 i256;
        v1.i256 = evm_calldata_load 0.i256;
        v2.i1 = is_zero v1;
        br v2 block1 block2;

    block1:
        v3.i256 = ptr_to_int v0 i256;
        jump block3;

    block2:
        {raw}
        v5.i256 = add v4 {offset}.i256;
        jump block3;

    block3:
        v6.i256 = phi (v3 block1) (v5 block2);
        v7.i256 = mload v6 i256;
        mstore 0.i256 v7 i256;
        evm_return 0.i256 32.i256;
}}
"#
    )
}

/// A zero-length `evm_mload_bytes` and a load of a zeroed allocation are 0, not addresses: the
/// scratch access through them reserves its word, so no allocation lands on it.
#[test]
fn raw_zero_word_access_misses_allocations_at_all_levels() {
    for raw in [
        "v4.i256 = evm_mload_bytes 0.i256 0.i256;",
        "v8.*i256 = alloca i256;\n        memzero v8 32.i256;\n        v4.i256 = mload v8 i256;",
    ] {
        for offset in [0, 32] {
            let body = raw_word_or_alloca_address(raw, offset);
            for (word, expected) in [(0, 42u64), (1, 0)] {
                for (level, result) in word_results_at_all_levels(&body, &calldata_words(&[word])) {
                    assert_eq!(
                        result,
                        Ok(IrU256::from(expected)),
                        "{level:?} {raw} +{offset} calldata {word}"
                    );
                }
            }
        }
    }
}

/// As above, with other words that may name no allocation. Each is 0 here; one read from bytes no
/// write has set is masked to 0, whatever the allocation starts with.
#[test]
fn non_address_word_access_misses_allocations_at_all_levels() {
    let callees = r#"
func private %maybe(v0.*i256, v1.i1) -> *i256 {
    block0:
        br v1 block1 block2;

    block1:
        jump block2;

    block2:
        v2.*i256 = phi (zero.*i256 block0) (v0 block1);
        return v2;
}

func private %widen(v0.i1) -> i256 {
    block0:
        v1.i256 = zext v0 i256;
        return v1;
}

func private %narrow(v0.i256) -> i256 {
    block0:
        v1.i1 = trunc_nuw v0 i1;
        v2.i256 = zext v1 i256;
        return v2;
}

func private %narrow_bitcast(v0.i256) -> i256 {
    block0:
        v1.i1 = bitcast v0 i1;
        v2.i256 = zext v1 i256;
        return v2;
}
"#;
    for raw in [
        // The high byte of a stored pointer.
        "v8.**i256 = alloca *i256;
        mstore v8 v0 *i256;
        v9.i256 = ptr_to_int v8 i256;
        v4.i256 = evm_mload_bytes v9 1.i256;",
        // Code bytes past the end of the code, whole and over all but a stored pointer's high byte.
        "v8.*i256 = alloca i256;
        v9.i256 = evm_code_size;
        evm_code_copy v8 v9 32.i256;
        v4.i256 = mload v8 i256;",
        "v8.**i256 = alloca *i256;
        mstore v8 v0 *i256;
        v9.i256 = ptr_to_int v8 i256;
        v10.i256 = add v9 1.i256;
        v11.i256 = evm_code_size;
        evm_code_copy v10 v11 31.i256;
        v4.i256 = mload v8 i256;",
        // Words widened from `i1`.
        "v4.i256 = call %widen 0.i1;",
        "v4.i256 = call %narrow 0.i256;",
        "v4.i256 = call %narrow_bitcast 0.i256;",
        // Bytes no write has set.
        "v8.*i256 = alloca i256;
        v9.i256 = mload v8 i256;
        v4.i256 = and v9 0.i256;",
        "v8.*[i256; 2] = alloca [i256; 2];
        v9.*i256 = gep v8 0.i256 0.i256;
        v10.i256 = ptr_to_int v0 i256;
        mstore v9 v10 i256;
        v11.*i256 = gep v8 0.i256 1.i256;
        v12.i256 = mload v11 i256;
        v4.i256 = and v12 0.i256;",
        "v8.*[i256; 2] = alloca [i256; 2];
        v9.*i256 = gep v8 0.i256 0.i256;
        v10.i256 = ptr_to_int v0 i256;
        mstore v9 v10 i256;
        v11.*[i256; 2] = alloca [i256; 2];
        evm_mcopy v11 v8 64.i256;
        v12.*i256 = gep v11 0.i256 1.i256;
        v13.i256 = mload v12 i256;
        v4.i256 = and v13 0.i256;",
        // A word straddling two stored pointers.
        "v8.*[i256; 2] = alloca [i256; 2];
        v9.*i256 = gep v8 0.i256 0.i256;
        v10.*i256 = gep v8 0.i256 1.i256;
        v11.i256 = ptr_to_int v0 i256;
        mstore v9 v11 i256;
        mstore v10 v11 i256;
        v12.i256 = ptr_to_int v8 i256;
        v13.i256 = add v12 16.i256;
        v14.i256 = mload v13 i256;
        v4.i256 = and v14 0.i256;",
        // A copy of words straddling stored pointers.
        "v8.*[i256; 2] = alloca [i256; 2];
        v9.*i256 = gep v8 0.i256 0.i256;
        v10.*i256 = gep v8 0.i256 1.i256;
        v11.i256 = ptr_to_int v0 i256;
        mstore v9 v11 i256;
        mstore v10 v11 i256;
        v12.i256 = ptr_to_int v8 i256;
        v13.i256 = add v12 16.i256;
        mstore v13 v11 i256;
        v14.*[i256; 2] = alloca [i256; 2];
        evm_mcopy v14 v8 64.i256;
        v4.i256 = mload v14 i256;",
        // The null pointer as an integer: directly, through memory and from a callee.
        "v4.i256 = ptr_to_int zero.*i256 i256;",
        "v8.**i256 = alloca *i256;
        mstore v8 zero.*i256 *i256;
        v4.i256 = mload v8 i256;",
        "v8.*i256 = call %maybe v0 v2;
        v4.i256 = ptr_to_int v8 i256;",
    ] {
        for offset in [0, 32] {
            let body = format!("{callees}{}", raw_word_or_alloca_address(raw, offset));
            for (word, expected) in [(0, 42u64), (1, 0)] {
                for (level, result) in word_results_at_all_levels(&body, &calldata_words(&[word])) {
                    assert_eq!(
                        result,
                        Ok(IrU256::from(expected)),
                        "{level:?} {raw} +{offset} calldata {word}"
                    );
                }
            }
        }
    }
}

/// As above, with the word loaded in a loop from an `alloca` the loop stores to after the load: the
/// first iteration reads bytes no write has set.
#[test]
fn read_before_write_access_misses_allocations_at_all_levels() {
    for offset in [0, 32] {
        let body = format!(
            r#"
func public %entry() {{
    block0:
        v0.*i256 = alloca i256;
        mstore v0 42.i256 i256;
        v1.i256 = evm_calldata_load 0.i256;
        v2.i1 = is_zero v1;
        v3.i256 = ptr_to_int v0 i256;
        v8.*i256 = alloca i256;
        br v2 block1 block2;

    block1:
        jump block3;

    block2:
        v9.i256 = mload v8 i256;
        v4.i256 = and v9 0.i256;
        mstore v8 v3 i256;
        br v2 block2 block4;

    block4:
        v5.i256 = add v4 {offset}.i256;
        jump block3;

    block3:
        v6.i256 = phi (v3 block1) (v5 block4);
        v7.i256 = mload v6 i256;
        mstore 0.i256 v7 i256;
        evm_return 0.i256 32.i256;
}}
"#
        );
        for (word, expected) in [(0, 42u64), (1, 0)] {
            for (level, result) in word_results_at_all_levels(&body, &calldata_words(&[word])) {
                assert_eq!(
                    result,
                    Ok(IrU256::from(expected)),
                    "{level:?} +{offset} calldata {word}"
                );
            }
        }
    }
}

/// A phi of an `alloca` and the null pointer, converted to an integer: on the null path the access
/// lies in the fixed scratch region, below the allocations, and reads 0.
#[test]
fn null_pointer_phi_access_misses_allocations_at_all_levels() {
    for offset in [0, 32] {
        let body = format!(
            r#"
func public %entry() {{
    block0:
        v0.*[i256; 2] = alloca [i256; 2];
        v8.*i256 = gep v0 0.i256 0.i256;
        v9.*i256 = gep v0 0.i256 1.i256;
        mstore v8 42.i256 i256;
        mstore v9 42.i256 i256;
        v1.i256 = evm_calldata_load 0.i256;
        v2.i1 = is_zero v1;
        br v2 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v3.*[i256; 2] = phi (v0 block1) (zero.*[i256; 2] block2);
        v4.i256 = ptr_to_int v3 i256;
        v5.i256 = add v4 {offset}.i256;
        v6.i256 = mload v5 i256;
        mstore 0.i256 v6 i256;
        evm_return 0.i256 32.i256;
}}
"#
        );
        for (word, expected) in [(0, 42u64), (1, 0)] {
            for (level, result) in word_results_at_all_levels(&body, &calldata_words(&[word])) {
                assert_eq!(
                    result,
                    Ok(IrU256::from(expected)),
                    "{level:?} +{offset} calldata {word}"
                );
            }
        }
    }
}

#[test]
fn evm_byte_table_defers_demanded_bits_across_all_levels() {
    let body = r#"
func public %entry() {
    block0:
        v0.i256 = evm_calldata_load 0.i256;
        v1.i256 = and v0 1.i256;
        v2.i256 = shl 7.i256 v1;
        v3.i256 = or 1.i256 v2;
        evm_mstore8 0.i256 v3;

        v10.i256 = evm_calldata_load 32.i256;
        v11.i256 = and v10 1.i256;
        v12.i256 = shl 7.i256 v11;
        v13.i256 = or 1.i256 v12;
        evm_mstore8 1.i256 v13;

        v20.i256 = evm_calldata_load 64.i256;
        v21.i256 = and v20 1.i256;
        v22.i256 = shl 7.i256 v21;
        v23.i256 = or 1.i256 v22;
        evm_mstore8 2.i256 v23;

        v30.i256 = evm_calldata_load 96.i256;
        v31.i256 = and v30 1.i256;
        v32.i256 = shl 7.i256 v31;
        v33.i256 = or 1.i256 v32;
        evm_mstore8 3.i256 v33;

        evm_return 0.i256 32.i256;
}
"#;
    let expected = IrU256::from(0x8101_8101u64) << 224;
    for (level, result) in word_results_at_all_levels(body, &calldata_words(&[3, 2, 1, 0])) {
        assert_eq!(result, Ok(expected), "{level:?}");
    }
}

#[test]
fn reloaded_pointer_from_fixed_memory_preserves_spill_slots() {
    use std::fmt::Write as _;

    let mut diff = String::from(
        "func inline(never) private %diff(v0.i256, v1.i256) -> i256 {\nblock0:\n\
         v2.i256 = sub v1 v0;\n\
         v3.i256 = add v2 32.i256;\n",
    );
    let n = 20usize;
    for i in 0..n {
        if i == 5 {
            diff.push_str("evm_mstore v2 7.i256;\nevm_mstore v3 9.i256;\n");
        }
        writeln!(
            diff,
            "v{c}.i256 = evm_calldata_load {off}.i256;\n\
             v{x}.i256 = evm_udiv v{c} 1000.i256;",
            c = 10 + 2 * i,
            off = 32 * i,
            x = 11 + 2 * i,
        )
        .unwrap();
    }
    let mut prev = 11usize;
    for i in 1..n {
        let mul = 100 + 2 * i;
        let acc = 101 + 2 * i;
        writeln!(
            diff,
            "v{mul}.i256 = mul v{prev} 3.i256;\n\
             v{acc}.i256 = add v{mul} v{x};",
            x = 11 + 2 * i,
        )
        .unwrap();
        prev = acc;
    }
    writeln!(diff, "return v{prev};\n}}").unwrap();

    let body = format!(
        "{diff}\n\
func public %entry() {{\n\
block0:\n\
    v0.*i8 = evm_malloc 64.i256;\n\
    v1.i256 = ptr_to_int v0 i256;\n\
    evm_mstore 0.i256 v1;\n\
    v2.i256 = evm_mload 0.i256;\n\
    v3.i256 = call %diff v2 v1;\n\
    v4.i256 = call %diff v2 v1;\n\
    v5.i256 = call %diff v2 v1;\n\
    v6.i256 = add v3 v4;\n\
    v7.i256 = sub v6 v5;\n\
    evm_mstore 0.i256 v7;\n\
    evm_return 0.i256 32.i256;\n\
}}\n"
    );

    let words: Vec<u64> = (0..n as u64).map(|i| (i + 1) * 1000).collect();
    let mut expected = 1u64;
    for i in 1..n as u64 {
        expected = expected * 3 + (i + 1);
    }
    assert_eq!(expected, 2_615_088_290);
    for (level, result) in word_results_at_all_levels(&body, &calldata_words(&words)) {
        assert_eq!(result, Ok(IrU256::from(expected)), "{level:?}");
    }
}

/// Loads a length of at most 31 into `v0` and computes `v201` from it and three
/// other calldata words, keeping enough values live that at reach depth 2 `v0`
/// is spilled across the instruction that uses `v201`.
const SPILLED_LENGTH_PRESSURE: &str = r#"
    v100.i256 = evm_calldata_load 0.i256;
    v0.i256 = and v100 31.i256;
    mstore 0.i256 v0 i256;
    mstore 32.i256 v0 i256;
    v101.i256 = evm_calldata_load 32.i256;
    v1.i256 = add v101 1.i256;
    v102.i256 = evm_calldata_load 64.i256;
    v2.i256 = add v102 1.i256;
    v103.i256 = evm_calldata_load 96.i256;
    v3.i256 = add v103 1.i256;
    v203.i256 = add v0 v3;
    v202.i256 = add v203 v2;
    v201.i256 = add v202 v1;"#;

/// The instructions that halt by `halt` with `v0` bytes copied to `addr` from
/// offset `v201` of calldata, or for `evm_return_code`, of the code.
fn payload_halt(halt: &str, addr: &str) -> String {
    match halt {
        "evm_return_code" => "evm_return_code v201 v0;".to_string(),
        _ => format!("evm_calldata_copy {addr} v201 v0;\n    {halt} {addr} v0;"),
    }
}

/// Compiles `funcs` as the runtime of `Contract` at O2 with stackify reach
/// depth `reach`.
fn compile_runtime_at_reach(funcs: &str, reach: u8) -> Result<Vec<u8>, String> {
    let src = format!(
        "target = \"evm-ethereum-osaka\"\n{funcs}\nobject @Contract {{ section runtime {{ entry %entry; }} }}\n"
    );
    let artifact = compile_object(
        &parse_sona(&src).module,
        &evm_test_backend(EvmOptPipeline::O2, reach),
        "Contract",
        &CompileOptions::default(),
    )
    .map_err(|err| format!("{err:?}"))?;
    Ok(artifact.sections.values().next().unwrap().bytes.clone())
}

/// Runs `runtime` on `calldata` and checks that it halts by `halt` with the
/// `len` bytes at `start` of calldata, or of the code for `evm_return_code`,
/// zero past their end.
fn assert_halt_payload(runtime: &[u8], halt: &str, calldata: &[u8], start: usize, len: usize) {
    let source = if halt == "evm_return_code" {
        runtime
    } else {
        calldata
    };
    let expected: Vec<u8> = (start..start + len)
        .map(|idx| source.get(idx).copied().unwrap_or(0))
        .collect();
    let output = match EvmHarness::from_runtime(runtime).call(calldata) {
        ExecutionResult::Success {
            output: Output::Call(output),
            ..
        } if halt != "evm_revert" => output,
        ExecutionResult::Revert { output, .. } if halt == "evm_revert" => output,
        other => panic!("{halt}: unexpected result for len={len}: {other:?}"),
    };
    assert_eq!(output.as_ref(), &expected[..], "{halt} len={len}");
}

/// Runs `runtime`, whose payload starts at `len + w1 + w2 + w3 + 3` as
/// `SPILLED_LENGTH_PRESSURE` computes `v201`, for lengths 0, 1 and 31.
fn assert_pressure_payloads(runtime: &[u8], halt: &str) {
    let pattern: Vec<u8> = (1..=32).collect();
    for len in [0, 1, 31] {
        // The fifth word of calldata, or offset 40 of the code.
        let start = if halt == "evm_return_code" { 40 } else { 128 };
        let mut calldata = calldata_words(&[len, start - len - 3, 0, 0]);
        calldata.extend(&pattern);
        assert_halt_payload(runtime, halt, &calldata, start as usize, len as usize);
    }
}

/// A halt payload at a literal address whose length is spilled: stackify keeps
/// a stack copy of the length for the halt, so it does not reload it from the
/// memory the payload overwrites.
#[test]
fn literal_address_payload_with_spilled_length_runs() {
    for halt in ["evm_return", "evm_revert", "evm_return_code"] {
        let runtime = compile_runtime_at_reach(
            &format!(
                "func public %entry() {{\nblock0:{SPILLED_LENGTH_PRESSURE}\n    {}\n}}",
                payload_halt(halt, "0.i256")
            ),
            2,
        )
        .unwrap_or_else(|err| panic!("{halt}: {err}"));
        assert_pressure_payloads(&runtime, halt);
    }
}

/// The same with a copy to a computed fixed-region address, which machine IR
/// folds to a literal.
#[test]
fn computed_fixed_address_copy_before_halt_runs() {
    for halt in ["evm_return", "evm_revert"] {
        let runtime = compile_runtime_at_reach(
            &format!(
                r#"func public %entry() {{
block0:
    v500.*i256 = alloca i256;
    v502.i256 = ptr_to_int v500 i256;
    v503.i1 = eq v502 23.i256;
    v501.i256 = zext v503 i256;{SPILLED_LENGTH_PRESSURE}
    {}
}}"#,
                payload_halt(halt, "v501")
            ),
            2,
        )
        .unwrap_or_else(|err| panic!("{halt}: {err}"));
        assert_pressure_payloads(&runtime, halt);
    }
}

/// `%payload` loads the length and the second calldata word before a branch
/// and the rest of `loads` words after it, then halts with their sum as the
/// payload offset; `%entry` calls it with the branch condition true. With
/// `folded`, there is no branch.
fn split_block_payload(loads: usize, halt: &str, folded: bool) -> String {
    let (param, branch, stop, arg) = if folded {
        ("", "", "", "")
    } else {
        (
            "v99.i1",
            "    br v99 block1 block2;\nblock1:\n",
            "block2:\n    evm_stop;\n",
            " 1.i1",
        )
    };
    let mut body = String::new();
    for idx in 2..=loads {
        body.push_str(&format!(
            "    v{idx}.i256 = evm_calldata_load {}.i256;\n",
            32 * idx
        ));
    }
    let mut sum = 0;
    for idx in (1..=loads).rev() {
        let acc = 200 + idx;
        let prev = if sum == 0 {
            "v0".to_string()
        } else {
            format!("v{sum}")
        };
        body.push_str(&format!("    v{acc}.i256 = add {prev} v{idx};\n"));
        sum = acc;
    }
    format!(
        r#"func inline(never) private %payload({param}) {{
block0:
    v100.i256 = evm_calldata_load 0.i256;
    v0.i256 = and v100 31.i256;
    v1.i256 = evm_calldata_load 32.i256;
{branch}{body}    {}
{stop}}}
func public %entry() {{
block0:
    call %payload{arg};
    evm_stop;
}}"#,
        payload_halt(halt, "0.i256")
    )
}

/// With the branch folded, the length is spilled across the payload copy; the
/// halt still takes it from the stack.
#[test]
fn split_block_payload_with_spilled_length_runs() {
    let pattern: Vec<u8> = (1..=32).collect();
    for (loads, reach) in [(3, 2), (17, 16)] {
        for halt in ["evm_return", "evm_revert", "evm_return_code"] {
            for folded in [false, true] {
                let runtime =
                    compile_runtime_at_reach(&split_block_payload(loads, halt, folded), reach)
                        .unwrap_or_else(|err| {
                            panic!("{loads} loads, {halt}, folded {folded}: {err}")
                        });
                for len in [0u64, 1, 31] {
                    // `v201` sums the words, so the payload starts at the
                    // second word's value plus `len`: past the words, or at
                    // offset 64 of the code.
                    let start = if halt == "evm_return_code" {
                        64
                    } else {
                        32 * (loads as u64 + 1)
                    };
                    let mut words = vec![0; loads + 1];
                    words[0] = len;
                    words[1] = start - len;
                    let mut calldata = calldata_words(&words);
                    calldata.extend(&pattern);
                    assert_halt_payload(&runtime, halt, &calldata, start as usize, len as usize);
                }
            }
        }
    }
}

/// `v0` is computed, used below 20 later values and spilled at the default
/// reach, and is the length of a code copy the halt returns.
#[test]
fn spilled_code_copy_length_runs() {
    let loads: String = (0..=20)
        .map(|i| {
            let raw = 100 + i;
            let offset = i * 32;
            format!("    v{raw}.i256 = evm_calldata_load {offset}.i32;\n    v{i}.i256 = add v{raw} 1.i256;\n")
        })
        .collect();
    let sums: String = (1..20)
        .rev()
        .map(|i| format!("    v{}.i256 = add v{} v{i};\n", 41 - i, 40 - i))
        .collect();
    let src = format!(
        r#"
target = "evm-ethereum-osaka"
func public %entry() {{
block0:
{loads}    v21.i256 = add v0 v20;
{sums}    evm_code_copy 0.i256 v40 v0;
    evm_return 0.i256 v0;
}}
object @Contract {{ section runtime {{ entry %entry; }} }}
"#
    );
    let artifact = compile_object(
        &parse_sona(&src).module,
        &EvmBackend::new(Evm::new(parse_sona(&src).module.ctx.triple)),
        "Contract",
        &CompileOptions::default(),
    )
    .unwrap();
    let runtime = &artifact.sections.values().next().unwrap().bytes;
    for len in [0usize, 1, 31] {
        // `v0` is the first word plus one, wrapping for a length of 0, and
        // `v40` is `v0` plus the other 20 values, each 1.
        let mut calldata = if len == 0 {
            vec![0xff; 32]
        } else {
            calldata_words(&[len as u64 - 1])
        };
        calldata.extend(calldata_words(&[0; 20]));
        assert_halt_payload(runtime, "evm_return_code", &calldata, len + 20, len);
    }
}

/// A dynamic-length copy followed by `evm_return` of the same range, where
/// the source module sees no halt payload: the copy's address is not a
/// literal there, or a call separates the two. Specializing a callee on an
/// allocation address and removing the call make the pair a payload in
/// machine IR, with the length spilled above the copy's start; the halt takes
/// the length from the stack, so each compiles and runs.
#[test]
fn specialized_copy_before_halt_compiles_and_runs() {
    let cases = [
        (
            "allocation, call removed",
            format!(
                r#"
func inline(never) private %maybe_store(v0.i1) {{
block0:
    br v0 block1 block2;
block1:
    evm_sstore 99.i256 1.i256;
    jump block2;
block2:
    return;
}}
func public %entry() {{
block0:
    v500.*[i256; 4] = alloca [i256; 4];
    v501.i256 = ptr_to_int v500 i256;{SPILLED_LENGTH_PRESSURE}
    evm_calldata_copy v501 v201 v0;
    call %maybe_store 0.i1;
    evm_return v501 v0;
}}"#
            ),
        ),
        (
            "masked pointer parameter",
            format!(
                r#"
func inline(never) private %copy_aligned(v500.*i8) {{
block0:
    v502.i256 = ptr_to_int v500 i256;
    v501.i256 = and v502 -32.i256;{SPILLED_LENGTH_PRESSURE}
    evm_calldata_copy v501 v201 v0;
    evm_return v501 v0;
}}
func public %entry() {{
block0:
    v0.*[i256; 4] = alloca [i256; 4];
    v1.*i8 = bitcast v0 *i8;
    call %copy_aligned v1;
    evm_stop;
}}"#
            ),
        ),
        (
            "address phi under a parameter",
            format!(
                r#"
func inline(never) private %copy_selected(v500.i1) {{
block0:
    v502.*[i256; 4] = alloca [i256; 4];
    v503.*[i256; 4] = alloca [i256; 4];{SPILLED_LENGTH_PRESSURE}
    br v500 block1 block2;
block1:
    v504.i256 = ptr_to_int v502 i256;
    evm_sstore 0.i256 1.i256;
    jump block3;
block2:
    v505.i256 = ptr_to_int v503 i256;
    evm_sstore 1.i256 2.i256;
    jump block3;
block3:
    v501.i256 = phi (v504 block1) (v505 block2);
    evm_calldata_copy v501 v201 v0;
    evm_return v501 v0;
}}
func public %entry() {{
block0:
    call %copy_selected 1.i1;
    evm_stop;
}}"#
            ),
        ),
    ];
    for (name, funcs) in cases {
        let runtime =
            compile_runtime_at_reach(&funcs, 2).unwrap_or_else(|err| panic!("{name}: {err}"));
        assert_pressure_payloads(&runtime, "evm_return");
    }
}
