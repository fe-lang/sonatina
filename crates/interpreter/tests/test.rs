mod common;

use common::parse_test_cases;
use dir_test::{Fixture, dir_test};
use sonatina_interpreter::Machine;
use sonatina_ir::{Immediate, interpret::EvalValue};
use sonatina_parser::ParsedModule;

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files",
    glob: "*.sntn",
    loader: common::parse_module,
)]
fn test(fixture: Fixture<ParsedModule>) {
    let parsed_module = fixture.into_content();
    let test_cases = match parse_test_cases(&parsed_module) {
        Ok(test_cases) => test_cases,
        Err(e) => panic!("{e}"),
    };

    let mut machine = Machine::new(parsed_module.module);

    let mut errors = Vec::new();
    for case in test_cases {
        if let Err(e) = case.run(&mut machine) {
            errors.push(e);
        }
    }

    if !errors.is_empty() {
        let mut s = String::new();
        let err_num = errors.len();
        for (i, err) in errors.into_iter().enumerate() {
            s.push_str(&err);
            if i != err_num - 1 {
                s.push('\n');
            }
        }
        panic!("{s}");
    }
}

#[test]
fn interpreter_executes_multi_return_calls() {
    let source = r#"
target = "evm-ethereum-london"

func private %pair_add(v0.i8, v1.i8) -> (i8, i1) {
    block0:
        (v2.i8, v3.i1) = uaddo v0 v1;
        return (v2, v3);
}

func public %caller(v0.i8, v1.i8) -> (i8, i1) {
    block0:
        (v2.i8, v3.i1) = call %pair_add v0 v1;
        return (v2, v3);
}
"#;

    let parsed = sonatina_parser::parse_module(source).expect("module should parse");
    let caller = parsed
        .module
        .ctx
        .declared_funcs
        .iter()
        .find_map(|entry| (entry.value().name() == "caller").then(|| *entry.key()))
        .expect("caller should be declared");
    let mut machine = Machine::new(parsed.module);
    let results = machine.run_results(
        caller,
        vec![
            EvalValue::Imm(Immediate::I8(-1)),
            EvalValue::Imm(Immediate::I8(1)),
        ],
    );

    assert_eq!(
        results.as_slice(),
        &[
            EvalValue::Imm(Immediate::I8(0)),
            EvalValue::Imm(Immediate::I1(true))
        ]
    );
}

#[test]
fn interpreter_single_return_calls_continue_execution() {
    let source = r#"
target = "evm-ethereum-london"

func private %add1(v0.i32) -> i32 {
    block0:
        v1.i32 = add v0 1.i32;
        return v1;
}

func public %caller(v0.i32) -> i32 {
    block0:
        v1.i32 = call %add1 v0;
        v2.i32 = mul v1 4.i32;
        return v2;
}
"#;

    let parsed = sonatina_parser::parse_module(source).expect("module should parse");
    let caller = parsed
        .module
        .ctx
        .declared_funcs
        .iter()
        .find_map(|entry| (entry.value().name() == "caller").then(|| *entry.key()))
        .expect("caller should be declared");
    let mut machine = Machine::new(parsed.module);

    assert_eq!(
        machine.run(caller, vec![EvalValue::Imm(Immediate::I32(3))]),
        EvalValue::Imm(Immediate::I32(16))
    );
}

#[test]
fn interpreter_executes_checked_evm_divmod_ops() {
    let source = r#"
target = "evm-ethereum-london"

func public %checked_div(v0.i8, v1.i8) -> (i8, i1) {
    block0:
        (v2.i8, v3.i1) = evm_sdivo v0 v1;
        return (v2, v3);
}

func public %checked_mod(v0.i8, v1.i8) -> (i8, i1) {
    block0:
        (v2.i8, v3.i1) = evm_smodo v0 v1;
        return (v2, v3);
}
"#;

    let parsed = sonatina_parser::parse_module(source).expect("module should parse");
    let checked_div = parsed
        .module
        .ctx
        .declared_funcs
        .iter()
        .find_map(|entry| (entry.value().name() == "checked_div").then(|| *entry.key()))
        .expect("checked_div should be declared");
    let checked_mod = parsed
        .module
        .ctx
        .declared_funcs
        .iter()
        .find_map(|entry| (entry.value().name() == "checked_mod").then(|| *entry.key()))
        .expect("checked_mod should be declared");
    let mut machine = Machine::new(parsed.module);

    assert_eq!(
        machine
            .run_results(
                checked_div,
                vec![
                    EvalValue::Imm(Immediate::I8(i8::MIN)),
                    EvalValue::Imm(Immediate::I8(-1)),
                ],
            )
            .as_slice(),
        &[
            EvalValue::Imm(Immediate::I8(i8::MIN)),
            EvalValue::Imm(Immediate::I1(true)),
        ]
    );
    assert_eq!(
        machine
            .run_results(
                checked_mod,
                vec![
                    EvalValue::Imm(Immediate::I8(5)),
                    EvalValue::Imm(Immediate::I8(0)),
                ],
            )
            .as_slice(),
        &[
            EvalValue::Imm(Immediate::I8(0)),
            EvalValue::Imm(Immediate::I1(true)),
        ]
    );
}

#[test]
#[should_panic(expected = "run called on multi-return function")]
fn interpreter_run_panics_on_multi_return_function() {
    let source = r#"
target = "evm-ethereum-london"

func public %pair() -> (i8, i1) {
    block0:
        return (1.i8, 0.i1);
}
"#;

    let parsed = sonatina_parser::parse_module(source).expect("module should parse");
    let pair = parsed
        .module
        .ctx
        .declared_funcs
        .iter()
        .find_map(|entry| (entry.value().name() == "pair").then(|| *entry.key()))
        .expect("pair should be declared");
    let mut machine = Machine::new(parsed.module);
    let _ = machine.run(pair, vec![]);
}

#[test]
#[should_panic(expected = "the interpreter cannot call %log, which has no body")]
fn interpreter_rejects_calls_to_variadic_externals() {
    let source = r#"
target = "x86_64-unknown-native"

declare external %log(i32, ...) -> i32;

func public %main() -> i32 {
    block0:
        v0.i32 = call %log 1.i32 2.i32 3.i64;
        return v0;
}
"#;

    let parsed = sonatina_parser::parse_module(source).expect("module should parse");
    let main = parsed
        .module
        .ctx
        .declared_funcs
        .iter()
        .find_map(|entry| (entry.value().name() == "main").then(|| *entry.key()))
        .expect("main should be declared");
    let mut machine = Machine::new(parsed.module);
    let _ = machine.run(main, vec![]);
}

#[test]
fn interpreter_executes_float_arithmetic_and_nan_comparison() {
    let source = r#"
target = "x86_64-unknown-native"

func public %arithmetic(v0.f64, v1.f64) -> (f64, f64, f64, f64, f64) {
block0:
    v2.f64 = fadd v0 v1;
    v3.f64 = fsub v0 v1;
    v4.f64 = fmul v0 v1;
    v5.f64 = fdiv v0 v1;
    v6.f64 = fsqrt v0;
    return (v2, v3, v4, v5, v6);
}

func public %ordered(v0.f32, v1.f32) -> (i1, i1, i1) {
block0:
    v2.i1 = feq v0 v1;
    v3.i1 = flt v0 v1;
    v4.i1 = fle v0 v1;
    return (v2, v3, v4);
}
"#;
    let parsed = sonatina_parser::parse_module(source).unwrap();
    let find = |name: &str| {
        parsed
            .module
            .ctx
            .declared_funcs
            .iter()
            .find_map(|entry| (entry.value().name() == name).then(|| *entry.key()))
            .unwrap()
    };
    let arithmetic = find("arithmetic");
    let ordered = find("ordered");
    let mut machine = Machine::new(parsed.module);
    let results = machine.run_results(
        arithmetic,
        vec![
            EvalValue::Imm(Immediate::F64(9.0f64.to_bits())),
            EvalValue::Imm(Immediate::F64(3.0f64.to_bits())),
        ],
    );
    let expected =
        [12.0f64, 6.0, 27.0, 3.0, 3.0].map(|value| EvalValue::Imm(Immediate::F64(value.to_bits())));
    assert_eq!(results.as_slice(), expected);
    let nan = EvalValue::Imm(Immediate::F32(f32::NAN.to_bits()));
    assert_eq!(
        machine
            .run_results(ordered, vec![nan.clone(), nan])
            .as_slice(),
        &[
            EvalValue::Imm(Immediate::I1(false)),
            EvalValue::Imm(Immediate::I1(false)),
            EvalValue::Imm(Immediate::I1(false)),
        ]
    );
}

#[test]
fn interpreter_roundtrips_float_memory_bits() {
    let source = r#"
target = "x86_64-unknown-native"

func public %f32_memory(v0.f32) -> f32 {
block0:
    v1.*f32 = alloca f32;
    mstore v1 v0 f32;
    v2.f32 = mload v1 f32;
    return v2;
}

func public %f64_memory(v0.f64) -> f64 {
block0:
    v1.*f64 = alloca f64;
    mstore v1 v0 f64;
    v2.f64 = mload v1 f64;
    return v2;
}
"#;
    let parsed = sonatina_parser::parse_module(source).unwrap();
    let find = |name: &str| {
        parsed
            .module
            .ctx
            .declared_funcs
            .iter()
            .find_map(|entry| (entry.value().name() == name).then(|| *entry.key()))
            .unwrap()
    };
    let f32_memory = find("f32_memory");
    let f64_memory = find("f64_memory");
    let mut machine = Machine::new(parsed.module);
    for bits in [0x8000_0000u32, 0x7fc0_1234] {
        let value = EvalValue::Imm(Immediate::F32(bits));
        assert_eq!(
            machine
                .run_results(f32_memory, vec![value.clone()])
                .as_slice(),
            &[value]
        );
    }
    for bits in [0x8000_0000_0000_0000u64, 0x7ff8_0000_0000_1234] {
        let value = EvalValue::Imm(Immediate::F64(bits));
        assert_eq!(
            machine
                .run_results(f64_memory, vec![value.clone()])
                .as_slice(),
            &[value]
        );
    }
}

#[test]
fn bitcasts_use_the_target_layout_for_aggregates_and_pointers() {
    let source = r#"
target = "x86_64-unknown-native"
type @Pair = {i16, i16};
func public %bits() -> (i32, i16, i32, i64, f64) {
block0:
    v0.[i8; 4] = bitcast 0x7fc01234.f32 [i8; 4];
    v1.i32 = bitcast v0 i32;
    v2.@Pair = bitcast v0 @Pair;
    v3.i16 = extract_value v2 0.i64;
    v4.[i8; 4] = bitcast 0x80000000.i32 [i8; 4];
    v5.f32 = bitcast v4 f32;
    v6.i32 = bitcast v5 i32;
    v7.*i8 = bitcast -0.0.f64 *i8;
    v8.i64 = ptr_to_int v7 i64;
    v9.f64 = bitcast v7 f64;
    return (v1, v3, v6, v8, v9);
}
"#;
    let module = sonatina_parser::parse_module(source).unwrap().module;
    let bits = module.funcs()[0];
    let mut machine = Machine::new(module);
    let expected = [
        Immediate::I32(0x7fc0_1234),
        Immediate::I16(0x1234),
        Immediate::I32(i32::MIN),
        Immediate::I64(i64::MIN),
        Immediate::F64((-0.0f64).to_bits()),
    ]
    .map(EvalValue::Imm);
    assert_eq!(machine.run_results(bits, vec![]).as_slice(), expected);
}
