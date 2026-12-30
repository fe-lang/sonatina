use ir::{Immediate, global_variable::GvInitializer, ir_writer::ModuleWriter};
use sonatina_parser::parse_module;

#[test]
fn float_global_bits_survive_ir_roundtrip() {
    let source = r#"
target = "x86_64-unknown-native"
type @Floats = { f32, [f64; 2] };
global private const f32 $scalar = -0.0;
global private const f32 $nan = 0x7fc01234;
global private const @Floats $aggregate = {1.5, [2.25, -0.0]};
"#;
    let parsed = parse_module(source).expect("decimal float globals should parse");
    let mut writer = ModuleWriter::new(&parsed.module);
    let dumped = writer.dump_string();
    let reparsed = parse_module(&dumped).expect("raw-bit float globals should reparse");
    let expected_scalar = GvInitializer::Immediate(Immediate::F32((-0.0f32).to_bits()));
    let expected_nan = GvInitializer::Immediate(Immediate::F32(0x7fc0_1234));
    let expected_aggregate = GvInitializer::make_struct(vec![
        GvInitializer::Immediate(Immediate::F32(1.5f32.to_bits())),
        GvInitializer::make_array(vec![
            GvInitializer::Immediate(Immediate::F64(2.25f64.to_bits())),
            GvInitializer::Immediate(Immediate::F64((-0.0f64).to_bits())),
        ]),
    ]);
    reparsed.module.ctx.with_gv_store(|store| {
        assert_eq!(
            store.init_data(store.lookup_gv("scalar").unwrap()),
            Some(&expected_scalar)
        );
        assert_eq!(
            store.init_data(store.lookup_gv("nan").unwrap()),
            Some(&expected_nan)
        );
        assert_eq!(
            store.init_data(store.lookup_gv("aggregate").unwrap()),
            Some(&expected_aggregate)
        );
    });
}

#[test]
fn oversized_raw_float_global_bits_report_an_error() {
    for (ty, literal) in [("f32", "0x100000000"), ("f64", "0x10000000000000000")] {
        let source = format!(
            "target = \"x86_64-unknown-native\"\nglobal private const {ty} $x = {literal};"
        );
        assert!(parse_module(&source).is_err(), "{ty} {literal}");
    }
}
