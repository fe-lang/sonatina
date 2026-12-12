use sonatina_parser::parse_module;

#[test]
fn out_of_range_global_initializers_are_rejected() {
    for (ty, literal) in [
        ("i1", "2"),
        ("i8", "256"),
        ("i8", "-129"),
        ("i16", "65536"),
        ("i32", "-2147483649"),
        ("i64", "18446744073709551616"),
    ] {
        let source = format!(
            "target = \"evm-ethereum-osaka\"\n\
             global private const {ty} $VALUE = {literal};"
        );
        let errors = parse_module(&source)
            .err()
            .expect("out-of-range initializer must be rejected");
        assert_eq!(errors.len(), 1, "{ty} {literal}: {errors:?}");
    }
}

#[test]
fn in_range_global_initializers_are_accepted() {
    for (ty, literal) in [
        ("i1", "1"),
        ("i8", "255"),
        ("i8", "-128"),
        ("i16", "-32768"),
        ("i32", "4294967295"),
        ("i64", "-9223372036854775808"),
    ] {
        let source = format!(
            "target = \"evm-ethereum-osaka\"\n\
             global private const {ty} $VALUE = {literal};"
        );
        parse_module(&source).unwrap_or_else(|errors| panic!("{ty} {literal}: {errors:?}"));
    }
}
