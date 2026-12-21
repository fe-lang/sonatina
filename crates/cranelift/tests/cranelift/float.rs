use super::{Compile, CraneliftJitBackend, OptLevel, parse_verified_native_module};

#[test]
fn native_float_values_keep_their_bits_across_calls_and_memory() {
    let source = r#"
func public %through_f32(v0.f32) -> f32 {
block0:
    v1.*f32 = alloca f32;
    mstore v1 v0 f32;
    v2.f32 = mload v1 f32;
    return v2;
}


func public %through_f64(v0.f64) -> f64 {
block0:
    v1.*f64 = alloca f64;
    mstore v1 v0 f64;
    v2.f64 = mload v1 f64;
    return v2;
}

func public %negative_zero_f64() -> f64 {
block0:
    return 0x8000000000000000.f64;
}
"#;
    for level in [OptLevel::O0, OptLevel::O2] {
        let artifact = Compile::new(
            parse_verified_native_module(source),
            CraneliftJitBackend::new(),
        )
        .with_opt_level(level)
        .compile()
        .expect("float value transport should compile");
        let f32_roundtrip: unsafe extern "C" fn(f32) -> f32 =
            unsafe { std::mem::transmute(artifact.function_address("through_f32").unwrap()) };
        let f64_roundtrip: unsafe extern "C" fn(f64) -> f64 =
            unsafe { std::mem::transmute(artifact.function_address("through_f64").unwrap()) };
        let negative_zero: unsafe extern "C" fn() -> f64 =
            unsafe { std::mem::transmute(artifact.function_address("negative_zero_f64").unwrap()) };
        for bits in [0u32, 0x8000_0000, 0x3fc0_0000, 0x7fc0_1234] {
            assert_eq!(
                unsafe { f32_roundtrip(f32::from_bits(bits)) }.to_bits(),
                bits
            );
        }
        for bits in [
            0u64,
            0x8000_0000_0000_0000,
            0x3ff8_0000_0000_0000,
            0x7ff8_0000_0000_1234,
        ] {
            assert_eq!(
                unsafe { f64_roundtrip(f64::from_bits(bits)) }.to_bits(),
                bits
            );
        }
        assert_eq!(unsafe { negative_zero() }.to_bits(), 0x8000_0000_0000_0000);
    }
}

#[test]
fn native_float_arithmetic_and_ordered_comparisons() {
    let source = r#"
func public %f32_math(v0.f32, v1.f32) -> f32 {
block0:
    v2.f32 = fadd v0 v1;
    v3.f32 = fmul v2 1.5.f32;
    return v3;
}


func public %f64_math(v0.f64, v1.f64) -> f64 {
block0:
    v2.f64 = fsub v0 v1;
    v3.f64 = fdiv v2 0.5.f64;
    return v3;
}

func public %f64_sqrt(v0.f64) -> f64 {
block0:
    v1.f64 = fsqrt v0;
    return v1;
}

func public %f64_neg(v0.f64) -> f64 {
block0:
    v1.f64 = fneg v0;
    return v1;
}

func public %f64_equal(v0.f64, v1.f64) -> i1 {
block0:
    v2.i1 = feq v0 v1;
    return v2;
}

func public %f64_less(v0.f64, v1.f64) -> i1 {
block0:
    v2.i1 = flt v0 v1;
    return v2;
}

func public %f64_less_equal(v0.f64, v1.f64) -> i1 {
block0:
    v2.i1 = fle v0 v1;
    return v2;
}
"#;
    for level in [OptLevel::O0, OptLevel::O2] {
        let artifact = Compile::new(
            parse_verified_native_module(source),
            CraneliftJitBackend::new(),
        )
        .with_opt_level(level)
        .compile()
        .unwrap();
        let f32_math: unsafe extern "C" fn(f32, f32) -> f32 =
            unsafe { std::mem::transmute(artifact.function_address("f32_math").unwrap()) };
        let f64_math: unsafe extern "C" fn(f64, f64) -> f64 =
            unsafe { std::mem::transmute(artifact.function_address("f64_math").unwrap()) };
        let sqrt: unsafe extern "C" fn(f64) -> f64 =
            unsafe { std::mem::transmute(artifact.function_address("f64_sqrt").unwrap()) };
        let neg: unsafe extern "C" fn(f64) -> f64 =
            unsafe { std::mem::transmute(artifact.function_address("f64_neg").unwrap()) };
        let equal: unsafe extern "C" fn(f64, f64) -> bool =
            unsafe { std::mem::transmute(artifact.function_address("f64_equal").unwrap()) };
        let less: unsafe extern "C" fn(f64, f64) -> bool =
            unsafe { std::mem::transmute(artifact.function_address("f64_less").unwrap()) };
        let less_equal: unsafe extern "C" fn(f64, f64) -> bool =
            unsafe { std::mem::transmute(artifact.function_address("f64_less_equal").unwrap()) };
        assert_eq!(unsafe { f32_math(1.25, 2.5) }, 5.625);
        assert_eq!(unsafe { f64_math(10.0, 2.0) }, 16.0);
        assert_eq!(unsafe { sqrt(9.0) }, 3.0);
        assert_eq!(unsafe { neg(0.0) }.to_bits(), (-0.0f64).to_bits());
        let nan = f64::from_bits(0x7ff8_0000_0000_1234);
        assert!(unsafe { equal(0.0, -0.0) });
        assert!(!unsafe { equal(nan, nan) });
        assert!(unsafe { less(1.0, 2.0) });
        assert!(!unsafe { less(nan, 2.0) });
        assert!(unsafe { less_equal(2.0, 2.0) });
        assert!(!unsafe { less_equal(nan, 2.0) });
    }
}

#[test]
fn native_float_bitcasts_roundtrip_exact_bits() {
    let source = r#"
func public %bits_f32(v0.i32) -> i32 {
block0:
    v1.f32 = bitcast v0 f32;
    v2.i32 = bitcast v1 i32;
    return v2;
}

func public %bits_f64(v0.i64) -> i64 {
block0:
    v1.f64 = bitcast v0 f64;
    v2.i64 = bitcast v1 i64;
    return v2;
}
"#;
    for level in [OptLevel::O0, OptLevel::O2] {
        let artifact = Compile::new(
            parse_verified_native_module(source),
            CraneliftJitBackend::new(),
        )
        .with_opt_level(level)
        .compile()
        .unwrap();
        let bits_f32: unsafe extern "C" fn(u32) -> u32 =
            unsafe { std::mem::transmute(artifact.function_address("bits_f32").unwrap()) };
        let bits_f64: unsafe extern "C" fn(u64) -> u64 =
            unsafe { std::mem::transmute(artifact.function_address("bits_f64").unwrap()) };
        for bits in [0u32, 0x8000_0000, 0x3fc0_0000, 0x7fc0_1234] {
            assert_eq!(unsafe { bits_f32(bits) }, bits);
        }
        for bits in [
            0u64,
            0x8000_0000_0000_0000,
            0x3ff8_0000_0000_0000,
            0x7ff8_0000_0000_1234,
        ] {
            assert_eq!(unsafe { bits_f64(bits) }, bits);
        }
    }
}
