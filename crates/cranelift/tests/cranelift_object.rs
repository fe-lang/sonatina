#[cfg(feature = "jit")]
use std::{hint::black_box, time::Instant};

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[path = "cranelift/linked.rs"]
mod linked;

use object::{Object, ObjectSection, ObjectSymbol, RelocationFlags};
use sonatina_codegen::{
    Compile,
    backend::{Backend, BackendOptions},
    compile::OptLevel,
};
#[cfg(feature = "jit")]
use sonatina_cranelift::CraneliftJitBackend;
use sonatina_cranelift::{CraneliftError, CraneliftObjectBackend};
use sonatina_ir::{
    Linkage, Signature, Type,
    builder::ModuleBuilder,
    func_cursor::InstInserter,
    inst::control_flow,
    isa::{Isa, native::Native},
    module::ModuleCtx,
};
use sonatina_triple::{Architecture, OperatingSystem, TargetTriple, Vendor};
use sonatina_verifier::{VerificationLevel, VerifierConfig, verify_module};

fn host_architecture() -> Architecture {
    if cfg!(target_arch = "x86_64") {
        Architecture::X86_64
    } else if cfg!(target_arch = "aarch64") {
        Architecture::Aarch64
    } else {
        panic!("Cranelift tests require an x86_64 or aarch64 host")
    }
}

fn native_isa(architecture: Architecture) -> Native {
    Native::new(TargetTriple::new(
        architecture,
        Vendor::Unknown,
        OperatingSystem::Native,
    ))
}

fn return_constant_module(isa: &Native) -> sonatina_ir::Module {
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(isa));
    let function = builder
        .declare_function(Signature::new_single(
            "main",
            Linkage::Public,
            &[],
            Type::I32,
        ))
        .unwrap();
    let mut function_builder = builder.func_builder::<InstInserter>(function);
    let entry = function_builder.append_block();
    function_builder.switch_to_block(entry);
    let value = function_builder.make_imm_value(42i32);
    function_builder.insert_inst_no_result(control_flow::Return::new_single(instructions, value));
    function_builder.seal_all();
    function_builder.finish();
    builder.build()
}

#[cfg(not(feature = "sp1"))]
#[test]
fn sp1_requires_its_explicit_feature() {
    let module = return_constant_module(&Native::new(TargetTriple::SP1));
    let errors = CraneliftObjectBackend::new()
        .compile_module(&module, &BackendOptions::default())
        .unwrap_err();
    assert!(matches!(&errors[0], CraneliftError::UnsupportedTarget(_)));
}

fn wide_division_module(width: usize, op: &str) -> sonatina_ir::Module {
    let triple = native_isa(host_architecture()).triple();
    let source = format!(
        r#"target = "{triple}"
func public %divide(v0.*i{width}, v1.*i{width}, v2.*i{width}) {{
block0:
    v3.i{width} = mload v0 i{width};
    v4.i{width} = mload v1 i{width};
    v5.i{width} = {op} v3 v4;
    mstore v2 v5 i{width};
    return;
}}
"#
    );
    let module = sonatina_parser::parse_module(&source).unwrap().module;
    let report = verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
    assert!(!report.has_errors(), "{report}");
    module
}

#[test]
fn wide_division_stays_within_text_budget() {
    for width in [128, 256] {
        for op in ["udiv", "umod", "sdiv", "smod"] {
            for level in [OptLevel::O0, OptLevel::O2] {
                let artifact = Compile::new(
                    wide_division_module(width, op),
                    CraneliftObjectBackend::new(),
                )
                .with_opt_level(level)
                .compile()
                .unwrap();
                let object = object::File::parse(artifact.as_bytes()).unwrap();
                let text_size: u64 = object
                    .sections()
                    .filter(|section| section.kind() == object::SectionKind::Text)
                    .map(|section| section.size())
                    .sum();
                assert!(
                    text_size > 0 && text_size < 16 * 1024,
                    "i{width} {op} {level:?} emitted {text_size} text bytes"
                );
            }
        }
    }
}

#[test]
fn aggregate_construction_has_linear_code_size_and_executes_large_arrays() {
    for length in [64, 4096] {
        let adds = (0..length)
            .map(|index| format!("v{}.i8 = add v1 {}.i8;\n", index + 2, index % 251))
            .collect::<String>();
        let elems = (0..length)
            .map(|index| format!(" v{}", index + 2))
            .collect::<String>();
        let triple = native_isa(host_architecture()).triple();
        let last = length + 2;
        let source = format!(
            "target = \"{triple}\"\nfunc public %construct(v0.*[i8; {length}], v1.i8) {{\nblock0:\n{adds}v{last}.[i8; {length}] = agg.make [i8; {length}]{elems};\nmstore v0 v{last} [i8; {length}];\nreturn;\n}}"
        );
        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let module = sonatina_parser::parse_module(&source).unwrap().module;
            let report =
                verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
            assert!(!report.has_errors(), "{report}");
            let artifact = Compile::new(
                module.clone_for_funcs(&module.funcs()),
                CraneliftObjectBackend::new(),
            )
            .with_opt_level(level)
            .compile()
            .unwrap();
            let object = object::File::parse(artifact.as_bytes()).unwrap();
            let text_size: u64 = object
                .sections()
                .filter(|section| section.kind() == object::SectionKind::Text)
                .map(|section| section.size())
                .sum();
            assert!(
                text_size > 0 && text_size < length * 64 + 4096,
                "{length}-byte construction at {level:?} emitted {text_size} text bytes"
            );
            #[cfg(feature = "jit")]
            {
                let artifact = Compile::new(module, CraneliftJitBackend::new())
                    .with_opt_level(level)
                    .compile()
                    .unwrap();
                let construct: unsafe extern "C" fn(*mut u8, u8) =
                    unsafe { std::mem::transmute(artifact.function_address("construct").unwrap()) };
                for seed in [0u8, 1, 127, 255] {
                    let mut output = vec![0xa5; length as usize];
                    unsafe { construct(output.as_mut_ptr(), seed) };
                    for (index, byte) in output.into_iter().enumerate() {
                        assert_eq!(byte, seed.wrapping_add((index % 251) as u8));
                    }
                }
            }
        }
    }
}

fn text_size(bytes: &[u8]) -> u64 {
    object::File::parse(bytes)
        .unwrap()
        .sections()
        .filter(|section| section.kind() == object::SectionKind::Text)
        .map(|section| section.size())
        .sum()
}

fn imports(bytes: &[u8], name: &str) -> bool {
    object::File::parse(bytes).unwrap().symbols().any(|symbol| {
        symbol.is_undefined()
            && symbol
                .name()
                .is_ok_and(|symbol| symbol.trim_start_matches('_') == name)
    })
}

#[test]
fn unread_i256_argument_limbs_are_not_loaded() {
    // An i256 argument arrives as a pointer to the caller's storage. Reading
    // one limb of it costs what one load through a pointer does.
    let triple = native_isa(host_architecture()).triple();
    let text_size_of = |func: &str| {
        let module = sonatina_parser::parse_module(&format!("target = \"{triple}\"\n{func}"))
            .unwrap()
            .module;
        let artifact = Compile::new(module, CraneliftObjectBackend::new())
            .with_opt_level(OptLevel::O2)
            .compile()
            .unwrap();
        text_size(artifact.as_bytes())
    };
    let low_limb = text_size_of(
        "func public %low(v0.i256) -> i64 {\nblock0:\n    v1.i64 = trunc v0 i64;\n    return v1;\n}\n",
    );
    let word = text_size_of(
        "func public %word(v0.*i64) -> i64 {\nblock0:\n    v1.i64 = mload v0 i64;\n    return v1;\n}\n",
    );
    assert_eq!(low_limb, word);
}

#[test]
fn lone_limb_carries_take_the_flag() {
    // A limb that adds only the previous limb's carry, or subtracts only its
    // borrow, compiles as if a zero were its other term: the flag continues
    // the chain instead of becoming an addend.
    let triple = native_isa(host_architecture()).triple();
    let text_size_of = |add: &str, sub: &str| {
        let source = format!(
            r#"target = "{triple}"
func public %apply(v0.*[i64; 3], v1.*[i64; 4]) {{
block0:
    v2.[i64; 3] = mload v0 [i64; 3];
    v3.i64 = extract_value v2 0.i256;
    v4.i64 = extract_value v2 1.i256;
    v5.i64 = extract_value v2 2.i256;
    v6.i128 = zext v3 i128;
    v7.i128 = zext v4 i128;
    v8.i128 = zext v5 i128;
    v9.i128 = add v6 v7;
    v10.i128 = shr 64.i128 v9;
    v11.i64 = trunc v10 i64;
    v12.i128 = zext v11 i128;
    {add}
    v14.i64 = trunc v13 i64;
    v15.i128 = shr 64.i128 v13;
    v16.i64 = trunc v15 i64;
    v17.i128 = sub v6 v7;
    v18.i128 = shr 127.i128 v17;
    v19.i64 = trunc v18 i64;
    v20.i128 = zext v19 i128;
    {sub}
    v22.i64 = trunc v21 i64;
    v23.i128 = shr 127.i128 v21;
    v24.i64 = trunc v23 i64;
    v28.[i64; 4] = agg.make [i64; 4] v14 v16 v22 v24;
    mstore v1 v28 [i64; 4];
    return;
}}
"#
        );
        let module = sonatina_parser::parse_module(&source).unwrap().module;
        let artifact = Compile::new(module, CraneliftObjectBackend::new())
            .with_opt_level(OptLevel::O0)
            .compile()
            .unwrap();
        text_size(artifact.as_bytes())
    };
    let alone = text_size_of("v13.i128 = add v8 v12;", "v21.i128 = sub v8 v20;");
    let with_zero = text_size_of(
        "v30.i128 = add v8 0.i128;\n    v13.i128 = add v30 v12;",
        "v31.i128 = sub v8 0.i128;\n    v21.i128 = sub v31 v20;",
    );
    assert_eq!(alone, with_zero);
}

#[test]
fn readonly_argument_fields_load_at_their_uses() {
    // Fields of a `noalias` `readonly` object argument loaded before a call
    // and stored after it load after it: nothing changes the object, so
    // they need no registers or spill slots across the call.
    let triple = native_isa(host_architecture()).triple();
    let text_size_of = |marks: &str| {
        let source = format!(
            r#"target = "{triple}"
type @Fields = {{i64, i64, i64, i64, i64, i64, i64, i64}};
declare external %clobber();
func inline(never) private %copy({marks} v0.objref<@Fields>, noalias nocapture v1.objref<@Fields>) {{
block0:
    v2.objref<i64> = obj.proj v0 0.i256;
    v3.i64 = obj.load v2;
    v5.objref<i64> = obj.proj v0 1.i256;
    v6.i64 = obj.load v5;
    v8.objref<i64> = obj.proj v0 2.i256;
    v9.i64 = obj.load v8;
    v11.objref<i64> = obj.proj v0 3.i256;
    v12.i64 = obj.load v11;
    v14.objref<i64> = obj.proj v0 4.i256;
    v15.i64 = obj.load v14;
    v17.objref<i64> = obj.proj v0 5.i256;
    v18.i64 = obj.load v17;
    v20.objref<i64> = obj.proj v0 6.i256;
    v21.i64 = obj.load v20;
    v23.objref<i64> = obj.proj v0 7.i256;
    v24.i64 = obj.load v23;
    call %clobber;
    v4.objref<i64> = obj.proj v1 0.i256;
    obj.store v4 v3;
    v7.objref<i64> = obj.proj v1 1.i256;
    obj.store v7 v6;
    v10.objref<i64> = obj.proj v1 2.i256;
    obj.store v10 v9;
    v13.objref<i64> = obj.proj v1 3.i256;
    obj.store v13 v12;
    v16.objref<i64> = obj.proj v1 4.i256;
    obj.store v16 v15;
    v19.objref<i64> = obj.proj v1 5.i256;
    obj.store v19 v18;
    v22.objref<i64> = obj.proj v1 6.i256;
    obj.store v22 v21;
    v25.objref<i64> = obj.proj v1 7.i256;
    obj.store v25 v24;
    return;
}}
func public %entry() -> i64 {{
block0:
    v0.objref<@Fields> = obj.alloc @Fields;
    v1.objref<@Fields> = obj.alloc @Fields;
    v2.objref<i64> = obj.proj v0 0.i256;
    obj.store v2 1.i64;
    v4.objref<i64> = obj.proj v0 1.i256;
    obj.store v4 2.i64;
    v6.objref<i64> = obj.proj v0 2.i256;
    obj.store v6 3.i64;
    v8.objref<i64> = obj.proj v0 3.i256;
    obj.store v8 4.i64;
    v10.objref<i64> = obj.proj v0 4.i256;
    obj.store v10 5.i64;
    v12.objref<i64> = obj.proj v0 5.i256;
    obj.store v12 6.i64;
    v14.objref<i64> = obj.proj v0 6.i256;
    obj.store v14 7.i64;
    v16.objref<i64> = obj.proj v0 7.i256;
    obj.store v16 8.i64;
    call %copy v0 v1;
    v20.objref<i64> = obj.proj v1 7.i256;
    v21.i64 = obj.load v20;
    return v21;
}}
"#
        );
        let module = sonatina_parser::parse_module(&source).unwrap().module;
        let artifact = Compile::new(module, CraneliftObjectBackend::new())
            .with_opt_level(OptLevel::O2)
            .compile()
            .unwrap();
        text_size(artifact.as_bytes())
    };
    let readonly = text_size_of("noalias nocapture readonly");
    let writable = text_size_of("noalias nocapture");
    assert!(readonly < writable, "{readonly} >= {writable}");
}

#[test]
fn large_aggregate_copies_have_constant_code_size() {
    // Snapshot loads, chain-head copies, return buffers, stores and zero
    // fills of every length share one bounded code size.
    for length in [8, 4096] {
        let triple = native_isa(host_architecture()).triple();
        let source = format!(
            r#"target = "{triple}"
type @Pair = {{[i64; {length}], [i64; {length}]}};
func inline(never) private %update(v0.[i64; {length}], v1.i64) -> [i64; {length}] {{
block0:
    v2.[i64; {length}] = insert_value v0 1.i64 v1;
    return v2;
}}
func public %copy(v0.*[i64; {length}], v1.*[i64; {length}], v2.*@Pair) {{
block0:
    v3.[i64; {length}] = mload v0 [i64; {length}];
    mstore v0 zero.[i64; {length}] [i64; {length}];
    v4.[i64; {length}] = call %update v3 99.i64;
    mstore v1 v4 [i64; {length}];
    v5.@Pair = agg.make @Pair v3 zero.[i64; {length}];
    mstore v2 v5 @Pair;
    return;
}}
"#
        );
        let module = sonatina_parser::parse_module(&source).unwrap().module;
        let report = verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        assert!(!report.has_errors(), "{report}");
        for level in [OptLevel::O0, OptLevel::O2] {
            let artifact = Compile::new(
                module.clone_for_funcs(&module.funcs()),
                CraneliftObjectBackend::new(),
            )
            .with_opt_level(level)
            .compile()
            .unwrap();
            let bytes = artifact.as_bytes();
            let text_size = text_size(bytes);
            assert!(
                text_size > 0 && text_size < 4096,
                "[i64; {length}] copies at {level:?} emitted {text_size} text bytes"
            );
            // 64-byte arrays and 128-byte pairs stay inline; 32 KiB ones call libc.
            assert_eq!(imports(bytes, "memcpy"), length > 16, "{length} {level:?}");
            assert_eq!(imports(bytes, "memset"), length > 16, "{length} {level:?}");
            #[cfg(feature = "jit")]
            {
                let artifact = Compile::new(
                    module.clone_for_funcs(&module.funcs()),
                    CraneliftJitBackend::new(),
                )
                .with_opt_level(level)
                .compile()
                .unwrap();
                let copy: unsafe extern "C" fn(*mut i64, *mut i64, *mut i64) =
                    unsafe { std::mem::transmute(artifact.function_address("copy").unwrap()) };
                let length = length as usize;
                let original: Vec<i64> = (0..length as i64).map(|i| i * 3 - 7).collect();
                let mut source = original.clone();
                let mut updated = vec![-1; length];
                let mut pair = vec![-1; length * 2];
                unsafe { copy(source.as_mut_ptr(), updated.as_mut_ptr(), pair.as_mut_ptr()) };
                assert!(source.iter().all(|&word| word == 0), "{level:?}");
                let mut expected = original.clone();
                expected[1] = 99;
                assert_eq!(updated, expected, "{level:?}");
                assert_eq!(pair[..length], original[..], "{level:?}");
                assert!(pair[length..].iter().all(|&word| word == 0), "{level:?}");
            }
        }
    }
}

#[test]
fn exported_malloc_definitions_cannot_receive_dynamic_allocations() {
    let triple = native_isa(host_architecture()).triple();
    let source = format!(
        r#"target = "{triple}"
func public %malloc(v0.i64) -> *i8 {{
block0:
    v1.*i8 = int_to_ptr 16.i64 *i8;
    return v1;
}}
func public %allocate(v0.i64) -> *i8 {{
block0:
    v1.*i8 = mem.alloc_dynamic v0;
    return v1;
}}
"#
    );
    let module = sonatina_parser::parse_module(&source).unwrap().module;
    let errors = CraneliftObjectBackend::new()
        .compile_module(&module, &BackendOptions::default())
        .unwrap_err();
    assert!(
        errors.iter().any(|error| error
            .to_string()
            .contains("requires the host malloc symbol")),
        "{errors:?}"
    );
}

#[test]
fn memory_copies_call_memmove_only_beyond_the_inline_limit() {
    let triple = native_isa(host_architecture()).triple();
    for (len, calls) in [("128.i64", false), ("129.i64", true), ("v2", true)] {
        let source = format!(
            r#"target = "{triple}"
func public %copy(v0.*i8, v1.*i8, v2.i64) {{
block0:
    memcopy v0 v1 {len};
    return;
}}
"#
        );
        let module = sonatina_parser::parse_module(&source).unwrap().module;
        let report = verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        assert!(!report.has_errors(), "{report}");
        for level in [OptLevel::O0, OptLevel::O2] {
            let artifact = Compile::new(
                module.clone_for_funcs(&module.funcs()),
                CraneliftObjectBackend::new(),
            )
            .with_opt_level(level)
            .compile()
            .unwrap();
            assert_eq!(
                imports(artifact.as_bytes(), "memmove"),
                calls,
                "{len} at {level:?}"
            );
        }
    }
}

#[test]
fn loads_pass_other_loads_to_their_uses() {
    // `%mix` sums `a[i] ^ b[i]`. Loading every word of `a`, then every word of
    // `b`, compiles to no more code than loading each pair together: no load
    // traps, so each load moves past the later loads to its `xor`, and the
    // words are not all live at once.
    let triple = native_isa(host_architecture()).triple();
    let words = 24;
    let load = |array: usize, i: usize| {
        let address = 10 + 6 * i + 2 * array;
        format!(
            "    v{address}.*i64 = gep v{array} {i}.i64;\n    v{}.i64 = mload v{address} i64;\n",
            address + 1
        )
    };
    let mix = |i: usize| {
        let sum = if i == 0 { 2 } else { 9 + 6 * i };
        format!(
            "    v{}.i64 = xor v{} v{};\n    v{}.i64 = add v{sum} v{};\n",
            14 + 6 * i,
            11 + 6 * i,
            13 + 6 * i,
            15 + 6 * i,
            14 + 6 * i
        )
    };
    let paired: String = (0..words)
        .map(|i| load(0, i) + &load(1, i) + &mix(i))
        .collect();
    let grouped: String = (0..words)
        .map(|i| load(0, i))
        .chain((0..words).map(|i| load(1, i)))
        .chain((0..words).map(mix))
        .collect();
    let sizes = [paired, grouped].map(|body| {
        let source = format!(
            "target = \"{triple}\"\nfunc public %mix(v0.*i64, v1.*i64, v2.i64) -> i64 {{\nblock0:\n{body}    return v{};\n}}\n",
            9 + 6 * words
        );
        let module = sonatina_parser::parse_module(&source).unwrap().module;
        let report = verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        assert!(!report.has_errors(), "{report}");
        #[cfg(feature = "jit")]
        {
            let artifact = Compile::new(
                module.clone_for_funcs(&module.funcs()),
                CraneliftJitBackend::new(),
            )
            .with_opt_level(OptLevel::O2)
            .compile()
            .unwrap();
            let mix: unsafe extern "C" fn(*const i64, *const i64, i64) -> i64 =
                unsafe { std::mem::transmute(artifact.function_address("mix").unwrap()) };
            let a: Vec<i64> = (0..words as i64).map(|i| i * 0x0101_0101 - 3).collect();
            let b: Vec<i64> = (0..words as i64).map(|i| i.wrapping_mul(-0x7531)).collect();
            let expected = a
                .iter()
                .zip(&b)
                .fold(5i64, |sum, (a, b)| sum.wrapping_add(a ^ b));
            assert_eq!(unsafe { mix(a.as_ptr(), b.as_ptr(), 5) }, expected);
        }
        let artifact = Compile::new(module, CraneliftObjectBackend::new())
            .with_opt_level(OptLevel::O2)
            .compile()
            .unwrap();
        text_size(artifact.as_bytes())
    });
    assert!(
        sizes[1] <= sizes[0],
        "loading the words in groups took {} text bytes, in pairs {}",
        sizes[1],
        sizes[0]
    );
}

#[test]
fn agg_make_zeroes_only_unwritten_bytes() {
    // An `agg.make` that writes both halves needs no zero fill, and one with
    // a `zero` half zeroes it, past the inline limit. Padding is not written.
    let triple = native_isa(host_architecture()).triple();
    let cases = [
        ("v4.@T = agg.make @T v2 v2;", false),
        ("v4.@T = agg.make @T zero.[i64; 64] v2;", true),
    ];
    for (make, zero_fill) in cases {
        let source = format!(
            r#"target = "{triple}"
type @T = {{[i64; 64], [i64; 64]}};
type @Padded = {{i8, [i64; 32]}};
func public %build(v0.*[i64; 64], v1.*@T) {{
block0:
    v2.[i64; 64] = mload v0 [i64; 64];
    {make}
    mstore v1 v4 @T;
    return;
}}
func public %pad(v0.*[i64; 32], v1.i8, v2.*@Padded) {{
block0:
    v3.[i64; 32] = mload v0 [i64; 32];
    v5.@Padded = agg.make @Padded v1 v3;
    mstore v2 v5 @Padded;
    return;
}}
"#
        );
        let module = sonatina_parser::parse_module(&source).unwrap().module;
        let report = verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        assert!(!report.has_errors(), "{report}");
        let artifact = CraneliftObjectBackend::new()
            .compile_module(
                &module,
                &BackendOptions {
                    opt_level: OptLevel::O2,
                },
            )
            .unwrap();
        assert_eq!(imports(artifact.as_bytes(), "memset"), zero_fill, "{make}");
        #[cfg(feature = "jit")]
        {
            let artifact = CraneliftJitBackend::new()
                .compile_module(
                    &module,
                    &BackendOptions {
                        opt_level: OptLevel::O2,
                    },
                )
                .unwrap();
            let build: unsafe extern "C" fn(*const i64, *mut i64) =
                unsafe { std::mem::transmute(artifact.function_address("build").unwrap()) };
            let pad: unsafe extern "C" fn(*const i64, u8, *mut u8) =
                unsafe { std::mem::transmute(artifact.function_address("pad").unwrap()) };
            let input: Vec<i64> = (1..=64).collect();
            let mut output = vec![-1; 128];
            unsafe { build(input.as_ptr(), output.as_mut_ptr()) };
            let first: &[i64] = if zero_fill { &[0; 64] } else { &input };
            assert_eq!(output[..64], first[..], "{make}");
            assert_eq!(output[64..], input[..], "{make}");
            let mut padded = vec![0xa5u8; 8 + 256];
            unsafe { pad(input.as_ptr(), 7, padded.as_mut_ptr()) };
            assert_eq!(padded[0], 7);
            assert_eq!(padded[8..16], 1i64.to_le_bytes());
        }
    }
}

/// The number of references in text sections to symbol `name`. COFF reaches
/// an import through a `.refptr.` stub, and an aarch64 GOT load takes a page
/// relocation and a page-offset one, of which only the page one counts.
fn references(bytes: &[u8], name: &str) -> usize {
    reference_offsets(bytes, name).len()
}

/// The text offsets of the relocations against `name`.
fn reference_offsets(bytes: &[u8], name: &str) -> Vec<u64> {
    let object = object::File::parse(bytes).unwrap();
    let aarch64 = object.architecture() == object::Architecture::Aarch64;
    object
        .sections()
        .filter(|section| section.kind() == object::SectionKind::Text)
        .flat_map(|section| section.relocations())
        .filter(|(_, relocation)| {
            !aarch64
                || !matches!(
                    relocation.flags(),
                    RelocationFlags::MachO {
                        r_type: object::macho::ARM64_RELOC_GOT_LOAD_PAGEOFF12,
                        ..
                    } | RelocationFlags::Elf {
                        r_type: object::elf::R_AARCH64_LD64_GOT_LO12_NC
                    }
                )
        })
        .filter(|(_, relocation)| match relocation.target() {
            object::RelocationTarget::Symbol(index) => object
                .symbol_by_index(index)
                .and_then(|symbol| symbol.name())
                .is_ok_and(|symbol| {
                    let symbol = symbol.strip_prefix(".refptr.").unwrap_or(symbol);
                    symbol.trim_start_matches('_') == name
                }),
            _ => false,
        })
        .map(|(offset, _)| offset)
        .collect()
}

#[test]
fn aggregates_skip_temporary_copies() {
    // Each case's only memcpy calls are the copies its result needs: paths
    // build results in the return buffer, and a single-use load copies
    // straight from memory into its consumer.
    let cases = [
        (
            "func private %pair(v0.i1, v1.[i64; 32], v2.[i64; 32]) -> @Pair {
block0:
    br v0 block1 block2;
block1:
    v4.@Pair = agg.make @Pair v1 v2;
    return v4;
block2:
    v6.@Pair = agg.make @Pair v2 v1;
    return v6;
}",
            4,
        ),
        (
            "func private %load(v0.*[i64; 32]) -> [i64; 32] {
block0:
    v1.[i64; 32] = mload v0 [i64; 32];
    return v1;
}",
            1,
        ),
        (
            "func private %wrap(v0.*[i64; 32], v1.*@Pair) {
block0:
    v2.[i64; 32] = mload v0 [i64; 32];
    v3.@Pair = agg.make @Pair zero.[i64; 32] v2;
    mstore v1 v3 @Pair;
    return;
}",
            2,
        ),
        (
            "func private %update(v0.*@Pair, v1.[i64; 32]) -> @Pair {
block0:
    v2.@Pair = mload v0 @Pair;
    v3.@Pair = insert_value v2 0.i64 v1;
    return v3;
}",
            2,
        ),
    ];
    let triple = native_isa(host_architecture()).triple();
    for (function, copies) in cases {
        let source =
            format!("target = \"{triple}\"\ntype @Pair = {{[i64; 32], [i64; 32]}};\n{function}\n");
        let module = sonatina_parser::parse_module(&source).unwrap().module;
        let report = verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        assert!(!report.has_errors(), "{report}");
        for level in [OptLevel::O0, OptLevel::O2] {
            let artifact = CraneliftObjectBackend::new()
                .compile_module(&module, &BackendOptions { opt_level: level })
                .unwrap();
            assert_eq!(
                references(artifact.as_bytes(), "memcpy"),
                copies,
                "{level:?}\n{function}"
            );
        }
    }
}

#[test]
fn local_objects_move_through_calls_without_copies() {
    // `%fill` writes its result into `v1`, which `%sum` reads itself, and
    // `%peek` too, since it only reads the object it also gets a reference
    // to; `%poke` writes it, so its load keeps a copy. `%glance` reads it
    // through a raw pointer, which could write it, unless `readonly` says
    // nothing does.
    let cases = [
        ("v4.i64 = call %sum v3;", 0),
        ("v4.i64 = call %peek v3 v1;", 0),
        ("v4.i64 = call %poke v3 v1;", 1),
        ("v4.i64 = call %glance v3 v1;", 1),
        ("v4.i64 = call %glance_readonly v3 v1;", 0),
    ];
    let triple = native_isa(host_architecture()).triple();
    for (call, copies) in cases {
        let source = format!(
            "target = \"{triple}\"
func inline(never) private %fill(v0.i64) -> [i64; 32] {{
block0:
    v1.[i64; 32] = agg.make [i64; 32] v0 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64;
    return v1;
}}
func inline(never) private %sum(v0.[i64; 32]) -> i64 {{
block0:
    v1.i64 = extract_value v0 0.i64;
    return v1;
}}
func inline(never) private %peek(v0.[i64; 32], noalias nocapture v1.objref<[i64; 32]>) -> i64 {{
block0:
    v2.i64 = extract_value v0 0.i64;
    return v2;
}}
func inline(never) private %poke(v0.[i64; 32], noalias nocapture v1.objref<[i64; 32]>) -> i64 {{
block0:
    v2.objref<i64> = obj.index v1 0.i64;
    obj.store v2 9.i64;
    v3.i64 = extract_value v0 0.i64;
    return v3;
}}
func inline(never) private %glance(v0.[i64; 32], noalias nocapture v1.objref<[i64; 32]>) -> i64 {{
block0:
    v2.*[i64; 32] = obj.materialize.stack v1;
    v3.*i64 = gep v2 0.i64 1.i64;
    v4.i64 = mload v3 i64;
    v5.i64 = extract_value v0 0.i64;
    v6.i64 = add v4 v5;
    return v6;
}}
func inline(never) private %glance_readonly(v0.[i64; 32], noalias nocapture readonly v1.objref<[i64; 32]>) -> i64 {{
block0:
    v2.*[i64; 32] = obj.materialize.stack v1;
    v3.*i64 = gep v2 0.i64 1.i64;
    v4.i64 = mload v3 i64;
    v5.i64 = extract_value v0 0.i64;
    v6.i64 = add v4 v5;
    return v6;
}}
func public %f(v0.i64) -> i64 {{
block0:
    v1.objref<[i64; 32]> = obj.alloc [i64; 32];
    v2.[i64; 32] = call %fill v0;
    obj.store v1 v2;
    v3.[i64; 32] = obj.load v1;
    {call}
    return v4;
}}
"
        );
        let module = sonatina_parser::parse_module(&source).unwrap().module;
        let report = verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        assert!(!report.has_errors(), "{report}");
        for level in [OptLevel::O0, OptLevel::O2] {
            let artifact = CraneliftObjectBackend::new()
                .compile_module(&module, &BackendOptions { opt_level: level })
                .unwrap();
            assert_eq!(
                references(artifact.as_bytes(), "memcpy"),
                copies,
                "{level:?}\n{call}"
            );
        }
    }
}

#[test]
fn owned_arguments_skip_the_callee_copy() {
    // `%consume` builds its object in its argument's storage: a caller that
    // gives up its value copies nothing, one that reads it afterwards copies
    // it once into a temporary.
    let cases = [
        ("v3.i64 = add v2 0.i64;", 0),
        ("v3.i64 = extract_value v1 0.i64;", 1),
    ];
    let triple = native_isa(host_architecture()).triple();
    for (after, copies) in cases {
        let source = format!(
            "target = \"{triple}\"
func inline(never) private %fill(v0.i64) -> [i64; 32] {{
block0:
    v1.[i64; 32] = agg.make [i64; 32] v0 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64;
    return v1;
}}
func inline(never) private %consume(v0.[i64; 32]) -> i64 {{
block0:
    v1.objref<[i64; 32]> = obj.alloc [i64; 32];
    obj.store v1 v0;
    v2.objref<i64> = obj.index v1 0.i64;
    obj.store v2 1.i64;
    v3.i64 = obj.load v2;
    return v3;
}}
func public %f(v0.i64) -> i64 {{
block0:
    v1.[i64; 32] = call %fill v0;
    v2.i64 = call %consume v1;
    {after}
    v4.i64 = add v2 v3;
    return v4;
}}
"
        );
        let module = sonatina_parser::parse_module(&source).unwrap().module;
        let report = verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        assert!(!report.has_errors(), "{report}");
        for level in [OptLevel::O0, OptLevel::O2] {
            let artifact = CraneliftObjectBackend::new()
                .compile_module(&module, &BackendOptions { opt_level: level })
                .unwrap();
            assert_eq!(
                references(artifact.as_bytes(), "memcpy"),
                copies,
                "{level:?}\n{after}"
            );
        }
    }
}

#[test]
fn argument_fields_pass_in_place() {
    // `%field` passes a field of its by-reference argument on: a callee that
    // only reads it gets the field in the argument's storage, one that may
    // write it gets a copy.
    let cases = [
        ("noalias nocapture readonly", "v2.i64 = obj.load v1;", 0),
        ("", "obj.store v1 7.i64;\n    v2.i64 = obj.load v1;", 1),
    ];
    let triple = native_isa(host_architecture()).triple();
    for (marks, body, copies) in cases {
        let source = format!(
            "target = \"{triple}\"
func inline(never) private %fill(v0.i64) -> [[i64; 32]; 2] {{
block0:
    v2.[i64; 32] = agg.make [i64; 32] 0.i64 0.i64 0.i64 v0 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64 0.i64;
    v3.[[i64; 32]; 2] = agg.make [[i64; 32]; 2] zero.[i64; 32] v2;
    return v3;
}}
func inline(never) private %glance({marks} v0.objref<[i64; 32]>) -> i64 {{
block0:
    v1.objref<i64> = obj.index v0 3.i64;
    {body}
    return v2;
}}
func inline(never) private %field(v0.[[i64; 32]; 2]) -> i64 {{
block0:
    v1.[i64; 32] = extract_value v0 1.i64;
    v2.objref<[i64; 32]> = obj.alloc [i64; 32];
    obj.store v2 v1;
    v3.i64 = call %glance v2;
    return v3;
}}
func public %f(v0.i64) -> i64 {{
block0:
    v1.[[i64; 32]; 2] = call %fill v0;
    v2.i64 = call %field v1;
    return v2;
}}
"
        );
        let module = sonatina_parser::parse_module(&source).unwrap().module;
        let report = verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        assert!(!report.has_errors(), "{report}");
        for level in [OptLevel::O0, OptLevel::O2] {
            let artifact = CraneliftObjectBackend::new()
                .compile_module(&module, &BackendOptions { opt_level: level })
                .unwrap();
            assert_eq!(
                references(artifact.as_bytes(), "memcpy"),
                copies,
                "{level:?}\n{marks}"
            );
        }
    }
}

#[cfg(feature = "jit")]
#[test]
#[ignore = "manual release-profile compile/runtime measurement; run with --release --ignored --nocapture"]
fn wide_division_release_profile() {
    if cfg!(debug_assertions) {
        panic!("measure a release-built compiler");
    }
    for width in [128, 256] {
        for level in [OptLevel::O0, OptLevel::O2] {
            let module = wide_division_module(width, "udiv");
            let mut compile_times = Vec::new();
            let mut text_size = 0;
            for _ in 0..5 {
                let compiler = Compile::new(
                    module.clone_for_funcs(&module.funcs()),
                    CraneliftObjectBackend::new(),
                )
                .with_opt_level(level);
                let start = Instant::now();
                let artifact = compiler.compile().unwrap();
                compile_times.push(start.elapsed());
                text_size = object::File::parse(artifact.as_bytes())
                    .unwrap()
                    .sections()
                    .filter(|section| section.kind() == object::SectionKind::Text)
                    .map(|section| section.size())
                    .sum::<u64>();
            }
            compile_times.sort_unstable();
            let artifact = Compile::new(module, CraneliftJitBackend::new())
                .with_opt_level(level)
                .compile()
                .unwrap();
            let divide: unsafe extern "C" fn(*const u8, *const u8, *mut u8) =
                unsafe { std::mem::transmute(artifact.function_address("divide").unwrap()) };
            let lhs = [0xfdu8; 32];
            let mut rhs = [0u8; 32];
            rhs[0] = 7;
            let mut output = [0u8; 32];
            // A warmed, fixed-input microbenchmark isolates generated divider
            // throughput. It is not an application-level performance claim.
            unsafe { divide(lhs.as_ptr(), rhs.as_ptr(), output.as_mut_ptr()) };
            let start = Instant::now();
            for _ in 0..10_000 {
                unsafe {
                    divide(
                        black_box(lhs.as_ptr()),
                        black_box(rhs.as_ptr()),
                        output.as_mut_ptr(),
                    )
                };
                black_box(output);
            }
            eprintln!(
                "i{width} {level:?}: text={text_size} bytes, median compile={:?}, 10000 divisions={:?}",
                compile_times[2],
                start.elapsed()
            );
        }
    }
}

#[cfg(feature = "jit")]
#[test]
#[ignore = "manual release-profile runtime measurement; run with --release --ignored --nocapture"]
fn mulmod_release_profile() {
    if cfg!(debug_assertions) {
        panic!("measure a release-built compiler");
    }
    let triple = native_isa(host_architecture()).triple();
    let source = format!(
        r#"target = "{triple}"
func public %mulmod(v0.*i256, v1.*i256, v2.*i256) {{
block0:
    v3.i256 = mload v0 i256;
    v4.i256 = mload v1 i256;
    v5.i256 = mload v2 i256;
    v6.i256 = evm_mul_mod v3 v4 v5;
    mstore v0 v6 i256;
    return;
}}
"#
    );
    let module = sonatina_parser::parse_module(&source).unwrap().module;
    let artifact = Compile::new(module, CraneliftJitBackend::new())
        .with_opt_level(OptLevel::O2)
        .compile()
        .unwrap();
    let mulmod: unsafe extern "C" fn(*mut [u64; 4], *const [u64; 4], *const [u64; 4]) =
        unsafe { std::mem::transmute(artifact.function_address("mulmod").unwrap()) };
    // The BN254 base field modulus, as weierstrudel's multiplications use.
    let modulus: [u64; 4] = [
        0x3c208c16d87cfd47,
        0x97816a916871ca8d,
        0xb85045b68181585d,
        0x30644e72e131a029,
    ];
    let factor: [u64; 4] = [
        0x1234567890abcdef,
        0x0fedcba987654321,
        0x2468ace013579bdf,
        0x1357924680acebdf,
    ];
    let mut value = factor;
    // Each product feeds the next, as in a field computation.
    let start = Instant::now();
    for _ in 0..1_000_000 {
        unsafe { mulmod(&mut value, black_box(&factor), black_box(&modulus)) };
    }
    eprintln!(
        "1000000 dependent mulmods={:?} ({value:x?})",
        start.elapsed()
    );
}

#[test]
fn generic_pipeline_emits_a_host_object() {
    let isa = native_isa(host_architecture());
    let artifact = Compile::new(return_constant_module(&isa), CraneliftObjectBackend::new())
        .with_opt_level(OptLevel::O2)
        .compile()
        .expect("host object compilation should succeed");
    let bytes = artifact.as_bytes();

    let object = object::File::parse(bytes).expect("artifact should be a readable object file");
    assert_eq!(
        object.architecture(),
        match host_architecture() {
            Architecture::X86_64 => object::Architecture::X86_64,
            Architecture::Aarch64 => object::Architecture::Aarch64,
            Architecture::Evm
            | Architecture::Riscv64im
            | Architecture::Wasm32
            | Architecture::Shader => unreachable!(),
        }
    );
    assert!(object.symbols().any(|symbol| {
        symbol
            .name()
            .is_ok_and(|name| name.trim_start_matches('_') == "main")
    }));

    if cfg!(target_os = "macos") {
        assert_eq!(object.format(), object::BinaryFormat::MachO);
        assert_macos_platform_metadata(bytes);
    } else if cfg!(target_os = "linux") {
        assert_eq!(object.format(), object::BinaryFormat::Elf);
    }
}

#[test]
fn functions_start_at_the_preferred_alignment() {
    let triple = native_isa(host_architecture()).triple();
    let source = r#"
func public %first(v0.i64) -> i64 {
block0:
    v1.i64 = add v0 1.i64;
    return v1;
}

func public %second(v0.i64) -> i64 {
block0:
    v1.i64 = mul v0 3.i64;
    return v1;
}

func public %third(v0.i64) -> i64 {
block0:
    v1.i64 = sub v0 7.i64;
    return v1;
}
"#;
    let module = sonatina_parser::parse_module(&format!("target = \"{triple}\"\n{source}"))
        .unwrap()
        .module;
    let artifact = Compile::new(module, CraneliftObjectBackend::new())
        .with_opt_level(OptLevel::O0)
        .compile()
        .unwrap();
    let object = object::File::parse(artifact.as_bytes()).unwrap();
    let functions: Vec<_> = object
        .symbols()
        .filter(|symbol| symbol.kind() == object::SymbolKind::Text)
        .collect();
    assert_eq!(functions.len(), 3);
    // Both x86_64 and aarch64 prefer 32-byte function alignment.
    for function in functions {
        assert_eq!(function.address() % 32, 0, "{:?}", function.name());
    }
}

#[test]
fn cold_functions_follow_the_others() {
    let triple = native_isa(host_architecture()).triple();
    let source = r#"
func cold public %first(v0.i64) -> i64 {
block0:
    v1.i64 = add v0 1.i64;
    return v1;
}

func public %second(v0.i64) -> i64 {
block0:
    v1.i64 = mul v0 3.i64;
    return v1;
}

func cold public %third(v0.i64) -> i64 {
block0:
    v1.i64 = sub v0 7.i64;
    return v1;
}

func public %fourth(v0.i64) -> i64 {
block0:
    v1.i64 = xor v0 5.i64;
    return v1;
}
"#;
    let module = sonatina_parser::parse_module(&format!("target = \"{triple}\"\n{source}"))
        .unwrap()
        .module;
    let artifact = Compile::new(module, CraneliftObjectBackend::new())
        .with_opt_level(OptLevel::O0)
        .compile()
        .unwrap();
    let object = object::File::parse(artifact.as_bytes()).unwrap();
    let mut functions: Vec<_> = object
        .symbols()
        .filter(|symbol| symbol.kind() == object::SymbolKind::Text)
        .map(|symbol| {
            let name = symbol.name().unwrap().trim_start_matches('_').to_string();
            (symbol.address(), name)
        })
        .collect();
    functions.sort();
    let names: Vec<_> = functions.iter().map(|(_, name)| name.as_str()).collect();
    assert_eq!(names, ["second", "fourth", "first", "third"]);
}

#[test]
fn a_call_to_a_cold_function_leaves_the_hot_path() {
    // With no evidence, the branch keeps its false side, the call, next.
    // When the callee is cold, the call moves after the other side.
    let triple = native_isa(host_architecture()).triple();
    let call_offset = |hint: &str| {
        let source = format!(
            r#"target = "{triple}"
declare {hint}external %slow(i64) -> i64;

func public %f(v0.i1, v1.i64) -> i64 {{
block0:
    br v0 block2 block1;
block1:
    v2.i64 = call %slow v1;
    return v2;
block2:
    v3.i64 = mul v1 3.i64;
    v4.i64 = add v3 7.i64;
    return v4;
}}
"#
        );
        let module = sonatina_parser::parse_module(&source).unwrap().module;
        let artifact = Compile::new(module, CraneliftObjectBackend::new())
            .with_opt_level(OptLevel::O2)
            .compile()
            .unwrap();
        reference_offsets(artifact.as_bytes(), "slow")
            .into_iter()
            .min()
            .expect("f should call slow")
    };
    let (plain, cold) = (call_offset(""), call_offset("cold "));
    assert!(
        plain < cold,
        "the call should move later when its callee is cold: {plain} vs {cold}"
    );
}

#[test]
fn object_backend_compiles_direct_i128_signatures_and_calls() {
    let triple = native_isa(host_architecture()).triple();
    let source = include_str!("../test_files/i128_abi.sntn");
    for level in [OptLevel::O0, OptLevel::O2] {
        let module = sonatina_parser::parse_module(&format!("target = \"{triple}\"\n{source}"))
            .unwrap()
            .module;
        let report = verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        assert!(!report.has_errors(), "{report}");
        let artifact = Compile::new(module, CraneliftObjectBackend::new())
            .with_opt_level(level)
            .compile()
            .unwrap();
        let object = object::File::parse(artifact.as_bytes()).unwrap();
        for name in ["mix", "forward", "via_pointers"] {
            assert!(
                object.symbols().any(|symbol| !symbol.is_undefined()
                    && symbol
                        .name()
                        .is_ok_and(|s| s.trim_start_matches('_') == name)),
                "missing {name} at {level:?}"
            );
        }
    }
}

#[test]
fn object_globals_preserve_linkage_storage_and_relocations() {
    let triple = native_isa(host_architecture()).triple();
    let source = format!(
        r#"
target = "{triple}"
type @Aligned = {{i8, i128}};
global public const @Aligned $table = {{7, -1}};
global private i64 $counter = 42;
global public i256 $zero;
global external i64 $imported;
func public %read() -> i64 {{
block0:
    v0.i64 = mload $imported i64;
    v1.i64 = mload $counter i64;
    v2.i64 = add v0 v1;
    return v2;
}}
"#
    );
    for level in [OptLevel::O0, OptLevel::O2] {
        let module = sonatina_parser::parse_module(&source).unwrap().module;
        let report = verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        assert!(!report.has_errors(), "{report}");
        let artifact = Compile::new(module, CraneliftObjectBackend::new())
            .with_opt_level(level)
            .compile()
            .unwrap();
        let object = object::File::parse(artifact.as_bytes()).unwrap();
        for (name, public, kind, alignment) in [
            ("table", true, object::SectionKind::ReadOnlyData, 16),
            ("counter", false, object::SectionKind::Data, 8),
            ("zero", true, object::SectionKind::UninitializedData, 16),
        ] {
            let symbols: Vec<_> = object
                .symbols()
                .filter(|symbol| {
                    symbol
                        .name()
                        .is_ok_and(|s| s.trim_start_matches('_') == name)
                })
                .collect();
            assert_eq!(symbols.len(), 1, "{name} must have one shared definition");
            let symbol = &symbols[0];
            assert_eq!(symbol.is_global(), public, "{name}");
            assert!(!symbol.is_undefined(), "{name}");
            let section = object
                .section_by_index(symbol.section_index().unwrap())
                .unwrap();
            assert_eq!(section.kind(), kind, "{name}");
            assert!(section.align() >= alignment, "{name}");
            assert_eq!(symbol.address() % alignment, 0, "{name}");
            if name == "table" {
                let bytes = section.data_range(symbol.address(), 32).unwrap().unwrap();
                assert_eq!(bytes[0], 7);
                assert!(bytes[1..16].iter().all(|&byte| byte == 0));
                assert!(bytes[16..32].iter().all(|&byte| byte == 255));
            }
        }
        assert!(object.symbols().any(|symbol| {
            symbol.is_undefined()
                && symbol
                    .name()
                    .is_ok_and(|name| name.trim_start_matches('_') == "imported")
        }));
        assert!(
            object
                .sections()
                .any(|section| section.relocations().next().is_some())
        );
    }
}

#[test]
fn native_backends_reject_public_and_external_object_reference_signatures() {
    let triple = native_isa(host_architecture()).triple();
    let mut sources = vec![
        r#"
func public %escape() -> objref<i64> {
block0:
    v0.objref<i64> = obj.alloc i64;
    obj.store v0 42.i64;
    return v0;
}
"#
        .to_string(),
    ];
    for ty in [
        "objref<i64>",
        "constref<i64>",
        "[objref<i64>; 2]",
        "*objref<i64>",
    ] {
        sources.push(format!("declare external %consume({ty});"));
        sources.push(format!("declare external %produce() -> {ty};"));
        sources.push(format!(
            r#"
func public %identity(v0.{ty}) -> {ty} {{
block0:
    return v0;
}}
"#
        ));
    }
    for source in sources {
        let module = sonatina_parser::parse_module(&format!("target = \"{triple}\"\n{source}"))
            .expect("reference signatures should parse")
            .module;
        let errors = CraneliftObjectBackend::new()
            .compile_module(&module, &BackendOptions::default())
            .expect_err("object backend must reject reference escape");
        assert!(errors.iter().any(|error| matches!(error,
            CraneliftError::Translation(message) if message.contains("signatures must not expose object references")
        )), "{errors:?}");
        #[cfg(feature = "jit")]
        {
            let errors = CraneliftJitBackend::new()
                .compile_module(&module, &BackendOptions::default())
                .err()
                .expect("JIT backend must reject reference escape");
            assert!(errors.iter().any(|error| matches!(error,
                CraneliftError::Translation(message) if message.contains("signatures must not expose object references")
            )), "{errors:?}");
        }
    }
}

#[test]
fn object_backend_rejects_a_non_host_native_target() {
    let architecture = match host_architecture() {
        Architecture::X86_64 => Architecture::Aarch64,
        Architecture::Aarch64 => Architecture::X86_64,
        Architecture::Evm
        | Architecture::Riscv64im
        | Architecture::Wasm32
        | Architecture::Shader => unreachable!(),
    };
    let isa = native_isa(architecture);
    let errors = Compile::new(return_constant_module(&isa), CraneliftObjectBackend::new())
        .compile()
        .expect_err("cross-host native compilation must be rejected");

    assert!(matches!(
        errors.as_slice(),
        [CraneliftError::UnsupportedTarget(message)] if message.contains("does not match")
    ));
}

#[test]
fn object_backend_emits_external_import_relocations() {
    let isa = native_isa(host_architecture());
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let putchar = builder
        .declare_function(Signature::new_single(
            "putchar",
            Linkage::External,
            &[Type::I32],
            Type::I32,
        ))
        .unwrap();
    let main = builder
        .declare_function(Signature::new_single(
            "main",
            Linkage::Public,
            &[],
            Type::I32,
        ))
        .unwrap();
    let mut function_builder = builder.func_builder::<InstInserter>(main);
    let entry = function_builder.append_block();
    function_builder.switch_to_block(entry);
    let character = function_builder.make_imm_value(65i32);
    function_builder.insert_inst(
        control_flow::Call::new(instructions, putchar, smallvec::smallvec![character]),
        Type::I32,
    );
    let status = function_builder.make_imm_value(0i32);
    function_builder.insert_inst_no_result(control_flow::Return::new_single(instructions, status));
    function_builder.seal_all();
    function_builder.finish();

    let artifact = Compile::new(builder.build(), CraneliftObjectBackend::new())
        .compile()
        .expect("external import should compile to an object");
    let object = object::File::parse(artifact.as_bytes()).unwrap();
    assert!(object.symbols().any(|symbol| {
        symbol.is_undefined()
            && symbol
                .name()
                .is_ok_and(|name| name.trim_start_matches('_') == "putchar")
    }));
    assert!(
        object
            .sections()
            .any(|section| section.relocations().next().is_some())
    );
}

/// A chain of `count` public functions: each runs `ops` dependent i64
/// operations on its argument and returns the next one's result. With
/// enough instructions, Cranelift compiles the functions in parallel.
fn function_chain(count: usize, ops: usize) -> String {
    let triple = TargetTriple::new(
        host_architecture(),
        Vendor::Unknown,
        OperatingSystem::Native,
    );
    let mut source = format!("target = \"{triple}\"\n");
    for i in 0..count {
        source += &format!("func public %f{i}(v0.i64) -> i64 {{\nblock0:\n");
        for k in 0..ops {
            let op = ["add", "xor", "mul"][k % 3];
            source += &format!("    v{}.i64 = {op} v{k} {}.i64;\n", k + 1, 2 * k + 1);
        }
        let result = if i + 1 < count {
            source += &format!("    v{}.i64 = call %f{} v{ops};\n", ops + 1, i + 1);
            ops + 1
        } else {
            ops
        };
        source += &format!("    return v{result};\n}}\n");
    }
    source
}

/// What `%f0` of `function_chain(count, ops)` returns for `input`.
#[cfg(feature = "jit")]
fn function_chain_result(count: usize, ops: usize, input: i64) -> i64 {
    (0..count).fold(input, |value, _| {
        (0..ops).fold(value, |value, k| {
            let constant = 2 * k as i64 + 1;
            match k % 3 {
                0 => value.wrapping_add(constant),
                1 => value ^ constant,
                _ => value.wrapping_mul(constant),
            }
        })
    })
}

#[test]
fn functions_compiled_in_parallel_give_deterministic_objects() {
    let source = function_chain(80, 120);
    let compile = || {
        let module = sonatina_parser::parse_module(&source).unwrap().module;
        Compile::new(module, CraneliftObjectBackend::new())
            .compile()
            .unwrap()
            .into_bytes()
    };
    let object = compile();
    assert!(text_size(&object) > 0);
    for _ in 0..3 {
        assert!(
            compile() == object,
            "parallel compilation changed the object"
        );
    }
}

#[cfg(feature = "jit")]
#[test]
fn jit_runs_functions_compiled_in_parallel() {
    let module = sonatina_parser::parse_module(&function_chain(80, 120))
        .unwrap()
        .module;
    let artifact = Compile::new(module, CraneliftJitBackend::new())
        .compile()
        .unwrap();
    let f0: unsafe extern "C" fn(i64) -> i64 =
        unsafe { std::mem::transmute(artifact.function_address("f0").unwrap()) };
    for input in [0, 7, -3, i64::MAX] {
        assert_eq!(unsafe { f0(input) }, function_chain_result(80, 120, input));
    }
}

#[test]
fn parsed_native_ir_compiles_to_an_object() {
    let triple = TargetTriple::new(
        host_architecture(),
        Vendor::Unknown,
        OperatingSystem::Native,
    );
    let source = include_str!("../test_files/native_coverage.sntn")
        .replace("$NATIVE_TARGET", &triple.to_string());
    let parsed = sonatina_parser::parse_module(&source)
        .unwrap_or_else(|errors| panic!("native fixture should parse: {errors:?}"));
    let artifact = Compile::new(parsed.module, CraneliftObjectBackend::new())
        .compile()
        .expect("parsed native fixture should compile");
    let object = object::File::parse(artifact.as_bytes()).unwrap();
    assert!(object.symbols().any(|symbol| {
        symbol
            .name()
            .is_ok_and(|name| name.trim_start_matches('_') == "native_fixture")
    }));
}

fn assert_macos_platform_metadata(bytes: &[u8]) {
    let read_u32 = |offset: usize| {
        u32::from_le_bytes(bytes[offset..offset + 4].try_into().expect("u32 bytes"))
    };
    assert!(bytes.len() >= 32, "Mach-O header is truncated");
    assert_eq!(read_u32(0), 0xfeed_facfu32, "expected 64-bit Mach-O");

    let command_count = read_u32(16);
    let mut offset = 32usize;
    for _ in 0..command_count {
        assert!(
            offset + 8 <= bytes.len(),
            "Mach-O load command is truncated"
        );
        let command = read_u32(offset);
        let command_size = read_u32(offset + 4) as usize;
        assert!(command_size >= 8, "invalid Mach-O load command size");
        assert!(
            offset + command_size <= bytes.len(),
            "Mach-O load command exceeds the object"
        );
        if command == 0x32 {
            assert!(offset + 12 <= bytes.len(), "LC_BUILD_VERSION is truncated");
            assert_ne!(read_u32(offset + 8), 0, "Apple platform must be concrete");
            return;
        }
        offset += command_size;
    }
    panic!("Mach-O object is missing LC_BUILD_VERSION");
}

/// The names of the functions `bytes` defines.
fn defined_functions(bytes: &[u8]) -> Vec<String> {
    object::File::parse(bytes)
        .unwrap()
        .symbols()
        .filter(|symbol| symbol.kind() == object::SymbolKind::Text && symbol.is_definition())
        .filter_map(|symbol| Some(symbol.name().ok()?.trim_start_matches('_').to_string()))
        .collect()
}

/// The object of the host module `source`, compiled as it is at `level`.
fn compile_object_at(source: &str, level: OptLevel) -> Vec<u8> {
    let triple = native_isa(host_architecture()).triple();
    let module = sonatina_parser::parse_module(&format!("target = \"{triple}\"\n{source}"))
        .unwrap()
        .module;
    let report = verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
    assert!(!report.has_errors(), "{report}");
    CraneliftObjectBackend::new()
        .compile_module(&module, &BackendOptions { opt_level: level })
        .unwrap()
        .into_bytes()
}

/// The object of the host module `source`, compiled as it is with
/// optimization.
fn compile_object(source: &str) -> Vec<u8> {
    compile_object_at(source, OptLevel::O1)
}

#[track_caller]
fn assert_defines(bytes: &[u8], defined: &[&str], folded: &[&str]) {
    let functions = defined_functions(bytes);
    for name in defined {
        assert!(
            functions.iter().any(|function| function == name),
            "{name}: {functions:?}"
        );
    }
    for name in folded {
        assert!(
            functions.iter().all(|function| function != name),
            "{name}: {functions:?}"
        );
    }
}

const TWINS: &str = r#"
func private %first(v0.i64) -> i64 {
block0:
    v1.i64 = mul v0 3.i64;
    v2.i64 = add v1 7.i64;
    return v2;
}

func private %second(v0.i64) -> i64 {
block0:
    v1.i64 = mul v0 3.i64;
    v2.i64 = add v1 7.i64;
    return v2;
}

func public %run(v0.i64) -> i64 {
block0:
    v1.i64 = call %first v0;
    v2.i64 = call %second v1;
    v3.i64 = add v1 v2;
    return v3;
}
"#;

#[test]
fn identical_private_functions_share_one_body() {
    let bytes = compile_object(TWINS);
    assert_defines(&bytes, &["first", "run"], &["second"]);
    assert_eq!(references(&bytes, "first"), 2);
    assert_eq!(compile_object(TWINS), bytes, "the object is deterministic");
}

#[test]
fn functions_calling_different_functions_stay_apart() {
    let bytes = compile_object(
        r#"
func private %one(v0.i64) -> i64 {
block0:
    v1.i64 = add v0 1.i64;
    return v1;
}

func private %two(v0.i64) -> i64 {
block0:
    v1.i64 = add v0 2.i64;
    return v1;
}

func private %call_one(v0.i64) -> i64 {
block0:
    v1.i64 = call %one v0;
    v2.i64 = mul v1 5.i64;
    return v2;
}

func private %call_two(v0.i64) -> i64 {
block0:
    v1.i64 = call %two v0;
    v2.i64 = mul v1 5.i64;
    return v2;
}

func private %call_one_again(v0.i64) -> i64 {
block0:
    v1.i64 = call %one v0;
    v2.i64 = mul v1 5.i64;
    return v2;
}

func public %run(v0.i64) -> i64 {
block0:
    v1.i64 = call %call_one v0;
    v2.i64 = call %call_two v0;
    v3.i64 = call %call_one_again v0;
    v4.i64 = add v1 v2;
    v5.i64 = add v4 v3;
    return v5;
}
"#,
    );
    assert_defines(
        &bytes,
        &["one", "two", "call_one", "call_two", "run"],
        &["call_one_again"],
    );
}

#[test]
fn identical_recursive_pairs_fold_to_one_pair() {
    // `f3` is `f` but for its callee `g3`, which adds 3 where `g` adds 2.
    let pair = |f: &str, g: &str, step: i64| {
        format!(
            r#"
func private %{f}(v0.i64) -> i64 {{
block0:
    v1.i1 = eq v0 0.i64;
    br v1 block1 block2;
block1:
    return 0.i64;
block2:
    v2.i64 = sub v0 1.i64;
    v3.i64 = call %{g} v2;
    v4.i64 = add v3 1.i64;
    return v4;
}}

func private %{g}(v0.i64) -> i64 {{
block0:
    v1.i1 = eq v0 0.i64;
    br v1 block1 block2;
block1:
    return 0.i64;
block2:
    v2.i64 = sub v0 1.i64;
    v3.i64 = call %{f} v2;
    v4.i64 = add v3 {step}.i64;
    return v4;
}}
"#
        )
    };
    let bytes = compile_object(&format!(
        r#"{}{}{}
func public %run(v0.i64) -> i64 {{
block0:
    v1.i64 = call %f v0;
    v2.i64 = call %f2 v0;
    v3.i64 = call %f3 v0;
    v4.i64 = add v1 v2;
    v5.i64 = add v4 v3;
    return v5;
}}
"#,
        pair("f", "g", 2),
        pair("f2", "g2", 2),
        pair("f3", "g3", 3),
    ));
    assert_defines(&bytes, &["f", "g", "f3", "g3", "run"], &["f2", "g2"]);
}

#[test]
fn identical_public_functions_keep_their_symbols() {
    // The private twins fold into each other, not into the public ones.
    let body = "(v0.i64) -> i64 {\nblock0:\n    v1.i64 = mul v0 3.i64;\n    v2.i64 = add v1 7.i64;\n    return v2;\n}\n";
    let bytes = compile_object(&format!(
        "func public %left{body}\nfunc public %right{body}\nfunc private %inner{body}\nfunc private %inner2{body}
func public %run(v0.i64) -> i64 {{
block0:
    v1.i64 = call %inner v0;
    v2.i64 = call %inner2 v1;
    v3.i64 = add v1 v2;
    return v3;
}}
"
    ));
    assert_defines(&bytes, &["left", "right", "inner", "run"], &["inner2"]);
}

#[test]
fn unoptimized_builds_keep_every_function() {
    // Each function keeps its name for debuggers and profilers.
    assert_defines(
        &compile_object_at(TWINS, OptLevel::O0),
        &["first", "second", "run"],
        &[],
    );
}

#[test]
fn cold_functions_fold_into_hot_twins() {
    // The group's body is the hot one, which comes before cold code.
    let bytes = compile_object(
        r#"
func cold private %rare(v0.i64) -> i64 {
block0:
    v1.i64 = mul v0 3.i64;
    v2.i64 = add v1 7.i64;
    return v2;
}

func private %common(v0.i64) -> i64 {
block0:
    v1.i64 = mul v0 3.i64;
    v2.i64 = add v1 7.i64;
    return v2;
}

func public %run(v0.i64) -> i64 {
block0:
    v1.i64 = call %rare v0;
    v2.i64 = call %common v1;
    v3.i64 = add v1 v2;
    return v3;
}
"#,
    );
    assert_defines(&bytes, &["common", "run"], &["rare"]);
    assert_eq!(references(&bytes, "common"), 2);
}

#[test]
fn functions_reading_different_globals_stay_apart() {
    // `$left` and `$right` hold the same value but are different objects.
    let read = |name: &str, global: &str| {
        format!(
            "func private %{name}(v0.i64) -> i64 {{\nblock0:\n    v1.i64 = mload ${global} i64;\n    v2.i64 = add v0 v1;\n    return v2;\n}}\n"
        )
    };
    let bytes = compile_object(&format!(
        r#"global private i64 $left = 5;
global private i64 $right = 5;
{}{}{}
func public %run(v0.i64) -> i64 {{
block0:
    v1.i64 = call %read_left v0;
    v2.i64 = call %read_right v1;
    v3.i64 = call %read_left_again v2;
    v4.i64 = add v1 v3;
    return v4;
}}
"#,
        read("read_left", "left"),
        read("read_right", "right"),
        read("read_left_again", "left"),
    ));
    assert_defines(
        &bytes,
        &["read_left", "read_right", "run"],
        &["read_left_again"],
    );
}

#[test]
fn identical_three_cycles_fold_to_one_cycle() {
    // Each cycle's members differ from each other. The second cycle differs
    // from the first only in `c2`, which splits off first, then `b2` that
    // calls it, then `a2`.
    let cycle = |suffix: &str, step: i64| {
        let call = |from: &str, to: &str, step: i64| {
            format!(
                r#"
func private %{from}{suffix}(v0.i64) -> i64 {{
block0:
    v1.i1 = eq v0 0.i64;
    br v1 block1 block2;
block1:
    return 0.i64;
block2:
    v2.i64 = sub v0 1.i64;
    v3.i64 = call %{to}{suffix} v2;
    v4.i64 = add v3 {step}.i64;
    return v4;
}}
"#
            )
        };
        [call("a", "b", 1), call("b", "c", 2), call("c", "a", step)].concat()
    };
    let bytes = compile_object(&format!(
        r#"{}{}{}
func public %run(v0.i64) -> i64 {{
block0:
    v1.i64 = call %a1 v0;
    v2.i64 = call %a2 v0;
    v3.i64 = call %a3 v0;
    v4.i64 = add v1 v2;
    v5.i64 = add v4 v3;
    return v5;
}}
"#,
        cycle("1", 3),
        cycle("2", 4),
        cycle("3", 3),
    ));
    assert_defines(
        &bytes,
        &["a1", "b1", "c1", "a2", "b2", "c2", "run"],
        &["a3", "b3", "c3"],
    );
}

#[test]
fn self_recursive_functions_fold_with_twins_calling_them() {
    // `twin` is `count` but calls `count`, which is itself; `other` calls
    // `unrelated`.
    let count = |name: &str, callee: &str| {
        format!(
            r#"
func private %{name}(v0.i64) -> i64 {{
block0:
    v1.i1 = eq v0 0.i64;
    br v1 block1 block2;
block1:
    return 0.i64;
block2:
    v2.i64 = sub v0 1.i64;
    v3.i64 = call %{callee} v2;
    v4.i64 = add v3 1.i64;
    return v4;
}}
"#
        )
    };
    let bytes = compile_object(&format!(
        r#"{}{}{}
func private %unrelated(v0.i64) -> i64 {{
block0:
    v1.i64 = mul v0 7.i64;
    return v1;
}}

func public %run(v0.i64) -> i64 {{
block0:
    v1.i64 = call %count v0;
    v2.i64 = call %twin v0;
    v3.i64 = call %other v0;
    v4.i64 = add v1 v2;
    v5.i64 = add v4 v3;
    return v5;
}}
"#,
        count("count", "count"),
        count("twin", "count"),
        count("other", "unrelated"),
    ));
    assert_defines(&bytes, &["count", "other", "unrelated", "run"], &["twin"]);
}

#[test]
fn calls_to_outside_functions_compare_by_callee() {
    // Calls to the same external function, variadic or not, are alike;
    // calls to different external or public functions are not, even public
    // functions with the same code.
    let call = |name: &str, callee: &str| {
        format!(
            "func private %{name}(v0.i64) -> i64 {{\nblock0:\n    v1.i64 = call %{callee} v0;\n    v2.i64 = mul v1 5.i64;\n    return v2;\n}}\n"
        )
    };
    let print = |name: &str| {
        format!(
            "func private %{name}(v0.*i8, v1.i64) -> i64 {{\nblock0:\n    v2.i32 = call %printf v0 v1;\n    v3.i64 = sext v2 i64;\n    v4.i64 = mul v3 5.i64;\n    return v4;\n}}\n"
        )
    };
    let public = |name: &str| {
        format!(
            "func public %{name}(v0.i64) -> i64 {{\nblock0:\n    v1.i64 = add v0 1.i64;\n    return v1;\n}}\n"
        )
    };
    let bytes = compile_object(&format!(
        r#"declare external %ext_a(i64) -> i64;
declare external %ext_b(i64) -> i64;
declare external %printf(*i8, ...) -> i32;
{}{}{}{}{}{}{}{}{}
func public %run(v0.*i8, v1.i64) -> i64 {{
block0:
    v2.i64 = call %call_a v1;
    v3.i64 = call %call_a_again v2;
    v4.i64 = call %call_b v3;
    v5.i64 = call %call_pub_a v4;
    v6.i64 = call %call_pub_b v5;
    v7.i64 = call %print v0 v6;
    v8.i64 = call %print_again v0 v7;
    v9.i64 = add v2 v8;
    return v9;
}}
"#,
        public("pub_a"),
        public("pub_b"),
        call("call_a", "ext_a"),
        call("call_a_again", "ext_a"),
        call("call_b", "ext_b"),
        call("call_pub_a", "pub_a"),
        call("call_pub_b", "pub_b"),
        print("print"),
        print("print_again"),
    ));
    assert_defines(
        &bytes,
        &[
            "pub_a",
            "pub_b",
            "call_a",
            "call_b",
            "call_pub_a",
            "call_pub_b",
            "print",
            "run",
        ],
        &["call_a_again", "print_again"],
    );
}

#[test]
fn native_hooks_are_omitted_when_unreferenced() {
    let bytes = compile_object_at(
        r#"
declare external %__fe_native_frame_pointer() -> *i8;
declare external %__fe_native_symtab_entries() -> *i8;
declare external %__fe_native_symtab_len() -> i64;
declare external %__fe_native_symtab_names() -> *i8;

func public %main() -> i64 {
block0:
    return 42.i64;
}
"#,
        OptLevel::O0,
    );
    let object = object::File::parse(bytes.as_slice()).unwrap();
    for hook in [
        "__fe_native_frame_pointer",
        "__fe_native_symtab_entries",
        "__fe_native_symtab_len",
        "__fe_native_symtab_names",
    ] {
        assert!(!imports(&bytes, hook), "unexpected import {hook}");
        assert!(
            !object
                .symbols()
                .any(|sym| sym.name().is_ok_and(|name| name.contains(hook))),
            "unexpected symbol {hook}"
        );
    }
    assert!(
        !object
            .sections()
            .any(|sec| sec.relocations().next().is_some()),
        "unreferenced native hooks should emit no relocations"
    );
}

#[test]
fn native_hooks_emit_local_symtab_and_fp_when_referenced() {
    let bytes = compile_object_at(
        r#"
declare external %__fe_native_frame_pointer() -> *i8;
declare external %__fe_native_symtab_entries() -> *i8;
declare external %__fe_native_symtab_len() -> i64;
declare external %__fe_native_symtab_names() -> *i8;

func inline(never) private %helper() -> i64 {
block0:
    v0.*i8 = call %__fe_native_frame_pointer;
    v1.*i8 = call %__fe_native_symtab_entries;
    v2.i64 = call %__fe_native_symtab_len;
    v3.*i8 = call %__fe_native_symtab_names;
    v4.i64 = ptr_to_int v0 i64;
    v5.i64 = ptr_to_int v1 i64;
    v6.i64 = ptr_to_int v3 i64;
    v7.i64 = add v2 v4;
    v8.i64 = add v5 v6;
    v9.i64 = add v7 v8;
    return v9;
}

func public %main() -> i64 {
block0:
    v0.i64 = call %helper;
    return v0;
}
"#,
        OptLevel::O0,
    );
    let object = object::File::parse(bytes.as_slice()).unwrap();
    for hook in [
        "__fe_native_frame_pointer",
        "__fe_native_symtab_entries",
        "__fe_native_symtab_len",
        "__fe_native_symtab_names",
    ] {
        assert!(!imports(&bytes, hook), "hook {hook} should not be imported");
        let sym = object
            .symbols()
            .find(|sym| {
                sym.name()
                    .is_ok_and(|name| name.trim_start_matches('_') == hook.trim_start_matches('_'))
            })
            .unwrap_or_else(|| panic!("missing synthesized local symbol {hook}"));
        assert!(!sym.is_undefined(), "{hook} should be defined");
        assert!(!sym.is_global(), "{hook} should have local linkage");
    }
    let has_rodata_names = object.sections().any(|section| {
        section
            .data()
            .is_ok_and(|data| data.windows(b"helper\0".len()).any(|w| w == b"helper\0"))
    });
    assert!(has_rodata_names, "symtab names blob missing 'helper'");
}

#[test]
fn native_hooks_in_unreachable_blocks_are_omitted_at_o0() {
    let bytes = compile_object_at(
        r#"
declare external %__fe_native_frame_pointer() -> *i8;
declare external %__fe_native_symtab_entries() -> *i8;
declare external %__fe_native_symtab_len() -> i64;
declare external %__fe_native_symtab_names() -> *i8;

func public %main() -> i64 {
block0:
    return 42.i64;
block1:
    v0.*i8 = call %__fe_native_frame_pointer;
    v1.*i8 = call %__fe_native_symtab_entries;
    v2.i64 = call %__fe_native_symtab_len;
    v3.*i8 = call %__fe_native_symtab_names;
    v4.i64 = ptr_to_int v0 i64;
    v5.i64 = ptr_to_int v1 i64;
    v6.i64 = ptr_to_int v3 i64;
    v7.i64 = add v2 v4;
    v8.i64 = add v5 v6;
    v9.i64 = add v7 v8;
    return v9;
}
"#,
        OptLevel::O0,
    );
    let object = object::File::parse(bytes.as_slice()).unwrap();
    for hook in [
        "__fe_native_frame_pointer",
        "__fe_native_symtab_entries",
        "__fe_native_symtab_len",
        "__fe_native_symtab_names",
    ] {
        assert!(!imports(&bytes, hook), "unexpected import {hook}");
        assert!(
            !object
                .symbols()
                .any(|sym| sym.name().is_ok_and(|name| name.contains(hook))),
            "unexpected symbol {hook}"
        );
    }
    assert!(
        !object
            .sections()
            .any(|sec| sec.relocations().next().is_some()),
        "unreachable native hooks should emit no relocations"
    );
}
