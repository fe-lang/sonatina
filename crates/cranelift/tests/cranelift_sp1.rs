use object::{
    Object, ObjectSection, ObjectSymbol, RelocationFlags, RelocationTarget, SectionKind, SymbolKind,
};
use sonatina_codegen::{
    Compile,
    backend::{Backend, BackendOptions},
    compile::OptLevel,
};
#[cfg(feature = "jit")]
use sonatina_cranelift::CraneliftJitBackend;
use sonatina_cranelift::{CraneliftError, CraneliftObjectBackend};
use sonatina_ir::{Module, Type};
use sonatina_triple::TargetTriple;
use sonatina_verifier::{VerificationLevel, VerifierConfig, verify_module};

fn parse(source: &str) -> Module {
    let source = format!("target = \"{}\"\n{source}", TargetTriple::SP1);
    let module = sonatina_parser::parse_module(&source).unwrap().module;
    let report = verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
    assert!(!report.has_errors(), "{report}");
    module
}

#[test]
fn emits_rv64_soft_float_elf_at_every_optimization_level() {
    for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2, OptLevel::Os] {
        let source = include_str!("../test_files/native_coverage.sntn")
            .replace("$NATIVE_TARGET", &TargetTriple::SP1.to_string());
        let module = sonatina_parser::parse_module(&source).unwrap().module;
        let artifact = Compile::new(module, CraneliftObjectBackend::new())
            .with_opt_level(level)
            .compile()
            .unwrap();
        let object = object::File::parse(artifact.as_bytes()).unwrap();
        assert_eq!(object.format(), object::BinaryFormat::Elf);
        assert_eq!(object.architecture(), object::Architecture::Riscv64);
        assert!(object.is_little_endian());
        assert_eq!(
            object.flags(),
            object::FileFlags::Elf {
                os_abi: 0,
                abi_version: 0,
                e_flags: 0
            }
        );
    }
}

#[test]
fn sp1_layout_has_64_bit_pointers_and_16_byte_wide_alignment() {
    let module = parse("func public %main() -> i32 {\nblock0:\n    return 0.i32;\n}");
    assert_eq!(module.ctx.type_layout.pointer_repl(), Type::I64);
    for (ty, size, alignment) in [
        (Type::I32, 4, 4),
        (Type::I64, 8, 8),
        (Type::I128, 16, 16),
        (Type::I256, 32, 16),
    ] {
        assert_eq!(module.ctx.size_of(ty).unwrap(), size);
        assert_eq!(module.ctx.align_of(ty).unwrap(), alignment);
    }
}

#[test]
fn explicit_traps_are_four_byte_ebreaks() {
    let artifact = CraneliftObjectBackend::new()
        .compile_module(
            &parse("func public %fail() {\nblock0:\n    unreachable;\n}"),
            &BackendOptions::default(),
        )
        .unwrap();
    let object = object::File::parse(artifact.as_bytes()).unwrap();
    let text = object
        .sections()
        .find(|section| section.kind() == SectionKind::Text)
        .unwrap();
    assert!(
        text.data()
            .unwrap()
            .as_chunks::<4>()
            .0
            .contains(&[0x73, 0, 0x10, 0])
    );
}

#[test]
fn text_has_no_padding_between_functions() {
    // SP1 decodes every word of executable text as an instruction, and zero
    // is not one. The object writer pads a function's alignment gap with
    // zeros, and the linker pads before a section aligned past four bytes.
    for level in [OptLevel::O0, OptLevel::O2] {
        let module = parse(include_str!("../test_files/linked_abi.sntn"));
        let artifact = Compile::new(module, CraneliftObjectBackend::new())
            .with_opt_level(level)
            .compile()
            .unwrap();
        let object = object::File::parse(artifact.as_bytes()).unwrap();
        let text = object
            .sections()
            .find(|section| section.kind() == SectionKind::Text)
            .unwrap();
        assert_eq!(text.align(), 4, "{level:?}");
        let (words, rest) = text.data().unwrap().as_chunks::<4>();
        assert!(rest.is_empty() && !words.contains(&[0; 4]), "{level:?}");
    }
}

#[test]
fn wide_divisions_call_a_local_divider() {
    let source = r#"
func public %divide(v0.*i256, v1.*i256, v2.*i128) {
block0:
    v3.i256 = mload v0 i256;
    v4.i256 = mload v1 i256;
    v5.i256 = sdiv v3 v4;
    v6.i256 = umod v5 v3;
    mstore v0 v6 i256;
    v7.i128 = mload v2 i128;
    v8.i128 = udiv v7 3.i128;
    mstore v2 v8 i128;
    return;
}
"#;
    for level in [OptLevel::O0, OptLevel::O2] {
        let artifact = Compile::new(parse(source), CraneliftObjectBackend::new())
            .with_opt_level(level)
            .compile()
            .unwrap();
        let object = object::File::parse(artifact.as_bytes()).unwrap();
        // The divider and its reciprocal table are defined in the object, so
        // nothing is imported: calls reach the divider and the divider reads
        // the table PC-relative.
        assert!(!object.symbols().any(|symbol| symbol.is_undefined()));
        let relocations: Vec<_> = object
            .sections()
            .filter(|section| section.kind() == SectionKind::Text)
            .flat_map(|section| section.relocations())
            .map(|(_, relocation)| match relocation.flags() {
                RelocationFlags::Elf { r_type } => r_type,
                flags => panic!("unexpected relocation {flags:?}"),
            })
            .collect();
        assert!(relocations.contains(&object::elf::R_RISCV_CALL_PLT));
        assert!(relocations.iter().all(|r_type| {
            [
                object::elf::R_RISCV_CALL_PLT,
                object::elf::R_RISCV_PCREL_HI20,
                object::elf::R_RISCV_PCREL_LO12_I,
            ]
            .contains(r_type)
        }));
    }
}

#[test]
fn bit_counts_compile_without_a_count_instruction() {
    let source = r#"
func public %count(v0.*i256, v1.*i64, v2.*i8) {
block0:
    v3.i256 = mload v0 i256;
    v4.i256 = clz v3;
    v5.i256 = ctz v4;
    mstore v0 v5 i256;
    v6.i64 = mload v1 i64;
    v7.i64 = clz v6;
    v8.i64 = ctz v7;
    mstore v1 v8 i64;
    v9.i8 = mload v2 i8;
    v10.i8 = clz v9;
    v11.i8 = ctz v10;
    mstore v2 v11 i8;
    return;
}
"#;
    for level in [OptLevel::O0, OptLevel::O2] {
        Compile::new(parse(source), CraneliftObjectBackend::new())
            .with_opt_level(level)
            .compile()
            .unwrap();
    }
}

#[test]
fn imports_globals_and_memory_helpers_use_pc_relative_relocations() {
    let source = r#"
global external i64 $imported;
declare external %consume(*i8);
func public %main(v0.*i8, v1.i64) -> i64 {
block0:
    memzero v0 v1;
    call %consume v0;
    v2.i64 = mload $imported i64;
    return v2;
}
func public %copy(v0.*[i64; 32], v1.*[i64; 32]) {
block0:
    v2.[i64; 32] = mload v0 [i64; 32];
    mstore v1 v2 [i64; 32];
    return;
}
"#;
    let artifact = CraneliftObjectBackend::new()
        .compile_module(&parse(source), &BackendOptions::default())
        .unwrap();
    let object = object::File::parse(artifact.as_bytes()).unwrap();
    // The SP1 runtime archive defines both memory helpers; sp1-zkvm
    // assembles its own `memcpy`.
    for name in ["consume", "imported", "memset", "memcpy"] {
        assert!(
            object
                .symbols()
                .any(|symbol| symbol.is_undefined() && symbol.name() == Ok(name)),
            "missing {name}"
        );
    }
    let mut count = 0;
    for section in object
        .sections()
        .filter(|section| section.kind() == SectionKind::Text)
    {
        for (_, relocation) in section.relocations() {
            let RelocationFlags::Elf { r_type } = relocation.flags() else {
                panic!("expected ELF relocation")
            };
            assert!(
                matches!(
                    r_type,
                    object::elf::R_RISCV_CALL_PLT
                        | object::elf::R_RISCV_PCREL_HI20
                        | object::elf::R_RISCV_PCREL_LO12_I
                ),
                "unexpected text relocation {r_type}"
            );
            count += 1;
        }
    }
    assert!(count >= 5);
}

#[cfg(feature = "jit")]
#[test]
fn jit_rejects_sp1_without_translating_it() {
    let module = parse("func public %main() -> i32 {\nblock0:\n    return 0.i32;\n}");
    let errors = CraneliftJitBackend::new()
        .compile_module(&module, &BackendOptions::default())
        .err()
        .unwrap();
    assert!(matches!(
        errors.as_slice(),
        [CraneliftError::UnsupportedTarget(_)]
    ));
}

#[test]
fn variadic_imports_are_rejected() {
    let module = parse(
        "declare external %log(i32, ...);\nfunc public %main() -> i32 {\nblock0:\n    call %log 1.i32 2.i64;\n    return 0.i32;\n}",
    );
    let errors = CraneliftObjectBackend::new()
        .compile_module(&module, &BackendOptions::default())
        .err()
        .unwrap();
    assert!(
        matches!(errors.as_slice(), [CraneliftError::Translation(text)] if text.contains("variadic")),
        "{errors:?}"
    );
}

#[test]
fn folded_functions_keep_their_pc_relative_pairs() {
    // Each load of `$value` is an `auipc` with a `PCREL_HI20` relocation and
    // a load whose `PCREL_LO12_I` relocation names that `auipc`, a place in
    // the function itself. `second` folds into `first`, whose pairs stay.
    let read = |name: &str| {
        format!(
            "func private %{name}(v0.i64) -> i64 {{\nblock0:\n    v1.i64 = mload $value i64;\n    v2.i64 = add v0 v1;\n    return v2;\n}}\n"
        )
    };
    let source = format!(
        "global private i64 $value = 5;\n{}{}func public %main(v0.i64) -> i64 {{\nblock0:\n    v1.i64 = call %first v0;\n    v2.i64 = call %second v1;\n    v3.i64 = add v1 v2;\n    return v3;\n}}\n",
        read("first"),
        read("second"),
    );
    let artifact = CraneliftObjectBackend::new()
        .compile_module(
            &parse(&source),
            &BackendOptions {
                opt_level: OptLevel::O1,
            },
        )
        .unwrap();
    let object = object::File::parse(artifact.as_bytes()).unwrap();
    let function = |name| {
        object
            .symbols()
            .find(|symbol| symbol.kind() == SymbolKind::Text && symbol.name() == Ok(name))
    };
    assert!(function("second").is_none());
    let first = function("first").unwrap();
    let first = first.address()..first.address() + first.size();
    let (mut high, mut low) = (Vec::new(), Vec::new());
    for section in object
        .sections()
        .filter(|section| section.kind() == SectionKind::Text)
    {
        for (offset, relocation) in section.relocations() {
            match relocation.flags() {
                RelocationFlags::Elf {
                    r_type: object::elf::R_RISCV_PCREL_HI20,
                } => high.push(offset),
                RelocationFlags::Elf {
                    r_type: object::elf::R_RISCV_PCREL_LO12_I,
                } => {
                    let RelocationTarget::Symbol(label) = relocation.target() else {
                        panic!("a low part names its high part's label")
                    };
                    low.push(object.symbol_by_index(label).unwrap().address());
                }
                _ => {}
            }
        }
    }
    assert!(!low.is_empty());
    for label in low {
        assert!(first.contains(&label), "{label:#x} outside {first:x?}");
        assert!(high.contains(&label), "no high part at {label:#x}");
    }
}

#[test]
fn sp1_rejects_float_operations_with_an_integer_abi() {
    let source = r#"
target = "riscv64im-succinct-zkvm-elf"
func public %add(v0.i32, v1.i32) -> i32 {
block0:
    v2.f32 = bitcast v0 f32;
    v3.f32 = bitcast v1 f32;
    v4.f32 = fadd v2 v3;
    v5.i32 = bitcast v4 i32;
    return v5;
}
"#;
    for level in [OptLevel::O0, OptLevel::O2] {
        let module = sonatina_parser::parse_module(source).unwrap().module;
        let errors = Compile::new(module, CraneliftObjectBackend::new())
            .with_opt_level(level)
            .compile()
            .unwrap_err();
        assert!(
            errors[0]
                .to_string()
                .contains("floating-point types are unsupported"),
            "{errors:?}"
        );
    }
}
