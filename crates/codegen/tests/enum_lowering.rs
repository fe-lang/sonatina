mod common;

use dir_test::{Fixture, dir_test};
use sonatina_codegen::{
    isa::evm::{EvmBackend, PushWidthPolicy, test_util::prepare_root},
    object::{CompileOptions, compile_all_objects},
    optim::Pipeline,
    transform::aggregate::{EnumTagLower, ObjectLowerToMemory},
};
use sonatina_ir::{
    I256, Immediate, Linkage, Module, Signature, Type, Value,
    builder::{ModuleBuilder, ObjectBuilder},
    func_cursor::InstInserter,
    global_variable::{GlobalVariableData, GvInitializer},
    inst::{
        control_flow::{BrTable, Return},
        data::{EnumAssertVariantRef, EnumGetTag, EnumProj, EnumSetTag, ObjAlloc, ObjLoad},
        downcast, evm,
    },
    ir_writer::ModuleWriter,
    isa::{Isa, evm::Evm, native::Native},
    module::{FuncRef, ModuleCtx},
    types::{CompoundType, EnumReprHint, EnumVariantRef, VariantData},
};
use sonatina_triple::{Architecture, EvmVersion, OperatingSystem, TargetTriple, Vendor};
use sonatina_verifier::{VerificationLevel, VerifierConfig, verify_module};

#[dir_test(dir: "$CARGO_MANIFEST_DIR/test_files/enum_lowering/", glob: "*.sntn")]
fn test_enum_lowering(fixture: Fixture<&str>) {
    let parsed = common::parse_module(fixture.path());

    let report = verify_module(
        &parsed.module,
        &VerifierConfig::for_level(VerificationLevel::Standard),
    );
    assert!(
        !report.has_errors(),
        "enum IR should verify before lowering:\n{report}"
    );

    ObjectLowerToMemory.run(&parsed.module);

    let report = verify_module(
        &parsed.module,
        &VerifierConfig {
            check_value_caches: true,
            ..VerifierConfig::for_level(VerificationLevel::Standard)
        },
    );
    assert!(
        !report.has_errors(),
        "enum lowering should preserve verifier invariants:\n{report}"
    );

    let mut writer = ModuleWriter::with_debug_provider(&parsed.module, &parsed.debug);
    snap_test!(writer.dump_string(), fixture.path());
}

#[test]
fn enum_lowering_output_is_deterministic() {
    // Each parse gets a freshly hashed declaration map, so unordered signature
    // rewrites would create the lowered structs in a different order.
    let dumps: Vec<_> = (0..8)
        .map(|_| {
            let parsed = sonatina_parser::parse_module(
                r#"
target = "evm-ethereum-osaka"

type @A = enum {
    #Some(i8),
    #None,
};

type @B = enum {
    #Some(i16),
    #None,
};

type @C = enum {
    #Some(i32),
    #None,
};

func private %a(v0.@A) {
block0:
    return;
}

func private %b(v0.@B) {
block0:
    return;
}

func private %c(v0.@C) {
block0:
    return;
}
"#,
            )
            .expect("module should parse");
            ObjectLowerToMemory.run(&parsed.module);
            ModuleWriter::new(&parsed.module).dump_string()
        })
        .collect();
    assert!(dumps.iter().all(|dump| *dump == dumps[0]), "{dumps:#?}");
}

#[test]
fn enum_tag_global_initializers_follow_lowered_types() {
    let triple = TargetTriple::new(
        Architecture::Evm,
        Vendor::Ethereum,
        OperatingSystem::Evm(EvmVersion::Osaka),
    );
    let isa = Evm::new(triple);
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let enum_ty = builder.declare_enum_type(
        "Flag",
        &[
            VariantData {
                name: "Off".to_string(),
                explicit_discriminant: Some(0),
                fields: vec![],
            },
            VariantData {
                name: "On".to_string(),
                explicit_discriminant: Some(1),
                fields: vec![],
            },
        ],
        EnumReprHint::Default,
    );
    let Type::Compound(enum_ty) = enum_ty else {
        unreachable!();
    };
    let tags_ty = builder.declare_array_type(Type::EnumTag(enum_ty), 2);
    let wrapper_ty = builder.declare_struct_type("Flags", &[tags_ty, Type::I64], false);
    let initializer = GvInitializer::make_struct(vec![
        GvInitializer::make_array(vec![
            GvInitializer::Immediate(Immediate::EnumTag {
                enum_ty,
                value: I256::zero(),
            }),
            GvInitializer::Immediate(Immediate::EnumTag {
                enum_ty,
                value: I256::from(1),
            }),
        ]),
        GvInitializer::make_imm(7i64),
    ]);
    let global = builder.declare_gv(GlobalVariableData::constant(
        "flags".to_string(),
        wrapper_ty,
        Linkage::Private,
        initializer,
    ));
    let module = builder.build();

    let before = verify_module(
        &module,
        &VerifierConfig::for_level(VerificationLevel::Standard),
    );
    assert!(
        !before.has_errors(),
        "global should initially verify:\n{before}"
    );

    assert!(ObjectLowerToMemory.run(&module));

    let after = verify_module(
        &module,
        &VerifierConfig::for_level(VerificationLevel::Standard),
    );
    assert!(
        !after.has_errors(),
        "lowered global should still verify:\n{after}"
    );
    module.ctx.with_gv_store(|store| {
        let data = store.gv_data(global);
        let Some(CompoundType::Struct(wrapper)) = data.ty.resolve_compound(&module.ctx) else {
            panic!("wrapper should remain a struct")
        };
        let Some(CompoundType::Array { elem, len: 2 }) =
            wrapper.fields[0].resolve_compound(&module.ctx)
        else {
            panic!("tag array should remain an array")
        };
        assert_eq!(elem, Type::I1);

        let Some(GvInitializer::Struct(fields)) = &data.initializer else {
            panic!("wrapper initializer should remain a struct")
        };
        let GvInitializer::Array(tags) = &fields[0] else {
            panic!("tag initializer should remain an array")
        };
        assert_eq!(
            tags,
            &vec![
                GvInitializer::Immediate(Immediate::I1(false)),
                GvInitializer::Immediate(Immediate::I1(true))
            ]
        );
    });
}

#[test]
fn enum_tag_initializers_use_original_shared_struct_fields() {
    let isa = Evm::new(TargetTriple::new(
        Architecture::Evm,
        Vendor::Ethereum,
        OperatingSystem::Evm(EvmVersion::Osaka),
    ));
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let Type::Compound(enum_ty) = builder.declare_enum_type(
        "Flag",
        &["Off", "On"].map(|name| VariantData {
            name: name.to_string(),
            explicit_discriminant: None,
            fields: vec![],
        }),
        EnumReprHint::Default,
    ) else {
        unreachable!();
    };
    let inner = builder.declare_struct_type("Inner", &[Type::EnumTag(enum_ty)], false);
    let array = builder.declare_array_type(inner, 2);
    let outer = builder.declare_struct_type("Outer", &[array, inner], false);
    let tag = GvInitializer::make_struct(vec![GvInitializer::Immediate(Immediate::EnumTag {
        enum_ty,
        value: I256::from(1),
    })]);
    let initializer = GvInitializer::make_struct(vec![
        GvInitializer::make_array(vec![tag.clone(), tag.clone()]),
        tag,
    ]);
    for name in ["first", "second"] {
        builder.declare_gv(GlobalVariableData::constant(
            name.to_string(),
            outer,
            Linkage::Private,
            initializer.clone(),
        ));
    }
    let function = builder
        .declare_function(Signature::new_unit(
            "accept_outer",
            Linkage::Private,
            &[builder.ptr_type(outer)],
        ))
        .unwrap();
    let mut fb = builder.func_builder::<InstInserter>(function);
    let entry = fb.append_block();
    fb.switch_to_block(entry);
    fb.insert_inst_no_result(Return::new_unit(isa.inst_set()));
    fb.seal_all();
    fb.finish();
    let module = builder.build();
    let config = VerifierConfig::for_level(VerificationLevel::Standard);
    let before = verify_module(&module, &config);
    assert!(!before.has_errors(), "{before}");

    assert!(ObjectLowerToMemory.run(&module));
    let after = verify_module(&module, &config);
    assert!(!after.has_errors(), "{after}");
    let tag = GvInitializer::make_struct(vec![GvInitializer::make_imm(true)]);
    let expected = GvInitializer::make_struct(vec![
        GvInitializer::make_array(vec![tag.clone(), tag.clone()]),
        tag,
    ]);
    module.ctx.with_gv_store(|store| {
        for global in store.all_gv_refs() {
            assert_eq!(store.gv_data(global).initializer.as_ref(), Some(&expected));
        }
    });
    assert!(!ObjectLowerToMemory.run(&module));
}

#[test]
fn enum_helpers_compile_through_evm_pipeline() {
    let parsed = sonatina_parser::parse_module(
        r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func private %make_some(v0.i256) -> objref<@OptionI256> {
block0:
    v1.objref<@OptionI256> = obj.alloc @OptionI256;
    enum.write_variant v1 #Some (v0);
    return v1;
}

func public %entry(v0.i256) -> i256 {
block0:
    v1.objref<@OptionI256> = call %make_some v0;
    v2.objref<@OptionI256> = enum.assert_variant_ref v1 #Some;
    v3.objref<i256> = enum.proj v2 #Some 0.i8;
    v4.i256 = obj.load v3;
    return v4;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#,
    )
    .expect("module should parse");

    let report = verify_module(
        &parsed.module,
        &VerifierConfig::for_level(VerificationLevel::Standard),
    );
    assert!(
        !report.has_errors(),
        "enum IR should verify before codegen:\n{report}"
    );

    let opts = CompileOptions {
        fixup_policy: PushWidthPolicy::MinimalRelax,
        emit_symtab: false,
        emit_observability: false,
        emit_lowering: false,
        emit_geas: false,
        verifier_cfg: VerifierConfig::for_level(VerificationLevel::Fast),
    };
    let backend = test_backend();
    compile_all_objects(&parsed.module, &backend, &opts).expect("compile should succeed");

    let prepared = prepare_root(
        &parsed.module,
        &backend,
        lookup_func(&parsed.module, "entry"),
    )
    .expect("prepare should succeed");
    assert_no_live_enum_ir(prepared.module());
    let entry = lookup_func(prepared.module(), "entry");
    let make_some = lookup_func(prepared.module(), "make_some");
    for func_ref in [entry, make_some] {
        prepared.module().func_store.view(func_ref, |func| {
            assert!(
                func.layout.iter_all_insts().all(|inst| {
                    downcast::<&evm::EvmMalloc>(func.inst_set(), func.dfg.inst(inst)).is_none()
                }),
                "enum helper chain should not force heap materialization",
            );
        });
    }
}

#[test]
fn optimization_pipeline_preserves_enum_assert_variant_ref_proofs() {
    let mut parsed = sonatina_parser::parse_module(
        r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func private %entry(v0.i256) -> i256 {
block0:
    v1.objref<@OptionI256> = obj.alloc @OptionI256;
    enum.write_variant v1 #Some (v0);
    v2.objref<@OptionI256> = enum.assert_variant_ref v1 #Some;
    v3.objref<i256> = enum.proj v2 #Some 0.i8;
    v4.i256 = obj.load v3;
    return v4;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#,
    )
    .expect("module should parse");

    Pipeline::speed().run(&mut parsed.module);

    let report = verify_module(
        &parsed.module,
        &VerifierConfig::for_level(VerificationLevel::Full),
    );
    assert!(
        !report.has_errors(),
        "optimization pipeline must preserve enum assert proofs:\n{report}"
    );
}

#[test]
fn optimization_pipeline_preserves_branch_proven_nested_enum_payload_loads() {
    let mut parsed = sonatina_parser::parse_module(
        r#"
target = "evm-ethereum-osaka"

type @Inner = enum {
    #None,
    #Some(i256),
};

type @Outer = enum {
    #None,
    #Some(@Inner),
};

func private %entry(v0.objref<@Outer>) -> i256 {
block0:
    v1.enumtag(@Outer) = enum.get_tag v0;
    br_table v1 block2 (1.enumtag(@Outer) block1) (0.enumtag(@Outer) block2);

block1:
    v2.objref<@Outer> = enum.assert_variant_ref v0 #Some;
    v3.objref<@Inner> = enum.proj v2 #Some 0.i8;
    v4.@Inner = obj.load v3;
    return 0.i256;

block2:
    return 0.i256;
}
"#,
    )
    .expect("module should parse");

    Pipeline::speed().run(&mut parsed.module);

    let report = verify_module(
        &parsed.module,
        &VerifierConfig::for_level(VerificationLevel::Full),
    );
    assert!(
        !report.has_errors(),
        "optimization pipeline must preserve branch-proven nested enum payload loads:\n{report}"
    );
}

#[test]
fn enum_tag_br_table_cases_compile_through_evm_codegen() {
    let triple = TargetTriple::new(
        Architecture::Evm,
        Vendor::Ethereum,
        OperatingSystem::Evm(EvmVersion::Osaka),
    );
    let isa = Evm::new(triple);
    let mut builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let is = isa.inst_set();
    let option_ty = builder.declare_enum_type(
        "OptionI256",
        &[
            VariantData {
                name: "None".to_string(),
                explicit_discriminant: Some(0),
                fields: vec![],
            },
            VariantData {
                name: "Some".to_string(),
                explicit_discriminant: Some(1),
                fields: vec![Type::I256],
            },
        ],
        EnumReprHint::Default,
    );
    let Type::Compound(option_enum_ty) = option_ty else {
        panic!("enum type must be compound");
    };
    let option_objref_ty = builder.objref_type(option_ty);
    let some_variant = EnumVariantRef::new(option_enum_ty, 1);
    let none_variant = EnumVariantRef::new(option_enum_ty, 0);
    let func_ref = builder
        .declare_function(Signature::new_single(
            "entry",
            Linkage::Public,
            &[],
            Type::I256,
        ))
        .expect("function declaration should succeed");

    {
        let mut fb = builder.func_builder::<InstInserter>(func_ref);
        let entry = fb.append_block();
        let some_block = fb.append_block();
        let none_block = fb.append_block();
        let default_block = fb.append_block();
        let some_case = fb.make_imm_value(Immediate::EnumTag {
            enum_ty: option_enum_ty,
            value: I256::from(1),
        });
        let none_case = fb.make_imm_value(Immediate::EnumTag {
            enum_ty: option_enum_ty,
            value: I256::from(0),
        });
        let field_idx = fb.make_imm_value(0i8);
        let zero = fb.make_imm_value(I256::zero());
        let fallback = fb.make_imm_value(I256::from(7));

        fb.switch_to_block(entry);
        let option = fb.insert_inst(ObjAlloc::new(is, option_ty), option_objref_ty);
        fb.insert_inst_no_result(EnumSetTag::new(is, option, none_variant));
        let tag = fb.insert_inst(EnumGetTag::new(is, option), Type::EnumTag(option_enum_ty));
        fb.insert_inst_no_result(BrTable::new(
            is,
            tag,
            Some(default_block),
            vec![(some_case, some_block), (none_case, none_block)],
        ));

        fb.switch_to_block(some_block);
        let asserted = fb.insert_inst(
            EnumAssertVariantRef::new(is, option, some_variant),
            option_objref_ty,
        );
        let field = fb.insert_inst(
            EnumProj::new(is, asserted, some_variant, field_idx),
            builder.objref_type(Type::I256),
        );
        let loaded = fb.insert_inst(ObjLoad::new(is, field), Type::I256);
        fb.insert_return(loaded);

        fb.switch_to_block(none_block);
        fb.insert_return(zero);

        fb.switch_to_block(default_block);
        fb.insert_return(fallback);

        fb.seal_all();
        fb.finish();
    }

    let mut object = ObjectBuilder::new("Contract");
    object.section("runtime").entry(func_ref);
    object
        .declare(&mut builder)
        .expect("object declaration should succeed");
    let module = builder.build();

    let opts = CompileOptions {
        fixup_policy: PushWidthPolicy::MinimalRelax,
        emit_symtab: false,
        emit_observability: false,
        emit_lowering: false,
        emit_geas: false,
        verifier_cfg: VerifierConfig::for_level(VerificationLevel::Full),
    };
    let backend = test_backend();
    compile_all_objects(&module, &backend, &opts).expect("compile should succeed");
    let prepared = prepare_root(&module, &backend, func_ref).expect("prepare should succeed");
    assert_no_live_enum_ir(prepared.module());
}

fn lookup_func(module: &Module, name: &str) -> FuncRef {
    module
        .funcs()
        .into_iter()
        .find(|&func_ref| module.ctx.func_sig(func_ref, |sig| sig.name() == name))
        .expect("function should exist")
}

fn assert_no_live_enum_ir(module: &Module) {
    for func_ref in module.funcs() {
        let sig = module
            .ctx
            .get_sig(func_ref)
            .expect("signature should exist");
        for &ty in sig.args().iter().chain(sig.ret_tys().iter()) {
            assert!(
                !type_contains_live_enum(module, ty),
                "signature still contains enum type"
            );
        }

        module.func_store.view(func_ref, |func| {
            for value in func.dfg.value_ids() {
                assert!(
                    !type_contains_live_enum(module, func.dfg.value_ty(value)),
                    "value {:?} still contains enum type",
                    value
                );
                if let sonatina_ir::Value::Immediate { imm, .. } = func.dfg.value(value) {
                    assert!(
                        !type_contains_live_enum(module, imm.ty()),
                        "immediate {:?} still contains enum type",
                        value
                    );
                }
            }

            for block in func.layout.iter_block() {
                for inst in func.layout.iter_inst(block) {
                    assert!(
                        downcast::<&sonatina_ir::inst::data::EnumMake>(
                            func.inst_set(),
                            func.dfg.inst(inst)
                        )
                        .is_none()
                            && downcast::<&sonatina_ir::inst::data::EnumTag>(
                                func.inst_set(),
                                func.dfg.inst(inst)
                            )
                            .is_none()
                            && downcast::<&sonatina_ir::inst::data::EnumIsVariant>(
                                func.inst_set(),
                                func.dfg.inst(inst)
                            )
                            .is_none()
                            && downcast::<&sonatina_ir::inst::data::EnumAssertVariant>(
                                func.inst_set(),
                                func.dfg.inst(inst)
                            )
                            .is_none()
                            && downcast::<&sonatina_ir::inst::data::EnumAssertVariantRef>(
                                func.inst_set(),
                                func.dfg.inst(inst)
                            )
                            .is_none()
                            && downcast::<&sonatina_ir::inst::data::EnumExtract>(
                                func.inst_set(),
                                func.dfg.inst(inst)
                            )
                            .is_none()
                            && downcast::<&sonatina_ir::inst::data::EnumSetTag>(
                                func.inst_set(),
                                func.dfg.inst(inst)
                            )
                            .is_none()
                            && downcast::<&sonatina_ir::inst::data::EnumWriteVariant>(
                                func.inst_set(),
                                func.dfg.inst(inst)
                            )
                            .is_none()
                            && downcast::<&sonatina_ir::inst::data::EnumGetTag>(
                                func.inst_set(),
                                func.dfg.inst(inst)
                            )
                            .is_none()
                            && downcast::<&sonatina_ir::inst::data::EnumProj>(
                                func.inst_set(),
                                func.dfg.inst(inst)
                            )
                            .is_none(),
                        "live enum instruction remained after codegen preparation"
                    );
                }
            }
        });
    }
}

fn type_contains_live_enum(module: &Module, ty: Type) -> bool {
    match ty {
        Type::EnumTag(_) => true,
        Type::Compound(cmpd_ref) => match module
            .ctx
            .with_ty_store(|store| store.resolve_compound(cmpd_ref).clone())
        {
            CompoundType::Enum(_) => true,
            CompoundType::Array { elem, .. }
            | CompoundType::Ptr(elem)
            | CompoundType::ObjRef(elem)
            | CompoundType::ConstRef(elem) => type_contains_live_enum(module, elem),
            CompoundType::Struct(data) => data
                .fields
                .iter()
                .copied()
                .any(|field| type_contains_live_enum(module, field)),
            CompoundType::Func { args, ret_tys } => args
                .iter()
                .chain(ret_tys.iter())
                .copied()
                .any(|nested| type_contains_live_enum(module, nested)),
        },
        _ => false,
    }
}

fn test_backend() -> EvmBackend {
    let triple = TargetTriple::new(
        Architecture::Evm,
        Vendor::Ethereum,
        OperatingSystem::Evm(EvmVersion::Osaka),
    );
    EvmBackend::new(Evm::new(triple))
}

#[test]
fn layout_queries_preserve_types_and_match_enum_legalization() {
    for native in [false, true] {
        let ctx = if native {
            ModuleCtx::new(&Native::new(TargetTriple::new(
                Architecture::Aarch64,
                Vendor::Unknown,
                OperatingSystem::Native,
            )))
        } else {
            ModuleCtx::new(&Evm::new(TargetTriple::new(
                Architecture::Evm,
                Vendor::Ethereum,
                OperatingSystem::Evm(EvmVersion::Cancun),
            )))
        };
        let builder = ModuleBuilder::new(ctx);
        let choice = builder.declare_enum_type(
            "Choice",
            &[
                VariantData {
                    name: "A".into(),
                    explicit_discriminant: None,
                    fields: vec![Type::I8],
                },
                VariantData {
                    name: "B".into(),
                    explicit_discriminant: None,
                    fields: vec![Type::I64, Type::I8],
                },
            ],
            EnumReprHint::Default,
        );
        let array = builder.declare_array_type(choice, 2);
        let wrapper = builder.declare_struct_type("Wrapper", &[Type::I8, array, Type::I8], false);
        let outer = builder.declare_enum_type(
            "Outer",
            &[
                VariantData {
                    name: "Some".into(),
                    explicit_discriminant: None,
                    fields: vec![choice],
                },
                VariantData {
                    name: "None".into(),
                    explicit_discriminant: None,
                    fields: vec![],
                },
            ],
            EnumReprHint::Default,
        );
        let signature = builder
            .declare_function(Signature::new(
                "observe",
                Linkage::External,
                &[choice, array, wrapper, outer],
                &[],
            ))
            .unwrap();
        let module = builder.build();
        let before = ModuleWriter::new(&module).dump_string();
        let sizes = [choice, array, wrapper, outer].map(|ty| module.ctx.size_of(ty).ok());
        if native {
            // Natively the variants share one payload, from the i64's offset.
            assert_eq!(sizes, [Some(24), Some(48), Some(64), Some(32)]);
            let offset = |ty, variant, field| {
                module
                    .ctx
                    .enum_variant_field_offset(ty, variant, field)
                    .map(|(offset, _)| offset)
            };
            assert_eq!(offset(choice, 0, 0), Some(8));
            assert_eq!(offset(choice, 1, 0), Some(8));
            assert_eq!(offset(choice, 1, 1), Some(16));
            assert_eq!(offset(choice, 1, 2), None);
            assert_eq!(offset(choice, 2, 0), None);
            assert_eq!(offset(outer, 0, 0), Some(8));
            assert_eq!(module.ctx.aggregate_elem_offset(array, 1).unwrap().0, 24);
            assert_eq!(module.ctx.aggregate_elem_offset(wrapper, 1).unwrap().0, 8);
            assert_eq!(module.ctx.aggregate_elem_offset(wrapper, 2).unwrap().0, 56);
            assert_eq!(ModuleWriter::new(&module).dump_string(), before);
            EnumTagLower.run(&module);
            let args = module.ctx.func_sig(signature, |sig| sig.args().to_vec());
            let lowered: Vec<_> = args.iter().map(|&ty| module.ctx.size_of(ty).ok()).collect();
            assert_eq!(lowered, sizes);
        } else {
            assert!(ObjectLowerToMemory.run(&module));
            let args = module.ctx.func_sig(signature, |sig| sig.args().to_vec());
            let sizes = args.iter().map(|&ty| module.ctx.size_of(ty).unwrap());
            // `{ tag, i64, i8 }`: `A`'s i8 shares the word of `B`'s i64.
            assert!(sizes.eq([96, 192, 256, 128]));
            let offset = |ty, index| module.ctx.aggregate_elem_offset(ty, index).unwrap().0;
            assert_eq!(module.ctx.aggregate_len(args[0]), Some(3));
            assert_eq!(offset(args[0], 1), 32);
            assert_eq!(offset(args[0], 2), 64);
            assert_eq!(offset(args[1], 1), 96);
            assert_eq!(offset(args[2], 1), 32);
            assert_eq!(offset(args[2], 2), 224);
            assert_eq!(offset(args[3], 1), 32);
        }
    }
}

#[test]
fn enum_tags_lay_out_without_their_enums() {
    let source = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/test_files/enum_lowering/recursive_tags.sntn"
    ))
    .unwrap()
    .replace("evm-ethereum-osaka", "aarch64-unknown-native");
    let parsed = sonatina_parser::parse_module(&source).unwrap();
    for (name, tag) in [("Loop", Type::I1), ("Ping", Type::I1), ("Pong", Type::I8)] {
        let ctx = &parsed.module.ctx;
        let enum_ty = ctx.with_ty_store(|store| store.lookup_enum(name)).unwrap();
        let tag_ty = ctx.with_ty_store(|store| store.enum_data(enum_ty).unwrap().tag_ty());
        assert_eq!(tag_ty, tag);
        // A one-byte tag, then one payload holding a one-byte tag.
        assert_eq!(ctx.size_of(Type::Compound(enum_ty)).unwrap(), 2);
        assert_eq!(
            ctx.enum_variant_field_offset(Type::Compound(enum_ty), 0, 0)
                .map(|(offset, _)| offset),
            Some(1)
        );
    }
}

#[test]
fn native_tag_lowering_merges_colliding_tags() {
    let source = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/test_files/enum_lowering/tag_immediates.sntn"
    ))
    .unwrap()
    .replace("evm-ethereum-osaka", "aarch64-unknown-native");
    let module = sonatina_parser::parse_module(&source).unwrap().module;
    let func = lookup_func(&module, "both_set");
    // Move every use of `1.enumtag(@Flag)` to a value missing from the cache.
    module.func_store.modify(func, |function| {
        let enum_ty = function
            .ctx()
            .with_ty_store(|store| store.lookup_enum("Flag"))
            .unwrap();
        let imm = Immediate::EnumTag {
            enum_ty,
            value: I256::one(),
        };
        let uncached = function
            .dfg
            .make_value(Value::Immediate { imm, ty: imm.ty() });
        function
            .dfg
            .change_to_alias(function.dfg.immediates[&imm], uncached);
    });

    EnumTagLower.run(&module);

    // Natively `enum.tag` keeps producing the lowered tag, which type checks reject.
    let report = verify_module(
        &module,
        &VerifierConfig {
            check_value_caches: true,
            ..VerifierConfig::for_level(VerificationLevel::Fast)
        },
    );
    assert!(!report.has_errors(), "{report}");
    // Both enums' tags and the returned constants are `0.i1` and `1.i1`.
    let imms: Vec<_> = module.func_store.view(func, |function| {
        function
            .dfg
            .values_iter()
            .filter_map(|(_, value)| match value {
                Value::Immediate { imm, .. } => Some(*imm),
                _ => None,
            })
            .collect()
    });
    assert_eq!(imms.len(), 2, "{imms:?}");
    assert!(imms.iter().all(|imm| imm.ty() == Type::I1), "{imms:?}");
}
