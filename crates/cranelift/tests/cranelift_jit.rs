#![allow(clippy::crosspointer_transmute)]

// Shared with the EVM execution tests in sonatina-codegen.
#[path = "../../codegen/tests/alias_execution/mod.rs"]
mod alias_execution;
#[path = "../../codegen/tests/zero_values/mod.rs"]
mod zero_values;

#[path = "cranelift/abi.rs"]
mod abi;
#[path = "cranelift/casts.rs"]
mod casts;
#[path = "cranelift/float.rs"]
mod float;
#[path = "cranelift/globals.rs"]
mod globals;
#[path = "cranelift/i256.rs"]
mod i256;
#[path = "cranelift/memory.rs"]
mod memory;
#[path = "cranelift/object_alias.rs"]
mod object_alias;
#[path = "cranelift/references.rs"]
mod references;
#[path = "cranelift/scalar.rs"]
mod scalar;
#[path = "cranelift/tail_calls.rs"]
mod tail_calls;
#[path = "cranelift/control_flow.rs"]
mod wide_control_flow;

use sonatina_codegen::{
    Compile, OptLevel,
    backend::{Backend, BackendOptions},
};
use sonatina_cranelift::{CraneliftError, CraneliftJitArtifact, CraneliftJitBackend};
use sonatina_ir::{
    I256, Immediate, Linkage, Signature, Type, U256,
    builder::ModuleBuilder,
    func_cursor::InstInserter,
    global_variable::{GlobalVariableData, GvInitializer},
    inst::{arith, cast, cmp, control_flow, data, logic},
    isa::{Isa, native::Native},
    module::ModuleCtx,
    types::{EnumReprHint, EnumVariantRef, VariantData},
};
use sonatina_triple::{Architecture, OperatingSystem, TargetTriple, Vendor};
use sonatina_verifier::{VerificationLevel, VerifierConfig, verify_module};

fn native_isa() -> Native {
    let architecture = if cfg!(target_arch = "x86_64") {
        Architecture::X86_64
    } else if cfg!(target_arch = "aarch64") {
        Architecture::Aarch64
    } else {
        panic!("Cranelift tests require an x86_64 or aarch64 host")
    };
    Native::new(TargetTriple::new(
        architecture,
        Vendor::Unknown,
        OperatingSystem::Native,
    ))
}

fn parse_native_module(source: &str) -> sonatina_ir::Module {
    sonatina_parser::parse_module(&format!("target = \"{}\"\n{source}", native_isa().triple()))
        .expect("native IR should parse")
        .module
}

fn parse_verified_native_module(source: &str) -> sonatina_ir::Module {
    let module = parse_native_module(source);
    let report = verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
    assert!(!report.has_errors(), "{report}");
    module
}

/// Asserts `actual` holds `expected`'s bytes outside `padding`: bytes no
/// field covers, which copies and `enum.make` leave as they are.
#[track_caller]
fn assert_fields_eq(
    actual: &[u8],
    expected: &[u8],
    padding: impl IntoIterator<Item = std::ops::Range<usize>>,
    message: impl std::fmt::Display,
) {
    let (mut actual, mut expected) = (actual.to_vec(), expected.to_vec());
    for range in padding {
        actual[range.clone()].fill(0);
        expected[range].fill(0);
    }
    assert_eq!(actual, expected, "{message}");
}

fn compile_add() -> CraneliftJitArtifact {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let function = builder
        .declare_function(Signature::new_single(
            "add_i64",
            Linkage::Public,
            &[Type::I64, Type::I64],
            Type::I64,
        ))
        .unwrap();
    let mut function_builder = builder.func_builder::<InstInserter>(function);
    let entry = function_builder.append_block();
    function_builder.switch_to_block(entry);
    let sum = function_builder.insert_inst(
        arith::Add::new(
            instructions,
            function_builder.args()[0],
            function_builder.args()[1],
        ),
        Type::I64,
    );
    function_builder.insert_inst_no_result(control_flow::Return::new_single(instructions, sum));
    function_builder.seal_all();
    function_builder.finish();

    Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("JIT compilation should succeed")
}

#[test]
fn jit_executes_a_native_c_abi_function() {
    let artifact = compile_add();
    let address = artifact
        .function_address("add_i64")
        .expect("compiled function should be addressable");
    let add: unsafe extern "C" fn(i64, i64) -> i64 = unsafe { std::mem::transmute(address) };

    assert_eq!(unsafe { add(3, 4) }, 7);
    assert_eq!(unsafe { add(-10, 25) }, 15);
}

#[test]
fn memzero_uses_i256_addresses_and_lengths() {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let function = builder
        .declare_function(Signature::new_unit(
            "zero_memory",
            Linkage::Public,
            &[Type::I256, Type::I256],
        ))
        .unwrap();
    let mut function_builder = builder.func_builder::<InstInserter>(function);
    let entry = function_builder.append_block();
    function_builder.switch_to_block(entry);
    function_builder.insert_inst_no_result(data::Memzero::new(
        instructions,
        function_builder.args()[0],
        function_builder.args()[1],
    ));
    function_builder.insert_inst_no_result(control_flow::Return::new_unit(instructions));
    function_builder.seal_all();
    function_builder.finish();

    let artifact = Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("memzero should compile");
    let address = artifact.function_address("zero_memory").unwrap();
    let zero_memory: unsafe extern "C" fn(*const u64, *const u64) =
        unsafe { std::mem::transmute(address) };

    let mut bytes = [0xa5u8; 8];
    let dest = [bytes[2..].as_mut_ptr() as usize as u64, 0, 0, 0];
    let len = [3, 0, 0, 0];
    unsafe { zero_memory(dest.as_ptr(), len.as_ptr()) };
    assert_eq!(bytes, [0xa5, 0xa5, 0, 0, 0, 0xa5, 0xa5, 0xa5]);
}

#[test]
fn memzero_accepts_pointer_destinations() {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let pointer_type = builder.ptr_type(Type::I8);
    let function = builder
        .declare_function(Signature::new_unit(
            "zero_memory",
            Linkage::Public,
            &[pointer_type, Type::I64],
        ))
        .unwrap();
    let mut function_builder = builder.func_builder::<InstInserter>(function);
    let entry = function_builder.append_block();
    function_builder.switch_to_block(entry);
    function_builder.insert_inst_no_result(data::Memzero::new(
        instructions,
        function_builder.args()[0],
        function_builder.args()[1],
    ));
    function_builder.insert_inst_no_result(control_flow::Return::new_unit(instructions));
    function_builder.seal_all();
    function_builder.finish();

    let artifact = Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("memzero should compile");
    let address = artifact.function_address("zero_memory").unwrap();
    let zero_memory: unsafe extern "C" fn(*mut u8, u64) = unsafe { std::mem::transmute(address) };

    let mut bytes = [0xa5u8; 4];
    unsafe { zero_memory(bytes[1..].as_mut_ptr(), 2) };
    assert_eq!(bytes, [0xa5, 0, 0, 0xa5]);
}

#[test]
fn function_address_is_scoped_to_the_artifact() {
    let isa = native_isa();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    builder
        .declare_function(Signature::new_single(
            "external_function",
            Linkage::External,
            &[],
            Type::I64,
        ))
        .unwrap();
    let artifact = Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("external declaration should compile");
    assert!(artifact.function_address("missing").is_none());
    assert!(artifact.function_address("external_function").is_none());

    let artifact = compile_add();
    assert!(artifact.function_address("add_i64").is_some());
}

#[test]
fn enum_tag_constant_initializers_are_legalized_before_emission() {
    let isa = native_isa();
    let instructions = isa.inst_set();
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
    let tag_ty = Type::EnumTag(enum_ty);
    let tags_ty = builder.declare_array_type(tag_ty, 2);
    let global = builder.declare_gv(GlobalVariableData::constant(
        "FLAGS".to_string(),
        tags_ty,
        Linkage::Private,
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
    ));
    let function = builder
        .declare_function(Signature::new_single(
            "read_flag",
            Linkage::Public,
            &[],
            tag_ty,
        ))
        .unwrap();
    let tags_ref_ty = builder.constref_type(tags_ty);
    let tag_ref_ty = builder.constref_type(tag_ty);
    let mut function_builder = builder.func_builder::<InstInserter>(function);
    let entry = function_builder.append_block();
    function_builder.switch_to_block(entry);
    let index = function_builder.make_imm_value(1i64);
    let tags = function_builder.insert_inst(
        data::ConstRef::new(instructions, global.into()),
        tags_ref_ty,
    );
    let tag =
        function_builder.insert_inst(data::ConstIndex::new(instructions, tags, index), tag_ref_ty);
    let tag = function_builder.insert_inst(data::ConstLoad::new(instructions, tag), tag_ty);
    function_builder.insert_inst_no_result(control_flow::Return::new_single(instructions, tag));
    function_builder.seal_all();
    function_builder.finish();

    let artifact = Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("enum-tag constant should compile");
    let address = artifact.function_address("read_flag").unwrap();
    let read_flag: unsafe extern "C" fn() -> u8 = unsafe { std::mem::transmute(address) };
    assert_eq!(unsafe { read_flag() }, 1);
}

#[test]
fn enum_instructions_are_legalized_before_translation() {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let option_type = builder.declare_enum_type(
        "OptionI64",
        &[
            VariantData {
                name: "None".to_string(),
                explicit_discriminant: Some(0),
                fields: vec![],
            },
            VariantData {
                name: "Some".to_string(),
                explicit_discriminant: Some(1),
                fields: vec![],
            },
        ],
        EnumReprHint::Default,
    );
    let option_enum = match option_type {
        Type::Compound(option_enum) => option_enum,
        _ => panic!("enum type should be compound"),
    };
    let option_ref_type = builder.objref_type(option_type);
    let none_variant = EnumVariantRef::new(option_enum, 0);
    let function = builder
        .declare_function(Signature::new_single(
            "enum_branch",
            Linkage::Public,
            &[],
            Type::I64,
        ))
        .unwrap();
    let mut function_builder = builder.func_builder::<InstInserter>(function);
    let entry = function_builder.append_block();
    let some_block = function_builder.append_block();
    let none_block = function_builder.append_block();
    let default_block = function_builder.append_block();
    function_builder.switch_to_block(entry);
    let option = function_builder.insert_inst(
        data::ObjAlloc::new(instructions, option_type),
        option_ref_type,
    );
    function_builder.insert_inst_no_result(data::EnumSetTag::new(
        instructions,
        option,
        none_variant,
    ));
    let tag = function_builder.insert_inst(
        data::EnumGetTag::new(instructions, option),
        Type::EnumTag(option_enum),
    );
    let none_case = function_builder.make_imm_value(Immediate::EnumTag {
        enum_ty: option_enum,
        value: I256::zero(),
    });
    let some_case = function_builder.make_imm_value(Immediate::EnumTag {
        enum_ty: option_enum,
        value: I256::from(1),
    });
    function_builder.insert_inst_no_result(control_flow::BrTable::new(
        instructions,
        tag,
        Some(default_block),
        vec![(some_case, some_block), (none_case, none_block)],
    ));

    for (block, result) in [
        (some_block, 11i64),
        (none_block, 22i64),
        (default_block, 33i64),
    ] {
        function_builder.switch_to_block(block);
        let result = function_builder.make_imm_value(result);
        function_builder
            .insert_inst_no_result(control_flow::Return::new_single(instructions, result));
    }
    function_builder.seal_all();
    function_builder.finish();

    let artifact = Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("enum instructions should be legalized");
    let address = artifact.function_address("enum_branch").unwrap();
    let function: unsafe extern "C" fn() -> i64 = unsafe { std::mem::transmute(address) };
    assert_eq!(unsafe { function() }, 22);
}

#[test]
fn views_of_host_memory_are_objects_in_place() {
    // One `%bump` serves a local object and a view of host memory; a raw load
    // after a store through a view reads the stored value, also when the view
    // is of an `alloca`.
    let source = r#"
type @Rec = { i8, i64, i256 };
func private %bump(v0.objref<@Rec>, v1.i64) {
block0:
    v2.objref<i64> = obj.proj v0 1.i8;
    v3.i64 = obj.load v2;
    v4.i64 = add v3 v1;
    obj.store v2 v4;
    v5.objref<i256> = obj.proj v0 2.i8;
    v6.i256 = zext v4 i256;
    obj.store v5 v6;
    return;
}
func public %bump_host(v10.*i8, v1.i64) {
block0:
    v0.*@Rec = bitcast v10 *@Rec;
    v2.objref<@Rec> = obj.from_ptr v0;
    call %bump v2 v1;
    return;
}
func public %bump_local(v1.i64) -> i64 {
block0:
    v0.objref<@Rec> = obj.alloc @Rec;
    v4.@Rec = agg.make @Rec 0.i8 0.i64 0.i256;
    obj.store v0 v4;
    call %bump v0 v1;
    v5.objref<i64> = obj.proj v0 1.i8;
    v6.i64 = obj.load v5;
    return v6;
}
func public %store_through_view(v10.*i8) -> i64 {
block0:
    v0.*@Rec = bitcast v10 *@Rec;
    v1.*i64 = gep v0 0.i64 1.i64;
    mstore v1 1.i64 i64;
    v2.objref<@Rec> = obj.from_ptr v0;
    v3.objref<i64> = obj.proj v2 1.i8;
    obj.store v3 5.i64;
    v4.i64 = mload v1 i64;
    return v4;
}
func public %view_alloca(v1.i64) -> i64 {
block0:
    v0.*@Rec = alloca @Rec;
    v2.objref<@Rec> = obj.from_ptr v0;
    v3.objref<i64> = obj.proj v2 1.i8;
    v4.*i64 = gep v0 0.i64 1.i64;
    obj.store v3 v1;
    v5.i64 = mload v4 i64;
    mstore v4 7.i64 i64;
    v6.i64 = obj.load v3;
    obj.store v3 9.i64;
    v7.i64 = mload v4 i64;
    v8.i64 = mul v5 100.i64;
    v9.i64 = mul v6 10.i64;
    v10.i64 = add v8 v9;
    v11.i64 = add v10 v7;
    return v11;
}
"#;
    #[repr(C, align(16))]
    struct Rec([u8; 48]);
    for level in [OptLevel::O0, OptLevel::O2] {
        let artifact = Compile::new(
            parse_verified_native_module(source),
            CraneliftJitBackend::new(),
        )
        .with_opt_level(level)
        .compile()
        .unwrap();
        let function = |name| artifact.function_address(name).unwrap();
        let bump_host: unsafe extern "C" fn(*mut Rec, i64) =
            unsafe { std::mem::transmute(function("bump_host")) };
        let bump_local: unsafe extern "C" fn(i64) -> i64 =
            unsafe { std::mem::transmute(function("bump_local")) };
        let store_through_view: unsafe extern "C" fn(*mut Rec) -> i64 =
            unsafe { std::mem::transmute(function("store_through_view")) };
        let view_alloca: unsafe extern "C" fn(i64) -> i64 =
            unsafe { std::mem::transmute(function("view_alloca")) };
        let mut rec = Rec([0; 48]);
        unsafe { bump_host(&mut rec, 7) };
        unsafe { bump_host(&mut rec, 7) };
        assert_eq!(rec.0[8..16], 14i64.to_le_bytes(), "{level:?}");
        let mut wide = [0; 32];
        wide[0] = 14;
        assert_eq!(rec.0[16..48], wide, "{level:?}");
        assert_eq!(unsafe { bump_local(3) }, 3, "{level:?}");
        assert_eq!(unsafe { store_through_view(&mut rec) }, 5, "{level:?}");
        // Raw and object accesses of the `alloca` each read the other's store.
        assert_eq!(unsafe { view_alloca(5) }, 579, "{level:?}");
    }
}

#[test]
fn enum_variants_share_payload_storage() {
    // An i8 tag, then every variant's payload from offset 16, the i256's
    // alignment: `Pair`'s fields lie inside `Some`'s.
    let source = r#"
type @Choice = enum { #None, #Some(i256), #Pair(i8, i64) };
func public %write_pair(v10.*i8, v1.i64) {
block0:
    v0.*@Choice = bitcast v10 *@Choice;
    v2.objref<@Choice> = obj.alloc @Choice;
    enum.write_variant v2 #Pair (3.i8, v1);
    v3.@Choice = obj.load v2;
    mstore v0 v3 @Choice;
    return;
}
func public %write_some(v10.*i8, v1.i64) {
block0:
    v0.*@Choice = bitcast v10 *@Choice;
    v2.objref<@Choice> = obj.alloc @Choice;
    enum.set_tag v2 #Some;
    v3.objref<i256> = enum.proj v2 #Some 0.i8;
    v4.i256 = zext v1 i256;
    obj.store v3 v4;
    v5.@Choice = obj.load v2;
    mstore v0 v5 @Choice;
    return;
}
func public %read(v10.*i8) -> i64 {
block0:
    v0.*@Choice = bitcast v10 *@Choice;
    v1.@Choice = mload v0 @Choice;
    v2.i1 = enum.is_variant v1 #Pair;
    br v2 block1 block2;
block1:
    enum.assert_variant v1 #Pair;
    v3.i64 = enum.extract v1 #Pair 1.i8;
    return v3;
block2:
    v4.i1 = enum.is_variant v1 #Some;
    br v4 block3 block4;
block3:
    enum.assert_variant v1 #Some;
    v5.i256 = enum.extract v1 #Some 0.i8;
    v6.i64 = trunc v5 i64;
    return v6;
block4:
    return -1.i64;
}
func public %object_tag(v10.*i8) -> i64 {
block0:
    v0.*@Choice = bitcast v10 *@Choice;
    v1.@Choice = mload v0 @Choice;
    v2.objref<@Choice> = obj.alloc @Choice;
    obj.store v2 v1;
    v3.enumtag(@Choice) = enum.get_tag v2;
    br_table v3 block4 (0.enumtag(@Choice) block1) (1.enumtag(@Choice) block2) (2.enumtag(@Choice) block3);
block1:
    return 10.i64;
block2:
    return 11.i64;
block3:
    return 12.i64;
block4:
    return -1.i64;
}
func public %value_tag(v10.*i8) -> i64 {
block0:
    v0.*@Choice = bitcast v10 *@Choice;
    v1.@Choice = mload v0 @Choice;
    v2.enumtag(@Choice) = enum.tag v1;
    br_table v2 block4 (0.enumtag(@Choice) block1) (1.enumtag(@Choice) block2) (2.enumtag(@Choice) block3);
block1:
    return 20.i64;
block2:
    return 21.i64;
block3:
    return 22.i64;
block4:
    return -1.i64;
}
"#;
    #[repr(C, align(16))]
    struct Choice([u8; 48]);
    for level in [OptLevel::O0, OptLevel::O2] {
        let artifact = Compile::new(
            parse_verified_native_module(source),
            CraneliftJitBackend::new(),
        )
        .with_opt_level(level)
        .compile()
        .unwrap();
        let function = |name| artifact.function_address(name).unwrap();
        let write_pair: unsafe extern "C" fn(*mut Choice, i64) =
            unsafe { std::mem::transmute(function("write_pair")) };
        let write_some: unsafe extern "C" fn(*mut Choice, i64) =
            unsafe { std::mem::transmute(function("write_some")) };
        let read: unsafe extern "C" fn(*const Choice) -> i64 =
            unsafe { std::mem::transmute(function("read")) };
        let object_tag: unsafe extern "C" fn(*const Choice) -> i64 =
            unsafe { std::mem::transmute(function("object_tag")) };
        let value_tag: unsafe extern "C" fn(*const Choice) -> i64 =
            unsafe { std::mem::transmute(function("value_tag")) };
        let mut choice = Choice([0xaa; 48]);
        unsafe { write_pair(&mut choice, 0x1122_3344_5566_7788) };
        assert_eq!(choice.0[0], 2, "{level:?}");
        assert_eq!(choice.0[16], 3, "{level:?}");
        assert_eq!(
            choice.0[24..32],
            0x1122_3344_5566_7788i64.to_le_bytes(),
            "{level:?}"
        );
        assert_eq!(unsafe { read(&choice) }, 0x1122_3344_5566_7788, "{level:?}");
        assert_eq!(unsafe { object_tag(&choice) }, 12, "{level:?}");
        assert_eq!(unsafe { value_tag(&choice) }, 22, "{level:?}");
        unsafe { write_some(&mut choice, 99) };
        assert_eq!(choice.0[0], 1, "{level:?}");
        let mut some = [0; 32];
        some[0] = 99;
        assert_eq!(choice.0[16..48], some, "{level:?}");
        assert_eq!(unsafe { read(&choice) }, 99, "{level:?}");
        assert_eq!(unsafe { object_tag(&choice) }, 11, "{level:?}");
        assert_eq!(unsafe { value_tag(&choice) }, 21, "{level:?}");
    }
}

#[test]
fn enum_values_write_their_tag_and_fields() {
    // `Some`'s value dies before `Pair`'s and `None`'s are made, so the frame
    // slot they share still holds its ones. Bytes outside the variant's tag
    // and fields are not part of the value.
    let source = r#"
type @Choice = enum { #None, #Some(i256), #Pair(i8, i64) };
func public %make(v10.*i8, v11.*i8, v12.*i8, v1.i64) {
block0:
    v0.*@Choice = bitcast v10 *@Choice;
    v2.@Choice = enum.make @Choice #Some (-1.i256);
    mstore v0 v2 @Choice;
    v3.*@Choice = bitcast v11 *@Choice;
    v4.@Choice = enum.make @Choice #Pair (3.i8, v1);
    mstore v3 v4 @Choice;
    v5.*@Choice = bitcast v12 *@Choice;
    v6.@Choice = enum.make @Choice #None;
    mstore v5 v6 @Choice;
    return;
}
"#;
    #[repr(C, align(16))]
    struct Choice([u8; 48]);
    for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
        let artifact = Compile::new(
            parse_verified_native_module(source),
            CraneliftJitBackend::new(),
        )
        .with_opt_level(level)
        .compile()
        .unwrap();
        let make: unsafe extern "C" fn(*mut Choice, *mut Choice, *mut Choice, i64) =
            unsafe { std::mem::transmute(artifact.function_address("make").unwrap()) };
        let [mut some, mut pair, mut none] = [0, 1, 2].map(|_| Choice([0xaa; 48]));
        unsafe { make(&mut some, &mut pair, &mut none, 0x1122_3344_5566_7788) };
        assert_eq!(some.0[0], 1, "{level:?}");
        assert_eq!(some.0[16..48], [0xff; 32], "{level:?}");
        assert_eq!(pair.0[0], 2, "{level:?}");
        assert_eq!(pair.0[16], 3, "{level:?}");
        assert_eq!(
            pair.0[24..32],
            0x1122_3344_5566_7788i64.to_le_bytes(),
            "{level:?}"
        );
        assert_eq!(none.0[0], 0, "{level:?}");
    }
}

#[test]
fn zero_enum_values_are_their_first_variant() {
    // A zero enum is its first variant with a zero payload.
    for payload in ["i64", "i256"] {
        let source = format!(
            r#"
type @Choice = enum {{ #Some({payload}), #None }};
func public %read() -> i64 {{
block0:
    v0.enumtag(@Choice) = enum.tag zero.@Choice;
    br_table v0 block3 (0.enumtag(@Choice) block1) (1.enumtag(@Choice) block3);
block1:
    v1.i1 = enum.is_variant zero.@Choice #Some;
    br v1 block2 block3;
block2:
    return 1.i64;
block3:
    return -1.i64;
}}
"#
        );
        let artifact = Compile::new(
            parse_verified_native_module(&source),
            CraneliftJitBackend::new(),
        )
        .with_opt_level(OptLevel::O0)
        .compile()
        .unwrap();
        let read: unsafe extern "C" fn() -> i64 =
            unsafe { std::mem::transmute(artifact.function_address("read").unwrap()) };
        assert_eq!(unsafe { read() }, 1, "{payload}");
    }
}

#[test]
fn nested_enums_verify_before_lowering_and_execute_afterward() {
    let source = r#"
type @OptionI64 = enum { #None, #Some(i64) };
type @Options = { [@OptionI64; 2] };
func private %read(v0.@Options) -> i64 {
block0:
    v1.[@OptionI64; 2] = extract_value v0 0.i64;
    v2.@OptionI64 = extract_value v1 1.i64;
    v3.i1 = enum.is_variant v2 #Some;
    br v3 block1 block2;
block1:
    v4.i64 = enum.extract v2 #Some 0.i8;
    return v4;
block2:
    return 7.i64;
}
func public %roundtrip(v0.i64, v1.i1) -> i64 {
block0:
    br v1 block1 block2;
block1:
    v2.@OptionI64 = enum.make @OptionI64 #Some (v0);
    jump block3;
block2:
    v3.@OptionI64 = enum.make @OptionI64 #None;
    jump block3;
block3:
    v4.@OptionI64 = phi (v2 block1) (v3 block2);
    v5.@OptionI64 = enum.make @OptionI64 #None;
    v7.[@OptionI64; 2] = agg.make [@OptionI64; 2] v5 v4;
    v8.@Options = agg.make @Options v7;
    v9.i64 = call %read v8;
    return v9;
}
"#;
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
        let module = parse_verified_native_module(source);
        let mut compile = Compile::new(module, CraneliftJitBackend::new()).with_opt_level(level);
        let report = verify_module(compile.optimize(), &config);
        assert!(!report.has_errors(), "{level:?}: {report}");
        let artifact = compile.compile().unwrap();
        let roundtrip: unsafe extern "C" fn(i64, bool) -> i64 =
            unsafe { std::mem::transmute(artifact.function_address("roundtrip").unwrap()) };
        for value in [0, 42, -1, i64::MIN, i64::MAX] {
            assert_eq!(unsafe { roundtrip(value, true) }, value, "{level:?}");
            assert_eq!(unsafe { roundtrip(value, false) }, 7, "{level:?}");
        }
    }
}

#[test]
fn jit_reports_the_root_translation_error() {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let function = builder
        .declare_function(Signature::new_single(
            "bad_cmp",
            Linkage::Public,
            &[Type::I64],
            Type::I1,
        ))
        .unwrap();
    let mut function_builder = builder.func_builder::<InstInserter>(function);
    let entry = function_builder.append_block();
    function_builder.switch_to_block(entry);
    let lhs = function_builder.args()[0];
    let rhs = function_builder.make_imm_value(Immediate::from_i256(I256::from(3u8), Type::I256));
    let result = function_builder.insert_inst(cmp::Lt::new(instructions, lhs, rhs), Type::I1);
    function_builder.insert_inst_no_result(control_flow::Return::new_single(instructions, result));
    function_builder.seal_all();
    function_builder.finish();

    let errors = match Compile::new(builder.build(), CraneliftJitBackend::new()).compile() {
        Ok(_) => panic!("mismatched comparison should fail translation"),
        Err(errors) => errors,
    };
    assert!(matches!(
        errors.as_slice(),
        [CraneliftError::Translation(message)]
            if message.contains("failed to translate function bad_cmp")
                && message.contains("cannot compare mismatched i256 and scalar values")
    ));
}

#[test]
fn jit_emits_blocks_in_reverse_postorder() {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let function = builder
        .declare_function(Signature::new_single(
            "late_layout_def",
            Linkage::Public,
            &[],
            Type::I64,
        ))
        .unwrap();
    let mut function_builder = builder.func_builder::<InstInserter>(function);
    let entry = function_builder.append_block();
    let use_block = function_builder.append_block();
    let definition_block = function_builder.append_block();

    function_builder.switch_to_block(definition_block);
    let lhs = function_builder.make_imm_value(37i64);
    let rhs = function_builder.make_imm_value(5i64);
    let value = function_builder.insert_inst(arith::Add::new(instructions, lhs, rhs), Type::I64);
    function_builder.insert_inst_no_result(control_flow::Jump::new(instructions, use_block));

    function_builder.switch_to_block(entry);
    function_builder.insert_inst_no_result(control_flow::Jump::new(instructions, definition_block));

    function_builder.switch_to_block(use_block);
    let one = function_builder.make_imm_value(1i64);
    let result = function_builder.insert_inst(arith::Add::new(instructions, value, one), Type::I64);
    function_builder.insert_inst_no_result(control_flow::Return::new_single(instructions, result));
    function_builder.seal_all();
    function_builder.finish();

    let artifact = Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("JIT compilation should follow control-flow order");
    let address = artifact.function_address("late_layout_def").unwrap();
    let function: unsafe extern "C" fn() -> i64 = unsafe { std::mem::transmute(address) };
    assert_eq!(unsafe { function() }, 43);
}

#[test]
fn jit_predeclares_phi_block_parameters() {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let function = builder
        .declare_function(Signature::new_single(
            "later_phi_target",
            Linkage::Public,
            &[],
            Type::I64,
        ))
        .unwrap();
    let mut function_builder = builder.func_builder::<InstInserter>(function);
    let entry = function_builder.append_block();
    let then_block = function_builder.append_block();
    let else_block = function_builder.append_block();
    let join_block = function_builder.append_block();

    function_builder.switch_to_block(entry);
    let condition = function_builder.make_imm_value(true);
    function_builder.insert_inst_no_result(control_flow::Br::new(
        instructions,
        condition,
        then_block,
        else_block,
    ));

    function_builder.switch_to_block(then_block);
    let then_value = function_builder.make_imm_value(11i64);
    function_builder.insert_inst_no_result(control_flow::Jump::new(instructions, join_block));

    function_builder.switch_to_block(else_block);
    let else_value = function_builder.make_imm_value(22i64);
    function_builder.insert_inst_no_result(control_flow::Jump::new(instructions, join_block));

    function_builder.switch_to_block(join_block);
    let phi = function_builder.insert_inst(
        control_flow::Phi::new(
            instructions,
            smallvec::smallvec![(then_value, then_block), (else_value, else_block)],
        ),
        Type::I64,
    );
    function_builder.insert_inst_no_result(control_flow::Return::new_single(instructions, phi));
    function_builder.seal_all();
    function_builder.finish();

    let artifact = Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("JIT compilation should predeclare phi block parameters");
    let address = artifact.function_address("later_phi_target").unwrap();
    let function: unsafe extern "C" fn() -> i64 = unsafe { std::mem::transmute(address) };
    assert_eq!(unsafe { function() }, 11);
}

#[test]
fn empty_branch_table_jumps_to_its_default() {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let function = builder
        .declare_function(Signature::new_single(
            "empty_branch_table",
            Linkage::Public,
            &[],
            Type::I64,
        ))
        .unwrap();
    let mut function_builder = builder.func_builder::<InstInserter>(function);
    let entry = function_builder.append_block();
    let default = function_builder.append_block();
    function_builder.switch_to_block(entry);
    let scrutinee = function_builder.make_imm_value(0i8);
    function_builder.insert_inst_no_result(control_flow::BrTable::new(
        instructions,
        scrutinee,
        Some(default),
        vec![],
    ));
    function_builder.switch_to_block(default);
    let value = function_builder.make_imm_value(42i64);
    function_builder.insert_inst_no_result(control_flow::Return::new_single(instructions, value));
    function_builder.seal_all();
    function_builder.finish();

    let artifact = Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("empty branch table should compile");
    let address = artifact.function_address("empty_branch_table").unwrap();
    let function: unsafe extern "C" fn() -> i64 = unsafe { std::mem::transmute(address) };
    assert_eq!(unsafe { function() }, 42);
}

#[test]
fn branch_table_compares_i256_values() {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let function = builder
        .declare_function(Signature::new_single(
            "i256_branch_table",
            Linkage::Public,
            &[],
            Type::I64,
        ))
        .unwrap();
    let mut function_builder = builder.func_builder::<InstInserter>(function);
    let entry = function_builder.append_block();
    let matched = function_builder.append_block();
    let default = function_builder.append_block();
    function_builder.switch_to_block(entry);
    let value = function_builder.make_imm_value(Immediate::from_i256(
        I256::from(U256::one() << 128),
        Type::I256,
    ));
    let case = function_builder.make_imm_value(Immediate::from_i256(
        I256::from(U256::one() << 128),
        Type::I256,
    ));
    function_builder.insert_inst_no_result(control_flow::BrTable::new(
        instructions,
        value,
        Some(default),
        vec![(case, matched)],
    ));
    function_builder.switch_to_block(matched);
    let value = function_builder.make_imm_value(42i64);
    function_builder.insert_inst_no_result(control_flow::Return::new_single(instructions, value));
    function_builder.switch_to_block(default);
    let value = function_builder.make_imm_value(0i64);
    function_builder.insert_inst_no_result(control_flow::Return::new_single(instructions, value));
    function_builder.seal_all();
    function_builder.finish();

    let artifact = Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("i256 branch table should compile");
    let address = artifact.function_address("i256_branch_table").unwrap();
    let function: unsafe extern "C" fn() -> i64 = unsafe { std::mem::transmute(address) };
    assert_eq!(unsafe { function() }, 42);
}

#[test]
fn i128_immediates_preserve_their_upper_half() {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let function = builder
        .declare_function(Signature::new_single(
            "i128_high_half",
            Linkage::Public,
            &[],
            Type::I64,
        ))
        .unwrap();
    let mut function_builder = builder.func_builder::<InstInserter>(function);
    let entry = function_builder.append_block();
    function_builder.switch_to_block(entry);
    let value = function_builder.make_imm_value(Immediate::I128(
        (0x1234_5678_9abc_def0_i128 << 64) | 0x0fed_cba9_8765_4321_i128,
    ));
    let shift = function_builder.make_imm_value(Immediate::I128(64));
    let high =
        function_builder.insert_inst(arith::Shr::new(instructions, shift, value), Type::I128);
    let high =
        function_builder.insert_inst(cast::Trunc::new(instructions, high, Type::I64), Type::I64);
    function_builder.insert_inst_no_result(control_flow::Return::new_single(instructions, high));
    function_builder.seal_all();
    function_builder.finish();

    let artifact = Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("i128 immediate should compile");
    let address = artifact.function_address("i128_high_half").unwrap();
    let function: unsafe extern "C" fn() -> i64 = unsafe { std::mem::transmute(address) };
    assert_eq!(unsafe { function() }, 0x1234_5678_9abc_def0_i64);
}

#[test]
fn native_pointer_casts_round_trip() {
    let module = parse_verified_native_module(
        r#"
func public %cast_round_trip() -> i64 {
block0:
    v0.*i64 = alloca i64;
    v1.i64 = ptr_to_int v0 i64;
    v2.*i64 = int_to_ptr v1 *i64;
    mstore v2 123.i64 i64;
    v3.i64 = mload v2 i64;
    return v3;
}
"#,
    );
    let artifact = Compile::new(module, CraneliftJitBackend::new())
        .compile()
        .expect("pointer casts should compile");
    let address = artifact.function_address("cast_round_trip").unwrap();
    let function: unsafe extern "C" fn() -> i64 = unsafe { std::mem::transmute(address) };
    assert_eq!(unsafe { function() }, 123);
}

#[test]
fn i256_addresses_and_boolean_extensions_round_trip() {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let pointer_type = builder.ptr_type(Type::I256);
    let function = builder
        .declare_function(Signature::new_single(
            "i256_address_round_trip",
            Linkage::Public,
            &[],
            Type::I32,
        ))
        .unwrap();
    let mut function_builder = builder.func_builder::<InstInserter>(function);
    let entry = function_builder.append_block();
    function_builder.switch_to_block(entry);
    let slot =
        function_builder.insert_inst(data::Alloca::new(instructions, Type::I256), pointer_type);
    let address = function_builder.insert_inst(
        cast::PtrToInt::new(instructions, slot, Type::I256),
        Type::I256,
    );
    let value = function_builder.make_imm_value(Immediate::from_i256(I256::from(12u8), Type::I256));
    function_builder.insert_inst_no_result(data::Mstore::new(
        instructions,
        address,
        value,
        Type::I256,
    ));
    let loaded =
        function_builder.insert_inst(data::Mload::new(instructions, slot, Type::I256), Type::I256);
    let loaded =
        function_builder.insert_inst(cast::Trunc::new(instructions, loaded, Type::I32), Type::I32);
    let true_value = function_builder.make_imm_value(true);
    let widened = function_builder.insert_inst(
        cast::Sext::new(instructions, true_value, Type::I256),
        Type::I256,
    );
    let widened = function_builder.insert_inst(
        cast::Trunc::new(instructions, widened, Type::I32),
        Type::I32,
    );
    let result =
        function_builder.insert_inst(arith::Add::new(instructions, loaded, widened), Type::I32);
    function_builder.insert_inst_no_result(control_flow::Return::new_single(instructions, result));
    function_builder.seal_all();
    function_builder.finish();

    let artifact = Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("i256 address casts should compile");
    let address = artifact
        .function_address("i256_address_round_trip")
        .unwrap();
    let function: unsafe extern "C" fn() -> i32 = unsafe { std::mem::transmute(address) };
    assert_eq!(unsafe { function() }, 11);
}

#[test]
fn fresh_object_returns_are_rejected() {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let object_ref_type = builder.objref_type(Type::I64);
    let make = builder
        .declare_function(Signature::new_single(
            "make_ref",
            Linkage::Private,
            &[],
            object_ref_type,
        ))
        .unwrap();
    let read = builder
        .declare_function(Signature::new_single(
            "load_returned_ref",
            Linkage::Public,
            &[],
            Type::I64,
        ))
        .unwrap();

    {
        let mut function_builder = builder.func_builder::<InstInserter>(make);
        let entry = function_builder.append_block();
        function_builder.switch_to_block(entry);
        let object = function_builder.insert_inst(
            data::ObjAlloc::new(instructions, Type::I64),
            object_ref_type,
        );
        let value = function_builder.make_imm_value(123i64);
        function_builder.insert_inst_no_result(data::ObjStore::new(instructions, object, value));
        function_builder
            .insert_inst_no_result(control_flow::Return::new_single(instructions, object));
        function_builder.seal_all();
        function_builder.finish();
    }

    {
        let mut function_builder = builder.func_builder::<InstInserter>(read);
        let entry = function_builder.append_block();
        function_builder.switch_to_block(entry);
        let object = function_builder.insert_inst(
            control_flow::Call::new(instructions, make, smallvec::smallvec![]),
            object_ref_type,
        );
        let value =
            function_builder.insert_inst(data::ObjLoad::new(instructions, object), Type::I64);
        function_builder
            .insert_inst_no_result(control_flow::Return::new_single(instructions, value));
        function_builder.seal_all();
        function_builder.finish();
    }

    let errors = match Compile::new(builder.build(), CraneliftJitBackend::new()).compile() {
        Ok(_) => panic!("a returned local allocation was accepted"),
        Err(errors) => errors,
    };
    assert!(
        errors.iter().any(|error| {
            let error = error.to_string();
            error.contains("frame object lifetime in make_ref: ")
                && error.contains("returns a reference to local object")
        }),
        "{errors:?}"
    );
}

#[test]
fn borrowed_object_references_return_directly() {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let object_ref_type = builder.objref_type(Type::I64);
    let identity = builder
        .declare_function(Signature::new_single(
            "identity_ref",
            Linkage::Private,
            &[object_ref_type],
            object_ref_type,
        ))
        .unwrap();
    let read = builder
        .declare_function(Signature::new_single(
            "read_identity_ref",
            Linkage::Public,
            &[],
            Type::I64,
        ))
        .unwrap();

    {
        let mut function_builder = builder.func_builder::<InstInserter>(identity);
        let entry = function_builder.append_block();
        function_builder.switch_to_block(entry);
        let object = function_builder.args()[0];
        function_builder
            .insert_inst_no_result(control_flow::Return::new_single(instructions, object));
        function_builder.seal_all();
        function_builder.finish();
    }

    {
        let mut function_builder = builder.func_builder::<InstInserter>(read);
        let entry = function_builder.append_block();
        function_builder.switch_to_block(entry);
        let object = function_builder.insert_inst(
            data::ObjAlloc::new(instructions, Type::I64),
            object_ref_type,
        );
        let value = function_builder.make_imm_value(123i64);
        function_builder.insert_inst_no_result(data::ObjStore::new(instructions, object, value));
        let object = function_builder.insert_inst(
            control_flow::Call::new(instructions, identity, smallvec::smallvec![object]),
            object_ref_type,
        );
        let value =
            function_builder.insert_inst(data::ObjLoad::new(instructions, object), Type::I64);
        function_builder
            .insert_inst_no_result(control_flow::Return::new_single(instructions, value));
        function_builder.seal_all();
        function_builder.finish();
    }

    let artifact = Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("borrowed object return should compile");
    let address = artifact.function_address("read_identity_ref").unwrap();
    let function: unsafe extern "C" fn() -> i64 = unsafe { std::mem::transmute(address) };
    assert_eq!(unsafe { function() }, 123);
}

#[test]
fn i256_integer_ops_preserve_all_limbs() {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let function = builder
        .declare_function(Signature::new_single(
            "i256_integer_ops",
            Linkage::Public,
            &[],
            Type::I32,
        ))
        .unwrap();
    let mut function_builder = builder.func_builder::<InstInserter>(function);
    let entry = function_builder.append_block();
    function_builder.switch_to_block(entry);

    macro_rules! word {
        ($value:expr) => {
            function_builder.make_imm_value(Immediate::from_i256($value, Type::I256))
        };
    }

    let three_high = word!(I256::from(U256::from(3u8) << 64));
    let one_high = word!(I256::from(U256::one() << 64));
    let three = word!(I256::from(3u8));
    let product =
        function_builder.insert_inst(arith::Mul::new(instructions, one_high, three), Type::I256);
    let product_ok =
        function_builder.insert_inst(cmp::Eq::new(instructions, product, three_high), Type::I1);

    let five = word!(I256::from(5u8));
    let neg_five = function_builder.insert_inst(arith::Neg::new(instructions, five), Type::I256);
    let neg_five = function_builder.insert_inst(
        cast::Trunc::new(instructions, neg_five, Type::I32),
        Type::I32,
    );

    let zero = word!(I256::zero());
    let not_zero = function_builder.insert_inst(logic::Not::new(instructions, zero), Type::I256);
    let not_zero = function_builder.insert_inst(
        cast::Trunc::new(instructions, not_zero, Type::I32),
        Type::I32,
    );

    let mask_lhs = word!(I256::from(0xf0u16));
    let mask_rhs = word!(I256::from(0xccu16));
    let mask = function_builder.insert_inst(
        logic::And::new(instructions, mask_lhs, mask_rhs),
        Type::I256,
    );
    let or_rhs = word!(I256::from(0x03u8));
    let masked =
        function_builder.insert_inst(logic::Or::new(instructions, mask, or_rhs), Type::I256);
    let xor_rhs = word!(I256::from(0x0fu8));
    let xored =
        function_builder.insert_inst(logic::Xor::new(instructions, masked, xor_rhs), Type::I256);
    let xored =
        function_builder.insert_inst(cast::Trunc::new(instructions, xored, Type::I32), Type::I32);

    let one = word!(I256::one());
    let shift_65 = word!(I256::from(65u8));
    let shift_64 = word!(I256::from(64u8));
    let shifted_left =
        function_builder.insert_inst(arith::Shl::new(instructions, shift_65, one), Type::I256);
    let shifted_right = function_builder.insert_inst(
        arith::Shr::new(instructions, shift_64, shifted_left),
        Type::I256,
    );
    let shifted_right = function_builder.insert_inst(
        cast::Trunc::new(instructions, shifted_right, Type::I32),
        Type::I32,
    );

    let negative_eight = word!(I256::from(-8i8));
    let shift_one = word!(I256::one());
    let shifted_arithmetic = function_builder.insert_inst(
        arith::Sar::new(instructions, shift_one, negative_eight),
        Type::I256,
    );
    let shifted_arithmetic = function_builder.insert_inst(
        cast::Trunc::new(instructions, shifted_arithmetic, Type::I32),
        Type::I32,
    );

    let product_ok = function_builder.insert_inst(
        cast::Zext::new(instructions, product_ok, Type::I32),
        Type::I32,
    );
    let mut accumulator = product_ok;
    for value in [neg_five, not_zero, xored, shifted_right, shifted_arithmetic] {
        accumulator = function_builder
            .insert_inst(arith::Add::new(instructions, accumulator, value), Type::I32);
    }
    function_builder
        .insert_inst_no_result(control_flow::Return::new_single(instructions, accumulator));
    function_builder.seal_all();
    function_builder.finish();

    let artifact = Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("i256 integer operations should compile");
    let address = artifact.function_address("i256_integer_ops").unwrap();
    let function: unsafe extern "C" fn() -> i32 = unsafe { std::mem::transmute(address) };
    assert_eq!(unsafe { function() }, 197);
}

#[test]
fn i256_division_overflow_and_saturating_ops_match_semantics() {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let function = builder
        .declare_function(Signature::new_single(
            "i256_checked_ops",
            Linkage::Public,
            &[],
            Type::I32,
        ))
        .unwrap();
    let mut function_builder = builder.func_builder::<InstInserter>(function);
    let entry = function_builder.append_block();
    function_builder.switch_to_block(entry);

    macro_rules! word {
        ($value:expr) => {
            function_builder.make_imm_value(Immediate::from_i256($value, Type::I256))
        };
    }
    macro_rules! add_bool {
        ($accumulator:ident, $value:expr) => {{
            let value = function_builder
                .insert_inst(cast::Zext::new(instructions, $value, Type::I32), Type::I32);
            $accumulator = function_builder.insert_inst(
                arith::Add::new(instructions, $accumulator, value),
                Type::I32,
            );
        }};
    }
    macro_rules! add_word_eq {
        ($accumulator:ident, $value:expr, $expected:expr) => {{
            let expected = word!($expected);
            let matches = function_builder
                .insert_inst(cmp::Eq::new(instructions, $value, expected), Type::I1);
            add_bool!($accumulator, matches);
        }};
    }

    let zero_i32 = function_builder.make_imm_value(0i32);
    let mut accumulator = zero_i32;
    let big = (U256::one() << 130) + U256::from(123u8);
    let seven_unsigned = U256::from(7u8);
    let big_word = word!(I256::from(big));
    let seven_word = word!(I256::from(seven_unsigned));
    let quotient = function_builder.insert_inst(
        arith::Udiv::new(instructions, big_word, seven_word),
        Type::I256,
    );
    let remainder = function_builder.insert_inst(
        arith::Umod::new(instructions, big_word, seven_word),
        Type::I256,
    );
    add_word_eq!(accumulator, quotient, I256::from(big / seven_unsigned));
    add_word_eq!(accumulator, remainder, I256::from(big % seven_unsigned));

    let negative_hundred = word!(I256::from(-100i8));
    let seven = word!(I256::from(7u8));
    let quotient = function_builder.insert_inst(
        arith::Sdiv::new(instructions, negative_hundred, seven),
        Type::I256,
    );
    let remainder = function_builder.insert_inst(
        arith::Smod::new(instructions, negative_hundred, seven),
        Type::I256,
    );
    add_word_eq!(accumulator, quotient, I256::from(-14i8));
    add_word_eq!(accumulator, remainder, I256::from(-2i8));

    let signed_min = I256::from(U256::one() << 255);
    let signed_max = I256::from((U256::one() << 255) - U256::one());
    let unsigned_max = I256::all_one();
    let signed_min_word = word!(signed_min);
    let negative_one = word!(I256::from(-1i8));
    let quotient = function_builder.insert_inst(
        arith::Sdiv::new(instructions, signed_min_word, negative_one),
        Type::I256,
    );
    let remainder = function_builder.insert_inst(
        arith::Smod::new(instructions, signed_min_word, negative_one),
        Type::I256,
    );
    add_word_eq!(accumulator, quotient, signed_min);
    add_word_eq!(accumulator, remainder, I256::zero());

    let zero = word!(I256::zero());
    let one = word!(I256::one());
    let two = word!(I256::from(2u8));
    let unsigned_max_word = word!(unsigned_max);
    let signed_max_word = word!(signed_max);
    let signed_min_word = word!(signed_min);

    let [raw, overflow] = function_builder.insert_uaddo(unsigned_max_word, one);
    add_word_eq!(accumulator, raw, I256::zero());
    add_bool!(accumulator, overflow);

    let [raw, overflow] = function_builder.insert_saddo(signed_max_word, one);
    add_word_eq!(accumulator, raw, signed_min);
    add_bool!(accumulator, overflow);

    let [raw, overflow] = function_builder.insert_usubo(zero, one);
    add_word_eq!(accumulator, raw, unsigned_max);
    add_bool!(accumulator, overflow);

    let [raw, overflow] = function_builder.insert_ssubo(signed_min_word, one);
    add_word_eq!(accumulator, raw, signed_max);
    add_bool!(accumulator, overflow);

    let high_a = word!(I256::from(U256::one() << 128));
    let high_b = word!(I256::from(U256::one() << 128));
    let [raw, overflow] = function_builder.insert_umulo(high_a, high_b);
    add_word_eq!(accumulator, raw, I256::zero());
    add_bool!(accumulator, overflow);

    let [raw, overflow] = function_builder.insert_smulo(signed_max_word, two);
    add_word_eq!(accumulator, raw, I256::from(-2i8));
    add_bool!(accumulator, overflow);

    let [raw, overflow] = function_builder.insert_snego(signed_min_word);
    add_word_eq!(accumulator, raw, signed_min);
    add_bool!(accumulator, overflow);

    let saturated = function_builder.insert_uaddsat(unsigned_max_word, one);
    add_word_eq!(accumulator, saturated, unsigned_max);

    let saturated = function_builder.insert_saddsat(signed_max_word, one);
    add_word_eq!(accumulator, saturated, signed_max);

    let saturated = function_builder.insert_usubsat(zero, one);
    add_word_eq!(accumulator, saturated, I256::zero());

    let saturated = function_builder.insert_ssubsat(signed_min_word, one);
    add_word_eq!(accumulator, saturated, signed_min);

    let high_a = word!(I256::from(U256::one() << 128));
    let high_b = word!(I256::from(U256::one() << 128));
    let saturated = function_builder.insert_umulsat(high_a, high_b);
    add_word_eq!(accumulator, saturated, unsigned_max);

    let saturated = function_builder.insert_smulsat(signed_max_word, two);
    add_word_eq!(accumulator, saturated, signed_max);

    let saturated = function_builder.insert_smulsat(signed_min_word, two);
    add_word_eq!(accumulator, saturated, signed_min);

    function_builder
        .insert_inst_no_result(control_flow::Return::new_single(instructions, accumulator));
    function_builder.seal_all();
    function_builder.finish();

    let artifact = Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("i256 checked operations should compile");
    let address = artifact.function_address("i256_checked_ops").unwrap();
    let function: unsafe extern "C" fn() -> i32 = unsafe { std::mem::transmute(address) };
    assert_eq!(unsafe { function() }, 27);
}

#[test]
fn scalar_integer_edge_ops_match_semantics() {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let function = builder
        .declare_function(Signature::new_single(
            "scalar_integer_edge_ops",
            Linkage::Public,
            &[],
            Type::I64,
        ))
        .unwrap();
    let mut function_builder = builder.func_builder::<InstInserter>(function);
    let entry = function_builder.append_block();
    function_builder.switch_to_block(entry);

    let ten = function_builder.make_imm_value(10i64);
    let three = function_builder.make_imm_value(3i64);
    let negative_ten = function_builder.make_imm_value(-10i64);
    let unsigned_remainder =
        function_builder.insert_inst(arith::Umod::new(instructions, ten, three), Type::I64);
    let signed_remainder = function_builder.insert_inst(
        arith::Smod::new(instructions, negative_ten, three),
        Type::I64,
    );

    let maximum = function_builder.make_imm_value(i32::MAX);
    let minimum = function_builder.make_imm_value(i32::MIN);
    let all_ones = function_builder.make_imm_value(-1i32);
    let one = function_builder.make_imm_value(1i32);
    let two = function_builder.make_imm_value(2i32);
    let zero = function_builder.make_imm_value(0i32);
    let [_, uadd_overflow] = function_builder.insert_uaddo(all_ones, one);
    let [_, sadd_overflow] = function_builder.insert_saddo(maximum, one);
    let [_, usub_overflow] = function_builder.insert_usubo(zero, one);
    let [_, ssub_overflow] = function_builder.insert_ssubo(minimum, one);
    let [_, umul_overflow] = function_builder.insert_umulo(all_ones, two);
    let [_, smul_overflow] = function_builder.insert_smulo(maximum, two);
    let [_, neg_overflow] = function_builder.insert_snego(minimum);

    let negative_six = function_builder.make_imm_value(-6i32);
    let ten = function_builder.make_imm_value(10i32);
    let five = function_builder.make_imm_value(5i32);
    let sixty_five_thousand = function_builder.make_imm_value(65_536i32);
    let unsigned_add = function_builder.insert_uaddsat(negative_six, ten);
    let signed_add = function_builder.insert_saddsat(maximum, one);
    let unsigned_sub = function_builder.insert_usubsat(five, ten);
    let signed_sub = function_builder.insert_ssubsat(minimum, one);
    let unsigned_mul = function_builder.insert_umulsat(sixty_five_thousand, sixty_five_thousand);
    let signed_mul_high = function_builder.insert_smulsat(maximum, two);
    let signed_mul_low = function_builder.insert_smulsat(minimum, two);

    let mut accumulator = function_builder.insert_inst(
        arith::Add::new(instructions, unsigned_remainder, signed_remainder),
        Type::I64,
    );
    for value in [
        uadd_overflow,
        sadd_overflow,
        usub_overflow,
        ssub_overflow,
        umul_overflow,
        smul_overflow,
        neg_overflow,
    ] {
        let value = function_builder
            .insert_inst(cast::Zext::new(instructions, value, Type::I64), Type::I64);
        accumulator = function_builder
            .insert_inst(arith::Add::new(instructions, accumulator, value), Type::I64);
    }
    for value in [unsigned_add, unsigned_sub, unsigned_mul] {
        let value = function_builder
            .insert_inst(cast::Zext::new(instructions, value, Type::I64), Type::I64);
        accumulator = function_builder
            .insert_inst(arith::Add::new(instructions, accumulator, value), Type::I64);
    }
    for value in [signed_add, signed_sub, signed_mul_high, signed_mul_low] {
        let value = function_builder
            .insert_inst(cast::Sext::new(instructions, value, Type::I64), Type::I64);
        accumulator = function_builder
            .insert_inst(arith::Add::new(instructions, accumulator, value), Type::I64);
    }
    function_builder
        .insert_inst_no_result(control_flow::Return::new_single(instructions, accumulator));
    function_builder.seal_all();
    function_builder.finish();

    let artifact = Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("scalar integer edge operations should compile");
    let address = artifact
        .function_address("scalar_integer_edge_ops")
        .unwrap();
    let function: unsafe extern "C" fn() -> i64 = unsafe { std::mem::transmute(address) };
    assert_eq!(unsafe { function() }, 8_589_934_595);
}

#[test]
fn i256_allocas_follow_native_alignment() {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let pointer_type = builder.ptr_type(Type::I256);
    let function = builder
        .declare_function(Signature::new_single(
            "i256_alloca_alignment",
            Linkage::Public,
            &[],
            Type::I64,
        ))
        .unwrap();
    let mut function_builder = builder.func_builder::<InstInserter>(function);
    let entry = function_builder.append_block();
    function_builder.switch_to_block(entry);
    let pointer =
        function_builder.insert_inst(data::Alloca::new(instructions, Type::I256), pointer_type);
    let address = function_builder.insert_inst(
        cast::PtrToInt::new(instructions, pointer, Type::I64),
        Type::I64,
    );
    let alignment_mask = function_builder.make_imm_value(15i64);
    let remainder = function_builder.insert_inst(
        logic::And::new(instructions, address, alignment_mask),
        Type::I64,
    );
    function_builder
        .insert_inst_no_result(control_flow::Return::new_single(instructions, remainder));
    function_builder.seal_all();
    function_builder.finish();

    let artifact = Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("aligned i256 alloca should compile");
    let address = artifact.function_address("i256_alloca_alignment").unwrap();
    let function: unsafe extern "C" fn() -> i64 = unsafe { std::mem::transmute(address) };
    assert_eq!(unsafe { function() }, 0);
}

#[test]
fn i256_call_results_do_not_alias_the_callee_stack() {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let make = builder
        .declare_function(Signature::new_single(
            "make_i256",
            Linkage::Private,
            &[Type::I32],
            Type::I256,
        ))
        .unwrap();
    let caller = builder
        .declare_function(Signature::new_single(
            "first_i256_result",
            Linkage::Public,
            &[],
            Type::I32,
        ))
        .unwrap();

    {
        let mut function_builder = builder.func_builder::<InstInserter>(make);
        let entry = function_builder.append_block();
        function_builder.switch_to_block(entry);
        let value = function_builder.insert_inst(
            cast::Zext::new(instructions, function_builder.args()[0], Type::I256),
            Type::I256,
        );
        function_builder
            .insert_inst_no_result(control_flow::Return::new_single(instructions, value));
        function_builder.seal_all();
        function_builder.finish();
    }

    {
        let mut function_builder = builder.func_builder::<InstInserter>(caller);
        let entry = function_builder.append_block();
        function_builder.switch_to_block(entry);
        let first_arg = function_builder.make_imm_value(1i32);
        let first = function_builder.insert_inst(
            control_flow::Call::new(instructions, make, smallvec::smallvec![first_arg]),
            Type::I256,
        );
        for value in [2i32, 3, 4, 5] {
            let argument = function_builder.make_imm_value(value);
            function_builder.insert_inst(
                control_flow::Call::new(instructions, make, smallvec::smallvec![argument]),
                Type::I256,
            );
        }
        let first = function_builder
            .insert_inst(cast::Trunc::new(instructions, first, Type::I32), Type::I32);
        function_builder
            .insert_inst_no_result(control_flow::Return::new_single(instructions, first));
        function_builder.seal_all();
        function_builder.finish();
    }

    let artifact = Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("indirect i256 returns should compile");
    let address = artifact.function_address("first_i256_result").unwrap();
    let function: unsafe extern "C" fn() -> i32 = unsafe { std::mem::transmute(address) };
    assert_eq!(unsafe { function() }, 1);
}

#[test]
fn object_load_snapshots_i256_values() {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let object_ref_type = builder.objref_type(Type::I256);
    let function = builder
        .declare_function(Signature::new_single(
            "obj_load_i256_snapshot",
            Linkage::Public,
            &[],
            Type::I32,
        ))
        .unwrap();
    let mut function_builder = builder.func_builder::<InstInserter>(function);
    let entry = function_builder.append_block();
    function_builder.switch_to_block(entry);
    let object = function_builder.insert_inst(
        data::ObjAlloc::new(instructions, Type::I256),
        object_ref_type,
    );
    let initial =
        function_builder.make_imm_value(Immediate::from_i256(I256::from(123u8), Type::I256));
    function_builder.insert_inst_no_result(data::ObjStore::new(instructions, object, initial));
    let loaded = function_builder.insert_inst(data::ObjLoad::new(instructions, object), Type::I256);
    let replacement =
        function_builder.make_imm_value(Immediate::from_i256(I256::from(45u8), Type::I256));
    function_builder.insert_inst_no_result(data::ObjStore::new(instructions, object, replacement));
    let matches =
        function_builder.insert_inst(cmp::Eq::new(instructions, loaded, initial), Type::I1);
    let result =
        function_builder.insert_inst(cast::Zext::new(instructions, matches, Type::I32), Type::I32);
    function_builder.insert_inst_no_result(control_flow::Return::new_single(instructions, result));
    function_builder.seal_all();
    function_builder.finish();

    let artifact = Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("i256 object load should compile");
    let address = artifact.function_address("obj_load_i256_snapshot").unwrap();
    let function: unsafe extern "C" fn() -> i32 = unsafe { std::mem::transmute(address) };
    assert_eq!(unsafe { function() }, 1);
}

#[test]
fn aggregate_memory_ops_copy_complete_values() {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let array_type = builder.declare_array_type(Type::I64, 5);
    let pointer_type = builder.ptr_type(array_type);
    let element_pointer_type = builder.ptr_type(Type::I64);
    let function = builder
        .declare_function(Signature::new_single(
            "aggregate_memory_copy",
            Linkage::Public,
            &[pointer_type],
            Type::I64,
        ))
        .unwrap();
    let mut function_builder = builder.func_builder::<InstInserter>(function);
    let entry = function_builder.append_block();
    function_builder.switch_to_block(entry);
    let target = function_builder.args()[0];
    let loaded = function_builder.insert_inst(
        data::Mload::new(instructions, target, array_type),
        array_type,
    );
    let last_index = function_builder.make_imm_value(4i64);
    let loaded_last = function_builder.insert_inst(
        data::ExtractValue::new(instructions, loaded, last_index),
        Type::I64,
    );
    let zero = function_builder.make_imm_value(0i64);
    let target_last = function_builder.insert_inst(
        data::Gep::new(instructions, smallvec::smallvec![target, zero, last_index]),
        element_pointer_type,
    );
    let ninety_nine = function_builder.make_imm_value(99i64);
    function_builder.insert_inst_no_result(data::Mstore::new(
        instructions,
        target_last,
        ninety_nine,
        Type::I64,
    ));

    let elements = [11i64, 22, 33, 44, 55]
        .into_iter()
        .map(|element| function_builder.make_imm_value(element))
        .collect();
    let value = function_builder.insert_inst(
        data::AggMake::new(instructions, array_type, elements),
        array_type,
    );
    function_builder.insert_inst_no_result(data::Mstore::new(
        instructions,
        target,
        value,
        array_type,
    ));
    let stored_last = function_builder.insert_inst(
        data::Mload::new(instructions, target_last, Type::I64),
        Type::I64,
    );
    let result = function_builder.insert_inst(
        arith::Add::new(instructions, loaded_last, stored_last),
        Type::I64,
    );
    function_builder.insert_inst_no_result(control_flow::Return::new_single(instructions, result));
    function_builder.seal_all();
    function_builder.finish();

    let artifact = Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("aggregate memory operations should compile");
    let address = artifact.function_address("aggregate_memory_copy").unwrap();
    let function: unsafe extern "C" fn(*mut i64) -> i64 = unsafe { std::mem::transmute(address) };
    let mut target = [0, 0, 0, 0, 55];
    assert_eq!(unsafe { function(target.as_mut_ptr()) }, 110);
    assert_eq!(target, [11, 22, 33, 44, 55]);
}

#[test]
fn aggregate_returns_copy_the_complete_value() {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let aggregate_type = builder.declare_struct_type("WideReturn", &[Type::I256, Type::I64], false);
    let make = builder
        .declare_function(Signature::new_single(
            "make_wide_return",
            Linkage::Private,
            &[],
            aggregate_type,
        ))
        .unwrap();
    let read = builder
        .declare_function(Signature::new_single(
            "read_wide_return_tail",
            Linkage::Public,
            &[],
            Type::I64,
        ))
        .unwrap();

    {
        let mut function_builder = builder.func_builder::<InstInserter>(make);
        let entry = function_builder.append_block();
        function_builder.switch_to_block(entry);
        let head =
            function_builder.make_imm_value(Immediate::from_i256(I256::from(17u8), Type::I256));
        let tail = function_builder.make_imm_value(29i64);
        let value = function_builder.insert_inst(
            data::AggMake::new(
                instructions,
                aggregate_type,
                smallvec::smallvec![head, tail],
            ),
            aggregate_type,
        );
        function_builder
            .insert_inst_no_result(control_flow::Return::new_single(instructions, value));
        function_builder.seal_all();
        function_builder.finish();
    }

    {
        let mut function_builder = builder.func_builder::<InstInserter>(read);
        let entry = function_builder.append_block();
        function_builder.switch_to_block(entry);
        let value = function_builder.insert_inst(
            control_flow::Call::new(instructions, make, smallvec::smallvec![]),
            aggregate_type,
        );
        let tail_index = function_builder.make_imm_value(1i8);
        let tail = function_builder.insert_inst(
            data::ExtractValue::new(instructions, value, tail_index),
            Type::I64,
        );
        function_builder
            .insert_inst_no_result(control_flow::Return::new_single(instructions, tail));
        function_builder.seal_all();
        function_builder.finish();
    }

    let artifact = Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("aggregate returns should compile");
    let address = artifact.function_address("read_wide_return_tail").unwrap();
    let function: unsafe extern "C" fn() -> i64 = unsafe { std::mem::transmute(address) };
    assert_eq!(unsafe { function() }, 29);
}

#[test]
fn constant_struct_projection_uses_native_field_offsets() {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let struct_type = builder.declare_struct_type("AlignedConstant", &[Type::I8, Type::I64], false);
    let global = builder.declare_gv(GlobalVariableData::constant(
        "ALIGNED_CONSTANT".to_string(),
        struct_type,
        Linkage::Private,
        GvInitializer::make_struct(vec![
            GvInitializer::make_imm(7i8),
            GvInitializer::make_imm(29i64),
        ]),
    ));
    let struct_ref_type = builder.constref_type(struct_type);
    let field_ref_type = builder.constref_type(Type::I64);
    let function = builder
        .declare_function(Signature::new_single(
            "read_aligned_constant",
            Linkage::Public,
            &[],
            Type::I64,
        ))
        .unwrap();
    let mut function_builder = builder.func_builder::<InstInserter>(function);
    let entry = function_builder.append_block();
    function_builder.switch_to_block(entry);
    let value = function_builder.insert_inst(
        data::ConstRef::new(instructions, global.into()),
        struct_ref_type,
    );
    let field_index = function_builder.make_imm_value(1i8);
    let field = function_builder.insert_inst(
        data::ConstProj::new(instructions, smallvec::smallvec![value, field_index]),
        field_ref_type,
    );
    let field = function_builder.insert_inst(data::ConstLoad::new(instructions, field), Type::I64);
    function_builder.insert_inst_no_result(control_flow::Return::new_single(instructions, field));
    function_builder.seal_all();
    function_builder.finish();

    let artifact = Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("constant struct projection should compile");
    let address = artifact.function_address("read_aligned_constant").unwrap();
    let function: unsafe extern "C" fn() -> i64 = unsafe { std::mem::transmute(address) };
    assert_eq!(unsafe { function() }, 29);
}

#[test]
fn returned_constant_references_use_caller_owned_storage() {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let array_type = builder.declare_array_type(Type::I64, 2);
    let array_ref_type = builder.constref_type(array_type);
    let element_ref_type = builder.constref_type(Type::I64);
    let expected = builder.declare_gv(GlobalVariableData::constant(
        "RETURNED_CONSTANT".to_string(),
        array_type,
        Linkage::Private,
        GvInitializer::make_array(vec![
            GvInitializer::make_imm(17i64),
            GvInitializer::make_imm(29i64),
        ]),
    ));
    let replacement = builder.declare_gv(GlobalVariableData::constant(
        "CLOBBER_CONSTANT".to_string(),
        array_type,
        Linkage::Private,
        GvInitializer::make_array(vec![
            GvInitializer::make_imm(998i64),
            GvInitializer::make_imm(999i64),
        ]),
    ));
    let get = builder
        .declare_function(Signature::new_single(
            "get_constant_ref",
            Linkage::Private,
            &[],
            array_ref_type,
        ))
        .unwrap();
    let clobber = builder
        .declare_function(Signature::new_single(
            "clobber_constant_stack",
            Linkage::Private,
            &[],
            Type::I64,
        ))
        .unwrap();
    let read = builder
        .declare_function(Signature::new_single(
            "read_returned_constant",
            Linkage::Public,
            &[],
            Type::I64,
        ))
        .unwrap();

    {
        let mut function_builder = builder.func_builder::<InstInserter>(get);
        let entry = function_builder.append_block();
        function_builder.switch_to_block(entry);
        let value = function_builder.insert_inst(
            data::ConstRef::new(instructions, expected.into()),
            array_ref_type,
        );
        function_builder
            .insert_inst_no_result(control_flow::Return::new_single(instructions, value));
        function_builder.seal_all();
        function_builder.finish();
    }

    {
        let mut function_builder = builder.func_builder::<InstInserter>(clobber);
        let entry = function_builder.append_block();
        function_builder.switch_to_block(entry);
        let value = function_builder.insert_inst(
            data::ConstRef::new(instructions, replacement.into()),
            array_ref_type,
        );
        let index = function_builder.make_imm_value(1i8);
        let value = function_builder.insert_inst(
            data::ConstIndex::new(instructions, value, index),
            element_ref_type,
        );
        let value =
            function_builder.insert_inst(data::ConstLoad::new(instructions, value), Type::I64);
        function_builder
            .insert_inst_no_result(control_flow::Return::new_single(instructions, value));
        function_builder.seal_all();
        function_builder.finish();
    }

    {
        let mut function_builder = builder.func_builder::<InstInserter>(read);
        let entry = function_builder.append_block();
        function_builder.switch_to_block(entry);
        let value = function_builder.insert_inst(
            control_flow::Call::new(instructions, get, smallvec::smallvec![]),
            array_ref_type,
        );
        function_builder.insert_inst(
            control_flow::Call::new(instructions, clobber, smallvec::smallvec![]),
            Type::I64,
        );
        let index = function_builder.make_imm_value(1i8);
        let value = function_builder.insert_inst(
            data::ConstIndex::new(instructions, value, index),
            element_ref_type,
        );
        let value =
            function_builder.insert_inst(data::ConstLoad::new(instructions, value), Type::I64);
        function_builder
            .insert_inst_no_result(control_flow::Return::new_single(instructions, value));
        function_builder.seal_all();
        function_builder.finish();
    }

    let artifact = Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("returned constant reference should compile");
    let address = artifact.function_address("read_returned_constant").unwrap();
    let function: unsafe extern "C" fn() -> i64 = unsafe { std::mem::transmute(address) };
    assert_eq!(unsafe { function() }, 29);
}

#[test]
fn object_and_constant_indices_accept_narrow_integers() {
    let isa = native_isa();
    let instructions = isa.inst_set();
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    let array_type = builder.declare_array_type(Type::I64, 2);
    let global = builder.declare_gv(GlobalVariableData::constant(
        "INDEX_VALUES".to_string(),
        array_type,
        Linkage::Private,
        GvInitializer::make_array(vec![
            GvInitializer::make_imm(11i64),
            GvInitializer::make_imm(31i64),
        ]),
    ));
    let const_array_ref_type = builder.constref_type(array_type);
    let const_element_ref_type = builder.constref_type(Type::I64);
    let object_array_ref_type = builder.objref_type(array_type);
    let object_element_ref_type = builder.objref_type(Type::I64);
    let function = builder
        .declare_function(Signature::new_single(
            "index_with_i32",
            Linkage::Public,
            &[Type::I32],
            Type::I64,
        ))
        .unwrap();
    let mut function_builder = builder.func_builder::<InstInserter>(function);
    let entry = function_builder.append_block();
    function_builder.switch_to_block(entry);
    let index = function_builder.args()[0];
    let constant = function_builder.insert_inst(
        data::ConstRef::new(instructions, global.into()),
        const_array_ref_type,
    );
    let constant_element = function_builder.insert_inst(
        data::ConstIndex::new(instructions, constant, index),
        const_element_ref_type,
    );
    let constant_value = function_builder.insert_inst(
        data::ConstLoad::new(instructions, constant_element),
        Type::I64,
    );
    let object = function_builder.insert_inst(
        data::ObjAlloc::new(instructions, array_type),
        object_array_ref_type,
    );
    let constant_array =
        function_builder.insert_inst(data::ConstLoad::new(instructions, constant), array_type);
    function_builder.insert_inst_no_result(data::ObjStore::new(
        instructions,
        object,
        constant_array,
    ));
    let object_element = function_builder.insert_inst(
        data::ObjIndex::new(instructions, object, index),
        object_element_ref_type,
    );
    let object_value =
        function_builder.insert_inst(data::ObjLoad::new(instructions, object_element), Type::I64);
    let sum = function_builder.insert_inst(
        arith::Add::new(instructions, constant_value, object_value),
        Type::I64,
    );
    function_builder.insert_inst_no_result(control_flow::Return::new_single(instructions, sum));
    function_builder.seal_all();
    function_builder.finish();

    let artifact = Compile::new(builder.build(), CraneliftJitBackend::new())
        .compile()
        .expect("narrow object and constant indices should compile");
    let address = artifact.function_address("index_with_i32").unwrap();
    let function: unsafe extern "C" fn(i32) -> i64 = unsafe { std::mem::transmute(address) };
    assert_eq!(unsafe { function(1) }, 62);
}

#[test]
fn folded_functions_share_one_address() {
    let module = parse_verified_native_module(
        r#"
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
"#,
    );
    let artifact = CraneliftJitBackend::new()
        .compile_module(
            &module,
            &BackendOptions {
                opt_level: OptLevel::O1,
            },
        )
        .unwrap();
    let first = artifact.function_address("first").unwrap();
    assert_eq!(artifact.function_address("second"), Some(first));
    let first: unsafe extern "C" fn(i64) -> i64 = unsafe { std::mem::transmute(first) };
    let run: unsafe extern "C" fn(i64) -> i64 =
        unsafe { std::mem::transmute(artifact.function_address("run").unwrap()) };
    assert_eq!(unsafe { first(4) }, 19);
    // 4 * 3 + 7 = 19, 19 * 3 + 7 = 64.
    assert_eq!(unsafe { run(4) }, 19 + 64);
}
