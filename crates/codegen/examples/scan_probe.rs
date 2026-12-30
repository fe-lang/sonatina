//! Emit one doubling step of an inclusive scan over a finite monoid.
//! Element zero of the input must be the identity. Below the current
//! distance the left operand is clamped to that sentinel. Each lane
//! consumes the previous dispatch's output and writes to a fresh buffer.
use naga::valid;
use sonatina_codegen::isa::shader::{
    BufferOp, FaultContract, InvocationAccess, LogicalAccess, ShaderStageDesc, StageBinding,
    StageKind, TargetProfile, compile_compute_stage,
};
use sonatina_ir::Type;
use std::{collections::BTreeMap, env, fs, path::Path};

fn main() {
    let args: Vec<_> = env::args().collect();
    match args.as_slice() {
        [_, flag, dir] if flag == "--demo" => demo(Path::new(dir)),
        [_, dir, width, order, size] => emit_steps(
            Path::new(dir),
            width.parse().unwrap(),
            order.parse().unwrap(),
            size.parse().unwrap(),
        ),
        _ => panic!(
            "usage: scan_probe --demo NEW_DIRECTORY | DIRECTORY LANES MONOID_ORDER PADDED_SIZE"
        ),
    }
}

fn demo(dir: &Path) {
    // The six permutations of three points, with the identity at index zero.
    let permutations = [
        [0, 1, 2],
        [1, 0, 2],
        [0, 2, 1],
        [2, 1, 0],
        [1, 2, 0],
        [2, 0, 1],
    ];
    let compose = |left: [usize; 3], right: [usize; 3]| right.map(|i| left[i]);
    let id = |p| permutations.iter().position(|&q| p == q).unwrap() as u32;
    let input = [0, 1, 2, 1, 3, 2, 4, 5];
    let mut prefix = permutations[0];
    let expected = input.map(|i| {
        prefix = compose(prefix, permutations[i as usize]);
        id(prefix)
    });
    let table: Vec<_> = permutations
        .iter()
        .flat_map(|&left| {
            permutations
                .iter()
                .map(move |&right| id(compose(left, right)))
        })
        .collect();
    let size = input.len() as u32;
    let write_words = |name: &str, words: &[u32]| {
        let bytes: Vec<_> = words.iter().copied().flat_map(u32::to_le_bytes).collect();
        fs::write(dir.join(name), bytes).unwrap();
    };
    fs::create_dir(dir).unwrap_or_else(|err| panic!("create {}: {err}", dir.display()));
    write_words("input.bin", &input);
    write_words("expected.bin", &expected);
    for step in 0..size.ilog2() {
        write_words(&format!("{step}.params"), &table);
    }
    emit_steps(dir, 4, permutations.len() as u32, size);
}

fn emit_steps(dir: &Path, width: u32, order: u32, size: u32) {
    assert!((1..=65535).contains(&order));
    assert!(width.is_power_of_two() && width <= 256);
    assert!(size.is_power_of_two() && size >= width && size > 1 && size < 1 << 31);
    let mut manifest = String::new();
    for step in 0..size.ilog2() {
        let distance = 1u32 << step;
        // The sign bit of the wrapping difference detects underflow
        // because both indices are smaller than 2^31.
        let source = format!(
            r#"target = "shader-unknown-unknown"

declare external %gx() -> i32;
declare external %load(i32, i32) -> i32;
declare external %store(i32, i32, i32);

func public %scan_step() {{
    block0:
        v0.i32 = call %gx;
        v1.i32 = sub v0 {distance}.i32;
        v2.i32 = shr 31.i32 v1;
        v3.i32 = sub v2 1.i32;
        v4.i32 = and v1 v3;
        v5.i32 = call %load 0.i32 v4;
        v6.i32 = call %load 0.i32 v0;
        v7.i32 = mul v5 {order}.i32;
        v8.i32 = add v7 v6;
        v9.i32 = call %load 2.i32 v8;
        call %store 1.i32 v0 v9;
        return;
}}
"#
        );
        let m = sonatina_parser::parse_module(&source).unwrap().module;
        let lookup = |name: &str| {
            m.funcs()
                .into_iter()
                .find(|&f| m.ctx.func_sig(f, |s| s.name() == name))
                .unwrap()
        };
        let desc = ShaderStageDesc {
            entry: lookup("scan_step"),
            kind: StageKind::Compute {
                workgroup_size: [width, 1, 1],
            },
            bindings: vec![
                StageBinding::new(0, Type::I32, LogicalAccess::ReadOnly),
                StageBinding::new(1, Type::I32, LogicalAccess::WriteOnly),
                StageBinding::new(2, Type::I32, LogicalAccess::ReadOnly),
            ],
            invocation: InvocationAccess::AllowGlobalX {
                callee: lookup("gx"),
            },
            buffer_ops: BTreeMap::from([
                (lookup("load"), BufferOp::LoadBySlot { elem_ty: Type::I32 }),
                (
                    lookup("store"),
                    BufferOp::StoreBySlot { elem_ty: Type::I32 },
                ),
            ]),
            fault: FaultContract::None,
            profile: TargetProfile::default(),
        };
        let program = compile_compute_stage(&m, &desc).unwrap();
        let wgsl = program.wgsl().unwrap().wgsl;
        let module = naga::front::wgsl::parse_str(&wgsl).unwrap();
        valid::Validator::new(valid::ValidationFlags::all(), valid::Capabilities::empty())
            .validate(&module)
            .unwrap();
        let spv: Vec<_> = program
            .spirv()
            .unwrap()
            .words
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect();
        fs::write(dir.join(format!("{step}.wgsl")), wgsl).unwrap();
        fs::write(dir.join(format!("{step}.spv")), spv).unwrap();
        fs::write(
            dir.join(format!("{step}.ll")),
            program.nvptx().unwrap().llvm_ir,
        )
        .unwrap();
        manifest.push_str(&format!("{step} {}\n", size / width));
    }
    fs::write(dir.join("manifest.txt"), manifest).unwrap();
}
