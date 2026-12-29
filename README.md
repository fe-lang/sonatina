# Sonatina

Sonatina is a compiler backend for the EVM.
It is not yet ready for production use.

It's currently used by [Fe](http://github.com/argotorg/fe/),
and as an optional backend for [Plank](https://github.com/plankevm/plank-monorepo).

## IR

Sonatina uses a fairly typical SSA/CFG representation.
Here's an example of the textual form:

```
target = "evm-ethereum-osaka"

type @Pair = { i256, i256 };

func public %init() {
    block0:
        v0.i256 = sym_addr &runtime;
        v1.i256 = sym_size &runtime;
        evm_code_copy 0.i256 v0 v1;
        evm_return 0.i256 v1;
}

func private %make_pair(v0.i256, v1.i256) -> objref<@Pair> {
    block0:
        v2.objref<@Pair> = obj.alloc @Pair;
        v3.objref<i256> = obj.proj v2 0.i8;
        obj.store v3 v0;
        v4.objref<i256> = obj.proj v2 1.i8;
        obj.store v4 v1;
        return v2;
}

func public %runtime() {
    block0:
        v0.objref<@Pair> = call %make_pair 7.i256 35.i256;
        v1.objref<i256> = obj.proj v0 0.i8;
        v2.objref<i256> = obj.proj v0 1.i8;
        v3.i256 = obj.load v1;
        v4.i256 = obj.load v2;
        v5.i256 = add v3 v4;
        mstore 0.i256 v5 i256;
        evm_return 0.i256 32.i256;
}

object @Contract {
    section init {
        entry %init;
        embed .runtime as &runtime;
    }

    section runtime {
        entry %runtime;
    }
}
```

Sonatina provides an easy IR Builder API, including automatic SSA construction via `.declare_var`/`.def_var`/`.use_var` methods.

## Optimization Pipeline

Sonatina currently performs the following optimizations:

- Inlining, dead argument elimination, and dead function elimination.
- CFG cleanup, branch canonicalization, SCCP, ADCE, GVN, LICM, and loop strength reduction.
- Scalar canonicalization, known-bits simplification, checked-arithmetic elimination.
- Aggregate combine/scalarization plus object-aware load/store forwarding and dead-store elimination.

## EVM Backend

- Stack layout is determined via symbolic execution. Unreachable values are spilled to memory as needed.
- Memory planner and memory reuse optimization: shared ephemeral memory region for short-lived values, stable regions with static offsets for non-recursive code, dynamic call frames for recursive code.

## Host-native Backend

The separate `sonatina-cranelift` crate provides host-native object codegen for
x86_64 and AArch64 using Cranelift. Its `jit` feature adds in-process
execution. See the [native support and ABI guide](crates/cranelift/README.md)
for platform coverage, calling conventions and integration boundaries.

## Shader Backend

The optional `shader-backend` feature in `sonatina-codegen` uses Naga to emit
WGSL for WebGPU and SPIR-V for Vulkan. For supported CUDA kernels, it emits
LLVM IR that LLVM's NVPTX backend lowers to PTX. See the
[ordered scan replay](tools/actor-vk-probe/README.md) for a runnable example.

## CLI

```sh
// Check if IR is valid
cargo run -p sonatina-cli -- verify input.sntn
// Apply optimization passes and write out optimized sonatina IR
cargo run -p sonatina-cli -- optimize -p input.sntn
// Build EVM bytecode
cargo run -p sonatina-cli -- build -O s -p input.sntn
```

`cargo run -p sonatina-cli -- build --emit-geas input.sntn` also writes
`input.evm.geas`, a self-contained listing of the selected bytecode section.
Reassemble it with `geas -a -bin input.evm.geas`. The library exposes the
same listing as `SectionArtifact::geas` when enabled with
`EvmCompile::with_geas(true)` or `CompileOptions::emit_geas`.
Use `GeasSource::display_with_header(Some(text))` to supply your own comment.
The CLI includes the Sonatina checkout revision when available. Set
`SONATINA_BUILD_REV` during the build to override it, or set it to an empty
string for a listing without a revision.

For a structured listing, use `--emit-geas-structured` in place of
`--emit-geas`, or `EvmCompile::with_geas_output(GeasOutput::Structured)`.
The output uses the same path and assembles to the same bytes.

```sh
cargo run -p sonatina-cli -- build -O 2 --emit-geas-structured input.sntn
geas -a -bin input.evm.geas > assembled.bin
cmp input.evm.bin assembled.bin
```

Block comments give section-relative offsets and identify loop headers.
Entry stacks show the compiler's planned values, top first. Names such as
`v17` refer to the machine IR. The caller's stack below those values is
omitted. Repeated instruction sequences within blocks can become macros
with literal arguments. Macro names include the final opcode, object and
section numbers, and the first occurrence's offset. Geas expands each
call in place, so sharing a definition has no effect on gas or code size.

## Tests

Set `SONATINA_GEAS` to the path of the geas executable to enable assembly
in the EVM round-trip tests.

```sh
./test_all.sh
```
