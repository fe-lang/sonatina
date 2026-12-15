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

- Accepted targets are `evm-ethereum-osaka` and later forks: `evm-ethereum-amsterdam` (the Osaka instruction set) and `evm-ethereum-bogota`. Older forks are rejected.
- `evm_tx_param`, `evm_frame_data_load`, `evm_frame_data_copy`, `evm_frame_param`, `evm_has_claim` and `evm_approve` need `evm-ethereum-bogota`. Their opcode bytes follow the frame transaction draft EIP-8141 (rev d44d2fd4, 2026-12-07) and may change. For earlier forks, codegen checks the instructions of functions selected by the object sections before optimization.
- `evm_set_self_delegate` is available on `evm-ethereum-bogota` and uses the EIP-7851 opcode `0xa7`.
- `evm_tx_trace` and `evm_event_data_copy` are available on `evm-ethereum-bogota` and use the draft EIP-7906 opcodes `0xb6` and `0xb7`.
- `evm_set_code_from` is available on `evm-ethereum-bogota`. The draft EIP-8298 opcode `0xa7` is shared with EIP-7851, so a module can use only one of `evm_set_code_from` and `evm_set_self_delegate`.
- Stack layout is determined via symbolic execution. Unreachable values are spilled to memory as needed.
- Memory planner and memory reuse optimization: shared ephemeral memory region for short-lived values, stable regions with static offsets for non-recursive code, dynamic call frames for recursive code.

## Host-native Backend

The separate `sonatina-cranelift` crate provides host-native object codegen for
x86_64 and AArch64 using Cranelift. Its `jit` feature adds in-process
execution. See the [native support and ABI guide](crates/cranelift/README.md)
for platform coverage, calling conventions and integration boundaries.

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

## Tests

Set `SONATINA_GEAS` to the path of the geas executable to enable assembly
in the EVM round-trip tests.

```sh
./test_all.sh
```
