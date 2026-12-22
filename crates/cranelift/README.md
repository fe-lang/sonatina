# Host-native Cranelift backend

`sonatina-cranelift` emits native object files through Cranelift 0.135 (Rust
1.97 or newer). It pins a temporary fe-lang fork of 0.135.2 shared with the
optional SP1 target, so it is not published to crates.io. The `jit` feature
enables in-process execution. EVM users need only `sonatina-codegen`, which
does not depend on Cranelift's code generator or JIT.

## Targets and artifacts

The native targets are `x86_64-unknown-native` and `aarch64-unknown-native`, and the
architecture must match the compiler's host. The host determines the real
operating system, object format and calling convention. CPU features are
inferred from the local CPU: these are host-tuned artifacts, not portable
baseline binaries or cross-compilation targets.

| Host | Runtime coverage / object format |
| --- | --- |
| x86_64 Linux | JIT and linked executables / ELF |
| AArch64 macOS | JIT and linked executables / Mach-O |
| Windows | Compilation-only CI; runtime support is not promised |

Other OS/architecture combinations have no runtime guarantee in this slice.
The separate `sp1` feature supports RV64IM objects and static SP1 executables;
see the [SP1 runtime guide](https://github.com/fe-lang/sonatina/blob/main/crates/sp1/README.md). Other RISC-V targets, wasm,
and EVM instruction emulation are outside this backend's scope.

Use `Compile` with `CraneliftObjectBackend` for object bytes. Linking them,
providing imports and selecting an executable entry point are the caller's
responsibility. The Sonatina CLI's `build` command remains EVM-specific.

```no_run
use sonatina_codegen::{Compile, compile::OptLevel};
use sonatina_cranelift::CraneliftObjectBackend;
use sonatina_ir::Module;

fn compile_object(module: Module) -> Vec<u8> {
    Compile::new(module, CraneliftObjectBackend::new())
        .with_opt_level(OptLevel::O2)
        .compile()
        .expect("native compilation failed")
        .into_bytes()
}
```

One optimization level configures both Sonatina's native pipeline
(`Pipeline::native`) and Cranelift. O2 runs the speed schedule with an inliner
tuned for native code, O1 stops that schedule after the second of its four
inline rounds for quicker builds, Os runs the size pipeline, and all three end
with the same native passes, among them switch formation. O0 runs none.
Cranelift uses `none` at O0, `speed` at O1/O2 and `speed_and_size` at Os.
Backend legalization runs on a private module clone at every level.
Cranelift's IR verifier runs only when Sonatina is built with debug
assertions.

## Native layout and function ABI

Native memory is little-endian with 64-bit pointers. Integer types are
signless; individual instructions select signed or unsigned semantics.

| Sonatina type | Memory size / alignment (bytes) | Argument / single return |
| --- | --- | --- |
| `i1` | 1 / 1; low bit, canonical 0 or 1 | Cranelift `I8` scalar |
| `i8`, `i16`, `i32`, `i64` | 1/1, 2/2, 4/4, 8/8 | Corresponding scalar |
| `f32`, `f64` (x86-64 and AArch64) | 4/4, 8/8 | Corresponding floating-point scalar |
| `i128` | 16 / 16 | Cranelift `I128` scalar |
| `*T` | 8 / 8 | Native pointer |
| `i256` | 32 / 16 | Pointer to value / hidden return buffer |
| Arrays and unpacked structs | Native element/field layout | Pointer to value / hidden return buffer |
| `objref<T>` (private only) | 8 / 8 | Reference pointer |
| `constref<T>` (private only) | 8 / 8 | Reference pointer / hidden buffer containing a copy of `T` |

Arrays use the element size as their stride and inherit its alignment.
Struct fields are individually aligned; total size includes trailing padding
to the maximum field alignment. Empty arrays/structs can have size zero but
retain their layout alignment. Packed structs are unsupported. An enum is its
tag, the narrowest integer holding every variant's index, at offset zero,
then every variant's fields placed like a struct's from one shared payload
offset aligned for all of them; its size is rounded to that alignment
(`ModuleCtx::enum_variant_field_offset` gives the offsets). Use the module's
type layout for storage.

Scalars use the host platform calling convention. LLVM ABI extensions are
enabled so x86_64 can pass and return `i128`, including register/stack
placement. No signed/unsigned extension attributes are attached to narrow
integer parameters or results. Only the declared width is meaningful;
upper register bits are not a sign-extension contract. `i1` inputs, loads
and results are normalized to their low bit.

Indirect value arguments point to caller-owned readable storage for the
whole value. Passing that pointer does not turn the value into a mutable
reference or transfer ownership. Keep its contents stable for the call and
distinct from any memory the callee writes, such as through a pointer
argument: the callee may read or copy the value at any point of the call,
and its copies assume no overlap. Value-producing loads and updates create
independent snapshots; private
object references instead preserve mutation aliases.

A single indirect return uses a caller-allocated, writable, suitably aligned
buffer large enough for the complete native value, including padding. Its
pointer is the first CLIF parameter with the `StructReturn` purpose, not
necessarily an ordinary first machine argument: AArch64 uses `x8`, for
example. Keep it distinct from argument storage and any other memory the
callee reads: the callee may build the value in this buffer at any point of
the call, and no result depends on a dead callee stack frame.
Even zero-sized indirect values retain the pointer parameter; provide a
valid aligned address, although no bytes are copied.

Multiple direct scalar returns follow Cranelift's platform convention, not
a C struct convention. Multi-return signatures containing indirect returns
are rejected. A function with no result has no return values; explicit
`unit` arguments or results are unsupported.

### Private references

Public and external signatures must not expose `objref` or `constref`,
including references nested inside other types. Private object returns may
borrow caller arguments or their projections.

Each `obj.alloc` is one stack slot of its function's frame, or the storage of
a by-reference argument that initializes it. An instance lives until the
function returns or the allocation runs again, and the frontend
guarantees that no reference derived from it, including an
`obj.materialize.stack` pointer, is used after that (see
[frame lifetimes](https://github.com/fe-lang/sonatina/blob/main/docs/object-aliasing.md#frame-lifetimes)).
Compilation rejects IR that certainly breaks the rule: a returned reference
into a local allocation, or a reference to an earlier instance that is live
when its allocation runs again. Do not call private reference-bearing
functions directly from foreign code.

`mem.alloc_dynamic` allocates host memory through `malloc`. Sizes that exceed
the native pointer width and allocation failures trap. Zero-sized allocations
request one byte so they also have non-null, distinct live addresses. Allocations
are uninitialized and use the host allocator's alignment. There is no implicit
reclamation: the caller or runtime owns their lifetime and can release the whole
allocation through a compatible host `free` import after all aliases are dead.
The `malloc` symbol must resolve to the host allocator, so a module that
allocates must not export a `malloc`. A private function or global named
`malloc`, or like one of Cranelift's libcalls such as `memcpy`, takes another
symbol in the object, so the backend's own calls never reach it.

`memcopy` copies bytes between ranges that may overlap. A copy of at most 128
constant bytes is inline; any other calls `memmove`. `memzero` calls `memset`.

## Calling from C or a JIT host

The supported C interop subset is fixed, non-variadic signatures using
`i32`/`i64`, `f32`/`f64`, native pointers and either no result or one scalar/pointer
result. Use matching fixed-width C integer types, `float` for `f32` and
`double` for `f64`. Raw pointers carry no
bounds or ownership checks: the caller must provide valid storage for all
accesses and keep it alive for the call.

Do not infer general C compatibility from the platform calling convention.
In particular, C aggregate-by-value signatures, `_Bool`, narrow signed
parameters/results and arbitrary multiple returns do not have a documented
mapping here. Use explicit scalar/pointer wrappers,
extending or truncating narrow values inside Sonatina. `i128` is supported
in the native ABI, but is not part of this portable C subset. Likewise an
`i256` result is not interchangeable with a C struct result.

With `CraneliftJitBackend`, `artifact.function_address(name)` returns a raw
code pointer for a defined function, or `None` for an unknown/import-only
name. Calling it is unsafe: use the exact ABI described here and keep the
artifact alive throughout every call. Prefer public scalar/pointer wrappers
when converting an address to an `extern "C"` function pointer. Generated
code is not sandboxed and must not unwind through foreign frames.

## Globals, imports and unsupported operations

Each defined global has one shared native data definition. Public globals
are exported, private globals are local, and external globals are imports.
Constants use read-only storage; mutable globals use writable storage.
Initializers use native little-endian field offsets with zero-filled
padding. Definitions without an initializer are zero-filled. Ordinary
global addresses and `const.ref` refer to the same definition; writing a
constant through a raw pointer is not supported.

Object imports are resolved by the system linker. JIT imports use
Cranelift's default process-symbol resolver, including its default libcall
names. A function or global present in an executable is not necessarily
visible to that resolver: it must be exported for dynamic lookup. There is
no user-supplied JIT symbol map in this API. Unresolved JIT symbols can panic
during finalization in upstream Cranelift; do not treat this as a recoverable
symbol-registration interface. Native memory helpers may require platform
libc symbols: aggregate copies and zero fills above 128 bytes call `memcpy` and
`memset`.

An external declaration whose parameters end in `...`, such as
`declare external %fcntl(i32, i32, ...) -> i32;`, imports a C variadic
function. Its fixed parameters are `i32`, `i64` or pointers, and a call may
pass more `i32`, `i64` or pointer arguments after them, which the callee's
`va_arg` reads as 32-bit, 64-bit or pointer values. Extend narrower values
to `i32` first, as C's default argument promotions do. On AArch64 macOS
each extra argument takes an eight-byte stack slot of its own, as Apple's
convention requires. On x86-64, `%al`, which bounds the vector registers a
System V variadic call uses, is left unset; extra arguments are never
floating point, so a callee that reads it at most saves registers it need
not. A variadic function has no address in Sonatina: `get_function_ptr`
and `sym_addr` reject it.

On x86-64 and AArch64, `f32` and `f64` support `fneg`, `fsqrt`, `fadd`, `fsub`,
`fmul` and `fdiv`. The ordered comparisons `feq`, `flt` and `fle` return false
if either operand is NaN. Both signs of zero compare equal. Floating-point
division follows IEEE 754, including division by zero. SP1 rejects float
types before lowering to RV64IM.

Use `bitcast` to reinterpret equal-sized values. For example, casting
`-0.0.f32` to `i32` gives `0x80000000`. Raw pointers use the target's integer
representation. Casts through arrays and structs use their memory layout.
Signed zeros and NaN payloads survive bitcasts and storage. Arithmetic can
change NaN payloads.

`zero.T` constants are materialized as zero, null or zero-filled aggregate
storage. Unresolved SSA values are compilation errors.

The native instruction set includes integer arithmetic, comparisons, casts,
control flow, direct calls, memory and aggregate/object operations. It also
accepts `evm_add_mod` and `evm_mul_mod`: `(a + b) % m` and `(a * b) % m` at
full precision, zero for a zero modulus, with narrower operands
zero-extended. `black_box` returns its integer operand, passing it through
memory that an opaque call could change, so Cranelift cannot see the value.
Enum operations are translated against the enum layout above;
`enum.make` writes its variant's tag and fields, and `agg.make` writes every
field from its operand. Padding and other variants'
payloads are not part of a value: copies, `agg.make` and `enum.make` leave
them as they are.
`get_function_ptr`, `sym_size` and `sym_addr` of anything but a global are
unsupported; `sym_addr` of a global is its address. Dynamic
allocation and object materialization use the allocation and lifetime rules
above.
There are no first-class function values, indirect calls, variadic
definitions or EVM-specific runtime services in
this slice. Integer division
by zero is undefined behavior in the IR (U5 in `docs/memory.md`): it traps up
to 128 bits, and at 256 bits gives an all-ones quotient and the dividend as
remainder. `i128` and `i256`
divisions call a divider function local to each object.
