# Sonatina IR Value, Memory, and Undefined-Behavior Contract

This document defines the semantics of SSA values, object memory, raw memory,
the EVM address space, and undefined behavior across Sonatina's IR dialects.
It replaces the earlier `docs/undef.md` contract.

## Values

- **V1 (Concrete values only).** Every SSA value holds a concrete value of its
  type. There is no `undef` and no `freeze`. Constants are immediates
  (including `Immediate::zero` for all integral and enum-tag types), globals,
  and `zero.T` (for unit and compound types: zero-filled aggregates, null
  pointers and object references, and the unit value).
- **V2 (Bit-width semantics).** A value of `iN` is an `N`-bit integer. Holding
  narrow integers in zero-extended (unsigned-normalized) 256-bit words on EVM
  is a backend representation invariant, not part of the IR's value domain.
- **V3 (Aggregates and enums).** A struct or array value contains all of its
  fields. An enum value consists of its variant tag together with that active
  variant's fields only; inactive variants have no representation in the IR
  value.
- **V4 (Inhabited types only).** No SSA value, function parameter, or function
  return may have an uninhabited type (0-variant enums, enums whose variants
  are all uninhabited, or structs and non-empty arrays containing an
  uninhabited type). Functions that never return use unit return signatures and
  callers follow them with `unreachable`. The verifier enforces V4.

## Memory, at Two Levels

### Objects (`obj.alloc`, `obj.*`, `enum.*`)

Prior to `ObjectLowerToMemory`:

- **O1.** An object is a tree of typed cells. Each cell is either unwritten or
  holds a concrete value of its type. A fresh `obj.alloc` starts unwritten.
- **O2.** Reading an object is defined if and only if every cell demanded by
  the read has been written (for a whole enum read: its tag and the active
  variant's fields only). Reading an unwritten cell is undefined behavior (U2).

Sonatina's `enum_proofs` verifier checks local intraprocedural enum payload
readability (`docs/enum-object-verification.md`); full O2 initialization is a
frontend contract.

### Raw Memory (`alloca`, `evm_malloc`, `mload`/`mstore`, and lowered objects)

- **R1.** Raw memory consists of byte allocations plus, on EVM, the declared
  fixed scratch region (below). Every byte in an allocation always holds a
  concrete byte value; there is no "unwritten" byte state.
- **R2.** A fresh raw allocation (`alloca`, `evm_malloc`) holds arbitrary bytes
  chosen nondeterministically at allocation time and stable until overwritten.
  Every pass refines an unread allocation locally at the allocation site (for
  example, raw storage promotion in `scalarize.rs` seeds unread paths with
  zero constants, refining the allocation having chosen zero bytes).
- **R3.** Every in-bounds read of raw memory is defined and returns the bytes
  stored there. A typed load decodes those bytes. A typed load of a narrow type
  is undefined behavior (U2) if the bytes do not form a valid representation of
  that type: on EVM, a 32-byte word whose upper `256 - N` bits are non-zero; on
  native/Wasm targets, an `i1` byte outside `{0, 1}`.
- **R4.** A load names the exact byte range it needs and accesses no bytes
  outside it. For sub-word reads out of packed byte buffers on EVM,
  `evm_mload_bytes addr len` reads `len` bytes (`0 <= len <= 32`) starting at
  `addr` and returns them big-endian, zero-extended in a 256-bit word (`len ==
  0` returns `0` without reading memory; `len > 32` is U5). `evm_mload_bytes`
  lowers to `evm_mload` plus shift/mask at machine lowering, where flat EVM
  memory is defined past the allocation.

## The EVM Address Space

- **E1.** An access through a pointer with an allocation origin must stay
  within that allocation. Pointer arithmetic (`gep`, `add`/`sub`, pointer/int
  casts) preserves allocation origin and must stay within the allocation
  (`ptr_provenance.rs`).
- **E2 (Fixed region).** A module has a fixed memory region `[0, L)`, where
  `L` is the module's `evm_fixed_memory_limit` when it declares one (a
  `ModuleCtx` field, written `evm_fixed_memory_limit = L` after `target` in
  `.sntn`; Fe declares `0`), and `0xa0` when it declares none. A memory access
  of nonzero length `len` at an address `addr` with no allocation origin is
  defined only if `addr <= L` and `len <= L - addr` (no wrap-around) and it
  touches neither backend-owned slot, `FREE_PTR_SLOT = [0x40, 0x60)` or
  `DYN_SP_SLOT = [0x80, 0xa0)`. This holds whether the address is a literal,
  computed, or loaded from memory: every other nonzero-length access with no
  allocation origin is undefined behavior (U1), whether or not an optimizer
  could fold its address to a constant. A module that declares no limit is
  promised only `[0, 0xa0)` less the two slots, and the shared free pointer
  below: an access with no allocation origin at or above `0xa0`, at a literal
  or a computed address, is undefined unless the module declares a limit that
  covers it. The backend never lets compiler-managed memory (static arena,
  frames, heap, spills) interfere with a defined access: it places the static
  arena at or above `L` rounded up to a word whenever some access with no
  allocation origin has a non-literal address, and otherwise above every
  literal range it sees. Fixed spill slots share `[0, 0x40)` with such
  accesses under liveness rules (`fixed_slots.rs`). When the module declares
  `L`, the verifier rejects constant accesses that leave `[0, L)` or touch a
  backend-owned slot. For a module that declares none it rejects constant
  accesses that end above `0xa0` or touch `[0x80, 0xa0)`, except a halt's
  payload (below), and leaves the free-pointer slot to the rules below and
  dynamic-length accesses to the backend.
  - *Shared free pointer.* A module that declares no limit may load and store
    the word at `0x40` through the literal address `0x40`, to share the free
    pointer with `evm_malloc` (solcore-rs), but never through a computed
    address. A literal address is an immediate operand, or an `int_to_ptr` or
    `bitcast` of one, as the verifier reads it. In a section with an access at
    a literal address that overlaps the slot's word, `[0x40, 0x60)`, other
    than the payload write of an `evm_return` or `evm_revert` that follows it,
    the section entry stores the start of the heap in the slot before any of
    the module's code runs, and when the entry runs again within an invocation
    it leaves the slot as it is. The start of the heap lies above all memory
    the backend places statically; it depends on the section's code and is not
    a constant the frontend can predict. Every value the module stores there
    is a memory address at or above the one the slot holds, and a store below
    it is undefined behavior (U1). So a value stored there derives from a load
    of the slot made since the last `evm_malloc` or call, or from the pointer
    the last `evm_malloc` returned, and the slot holds nothing else while an
    `evm_malloc` or call runs. The bytes from the free pointer's old value up
    to a value the module stores are the module's, as if allocated; bytes at
    or above the current free pointer may be used as scratch until the next
    `evm_malloc`. In a section whose entry stores the slot, where the free
    pointer is never below the start of the heap, during a call the backend
    writes nothing at or above the free pointer unless a function the call
    reaches has a dynamic frame, which its entry places there, or runs
    `evm_malloc`, whose heap allocation starts there and which that function
    may write; the rest of the backend's memory (the static arena, spills, the
    copies it saves around calls) lies below the start of the heap. So a
    module that writes a buffer above the free pointer, calls functions, and
    only then stores the free pointer past the buffer (solcore-rs
    `abi_encode`) is undefined when a function reached in between has a
    dynamic frame or allocates. The backend treats a literal store to `0x40`
    as moving the free pointer (it ends heap-base exactness and local malloc
    promotion), and a literal load from it as an allocation outside
    `evm_malloc`, so no transient malloc buffer live across the load sits at
    the frontier it reads. A function has a dynamic frame when it lies on a
    cycle of the section's call graph (it is recursive, directly or through
    other functions) and keeps something in memory across a call: an alloca or
    object, or a value the backend spills. In a section whose entry stores the
    slot, entering such a function allocates its frame at the free pointer,
    and the slot then holds the frame's end. When the function returns and the
    slot still holds that end, so nothing was allocated since the entry, the
    slot goes back to the frame's start: a call that allocates nothing returns
    with the free pointer where it was. Otherwise leaving the frame leaves the
    slot as it is. The frame is entered on entry to the function and left at
    its returns, never in between, so outside its calls a function sees the
    slot change only through its own stores and `evm_malloc`, and a call
    returns with the slot at or above its value before the call. Every live
    frame lies below the free pointer, out of reach of the module's
    allocations and scratch.
  - *Halt payloads.* The payload of an `evm_return` or `evm_revert` at a
    literal address is the write just before it when its length is dynamic,
    or else the block's last effectful instructions, each writing only memory
    at constant ranges inside it, that together cover it; the terminator's own
    read belongs to it. In a module that declares no limit, a payload of
    known or dynamic length may be written at any literal address, and the
    backend reserves no memory for it. In a module that declares a limit it
    must lie inside the region, and the verifier rejects an access at a
    literal address with a non-constant length, payloads included, since
    nothing bounds it by the limit. In a module that declares none, the
    backend rejects such an access unless it is a payload. Whether an address
    is literal depends on folding, so `v = add 0 0; evm_keccak256 v n`
    compiles at `-O0` and is rejected at `-O1`.
- **E3.** A pointer written to linear memory and read back preserves its
  allocation origin. A pointer written to storage, transient storage, logs, or
  returndata and read back loses its allocation origin and falls under E2.
- **E4.** `evm_msize` observes backend memory placement and spills and is
  outside the certified IR subset.
- **E5.** `evm_return_code off len` is a memory-free terminal instruction whose
  higher-IR semantics returns `code[off..off+len]` directly without touching IR
  memory. It lowers to `CODECOPY 0 off len; RETURN 0 len` at machine lowering,
  preserving E2 for contract init sections with zero immutable slots.
- **E6.** `evm_revert_word sel word` is a memory-free terminal instruction whose
  higher-IR semantics reverts with the 36 bytes of the four low bytes of `sel`
  and then `word`, without touching IR memory. It lowers to
  `MSTORE 0 (sel << 224); MSTORE 4 word; REVERT 0 36` at machine lowering.
- **E7.** `evm_frame_data_copy dst data_offset len frame_idx` writes `[dst, dst + len)`
  like `evm_calldata_copy dst data_offset len`, from the data of another frame
  of a frame transaction. `evm_approve addr len scope` ends the call like
  `evm_return addr len`: it returns `[addr, addr + len)`, and it also commits
  transaction-level state, so it is a committing exit and never a pure one. Its
  payload write gets none of the terminal-payload exemptions of `evm_return`
  and `evm_revert` described under E2. Both need `evm-ethereum-bogota`.
- **E8.** `evm_event_data_copy index dst data_offset len` writes
  `[dst, dst + len)` from the indexed transaction trace event's data. It
  requires `evm-ethereum-bogota`.

## Undefined Behavior (Complete List)

- **U1.** A memory access disallowed by E1 or E2, including any dereference of
  a null pointer or null object reference (`zero.*T`, `zero.objref<T>`).
- **U2.** An object read disallowed by O2; a narrow typed load of an invalid
  representation (R3); or an unchecked narrowing (`trunc_nuw`) whose discarded
  upper bits are non-zero.
- **U3.** Use of an `obj.alloc` (or any reference or materialized stack pointer
  derived from it) after its enclosing frame returns, or after its `obj.alloc`
  executes again in a loop (`docs/object-aliasing.md`).
- **U4.** Violation of an explicit IR annotation or assumption:
  - `noalias`, `readonly`, `nocapture` — including entry-initialization of
    `noalias readonly` `objref<T>` arguments (the caller guarantees `T`'s cells
    are initialized at call entry);
  - `obj.index` or `const.index` out of bounds;
  - `enum.assert_variant`, `enum.assert_variant_ref`, or `enum.extract` on an
    inactive variant.
- **U5.** An operand outside an instruction's domain:
  - `evm_mload_bytes` with `len > 32` (the verifier rejects a constant one;
    EVM machine lowering yields `0` for a dynamic one);
  - `udiv`, `sdiv`, `umod`, or `smod` with a zero divisor. Targets differ: EVM
    lowers them to its total division and yields `0`, WebAssembly traps,
    Cranelift traps up to 128 bits and at 256 bits yields an all-ones quotient
    and the dividend as remainder, and the interpreter yields no value;
  - `gep`, `obj.index`, `const.index` or `int_to_ptr` with an integer operand
    wider than a pointer whose value does not fit in one (WebAssembly traps).

## Defined Operations

- **EIP-8141 frame transactions.** `evm_tx_param`, `evm_frame_data_load`,
  `evm_frame_data_copy`, `evm_frame_param`, and `evm_has_claim` can halt
  exceptionally outside a frame transaction or in a proof verifier's pure
  context. Transaction and frame parameter reads also halt on undefined
  selectors. The frame operations halt on out-of-range frame indices, and
  frame data reads and copies halt when the source is a proof frame. A
  zero-length copy still checks its source frame. Reading a frame's status
  or gas usage requires that frame to have completed. `evm_approve` is a
  terminator that can revert or halt exceptionally when approval fails.
  These are defined execution outcomes.
- **EIP-7906 transaction trace.** `evm_tx_trace` and `evm_event_data_copy`
  can halt exceptionally outside an assertion frame or on an invalid trace
  request. An out-of-bounds event data offset can halt even when the copy
  length is zero.
- **State gas.** Selector `0x0b` in `evm_tx_param` reads the current frame's
  remaining state gas. The same selector in `evm_frame_param` reads the
  state gas attributed to a completed frame. Storage writes can change both
  observations, so the optimizer treats those selectors and dynamic
  selectors as reading storage.
- **`unreachable`** traps (EVM emits `INVALID` `0xfe`; Cranelift and Wasm
  trap). No pass propagates branch facts backward from `unreachable`.
- **Default-less `br_table`** is valid if and only if the scrutinee has type
  `enumtag(@E)` and the table contains an arm for every declared variant of
  `@E`. Any other `br_table` requires an explicit default block (enforced by
  the verifier). When `EnumTag` lowers to an integer, exhaustive default-less
  tables promote their last arm to the default target.
- **EVM division and remainder** (`evm_udiv`, `evm_sdiv`, `evm_umod`,
  `evm_smod` and their overflow-reporting variants) are total: dividing or taking
  remainder by zero yields `0`, and signed `INT_MIN / -1` / `INT_MIN % -1`
  follow EVM semantics.
- **Signed division overflow:** `sdiv` of the signed minimum by `-1` wraps to
  the signed minimum, and `smod` of it by `-1` is `0`, at every width, on every
  target and in the interpreter.
- **Enum lowering:** `obj.store p (enum.make V ...)` folds to
  `enum.write_variant p V ...` before `ObjectLowerToMemory` at every
  optimization level. Lowered enum payload words are widened to `i256` (or
  pointers) on EVM, unset payload words are initialized with zero constants,
  and narrow payload extraction uses `trunc_nuw` (discharged by U4's active
  variant contract and lowered without masking on EVM).

## Rules for Passes

Because every SSA value is concrete (V1), value equivalence is exact equality
(or equality on demanded bits) rather than `undef` refinement:

- `fold_fresh_aggregates` folds residual fresh `insert_value` chains into
  `agg.make` after the last IR pass of every backend, and
  `check_fresh_aggregates_folded` verifies none reach the backends.
- Operations with UB preconditions (`trunc_nuw`, `enum.extract`,
  `enum.assert_variant*`, memory accesses) must not be speculated above guards
  that establish their preconditions (`DataFlowGraph::can_speculate`). Nor
  may a call, whose callee may have them and costs what it does.
- LICM hoists an instruction that cannot be speculated only from a block that
  the first iteration of every loop entry runs, reached through no cycle and
  no instruction that may not return (`may_transfer_control`) or that is an
  `enum.assert_variant`. Since the instruction is undefined, not trapping, for
  the excluded operands, it may move above stores and other undefined
  instructions of the loop.
- Demanded-bits simplification must treat `trunc_nuw` as demanding all input
  bits so masks clearing discarded high bits are never dropped before it.
