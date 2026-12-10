use macros::Inst;
pub mod inst_set;
pub mod machine_inst_set;

use smallvec::SmallVec;
use tiny_keccak::{Hasher, Keccak};

use crate::{Type, U256, value::ValueId};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(kind(binary(EvmUdiv)))]
pub struct EvmUdiv {
    lhs: ValueId,
    rhs: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(kind(binary(EvmUdivo)))]
pub struct EvmUdivo {
    lhs: ValueId,
    rhs: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(kind(binary(EvmSdiv)))]
pub struct EvmSdiv {
    lhs: ValueId,
    rhs: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(kind(binary(EvmSdivo)))]
pub struct EvmSdivo {
    lhs: ValueId,
    rhs: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(kind(binary(EvmUmod)))]
pub struct EvmUmod {
    lhs: ValueId,
    rhs: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(kind(binary(EvmUmodo)))]
pub struct EvmUmodo {
    lhs: ValueId,
    rhs: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(kind(binary(EvmSmod)))]
pub struct EvmSmod {
    lhs: ValueId,
    rhs: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(kind(binary(EvmSmodo)))]
pub struct EvmSmodo {
    lhs: ValueId,
    rhs: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(kind(binary(EvmUaddsat)))]
pub struct EvmUaddsat {
    lhs: ValueId,
    rhs: ValueId,
    ty: Type,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(kind(binary(EvmSaddsat)))]
pub struct EvmSaddsat {
    lhs: ValueId,
    rhs: ValueId,
    ty: Type,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(kind(binary(EvmUsubsat)))]
pub struct EvmUsubsat {
    lhs: ValueId,
    rhs: ValueId,
    ty: Type,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(kind(binary(EvmSsubsat)))]
pub struct EvmSsubsat {
    lhs: ValueId,
    rhs: ValueId,
    ty: Type,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(kind(binary(EvmUmulsat)))]
pub struct EvmUmulsat {
    lhs: ValueId,
    rhs: ValueId,
    ty: Type,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(kind(binary(EvmSmulsat)))]
pub struct EvmSmulsat {
    lhs: ValueId,
    rhs: ValueId,
    ty: Type,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Control))]
#[inst(terminator)]
pub struct EvmStop {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Control))]
#[inst(terminator)]
pub struct EvmInvalid {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
pub struct EvmAddMod {
    lhs: ValueId,
    rhs: ValueId,
    modulus: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
pub struct EvmMulMod {
    lhs: ValueId,
    rhs: ValueId,
    modulus: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(kind(binary(EvmExp)))]
pub struct EvmExp {
    base: ValueId,
    exponent: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(text = "evm_signextend")]
#[inst(kind(binary(EvmSignExtend)))]
pub struct EvmSignExtend {
    byte: ValueId,
    value: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(kind(binary(EvmByte)))]
pub struct EvmByte {
    pos: ValueId,
    value: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmKeccak256 {
    addr: ValueId,
    len: ValueId,
}

/// Keccak-256 of `words`, each taken as 32 big-endian bytes, in order. It
/// reads no memory: the digest is a value of the words alone, so it folds
/// and value-numbers like arithmetic. EVM lowering builds the preimage in
/// compiler-owned memory after optimization.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Inst)]
#[inst(arity(at_least(0)))]
pub struct EvmKeccak256Words {
    words: SmallVec<[ValueId; 2]>,
}

impl EvmKeccak256Words {
    /// The digest of `words`, as `evm_keccak256_words` defines it.
    pub fn digest(words: impl IntoIterator<Item = U256>) -> U256 {
        let mut keccak = Keccak::v256();
        for word in words {
            keccak.update(&word.to_big_endian());
        }
        let mut digest = [0; 32];
        keccak.finalize(&mut digest);
        U256::from_big_endian(&digest)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmAddress {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmBalance {
    contract_addr: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmOrigin {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmCaller {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmCallValue {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmCalldataLoad {
    #[inst(value)]
    data_offset: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmCalldataSize {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmCalldataCopy {
    dst_addr: ValueId,
    data_offset: ValueId,
    len: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmCodeSize {}

/// Read a big-endian 256-bit word from the executing code, padding past its end
/// with zero. It does not modify program-addressable memory. EVM legalization
/// supplies compiler-owned scratch memory for CODECOPY and MLOAD; those accesses
/// may expand physical EVM memory and affect `evm_msize` and `evm_gas` observations.
/// Eliminating or combining code loads can therefore change those observations,
/// as with other compiler-generated memory accesses.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmCodeLoad {
    #[inst(value)]
    code_offset: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmCodeCopy {
    dst_addr: ValueId,
    code_offset: ValueId,
    len: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmGasPrice {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmExtCodeSize {
    ext_addr: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmExtCodeCopy {
    ext_addr: ValueId,
    dst_addr: ValueId,
    code_offset: ValueId,
    len: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmReturnDataSize {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmReturnDataCopy {
    dst_addr: ValueId,
    data_offset: ValueId,
    len: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmExtCodeHash {
    ext_addr: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmBlockHash {
    block_num: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmCoinBase {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmTimestamp {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmNumber {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmPrevRandao {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmGasLimit {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmChainId {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmSelfBalance {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmBaseFee {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmBlobHash {
    idx: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmBlobBaseFee {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmMload {
    addr: ValueId,
}

/// Read `len` (`0..=32`) big-endian bytes starting at `addr` from linear
/// memory, returning them zero-extended in the low `8 * len` bits of an
/// `i256` word. When `len == 0`, returns `0` without reading memory. A `len`
/// above 32 is undefined behavior (U5 in `docs/memory.md`); the verifier
/// rejects a constant one. Lowers to `evm_mload` + shift at EVM machine
/// lowering.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmMloadBytes {
    addr: ValueId,
    len: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmMstore {
    addr: ValueId,
    value: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmMstore8 {
    addr: ValueId,
    val: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmSload {
    key: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmSstore {
    key: ValueId,
    val: ValueId,
}

/// Observe the physical EVM memory high-water mark, including compiler-owned
/// scratch space and spills. Its value depends on memory layout and optimization;
/// it is not a stable measure of program allocations or an allocation frontier.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmMsize {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmGas {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmTload {
    key: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmTstore {
    key: ValueId,
    val: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmMcopy {
    dest: ValueId,
    addr: ValueId,
    len: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmLog0 {
    addr: ValueId,
    len: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmLog1 {
    addr: ValueId,
    len: ValueId,
    topic0: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmLog2 {
    addr: ValueId,
    len: ValueId,
    topic0: ValueId,
    topic1: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmLog3 {
    addr: ValueId,
    len: ValueId,
    topic0: ValueId,
    topic1: ValueId,
    topic2: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmLog4 {
    addr: ValueId,
    len: ValueId,
    topic0: ValueId,
    topic1: ValueId,
    topic2: ValueId,
    topic3: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmCreate {
    val: ValueId,
    addr: ValueId,
    len: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmCall {
    gas: ValueId,
    addr: ValueId,
    val: ValueId,
    arg_addr: ValueId,
    arg_len: ValueId,
    ret_addr: ValueId,
    ret_len: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmCallCode {
    gas: ValueId,
    addr: ValueId,
    val: ValueId,
    arg_addr: ValueId,
    arg_len: ValueId,
    ret_addr: ValueId,
    ret_len: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Control))]
#[inst(terminator)]
pub struct EvmReturn {
    addr: ValueId,
    len: ValueId,
}

/// Halt and return `code[code_offset..code_offset + len]` without modifying IR
/// linear memory. Lowers to `evm_code_copy 0 code_offset len; evm_return 0 len`
/// at EVM machine lowering.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Control))]
#[inst(terminator)]
pub struct EvmReturnCode {
    code_offset: ValueId,
    len: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmDelegateCall {
    gas: ValueId,
    ext_addr: ValueId,
    arg_addr: ValueId,
    arg_len: ValueId,
    ret_addr: ValueId,
    ret_len: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmCreate2 {
    val: ValueId,
    addr: ValueId,
    len: ValueId,
    salt: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmStaticCall {
    gas: ValueId,
    ext_addr: ValueId,
    arg_addr: ValueId,
    arg_len: ValueId,
    ret_addr: ValueId,
    ret_len: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Control))]
#[inst(terminator)]
pub struct EvmRevert {
    addr: ValueId,
    len: ValueId,
}

/// Halt and revert with the 36 bytes of the four low bytes of `sel`, big
/// endian, then `word`, without touching IR linear memory. Lowers to
/// `evm_mstore 0 (sel << 224); evm_mstore 4 word; evm_revert 0 36` at EVM
/// machine lowering.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Control))]
#[inst(terminator)]
pub struct EvmRevertWord {
    sel: ValueId,
    word: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
#[inst(terminator)]
pub struct EvmSelfDestruct {
    addr: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmMalloc {
    size: ValueId,
}

// Frame transaction instructions from EIP-8141 (rev d44d2fd4, 2026-12-07).
// Each instruction halts outside a frame transaction and requires the
// `bogota` target (see `crate::isa::evm::min_evm_version`).

/// `APPROVE` (EIP-8141). On success, return memory `[addr, addr + len)`
/// as return data and update the transaction-scoped approval context according
/// to the `scope` bitmask (1 for payment, 2 for execution, 3 for both).
/// Invalid approvals can revert. Execution halts exceptionally outside a frame
/// transaction, in a proof verifier's pure context, or if a required state-gas
/// charge cannot be paid.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Control))]
#[inst(terminator)]
pub struct EvmApprove {
    addr: ValueId,
    len: ValueId,
    scope: ValueId,
}

/// `TXPARAM` (EIP-8141): read the transaction-scoped value selected by `param`
/// (type, nonce, sender, signature hash, frame count, current frame index, state
/// gas left and so on). Some values change during execution. Halts outside a
/// frame transaction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmTxParam {
    param: ValueId,
}

/// `FRAMEDATALOAD` (EIP-8141): read one big-endian 32-byte word at byte
/// `offset` of the `data` of frame `frame_idx`, with the semantics of
/// `evm_calldata_load`. Halts outside a frame transaction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmFrameDataLoad {
    offset: ValueId,
    frame_idx: ValueId,
}

/// `FRAMEDATACOPY` (EIP-8141): copy `len` bytes starting at `data_offset` of the
/// `data` of frame `frame_idx` into memory at `dst_addr`, with the semantics of
/// `evm_calldata_copy`. Halts outside a frame transaction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmFrameDataCopy {
    dst_addr: ValueId,
    data_offset: ValueId,
    len: ValueId,
    frame_idx: ValueId,
}

/// `FRAMEPARAM` (EIP-8141): read the frame-scoped value selected by `param` of
/// frame `frame_idx` (resolved target, gas limit, mode, flags, data length,
/// status and so on). Some values change during execution. Halts outside a
/// frame transaction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmFrameParam {
    frame_idx: ValueId,
    param: ValueId,
}

/// `HASCLAIM` (EIP-8141): yield `1` if some proof frame of the transaction
/// proves the claim `(verifier, key, msg)`, else `0`. Operands are compared as
/// whole 32-byte words. Halts outside a frame transaction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmHasClaim {
    verifier: ValueId,
    key: ValueId,
    msg: ValueId,
}

/// `SETSELFDELEGATE` (EIP-7851) schedules an ECDSA-disabled delegation to the
/// low 160 bits of `delegate` for the current account and exits the current
/// call frame cleanly with empty return data. Halts exceptionally in a static
/// context, when `delegate` is zero, or when the current account's raw code is
/// not an existing delegation indicator. Requires Bogota.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
#[inst(terminator)]
pub struct EvmSetSelfDelegate {
    delegate: ValueId,
}

// The instructions below follow the draft EIP-7906 (transaction trace), which
// builds on frame transactions. Their opcode byte values may change with the
// draft. Both halt unless they run in an assertion frame of a frame transaction
// and require the `bogota` target (see `crate::isa::evm::min_evm_version`).

/// `TXTRACE` (EIP-7906): read the value of the net state change of the
/// transaction selected by `param` and `index`, taken from the start of the
/// transaction to the point of execution. It reads transaction state and does
/// not access memory. The first operand is the top of the stack. Halts
/// outside an assertion frame of a frame transaction, and when the request
/// names nothing. Opcode byte follows the draft and may change.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Read))]
pub struct EvmTxTrace {
    param: ValueId,
    index: ValueId,
}

/// `EVENTDATACOPY` (EIP-7906): copy `len` bytes starting at `data_offset` of the
/// data of event `index` of the transaction into memory at `dst_addr`. A range
/// past the end of the data halts, unlike `evm_calldata_copy`. The first
/// operand, `index`, is the top of the stack, which differs from
/// `evm_frame_data_copy`, whose frame index is the last operand. Halts outside
/// an assertion frame of a frame transaction. Opcode byte follows the draft and
/// may change.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmEventDataCopy {
    index: ValueId,
    dst_addr: ValueId,
    data_offset: ValueId,
    len: ValueId,
}

/// `SETCODEFROM` (EIP-8298) schedules an update of the current account's code
/// hash from the account at the low 160 bits of `source`. Yields `1` on success
/// or `0` for an invalid source. It can halt exceptionally, for example in a
/// static context or a frame entered by DELEGATECALL or CALLCODE. Requires Bogota.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Inst)]
#[inst(side_effect(crate::inst::SideEffect::Write))]
pub struct EvmSetCodeFrom {
    source: ValueId,
}
