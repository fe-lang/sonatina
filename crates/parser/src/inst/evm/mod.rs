use ir::{HasInst, builder::FunctionBuilder, inst::evm::*};
use smallvec::SmallVec;

use crate::{BuildCtx, Error, ast};

super::impl_inst_build! {EvmUdiv, (lhs: ValueId, rhs:ValueId)}
super::impl_inst_build! {EvmUdivo, (lhs: ValueId, rhs:ValueId)}
super::impl_inst_build! {EvmSdiv, (lhs: ValueId, rhs:ValueId)}
super::impl_inst_build! {EvmSdivo, (lhs: ValueId, rhs:ValueId)}
super::impl_inst_build! {EvmUmod, (lhs: ValueId, rhs:ValueId)}
super::impl_inst_build! {EvmUmodo, (lhs: ValueId, rhs:ValueId)}
super::impl_inst_build! {EvmSmod, (lhs: ValueId, rhs:ValueId)}
super::impl_inst_build! {EvmSmodo, (lhs: ValueId, rhs:ValueId)}
super::impl_inst_build! {EvmUaddsat, (lhs: ValueId, rhs:ValueId, ty: Type)}
super::impl_inst_build! {EvmSaddsat, (lhs: ValueId, rhs:ValueId, ty: Type)}
super::impl_inst_build! {EvmUsubsat, (lhs: ValueId, rhs:ValueId, ty: Type)}
super::impl_inst_build! {EvmSsubsat, (lhs: ValueId, rhs:ValueId, ty: Type)}
super::impl_inst_build! {EvmUmulsat, (lhs: ValueId, rhs:ValueId, ty: Type)}
super::impl_inst_build! {EvmSmulsat, (lhs: ValueId, rhs:ValueId, ty: Type)}
super::impl_inst_build! {EvmStop, ()}
super::impl_inst_build! {EvmInvalid, ()}
super::impl_inst_build! {EvmAddMod, (lhs: ValueId, rhs: ValueId, modulus: ValueId)}
super::impl_inst_build! {EvmMulMod, (lhs: ValueId, rhs: ValueId, modulus: ValueId)}
super::impl_inst_build! {EvmExp, (base: ValueId, exponent: ValueId)}
super::impl_inst_build! {EvmSignExtend, (byte: ValueId, value: ValueId)}
super::impl_inst_build! {EvmByte, (pos: ValueId, value: ValueId)}
super::impl_inst_build! {EvmKeccak256, (addr: ValueId, len: ValueId)}
super::impl_inst_build_common! {EvmKeccak256Words, build_evm_keccak256_words}
super::impl_inst_build! {EvmAddress, ()}
super::impl_inst_build! {EvmBalance, (contract_addr: ValueId)}
super::impl_inst_build! {EvmOrigin, ()}
super::impl_inst_build! {EvmCaller, ()}
super::impl_inst_build! {EvmCallValue, ()}
super::impl_inst_build! {EvmCalldataLoad, (data_offset: ValueId)}
super::impl_inst_build! {EvmCalldataCopy, (dst_addr: ValueId, data_offset: ValueId, len: ValueId)}
super::impl_inst_build! {EvmCalldataSize, ()}
super::impl_inst_build! {EvmCodeSize, ()}
super::impl_inst_build! {EvmCodeLoad, (code_offset: ValueId)}
super::impl_inst_build! {EvmCodeCopy, (dst_addr: ValueId, code_offset: ValueId, len: ValueId)}
super::impl_inst_build! {EvmGasPrice, ()}
super::impl_inst_build! {EvmExtCodeSize, (ext_addr: ValueId)}
super::impl_inst_build! {EvmExtCodeCopy, (ext_addr: ValueId, dst_addr: ValueId, code_offset: ValueId, len: ValueId)}
super::impl_inst_build! {EvmReturnDataSize, ()}
super::impl_inst_build! {EvmReturnDataCopy, (dst_addr: ValueId, data_offset: ValueId, len: ValueId)}
super::impl_inst_build! {EvmExtCodeHash, (ext_addr: ValueId)}
super::impl_inst_build! {EvmBlockHash, (block_num: ValueId)}
super::impl_inst_build! {EvmCoinBase, ()}
super::impl_inst_build! {EvmTimestamp, ()}
super::impl_inst_build! {EvmNumber, ()}
super::impl_inst_build! {EvmPrevRandao, ()}
super::impl_inst_build! {EvmGasLimit, ()}
super::impl_inst_build! {EvmChainId, ()}
super::impl_inst_build! {EvmSelfBalance, ()}
super::impl_inst_build! {EvmBaseFee, ()}
super::impl_inst_build! {EvmBlobHash, (idx: ValueId)}
super::impl_inst_build! {EvmBlobBaseFee, ()}
super::impl_inst_build! {EvmMload, (addr: ValueId)}
super::impl_inst_build! {EvmMloadBytes, (addr: ValueId, len: ValueId)}
super::impl_inst_build! {EvmMstore, (addr: ValueId, value: ValueId)}
super::impl_inst_build! {EvmMstore8, (addr: ValueId, val: ValueId)}
super::impl_inst_build! {EvmSload, (key: ValueId)}
super::impl_inst_build! {EvmSstore, (key: ValueId, val: ValueId)}
super::impl_inst_build! {EvmMsize, ()}
super::impl_inst_build! {EvmGas, ()}
super::impl_inst_build! {EvmTload, (key: ValueId)}
super::impl_inst_build! {EvmTstore, (key: ValueId, val: ValueId)}
super::impl_inst_build! {EvmMcopy, (dest: ValueId, addr: ValueId, len: ValueId)}
super::impl_inst_build! {EvmLog0, (addr: ValueId, len: ValueId)}
super::impl_inst_build! {EvmLog1, (addr: ValueId, len: ValueId, topic0: ValueId)}
super::impl_inst_build! {EvmLog2, (addr: ValueId, len: ValueId, topic0: ValueId, topic1: ValueId)}
super::impl_inst_build! {EvmLog3, (addr: ValueId, len: ValueId, topic0: ValueId, topic1: ValueId, topic2: ValueId)}
super::impl_inst_build! {EvmLog4, (addr: ValueId, len: ValueId, topic0: ValueId, topic1: ValueId, topic2: ValueId, topic3: ValueId)}
super::impl_inst_build! {EvmCreate, (val: ValueId, addr: ValueId, len: ValueId)}
super::impl_inst_build! {EvmCall, (gas: ValueId, addr: ValueId, val: ValueId, arg_addr: ValueId, arg_len: ValueId, ret_addr: ValueId, ret_len: ValueId)}
super::impl_inst_build! {EvmCallCode, (gas: ValueId, addr: ValueId, val: ValueId, arg_addr: ValueId, arg_len: ValueId, ret_addr: ValueId, ret_len: ValueId)}
super::impl_inst_build! {EvmReturn, (addr: ValueId, len: ValueId)}
super::impl_inst_build! {EvmReturnCode, (code_offset: ValueId, len: ValueId)}
super::impl_inst_build! {EvmDelegateCall, (gas: ValueId, ext_addr: ValueId, arg_addr: ValueId, arg_len: ValueId, ret_addr: ValueId, ret_len: ValueId)}
super::impl_inst_build! {EvmCreate2, (val: ValueId, addr: ValueId, len: ValueId, salt: ValueId)}
super::impl_inst_build! {EvmStaticCall, (gas: ValueId, ext_addr: ValueId, arg_addr: ValueId, arg_len: ValueId, ret_addr: ValueId, ret_len: ValueId)}
super::impl_inst_build! {EvmRevert, (addr: ValueId, len: ValueId)}
super::impl_inst_build! {EvmRevertWord, (sel: ValueId, word: ValueId)}
super::impl_inst_build! {EvmSelfDestruct, (addr: ValueId)}
super::impl_inst_build! {EvmMalloc, (size: ValueId)}
super::impl_inst_build! {EvmApprove, (addr: ValueId, len: ValueId, scope: ValueId)}
super::impl_inst_build! {EvmTxParam, (param: ValueId)}
super::impl_inst_build! {EvmFrameDataLoad, (offset: ValueId, frame_idx: ValueId)}
super::impl_inst_build! {EvmFrameDataCopy, (dst_addr: ValueId, data_offset: ValueId, len: ValueId, frame_idx: ValueId)}
super::impl_inst_build! {EvmFrameParam, (frame_idx: ValueId, param: ValueId)}
super::impl_inst_build! {EvmHasClaim, (verifier: ValueId, key: ValueId, msg: ValueId)}
super::impl_inst_build! {EvmSetSelfDelegate, (delegate: ValueId)}
super::impl_inst_build! {EvmSetCodeFrom, (source: ValueId)}
super::impl_inst_build! {EvmTxTrace, (param: ValueId, index: ValueId)}
super::impl_inst_build! {EvmEventDataCopy, (index: ValueId, dst_addr: ValueId, data_offset: ValueId, len: ValueId)}

fn build_evm_keccak256_words(
    ctx: &mut BuildCtx,
    fb: &mut FunctionBuilder<ir::func_cursor::InstInserter>,
    args: &[ast::InstArg],
    has_inst: &dyn HasInst<EvmKeccak256Words>,
) -> Result<EvmKeccak256Words, Box<Error>> {
    let mut words = SmallVec::new();
    let mut ast_args = args.iter().peekable();
    while ast_args.peek().is_some() {
        words.push(super::process_arg!(ctx, fb, ast_args, ValueId));
    }
    Ok(EvmKeccak256Words::new(has_inst, words))
}
