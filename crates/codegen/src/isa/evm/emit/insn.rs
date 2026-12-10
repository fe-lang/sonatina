use rustc_hash::FxHashSet;
use smallvec::SmallVec;
use sonatina_ir::{
    InstId, InstSetExt, U256,
    inst::evm::machine_inst_set::EvmMachineInstKind,
    isa::{Isa, evm::EvmMachine},
};

use crate::{
    machinst::{
        lower::Lower,
        vcode::{Label, SymFixup, SymFixupKind},
    },
    stackalloc::{Action, ActionSite, Allocator},
};

use super::{
    super::{
        DYN_SP_SLOT, dense_jump_table_for_mode, machine::lazy_frame::FrameSite, opcode::OpCode,
        u32_to_be,
    },
    EvmMachineFunctionLowering,
    stack::{
        emit_narrow_signed_saturating_binary, emit_narrow_unsigned_saturating_binary,
        fold_stack_actions, init_slot, low_bits_mask, push_bytes, scalar_bit_width,
        split_at_continuation, swap_op,
    },
};

impl EvmMachineFunctionLowering<'_> {
    pub(crate) fn lower_insn(&self, ctx: &mut Lower<OpCode>, alloc: &dyn Allocator, insn: InstId) {
        if self.is_elided_block(ctx.insn_block(insn)) {
            return;
        }

        let frame_layout = self.frame_layout();
        let emit_pre_actions = |ctx: &mut Lower<OpCode>, actions: &[Action]| {
            self.emit_actions_for_site(ctx, actions, frame_layout, FrameSite::PreInst(insn))
        };
        let emit_post_actions = |ctx: &mut Lower<OpCode>, actions: &[Action]| {
            self.emit_actions_for_site(ctx, actions, frame_layout, FrameSite::PostInst(insn))
        };
        let args = ctx.insn_data(insn).collect_values();
        let machine = EvmMachine::new(ctx.module.triple);
        let data = machine.inst_set().resolve_inst(ctx.insn_data(insn));

        let basic_op = |ctx: &mut Lower<OpCode>, ops: &[OpCode]| {
            emit_pre_actions(ctx, alloc.pre_inst(insn));
            for op in ops {
                ctx.push(*op);
            }
            emit_post_actions(ctx, alloc.post_inst(insn));
        };

        match &data {
            EvmMachineInstKind::Add(_) => basic_op(ctx, &[OpCode::ADD]),
            EvmMachineInstKind::Mul(_) => basic_op(ctx, &[OpCode::MUL]),
            EvmMachineInstKind::Sub(_) => basic_op(ctx, &[OpCode::SUB]),
            EvmMachineInstKind::Shl(_) => basic_op(ctx, &[OpCode::SHL]),
            EvmMachineInstKind::Shr(_) => basic_op(ctx, &[OpCode::SHR]),
            EvmMachineInstKind::Sar(_) => basic_op(ctx, &[OpCode::SAR]),
            EvmMachineInstKind::Lt(_) => basic_op(ctx, &[OpCode::LT]),
            EvmMachineInstKind::Gt(_) => basic_op(ctx, &[OpCode::GT]),
            EvmMachineInstKind::Slt(_) => basic_op(ctx, &[OpCode::SLT]),
            EvmMachineInstKind::Sgt(_) => basic_op(ctx, &[OpCode::SGT]),
            EvmMachineInstKind::Eq(_) => basic_op(ctx, &[OpCode::EQ]),
            EvmMachineInstKind::IsZero(_) => basic_op(ctx, &[OpCode::ISZERO]),
            EvmMachineInstKind::Not(_) => basic_op(ctx, &[OpCode::NOT]),
            EvmMachineInstKind::And(_) => basic_op(ctx, &[OpCode::AND]),
            EvmMachineInstKind::Or(_) => basic_op(ctx, &[OpCode::OR]),
            EvmMachineInstKind::Xor(_) => basic_op(ctx, &[OpCode::XOR]),
            EvmMachineInstKind::Clz(_) => basic_op(ctx, &[OpCode::CLZ]),
            EvmMachineInstKind::Jump(jump) => {
                let dest = self.canonical_block_target(*jump.dest());
                emit_pre_actions(ctx, alloc.pre_inst(insn));

                if !ctx.is_next_block(dest) {
                    let push_op = ctx.push(OpCode::PUSH1);
                    ctx.add_label_reference(push_op, Label::Block(dest));
                    ctx.push(OpCode::JUMP);
                }
            }
            EvmMachineInstKind::Br(br) => {
                let nz_dest = self.canonical_block_target(*br.nz_dest());
                let z_dest = self.canonical_block_target(*br.z_dest());

                emit_pre_actions(ctx, alloc.pre_inst(insn));
                if nz_dest == z_dest {
                    ctx.push(OpCode::POP);
                    if !ctx.is_next_block(nz_dest) {
                        ctx.push_jump_target(OpCode::PUSH1, Label::Block(nz_dest));
                        ctx.push(OpCode::JUMP);
                    }
                } else if ctx.is_next_block(nz_dest) {
                    ctx.push(OpCode::ISZERO);
                    ctx.push_jump_target(OpCode::PUSH1, Label::Block(z_dest));
                    ctx.push(OpCode::JUMPI);
                } else {
                    ctx.push_jump_target(OpCode::PUSH1, Label::Block(nz_dest));
                    ctx.push(OpCode::JUMPI);

                    if !ctx.is_next_block(z_dest) {
                        ctx.push_jump_target(OpCode::PUSH1, Label::Block(z_dest));
                        ctx.push(OpCode::JUMP);
                    }
                }
            }
            EvmMachineInstKind::Phi(_) => {}
            EvmMachineInstKind::Unreachable(_) => {
                emit_pre_actions(ctx, alloc.pre_inst(insn));
                ctx.push(OpCode::INVALID);
            }
            EvmMachineInstKind::BrTable(br) => {
                let table = br.table().clone();
                let default = self.canonical_block_target(
                    br.default()
                        .expect("machine verification requires a br_table default"),
                );

                assert!(!table.is_empty(), "empty br_table");
                assert_eq!(
                    table.len(),
                    table
                        .iter()
                        .map(|(value, _)| value)
                        .collect::<FxHashSet<_>>()
                        .len(),
                    "br_table has duplicate scrutinee values"
                );

                emit_pre_actions(ctx, alloc.pre_inst(insn));

                if alloc.br_table_uses_jump_table(insn) {
                    let jt =
                        dense_jump_table_for_mode(ctx.function(), insn, self.jump_table_mode())
                            .expect("jump table planned by stackify");
                    let labels: SmallVec<[Label; 16]> = jt
                        .targets
                        .iter()
                        .map(|&dest| Label::Block(self.canonical_block_target(dest)))
                        .collect();
                    let oob_jump = if jt.needs_bounds_check {
                        // Stack: [idx, ...]
                        ctx.push(OpCode::DUP1);
                        push_bytes(ctx, &u32_to_be((jt.targets.len() - 1) as u32));
                        ctx.push(OpCode::LT);
                        let push_oob = ctx.push(OpCode::PUSH1);
                        ctx.push(OpCode::JUMPI);
                        Some(push_oob)
                    } else {
                        None
                    };

                    // Stack: [idx, ...] where 0 <= idx < jt.targets.len() <= 16.
                    // Extract 2-byte big-endian target PC from packed PUSH32 table:
                    //   target = (table << (idx << 4)) >> 240
                    push_bytes(ctx, &[4]);
                    ctx.push(OpCode::SHL);
                    ctx.push_jump_table(OpCode::PUSH32, &labels);
                    ctx.push(OpCode::SWAP1);
                    ctx.push(OpCode::SHL);
                    push_bytes(ctx, &[240]);
                    ctx.push(OpCode::SHR);
                    ctx.push(OpCode::JUMP);

                    if let Some(push_oob) = oob_jump {
                        let oob_dest = ctx.push(OpCode::JUMPDEST);
                        ctx.add_label_reference(push_oob, Label::Insn(oob_dest));
                        ctx.push(OpCode::POP);
                        if !ctx.is_next_block(default) {
                            ctx.push_jump_target(OpCode::PUSH1, Label::Block(default));
                            ctx.push(OpCode::JUMP);
                        }
                    }
                } else {
                    // The lazy-frame plan never transitions inside case compares.
                    for (case_idx, (_, dest)) in table.iter().enumerate() {
                        let dest = self.canonical_block_target(*dest);
                        self.emit_actions(
                            ctx,
                            alloc.br_table_case(insn, case_idx),
                            frame_layout,
                            ActionSite::Case(insn, case_idx),
                        );
                        ctx.push(OpCode::EQ);
                        ctx.push_jump_target(OpCode::PUSH1, Label::Block(dest));
                        ctx.push(OpCode::JUMPI);
                    }

                    if !ctx.is_next_block(default) {
                        ctx.push_jump_target(OpCode::PUSH1, Label::Block(default));
                        ctx.push(OpCode::JUMP);
                    }
                }
            }
            EvmMachineInstKind::Call(call) => {
                let callee = *call.callee();
                let site = FrameSite::PreInst(insn);
                let actions = alloc.pre_inst(insn);

                self.emit_lazy_frame_before_site(ctx, frame_layout, site);
                let push_callback = match split_at_continuation(actions) {
                    Some((prefix, suffix)) => {
                        self.emit_site_actions(ctx, prefix, frame_layout, site, 0);
                        let push_callback = ctx.push(OpCode::PUSH1);
                        let suffix_index = fold_stack_actions(prefix).len();
                        self.emit_site_actions(ctx, suffix, frame_layout, site, suffix_index);
                        Some(push_callback)
                    }
                    None => {
                        self.emit_site_actions(ctx, actions, frame_layout, site, 0);
                        None
                    }
                };
                self.emit_lazy_frame_after_site(ctx, frame_layout, site);

                if let Some(kind) = self.frontier_init_kind(insn) {
                    init_slot(ctx, DYN_SP_SLOT, self.dyn_base(), kind);
                }

                let p = ctx.push(OpCode::PUSH1);
                ctx.add_label_reference(p, Label::Function(callee));
                ctx.push(OpCode::JUMP);

                if let Some(push_callback) = push_callback {
                    let jumpdest_op = ctx.push(OpCode::JUMPDEST);
                    ctx.add_label_reference(push_callback, Label::Insn(jumpdest_op));
                    emit_post_actions(ctx, alloc.post_inst(insn));
                }
            }
            EvmMachineInstKind::Return(_) => {
                emit_pre_actions(ctx, alloc.pre_inst(insn));
                if !self.has_lazy_frame_lowering()
                    && let Some(frame_layout) = frame_layout
                {
                    self.emit_frame_leave(ctx, frame_layout);
                }

                for depth in 1..=args.len() {
                    ctx.push(swap_op(depth as u8));
                }
                ctx.push(OpCode::JUMP);
            }
            EvmMachineInstKind::EvmMcopy(_) => basic_op(ctx, &[OpCode::MCOPY]),
            EvmMachineInstKind::EvmStop(_) => basic_op(ctx, &[OpCode::STOP]),
            EvmMachineInstKind::EvmSdiv(_) => basic_op(ctx, &[OpCode::SDIV]),
            EvmMachineInstKind::EvmUdiv(_) => basic_op(ctx, &[OpCode::DIV]),
            EvmMachineInstKind::EvmUaddsat(sat) => {
                let bits = scalar_bit_width(*sat.ty(), ctx.module)
                    .expect("evm_uaddsat requires scalar type");
                assert!(
                    bits < 256,
                    "full-width saturating add must be legalized earlier"
                );
                emit_pre_actions(ctx, alloc.pre_inst(insn));
                emit_narrow_unsigned_saturating_binary(
                    ctx,
                    OpCode::ADD,
                    bits,
                    low_bits_mask(bits).unwrap(),
                );
                emit_post_actions(ctx, alloc.post_inst(insn));
            }
            EvmMachineInstKind::EvmSaddsat(sat) => {
                let bits = scalar_bit_width(*sat.ty(), ctx.module)
                    .expect("evm_saddsat requires scalar type");
                assert!(
                    bits < 256,
                    "full-width saturating add must be legalized earlier"
                );
                emit_pre_actions(ctx, alloc.pre_inst(insn));
                emit_narrow_signed_saturating_binary(ctx, OpCode::ADD, bits);
                emit_post_actions(ctx, alloc.post_inst(insn));
            }
            EvmMachineInstKind::EvmUsubsat(sat) => {
                let bits = scalar_bit_width(*sat.ty(), ctx.module)
                    .expect("evm_usubsat requires scalar type");
                assert!(
                    bits < 256,
                    "full-width saturating sub must be legalized earlier"
                );
                emit_pre_actions(ctx, alloc.pre_inst(insn));
                emit_narrow_unsigned_saturating_binary(ctx, OpCode::SUB, bits, U256::zero());
                emit_post_actions(ctx, alloc.post_inst(insn));
            }
            EvmMachineInstKind::EvmSsubsat(sat) => {
                let bits = scalar_bit_width(*sat.ty(), ctx.module)
                    .expect("evm_ssubsat requires scalar type");
                assert!(
                    bits < 256,
                    "full-width saturating sub must be legalized earlier"
                );
                emit_pre_actions(ctx, alloc.pre_inst(insn));
                emit_narrow_signed_saturating_binary(ctx, OpCode::SUB, bits);
                emit_post_actions(ctx, alloc.post_inst(insn));
            }
            EvmMachineInstKind::EvmUmulsat(sat) => {
                let bits = scalar_bit_width(*sat.ty(), ctx.module)
                    .expect("evm_umulsat requires scalar type");
                assert!(
                    bits < 256,
                    "full-width saturating mul must be legalized earlier"
                );
                emit_pre_actions(ctx, alloc.pre_inst(insn));
                emit_narrow_unsigned_saturating_binary(
                    ctx,
                    OpCode::MUL,
                    bits,
                    low_bits_mask(bits).unwrap(),
                );
                emit_post_actions(ctx, alloc.post_inst(insn));
            }
            EvmMachineInstKind::EvmSmulsat(sat) => {
                let bits = scalar_bit_width(*sat.ty(), ctx.module)
                    .expect("evm_smulsat requires scalar type");
                assert!(
                    bits < 256,
                    "full-width saturating mul must be legalized earlier"
                );
                emit_pre_actions(ctx, alloc.pre_inst(insn));
                emit_narrow_signed_saturating_binary(ctx, OpCode::MUL, bits);
                emit_post_actions(ctx, alloc.post_inst(insn));
            }
            EvmMachineInstKind::EvmUmod(_) => basic_op(ctx, &[OpCode::MOD]),
            EvmMachineInstKind::EvmSmod(_) => basic_op(ctx, &[OpCode::SMOD]),
            EvmMachineInstKind::EvmAddMod(_) => basic_op(ctx, &[OpCode::ADDMOD]),
            EvmMachineInstKind::EvmMulMod(_) => basic_op(ctx, &[OpCode::MULMOD]),
            EvmMachineInstKind::EvmExp(_) => basic_op(ctx, &[OpCode::EXP]),
            EvmMachineInstKind::EvmSignExtend(_) => basic_op(ctx, &[OpCode::SIGNEXTEND]),
            EvmMachineInstKind::EvmByte(_) => basic_op(ctx, &[OpCode::BYTE]),
            EvmMachineInstKind::EvmKeccak256(_) => basic_op(ctx, &[OpCode::KECCAK256]),
            EvmMachineInstKind::EvmAddress(_) => basic_op(ctx, &[OpCode::ADDRESS]),
            EvmMachineInstKind::EvmBalance(_) => basic_op(ctx, &[OpCode::BALANCE]),
            EvmMachineInstKind::EvmOrigin(_) => basic_op(ctx, &[OpCode::ORIGIN]),
            EvmMachineInstKind::EvmCaller(_) => basic_op(ctx, &[OpCode::CALLER]),
            EvmMachineInstKind::EvmCallValue(_) => basic_op(ctx, &[OpCode::CALLVALUE]),
            EvmMachineInstKind::EvmCalldataLoad(_) => basic_op(ctx, &[OpCode::CALLDATALOAD]),
            EvmMachineInstKind::EvmCalldataCopy(_) => basic_op(ctx, &[OpCode::CALLDATACOPY]),
            EvmMachineInstKind::EvmCalldataSize(_) => basic_op(ctx, &[OpCode::CALLDATASIZE]),
            EvmMachineInstKind::EvmCodeSize(_) => basic_op(ctx, &[OpCode::CODESIZE]),
            EvmMachineInstKind::EvmCodeCopy(_) => basic_op(ctx, &[OpCode::CODECOPY]),
            EvmMachineInstKind::EvmGasPrice(_) => basic_op(ctx, &[OpCode::GASPRICE]),
            EvmMachineInstKind::EvmExtCodeSize(_) => basic_op(ctx, &[OpCode::EXTCODESIZE]),
            EvmMachineInstKind::EvmExtCodeCopy(_) => basic_op(ctx, &[OpCode::EXTCODECOPY]),
            EvmMachineInstKind::EvmReturnDataSize(_) => basic_op(ctx, &[OpCode::RETURNDATASIZE]),
            EvmMachineInstKind::EvmReturnDataCopy(_) => basic_op(ctx, &[OpCode::RETURNDATACOPY]),
            EvmMachineInstKind::EvmExtCodeHash(_) => basic_op(ctx, &[OpCode::EXTCODEHASH]),
            EvmMachineInstKind::EvmBlockHash(_) => basic_op(ctx, &[OpCode::BLOCKHASH]),
            EvmMachineInstKind::EvmCoinBase(_) => basic_op(ctx, &[OpCode::COINBASE]),
            EvmMachineInstKind::EvmTimestamp(_) => basic_op(ctx, &[OpCode::TIMESTAMP]),
            EvmMachineInstKind::EvmNumber(_) => basic_op(ctx, &[OpCode::NUMBER]),
            EvmMachineInstKind::EvmPrevRandao(_) => basic_op(ctx, &[OpCode::PREVRANDAO]),
            EvmMachineInstKind::EvmGasLimit(_) => basic_op(ctx, &[OpCode::GASLIMIT]),
            EvmMachineInstKind::EvmChainId(_) => basic_op(ctx, &[OpCode::CHAINID]),
            EvmMachineInstKind::EvmSelfBalance(_) => basic_op(ctx, &[OpCode::SELFBALANCE]),
            EvmMachineInstKind::EvmBaseFee(_) => basic_op(ctx, &[OpCode::BASEFEE]),
            EvmMachineInstKind::EvmBlobHash(_) => basic_op(ctx, &[OpCode::BLOBHASH]),
            EvmMachineInstKind::EvmBlobBaseFee(_) => basic_op(ctx, &[OpCode::BLOBBASEFEE]),
            EvmMachineInstKind::EvmMload(_) => basic_op(ctx, &[OpCode::MLOAD]),
            EvmMachineInstKind::EvmMstore(_) => basic_op(ctx, &[OpCode::MSTORE]),
            EvmMachineInstKind::EvmMstore8(_) => basic_op(ctx, &[OpCode::MSTORE8]),
            EvmMachineInstKind::EvmSload(_) => basic_op(ctx, &[OpCode::SLOAD]),
            EvmMachineInstKind::EvmSstore(_) => basic_op(ctx, &[OpCode::SSTORE]),
            EvmMachineInstKind::EvmMsize(_) => basic_op(ctx, &[OpCode::MSIZE]),
            EvmMachineInstKind::EvmGas(_) => basic_op(ctx, &[OpCode::GAS]),
            EvmMachineInstKind::EvmTload(_) => basic_op(ctx, &[OpCode::TLOAD]),
            EvmMachineInstKind::EvmTstore(_) => basic_op(ctx, &[OpCode::TSTORE]),
            EvmMachineInstKind::EvmLog0(_) => basic_op(ctx, &[OpCode::LOG0]),
            EvmMachineInstKind::EvmLog1(_) => basic_op(ctx, &[OpCode::LOG1]),
            EvmMachineInstKind::EvmLog2(_) => basic_op(ctx, &[OpCode::LOG2]),
            EvmMachineInstKind::EvmLog3(_) => basic_op(ctx, &[OpCode::LOG3]),
            EvmMachineInstKind::EvmLog4(_) => basic_op(ctx, &[OpCode::LOG4]),
            EvmMachineInstKind::EvmCreate(_) => basic_op(ctx, &[OpCode::CREATE]),
            EvmMachineInstKind::EvmCall(_) => basic_op(ctx, &[OpCode::CALL]),
            EvmMachineInstKind::EvmCallCode(_) => basic_op(ctx, &[OpCode::CALLCODE]),
            EvmMachineInstKind::EvmReturn(_) => basic_op(ctx, &[OpCode::RETURN]),
            EvmMachineInstKind::EvmDelegateCall(_) => basic_op(ctx, &[OpCode::DELEGATECALL]),
            EvmMachineInstKind::EvmCreate2(_) => basic_op(ctx, &[OpCode::CREATE2]),
            EvmMachineInstKind::EvmStaticCall(_) => basic_op(ctx, &[OpCode::STATICCALL]),
            EvmMachineInstKind::EvmRevert(_) => basic_op(ctx, &[OpCode::REVERT]),
            EvmMachineInstKind::EvmSelfDestruct(_) => basic_op(ctx, &[OpCode::SELFDESTRUCT]),
            EvmMachineInstKind::EvmApprove(_) => basic_op(ctx, &[OpCode::APPROVE]),
            EvmMachineInstKind::EvmTxParam(_) => basic_op(ctx, &[OpCode::TXPARAM]),
            EvmMachineInstKind::EvmFrameDataLoad(_) => basic_op(ctx, &[OpCode::FRAMEDATALOAD]),
            EvmMachineInstKind::EvmFrameDataCopy(_) => basic_op(ctx, &[OpCode::FRAMEDATACOPY]),
            EvmMachineInstKind::EvmFrameParam(_) => basic_op(ctx, &[OpCode::FRAMEPARAM]),
            EvmMachineInstKind::EvmHasClaim(_) => basic_op(ctx, &[OpCode::HASCLAIM]),
            EvmMachineInstKind::EvmSetSelfDelegate(_) => basic_op(ctx, &[OpCode::SETSELFDELEGATE]),
            EvmMachineInstKind::EvmSetCodeFrom(_) => basic_op(ctx, &[OpCode::SETSELFDELEGATE]),
            EvmMachineInstKind::EvmTxTrace(_) => basic_op(ctx, &[OpCode::TXTRACE]),
            EvmMachineInstKind::EvmEventDataCopy(_) => basic_op(ctx, &[OpCode::EVENTDATACOPY]),
            EvmMachineInstKind::GetFunctionPtr(get_fn) => {
                let func = *get_fn.func();
                emit_pre_actions(ctx, alloc.pre_inst(insn));
                ctx.push_jump_target(OpCode::PUSH1, Label::Function(func));
                emit_post_actions(ctx, alloc.post_inst(insn));
            }
            EvmMachineInstKind::EvmInvalid(_) => basic_op(ctx, &[OpCode::INVALID]),
            EvmMachineInstKind::SymAddr(sym_addr) => {
                let sym = sym_addr.sym().clone();
                emit_pre_actions(ctx, alloc.pre_inst(insn));
                ctx.push_sym_fixup(
                    OpCode::PUSH0,
                    SymFixup {
                        kind: SymFixupKind::Addr,
                        sym,
                    },
                );
                emit_post_actions(ctx, alloc.post_inst(insn));
            }
            EvmMachineInstKind::SymSize(sym_size) => {
                let sym = sym_size.sym().clone();
                emit_pre_actions(ctx, alloc.pre_inst(insn));
                ctx.push_sym_fixup(
                    OpCode::PUSH0,
                    SymFixup {
                        kind: SymFixupKind::Size,
                        sym,
                    },
                );
                emit_post_actions(ctx, alloc.post_inst(insn));
            }
            // The operand stays on the stack as the result.
            EvmMachineInstKind::BlackBox(_) => basic_op(ctx, &[]),
        }
    }
}
