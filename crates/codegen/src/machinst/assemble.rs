use std::{fmt, io, ops::IndexMut};

use cranelift_entity::SecondaryMap;
use indexmap::IndexMap;
use smallvec::SmallVec;
use sonatina_ir::{
    BlockId, Module, U256,
    ir_writer::{DebugProvider, FuncWriteCtx, FunctionSignature, InstStatement, IrWrite},
    module::FuncRef,
};

use super::{
    lower::{FixupUpdate, SectionCodeUnit},
    vcode::{
        JumpTableFixup, Label, LabelId, SectionCodeUnitId, SymFixup, VCode, VCodeFixup, VCodeInst,
        section_code_unit_label_name,
    },
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LayoutError {
    MissingBlockOffset(BlockId),
    MissingFunctionOffset(FuncRef),
    MissingSectionUnitOffset(SectionCodeUnitId),
    JumpTableOffsetOverflow { offset: u32 },
}

impl std::fmt::Display for LayoutError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::MissingBlockOffset(block) => {
                write!(
                    f,
                    "missing layout offset for block label target block{}",
                    block.0
                )
            }
            Self::MissingFunctionOffset(func) => {
                write!(
                    f,
                    "missing layout offset for function label target {func:?}"
                )
            }
            Self::MissingSectionUnitOffset(unit) => {
                write!(
                    f,
                    "missing layout offset for section helper label target {unit:?}"
                )
            }
            Self::JumpTableOffsetOverflow { offset } => {
                write!(
                    f,
                    "jump table target offset 0x{offset:x} exceeds 16-bit PC range"
                )
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CodeUnitOwner {
    Function(FuncRef),
    SectionUnit(SectionCodeUnitId),
}

impl fmt::Display for CodeUnitOwner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Function(func) => write!(f, "function {func:?}"),
            Self::SectionUnit(unit) => write!(f, "section helper {}", unit.0),
        }
    }
}

pub struct ObjectLayout<Op> {
    // TODO: data, suffix (solc metadata)
    _offset: u32,
    _size: u32,
    functions: IndexMap<FuncRef, FuncLayout<Op>>,
    section_units: IndexMap<SectionCodeUnitId, SectionUnitLayout<Op>>,
    func_offsets: SecondaryMap<FuncRef, u32>,
    section_unit_offsets: SecondaryMap<SectionCodeUnitId, u32>,
}

impl<Op> ObjectLayout<Op> {
    pub fn new(
        funcs: Vec<(FuncRef, VCode<Op>, Vec<BlockId>)>,
        section_units: Vec<SectionCodeUnit<Op>>,
        mut offset: u32,
    ) -> Self {
        let start = offset;

        let mut func_offsets = SecondaryMap::with_capacity(funcs.len());
        let functions = funcs
            .into_iter()
            .map(|(f, vcode, block_order)| {
                func_offsets[f] = offset;
                let layout = FuncLayout::new(vcode, block_order, offset);
                offset += layout.size;
                (f, layout)
            })
            .collect();
        let mut section_unit_offsets = SecondaryMap::default();
        let section_units = section_units
            .into_iter()
            .map(|unit| {
                section_unit_offsets[unit.id] = offset;
                let layout = FuncLayout::new(unit.vcode, unit.block_order, offset);
                offset += layout.size;
                (
                    unit.id,
                    SectionUnitLayout {
                        name: unit.name,
                        layout,
                    },
                )
            })
            .collect();

        Self {
            _offset: start,
            _size: offset - start,
            functions,
            section_units,
            func_offsets,
            section_unit_offsets,
        }
    }

    pub fn resize(
        &mut self,
        update_opcode_with_label: &mut impl FnMut(&mut Op, u32) -> SmallVec<[u8; 4]>,
        update_opcode_with_immediate_bytes: &mut impl FnMut(&mut Op, &mut SmallVec<[u8; 8]>),
        mut offset: u32,
    ) -> Result<bool, LayoutError> {
        let mut did_change = false;
        for (funcref, layout) in self.functions.iter_mut() {
            did_change |= layout.resize(
                update_opcode_with_label,
                update_opcode_with_immediate_bytes,
                offset,
                &self.func_offsets,
                &self.section_unit_offsets,
            )?;
            self.func_offsets[*funcref] = offset;
            offset += layout.size;
        }
        for (unit_id, unit) in self.section_units.iter_mut() {
            did_change |= unit.layout.resize(
                update_opcode_with_label,
                update_opcode_with_immediate_bytes,
                offset,
                &self.func_offsets,
                &self.section_unit_offsets,
            )?;
            self.section_unit_offsets[*unit_id] = offset;
            offset += unit.layout.size;
        }
        did_change |= update(&mut self._size, offset - self._offset);
        Ok(did_change)
    }

    pub fn validate_jump_tables(&self) -> Result<(), LayoutError> {
        for layout in self.functions.values() {
            layout.validate_jump_tables()?;
        }
        for unit in self.section_units.values() {
            unit.layout.validate_jump_tables()?;
        }
        Ok(())
    }

    pub fn emit(
        &self,
        emit_opcode: &mut impl FnMut(&Op, &mut Vec<u8>),
        emit_immediate_bytes: &mut impl FnMut(&[u8], &mut Vec<u8>),
        emit_label: &mut impl FnMut(u32, &mut Vec<u8>),
        buf: &mut Vec<u8>,
    ) {
        for layout in self.functions.values() {
            layout.emit(emit_opcode, emit_immediate_bytes, emit_label, buf);
        }
        for unit in self.section_units.values() {
            unit.layout
                .emit(emit_opcode, emit_immediate_bytes, emit_label, buf);
        }
    }

    pub(crate) fn func_offset(&self, func: FuncRef) -> u32 {
        self.func_offsets[func]
    }

    pub(crate) fn func_size(&self, func: FuncRef) -> Option<u32> {
        self.functions.get(&func).map(|layout| layout.size)
    }

    pub(crate) fn func_layout(&self, func: FuncRef) -> Option<&FuncLayout<Op>> {
        self.functions.get(&func)
    }

    pub(crate) fn functions(&self) -> &IndexMap<FuncRef, FuncLayout<Op>> {
        &self.functions
    }

    pub(crate) fn code_end(&self) -> u32 {
        self._offset + self._size
    }

    pub(crate) fn section_units(&self) -> &IndexMap<SectionCodeUnitId, SectionUnitLayout<Op>> {
        &self.section_units
    }

    pub(crate) fn apply_sym_fixups<E>(
        &mut self,
        mut apply: impl FnMut(
            CodeUnitOwner,
            &mut VCode<Op>,
            VCodeInst,
            &SymFixup,
        ) -> Result<FixupUpdate, E>,
    ) -> Result<bool, E> {
        let mut layout_changed = false;
        for (func, layout) in self.functions.iter_mut() {
            layout_changed |= apply_sym_fixups_in_vcode(
                CodeUnitOwner::Function(*func),
                &mut layout.vcode,
                &mut apply,
            )?;
        }
        for (unit_id, unit) in self.section_units.iter_mut() {
            layout_changed |= apply_sym_fixups_in_vcode(
                CodeUnitOwner::SectionUnit(*unit_id),
                &mut unit.layout.vcode,
                &mut apply,
            )?;
        }
        Ok(layout_changed)
    }
}

pub struct SectionUnitLayout<Op> {
    name: String,
    layout: FuncLayout<Op>,
}

impl<Op> SectionUnitLayout<Op> {
    pub(crate) fn name(&self) -> &str {
        &self.name
    }

    pub(crate) fn layout(&self) -> &FuncLayout<Op> {
        &self.layout
    }
}

pub struct FuncLayout<Op> {
    offset: u32,
    size: u32,
    vcode: VCode<Op>,
    block_order: Vec<BlockId>,
    block_offsets: SecondaryMap<BlockId, u32>,
    insn_offsets: SecondaryMap<VCodeInst, u32>,
    label_targets: SecondaryMap<LabelId, u32>,
}

impl<Op> FuncLayout<Op> {
    fn new(vcode: VCode<Op>, block_order: Vec<BlockId>, mut offset: u32) -> Self {
        let start = offset;

        // Rough block offsets, ignoring immediates and labels
        let mut block_offsets = SecondaryMap::default();
        for b in &block_order {
            block_offsets[*b] = offset;
            let block_size = vcode
                .blocks
                .get(*b)
                .map(|block| block.len(&vcode.insts_pool) as u32)
                .unwrap_or(0);
            offset += block_size;
        }

        let imm_bytes: u32 = vcode
            .inst_imm_bytes
            .values()
            .map(|(_, bytes)| bytes.len() as u32)
            .sum();

        // Guess that each single-label fixup is 2 bytes; JumpTable fixups already
        // account for their 32-byte payload in `inst_imm_bytes`.
        let label_bytes = 2 * vcode
            .fixups
            .values()
            .filter(|(_, fixup)| matches!(fixup, VCodeFixup::Label(_)))
            .count() as u32;

        let size = offset - start + imm_bytes + label_bytes;

        Self {
            offset,
            size,
            vcode,
            block_order,
            block_offsets,
            insn_offsets: SecondaryMap::default(),
            label_targets: SecondaryMap::default(),
        }
    }

    fn resize(
        &mut self,
        update_opcode_with_label: &mut impl FnMut(&mut Op, u32) -> SmallVec<[u8; 4]>,
        update_opcode_with_immediate_bytes: &mut impl FnMut(&mut Op, &mut SmallVec<[u8; 8]>),
        mut offset: u32,
        fn_offsets: &SecondaryMap<FuncRef, u32>,
        section_unit_offsets: &SecondaryMap<SectionCodeUnitId, u32>,
    ) -> Result<bool, LayoutError> {
        let mut did_change = update(&mut self.offset, offset);

        for block in self.block_order.iter().copied() {
            did_change |= update(self.block_offsets.index_mut(block), offset);

            let block_insts = self.vcode.blocks[block].as_slice(&self.vcode.insts_pool);
            for insn in block_insts {
                did_change |= update(self.insn_offsets.index_mut(*insn), offset);
                offset += std::mem::size_of::<Op>() as u32;

                if let Some((_, fixup)) = self.vcode.fixups.get(*insn) {
                    match fixup {
                        VCodeFixup::Label(label) => {
                            let address = self.resolve_label_offset(
                                *label,
                                fn_offsets,
                                section_unit_offsets,
                            )?;
                            did_change |= update(self.label_targets.index_mut(*label), address);

                            let label_bytes =
                                update_opcode_with_label(&mut self.vcode.insts[*insn], address);
                            offset += label_bytes.len() as u32;
                        }
                        VCodeFixup::JumpTable(jt) => {
                            let mut table_bytes = SmallVec::<[u8; 8]>::with_capacity(32);
                            match jt {
                                JumpTableFixup::Abs16(labels) => {
                                    for &label in labels.iter() {
                                        let address = self.resolve_label_offset(
                                            label,
                                            fn_offsets,
                                            section_unit_offsets,
                                        )?;
                                        did_change |=
                                            update(self.label_targets.index_mut(label), address);
                                        table_bytes
                                            .extend_from_slice(&(address as u16).to_be_bytes());
                                    }
                                }
                                JumpTableFixup::Rel8 { pc_inst, labels } => {
                                    let pc = self.insn_offsets[*pc_inst];
                                    for &label in labels.iter() {
                                        let address = self.resolve_label_offset(
                                            label,
                                            fn_offsets,
                                            section_unit_offsets,
                                        )?;
                                        did_change |=
                                            update(self.label_targets.index_mut(label), address);
                                        let delta = address.saturating_sub(pc);
                                        table_bytes.push(delta as u8);
                                    }
                                }
                            }
                            while table_bytes.len() < 32 {
                                table_bytes.push(0);
                            }
                            let (_, bytes) = self
                                .vcode
                                .inst_imm_bytes
                                .get_mut(*insn)
                                .expect("jump table fixup missing immediate bytes");
                            if bytes.as_slice() != table_bytes.as_slice() {
                                bytes.clear();
                                bytes.extend_from_slice(&table_bytes);
                                did_change = true;
                            }
                        }
                        VCodeFixup::Sym(_) => {}
                    }
                }

                if let Some((_, bytes)) = self.vcode.inst_imm_bytes.get_mut(*insn) {
                    update_opcode_with_immediate_bytes(&mut self.vcode.insts[*insn], bytes);
                    offset += bytes.len() as u32;
                }
            }
        }
        did_change |= update(&mut self.size, offset - self.offset);
        Ok(did_change)
    }

    fn resolve_label_offset(
        &self,
        label: LabelId,
        fn_offsets: &SecondaryMap<FuncRef, u32>,
        section_unit_offsets: &SecondaryMap<SectionCodeUnitId, u32>,
    ) -> Result<u32, LayoutError> {
        match self.vcode.labels[label] {
            Label::Block(b) => Ok(self.block_offsets[b]),
            Label::Function(f) => fn_offsets
                .get(f)
                .copied()
                .ok_or(LayoutError::MissingFunctionOffset(f)),
            Label::SectionCodeUnit(unit) => section_unit_offsets
                .get(unit)
                .copied()
                .ok_or(LayoutError::MissingSectionUnitOffset(unit)),
            Label::Insn(i) => Ok(self.insn_offsets[i]),
        }
    }

    fn validate_jump_tables(&self) -> Result<(), LayoutError> {
        for &block in &self.block_order {
            for insn in self.vcode.block_insns(block) {
                let Some((_, VCodeFixup::JumpTable(jt))) = self.vcode.fixups.get(insn) else {
                    continue;
                };
                for &label in jt.labels() {
                    if let Label::Block(target) = self.vcode.labels[label]
                        && !self.block_order.contains(&target)
                    {
                        return Err(LayoutError::MissingBlockOffset(target));
                    }
                }
                match jt {
                    JumpTableFixup::Abs16(labels) => {
                        for &label in labels.iter() {
                            let address = self.label_targets[label];
                            if address > u16::MAX as u32 {
                                return Err(LayoutError::JumpTableOffsetOverflow {
                                    offset: address,
                                });
                            }
                        }
                    }
                    JumpTableFixup::Rel8 { pc_inst, labels } => {
                        let pc = self.insn_offsets[*pc_inst];
                        for &label in labels.iter() {
                            let address = self.label_targets[label];
                            if address < pc || address - pc > u8::MAX as u32 {
                                return Err(LayoutError::JumpTableOffsetOverflow {
                                    offset: address,
                                });
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn emit(
        &self,
        emit_opcode: &mut impl FnMut(&Op, &mut Vec<u8>),
        emit_immediate_bytes: &mut impl FnMut(&[u8], &mut Vec<u8>),
        emit_label: &mut impl FnMut(u32, &mut Vec<u8>),
        buf: &mut Vec<u8>,
    ) {
        for block in self.block_order.iter().copied() {
            for insn in self.vcode.block_insns(block) {
                emit_opcode(&self.vcode.insts[insn], buf);
                if let Some((_, fixup)) = self.vcode.fixups.get(insn)
                    && let VCodeFixup::Label(label) = fixup
                {
                    let address = self.label_targets[*label];
                    emit_label(address, buf); // xxx emit_address_bytes
                }

                if let Some((_, bytes)) = self.vcode.inst_imm_bytes.get(insn) {
                    emit_immediate_bytes(bytes, buf);
                }
            }
        }
    }

    pub(crate) fn block_order(&self) -> &[BlockId] {
        &self.block_order
    }

    pub(crate) fn block_insns(&self, block: BlockId) -> impl Iterator<Item = VCodeInst> + '_ {
        self.vcode.block_insns(block)
    }

    pub(crate) fn insn_offset(&self, insn: VCodeInst) -> u32 {
        self.insn_offsets[insn]
    }

    pub(crate) fn label_target(&self, label: LabelId) -> u32 {
        self.label_targets[label]
    }

    pub(crate) fn vcode(&self) -> &VCode<Op> {
        &self.vcode
    }

    pub(crate) fn end(&self) -> u32 {
        self.offset + self.size
    }

    pub(crate) fn offset(&self) -> u32 {
        self.offset
    }

    /// Exact section-relative range after layout and fixups. Emission order
    /// can differ from machine IR order, including omitted and empty blocks.
    pub(crate) fn block_range(&self, block: BlockId) -> Option<std::ops::Range<u32>> {
        let i = self.block_order.iter().position(|&b| b == block)?;
        let end = self
            .block_order
            .get(i + 1)
            .map_or_else(|| self.end(), |&next| self.block_offsets[next]);
        Some(self.block_offsets[block]..end)
    }
}

impl<Op> ObjectLayout<Op>
where
    Op: std::fmt::Debug,
{
    pub fn print(
        &self,
        w: &mut impl std::io::Write,
        module: &Module,
        dbg: &dyn DebugProvider,
    ) -> std::io::Result<()> {
        for (funcref, layout) in self.functions.iter() {
            module.func_store.view(*funcref, |function| {
                let ctx = FuncWriteCtx::with_debug_provider(function, *funcref, dbg);
                layout.write(w, &ctx)
            })?;
        }
        for unit in self.section_units.values() {
            unit.layout.write_synthetic(w, &unit.name)?;
        }
        Ok(())
    }
}

impl<Op> IrWrite<FuncWriteCtx<'_>> for FuncLayout<Op>
where
    Op: std::fmt::Debug,
{
    fn write<W>(&self, w: &mut W, ctx: &FuncWriteCtx) -> io::Result<()>
    where
        W: io::Write,
    {
        // Mostly copied from VCode::print

        write!(w, "// ")?;
        FunctionSignature.write(w, ctx)?;
        writeln!(w)?;
        ctx.module_ctx()
            .func_sig(ctx.func_ref, |sig| writeln!(w, "{}:", sig.name()))?;

        let mut cur_ir = None;
        for block in self.block_order.iter().copied() {
            writeln!(w, "  block{}:", block.0)?;
            for insn in self.vcode.block_insns(block) {
                write!(
                    w,
                    "{: >5}    {:?}",
                    self.insn_offsets[insn], self.vcode.insts[insn],
                )?;
                if let Some((_, VCodeFixup::JumpTable(jt))) = self.vcode.fixups.get(insn) {
                    self.write_jump_table(w, jt.labels())?;
                } else if let Some((_, bytes)) = self.vcode.inst_imm_bytes.get(insn) {
                    let mut be = [0; 32];
                    be[32 - bytes.len()..].copy_from_slice(bytes);
                    let imm = U256::from_big_endian(&be);
                    write!(w, " 0x{imm:x} ({imm})")?;
                } else if let Some((_, fixup)) = self.vcode.fixups.get(insn)
                    && let VCodeFixup::Label(label) = fixup
                {
                    write!(w, " {}", self.label_targets[*label])?;
                    match self.vcode.labels[*label] {
                        Label::Block(BlockId(n)) => write!(w, " (block{n})")?,
                        Label::Insn(_) => {}
                        Label::Function(func) => write!(w, " ({func:?})")?,
                        Label::SectionCodeUnit(unit) => {
                            write!(w, " ({})", section_code_unit_label_name(unit))?
                        }
                    };
                }

                if let Some(ir) = self.vcode.inst_ir[insn].expand()
                    && cur_ir != Some(ir)
                {
                    cur_ir = Some(ir);
                    write!(w, "  // ")?;
                    InstStatement(ir).write(w, ctx)?;
                }
                writeln!(w)?;
            }
        }
        Ok(())
    }
}

impl<Op> FuncLayout<Op>
where
    Op: std::fmt::Debug,
{
    fn write_jump_table<W>(&self, w: &mut W, labels: &[LabelId]) -> io::Result<()>
    where
        W: io::Write,
    {
        write!(w, " [")?;
        for (i, &label) in labels.iter().enumerate() {
            if i > 0 {
                write!(w, ", ")?;
            }
            write!(w, "{}", self.label_targets[label])?;
            match self.vcode.labels[label] {
                Label::Block(BlockId(n)) => write!(w, " (block{n})")?,
                Label::Insn(_) => {}
                Label::Function(func) => write!(w, " ({func:?})")?,
                Label::SectionCodeUnit(unit) => {
                    write!(w, " ({})", section_code_unit_label_name(unit))?
                }
            }
        }
        write!(w, "]")
    }

    pub(crate) fn write_synthetic<W>(&self, w: &mut W, name: &str) -> io::Result<()>
    where
        W: io::Write,
    {
        writeln!(w, "// synthetic section unit")?;
        writeln!(w, "{name}:")?;

        for block in self.block_order.iter().copied() {
            writeln!(w, "  block{}:", block.0)?;
            for insn in self.vcode.block_insns(block) {
                write!(
                    w,
                    "{: >5}    {:?}",
                    self.insn_offsets[insn], self.vcode.insts[insn],
                )?;
                if let Some((_, VCodeFixup::JumpTable(jt))) = self.vcode.fixups.get(insn) {
                    self.write_jump_table(w, jt.labels())?;
                } else if let Some((_, bytes)) = self.vcode.inst_imm_bytes.get(insn) {
                    let mut be = [0; 32];
                    be[32 - bytes.len()..].copy_from_slice(bytes);
                    let imm = U256::from_big_endian(&be);
                    write!(w, " 0x{imm:x} ({imm})")?;
                } else if let Some((_, fixup)) = self.vcode.fixups.get(insn)
                    && let VCodeFixup::Label(label) = fixup
                {
                    write!(w, " {}", self.label_targets[*label])?;
                    match self.vcode.labels[*label] {
                        Label::Block(BlockId(n)) => write!(w, " (block{n})")?,
                        Label::Insn(_) => {}
                        Label::Function(func) => write!(w, " ({func:?})")?,
                        Label::SectionCodeUnit(unit) => {
                            write!(w, " ({})", section_code_unit_label_name(unit))?
                        }
                    };
                }
                writeln!(w)?;
            }
        }
        Ok(())
    }
}

fn update(val: &mut u32, to: u32) -> bool {
    let did_change = *val != to;
    *val = to;
    did_change
}

fn apply_sym_fixups_in_vcode<Op, E>(
    owner: CodeUnitOwner,
    vcode: &mut VCode<Op>,
    apply: &mut impl FnMut(
        CodeUnitOwner,
        &mut VCode<Op>,
        VCodeInst,
        &SymFixup,
    ) -> Result<FixupUpdate, E>,
) -> Result<bool, E> {
    let fixups = collect_sym_fixups(vcode);
    let mut layout_changed = false;
    for (inst, fixup) in fixups {
        layout_changed |= apply(owner, vcode, inst, &fixup)? == FixupUpdate::LayoutChanged;
    }
    Ok(layout_changed)
}

fn collect_sym_fixups<Op>(vcode: &VCode<Op>) -> Vec<(VCodeInst, SymFixup)> {
    let mut out = Vec::new();
    for (insn, fixup) in vcode.fixups.values() {
        let VCodeFixup::Sym(fixup) = fixup else {
            continue;
        };
        out.push((*insn, fixup.clone()));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        isa::evm::opcode::OpCode,
        machinst::vcode::{SymFixup, SymFixupKind},
    };
    use smallvec::smallvec;
    use sonatina_ir::inst::data::SymbolRef;

    #[test]
    fn resize_rejects_missing_function_label_target() {
        let block = BlockId(0);
        let mut vcode = VCode::<OpCode>::default();
        let push = vcode.add_inst_to_block(OpCode::PUSH1, None, block);
        let label = vcode.labels.push(Label::Function(FuncRef::from_u32(1)));
        vcode.fixups.insert((push, VCodeFixup::Label(label)));
        vcode.add_inst_to_block(OpCode::JUMP, None, block);

        let mut layout =
            ObjectLayout::new(vec![(FuncRef::from_u32(0), vcode, vec![block])], vec![], 0);
        let err = layout
            .resize(&mut |_, _| SmallVec::new(), &mut |_, _| {}, 0)
            .expect_err("missing function label target must fail cleanly");
        assert_eq!(
            err,
            LayoutError::MissingFunctionOffset(FuncRef::from_u32(1))
        );
    }

    #[test]
    fn apply_sym_fixups_visits_function_and_section_unit_fixups() {
        let block = BlockId(0);
        let func = FuncRef::from_u32(0);
        let unit = SectionCodeUnitId(0);
        let gv = sonatina_ir::GlobalVariableRef::from_u32(0);

        let mut func_vcode = VCode::<OpCode>::default();
        let func_fixup = func_vcode.add_inst_to_block(OpCode::PUSH0, None, block);
        func_vcode.inst_imm_bytes.insert((func_fixup, smallvec![]));
        func_vcode.fixups.insert((
            func_fixup,
            VCodeFixup::Sym(SymFixup {
                kind: SymFixupKind::Addr,
                sym: SymbolRef::Global(gv),
            }),
        ));

        let mut unit_vcode = VCode::<OpCode>::default();
        let unit_fixup = unit_vcode.add_inst_to_block(OpCode::PUSH0, None, block);
        unit_vcode.inst_imm_bytes.insert((unit_fixup, smallvec![]));
        unit_vcode.fixups.insert((
            unit_fixup,
            VCodeFixup::Sym(SymFixup {
                kind: SymFixupKind::Size,
                sym: SymbolRef::Global(gv),
            }),
        ));

        let mut layout = ObjectLayout::new(
            vec![(func, func_vcode, vec![block])],
            vec![SectionCodeUnit {
                id: unit,
                name: "__helper".to_string(),
                vcode: unit_vcode,
                block_order: vec![block],
            }],
            0,
        );

        let mut visited = Vec::new();
        let layout_changed = layout
            .apply_sym_fixups(|owner, _, inst, fixup| {
                visited.push((owner, inst, fixup.kind.clone()));
                Ok::<_, ()>(FixupUpdate::Unchanged)
            })
            .expect("traversal should not fail");

        assert!(!layout_changed);
        assert_eq!(
            visited,
            vec![
                (
                    CodeUnitOwner::Function(func),
                    func_fixup,
                    SymFixupKind::Addr
                ),
                (
                    CodeUnitOwner::SectionUnit(unit),
                    unit_fixup,
                    SymFixupKind::Size,
                ),
            ]
        );
    }

    #[test]
    fn jump_table_abs16_and_rel8_layout_and_overflow_validation() {
        let func = FuncRef::from_u32(0);
        let b0 = BlockId(0);
        let b1 = BlockId(1);
        let b2 = BlockId(2);

        // Rel8: PUSH32 + SWAP1 + BYTE + PC + ADD + JUMP (38 bytes); PC is at offset 35.
        let mut vcode = VCode::<OpCode>::default();
        let push_tbl = vcode.add_inst_to_block(OpCode::PUSH32, None, b0);
        vcode.inst_imm_bytes.insert((push_tbl, smallvec![0u8; 32]));
        vcode.add_inst_to_block(OpCode::SWAP1, None, b0);
        vcode.add_inst_to_block(OpCode::BYTE, None, b0);
        let pc_inst = vcode.add_inst_to_block(OpCode::PC, None, b0);
        vcode.add_inst_to_block(OpCode::ADD, None, b0);
        vcode.add_inst_to_block(OpCode::JUMP, None, b0);
        let l1 = vcode.labels.push(Label::Block(b1));
        let l2 = vcode.labels.push(Label::Block(b2));
        vcode.fixups.insert((
            push_tbl,
            VCodeFixup::JumpTable(JumpTableFixup::Rel8 {
                pc_inst,
                labels: smallvec![l1, l2],
            }),
        ));
        vcode.add_inst_to_block(OpCode::JUMPDEST, None, b1);
        vcode.add_inst_to_block(OpCode::STOP, None, b1);
        vcode.add_inst_to_block(OpCode::JUMPDEST, None, b2);
        vcode.add_inst_to_block(OpCode::STOP, None, b2);

        let mut layout = ObjectLayout::new(vec![(func, vcode, vec![b0, b1, b2])], Vec::new(), 0);
        while layout
            .resize(&mut |_, _| smallvec![], &mut |_, _| {}, 0)
            .unwrap()
        {}
        layout.validate_jump_tables().expect("rel8 fits in u8");
        let (_, bytes) = layout
            .func_layout(func)
            .unwrap()
            .vcode()
            .inst_imm_bytes
            .get(push_tbl)
            .unwrap();
        assert_eq!(bytes[0], 3); // PC(35) -> b1(38)
        assert_eq!(bytes[1], 5); // PC(35) -> b2(40)

        // Abs16 overflow at start offset > u16::MAX fails post-convergence validation.
        let mut ov = VCode::<OpCode>::default();
        let pt = ov.add_inst_to_block(OpCode::PUSH32, None, b0);
        ov.inst_imm_bytes.insert((pt, smallvec![0u8; 32]));
        let lo = ov.labels.push(Label::Block(b1));
        ov.fixups.insert((
            pt,
            VCodeFixup::JumpTable(JumpTableFixup::Abs16(smallvec![lo])),
        ));
        ov.add_inst_to_block(OpCode::STOP, None, b1);
        let mut ov_layout = ObjectLayout::new(vec![(func, ov, vec![b0, b1])], Vec::new(), 0x1_0000);
        while ov_layout
            .resize(&mut |_, _| smallvec![], &mut |_, _| {}, 0x1_0000)
            .unwrap()
        {}
        assert!(matches!(
            ov_layout.validate_jump_tables(),
            Err(LayoutError::JumpTableOffsetOverflow { .. })
        ));
    }

    #[test]
    fn jump_table_validation_rejects_backward_rel8_and_checks_exact_boundaries() {
        let func = FuncRef::from_u32(0);
        let b0 = BlockId(0);
        let b1 = BlockId(1);
        let b2 = BlockId(2);
        let b3 = BlockId(3);
        let b4 = BlockId(4);

        // 4-target Rel8 packing and exact 255 / 256 delta boundary.
        let build_rel8_delta = |padding_in_b1: usize| {
            let mut vcode = VCode::<OpCode>::default();
            let push_tbl = vcode.add_inst_to_block(OpCode::PUSH32, None, b0);
            vcode.inst_imm_bytes.insert((push_tbl, smallvec![0u8; 32]));
            vcode.add_inst_to_block(OpCode::SWAP1, None, b0);
            vcode.add_inst_to_block(OpCode::BYTE, None, b0);
            let pc_inst = vcode.add_inst_to_block(OpCode::PC, None, b0);
            vcode.add_inst_to_block(OpCode::ADD, None, b0);
            vcode.add_inst_to_block(OpCode::JUMP, None, b0);
            let labels = smallvec![
                vcode.labels.push(Label::Block(b1)),
                vcode.labels.push(Label::Block(b2)),
                vcode.labels.push(Label::Block(b3)),
                vcode.labels.push(Label::Block(b4)),
            ];
            vcode.fixups.insert((
                push_tbl,
                VCodeFixup::JumpTable(JumpTableFixup::Rel8 { pc_inst, labels }),
            ));
            vcode.add_inst_to_block(OpCode::JUMPDEST, None, b1);
            for _ in 0..padding_in_b1 {
                vcode.add_inst_to_block(OpCode::STOP, None, b1);
            }
            for b in [b2, b3, b4] {
                vcode.add_inst_to_block(OpCode::JUMPDEST, None, b);
                vcode.add_inst_to_block(OpCode::STOP, None, b);
            }
            let mut layout =
                ObjectLayout::new(vec![(func, vcode, vec![b0, b1, b2, b3, b4])], Vec::new(), 0);
            while layout
                .resize(&mut |_, _| smallvec![], &mut |_, _| {}, 0)
                .unwrap()
            {}
            (layout, push_tbl)
        };

        // PC is at 35, b1 at 38 (+3), b2 at 38+1+247=286 (+251), b3 at 288 (+253), b4 at 290 (+255).
        let (ok_layout, pt_ok) = build_rel8_delta(247);
        ok_layout
            .validate_jump_tables()
            .expect("delta 255 fits in u8");
        let (_, bytes) = ok_layout
            .func_layout(func)
            .unwrap()
            .vcode()
            .inst_imm_bytes
            .get(pt_ok)
            .unwrap();
        assert_eq!(&bytes[..4], &[3, 251, 253, 255]);
        assert!(bytes[4..].iter().all(|&b| b == 0));

        // One more byte pushes b4 to delta 256 -> JumpTableOffsetOverflow.
        let (bad_layout, _) = build_rel8_delta(248);
        assert!(matches!(
            bad_layout.validate_jump_tables(),
            Err(LayoutError::JumpTableOffsetOverflow { .. })
        ));

        // Backward Rel8 target (address < pc) -> JumpTableOffsetOverflow.
        let mut back = VCode::<OpCode>::default();
        back.add_inst_to_block(OpCode::JUMPDEST, None, b1);
        back.add_inst_to_block(OpCode::STOP, None, b1);
        let pt_back = back.add_inst_to_block(OpCode::PUSH32, None, b0);
        back.inst_imm_bytes.insert((pt_back, smallvec![0u8; 32]));
        back.add_inst_to_block(OpCode::SWAP1, None, b0);
        back.add_inst_to_block(OpCode::BYTE, None, b0);
        let pc_back = back.add_inst_to_block(OpCode::PC, None, b0);
        back.add_inst_to_block(OpCode::ADD, None, b0);
        back.add_inst_to_block(OpCode::JUMP, None, b0);
        let lbl_back = back.labels.push(Label::Block(b1));
        back.fixups.insert((
            pt_back,
            VCodeFixup::JumpTable(JumpTableFixup::Rel8 {
                pc_inst: pc_back,
                labels: smallvec![lbl_back],
            }),
        ));
        let mut back_layout = ObjectLayout::new(vec![(func, back, vec![b1, b0])], Vec::new(), 0);
        while back_layout
            .resize(&mut |_, _| smallvec![], &mut |_, _| {}, 0)
            .unwrap()
        {}
        assert!(matches!(
            back_layout.validate_jump_tables(),
            Err(LayoutError::JumpTableOffsetOverflow { .. })
        ));

        // Exact Abs16 boundary: target at 0xffff succeeds, target at 0x10000 fails.
        let build_abs16_at = |start_offset: u32| {
            let mut v = VCode::<OpCode>::default();
            let pt = v.add_inst_to_block(OpCode::PUSH32, None, b0);
            v.inst_imm_bytes.insert((pt, smallvec![0u8; 32]));
            let lbl = v.labels.push(Label::Block(b1));
            v.fixups.insert((
                pt,
                VCodeFixup::JumpTable(JumpTableFixup::Abs16(smallvec![lbl])),
            ));
            v.add_inst_to_block(OpCode::JUMPDEST, None, b1);
            v.add_inst_to_block(OpCode::STOP, None, b1);
            let mut layout =
                ObjectLayout::new(vec![(func, v, vec![b0, b1])], Vec::new(), start_offset);
            while layout
                .resize(&mut |_, _| smallvec![], &mut |_, _| {}, start_offset)
                .unwrap()
            {}
            layout
        };
        // PUSH32 is 33 bytes, so start_offset = 0xffff - 33 puts b1 at exact 0xffff.
        build_abs16_at(0xffff - 33)
            .validate_jump_tables()
            .expect("Abs16 target at 0xffff fits");
        assert!(matches!(
            build_abs16_at(0x1_0000 - 33).validate_jump_tables(),
            Err(LayoutError::JumpTableOffsetOverflow { offset: 0x1_0000 })
        ));
    }
}
