//! Describe machine blocks and factor repeated instruction sequences in a
//! linked section. Nothing here edits the layout or introduces a jump.
use std::{collections::BTreeSet, fmt::Write};

use rustc_hash::FxHashMap;
use sonatina_ir::{Function, cfg::ControlFlowGraph};

use super::{Fork, ObjectLayout, OpCode, SectionId, ends_fallthrough, geas_mnemonic, write_hex};
use crate::{
    domtree::DomTree, isa::evm::EvmPreparedSection, loop_analysis::LoopTree, stackalloc::StackItem,
};

#[derive(Default)]
pub(super) struct Structure {
    pub(super) definitions: String,
    names: FxHashMap<u32, String>,
    pub(super) headings: FxHashMap<u32, String>,
    // Only the first instruction of a replaced sequence prints a call.
    pub(super) replacements: FxHashMap<u32, String>,
}

struct Instruction<'a> {
    pc: u32,
    op: OpCode,
    name: &'static str,
    source: Option<sonatina_ir::InstId>,
    immediate: &'a [u8],
}

fn write_stack(heading: &mut String, function: &Function, stack: &[StackItem]) {
    if !stack.is_empty() {
        heading.push_str("\n;; Entry stack, top first: [");
        for (i, item) in stack.iter().enumerate() {
            if i > 0 {
                heading.push_str(", ");
            }
            match item {
                StackItem::Value(v) => {
                    if let Some(imm) = function.dfg.value_imm(*v) {
                        write!(heading, "{imm}").unwrap();
                    } else {
                        write!(heading, "v{}", v.0).unwrap();
                    }
                }
                StackItem::FuncRetAddr => heading.push_str("return_pc"),
                StackItem::CallRetAddr => heading.push_str("continuation_pc"),
            }
        }
        heading.push(']');
    }
}

impl Structure {
    pub(super) fn label(&self, pc: u32) -> impl std::fmt::Display + '_ {
        std::fmt::from_fn(move |out| match self.names.get(&pc) {
            Some(name) => out.write_str(name),
            None => write!(out, "l{pc:x}"),
        })
    }

    pub(super) fn build(
        prepared: &EvmPreparedSection,
        section: SectionId,
        layout: &ObjectLayout<OpCode>,
        labels: &BTreeSet<u32>,
        fork: Fork,
    ) -> Self {
        let mut result = Self::default();
        let mut runs = Vec::new();
        for (index, (&func, unit)) in layout.functions().iter().enumerate() {
            let plan = prepared.function_plan(func).expect("laid out function");
            prepared.module().func_store.view(func, |function| {
                let mut cfg = ControlFlowGraph::new();
                cfg.compute(function);
                let mut dom = DomTree::new();
                dom.compute(&cfg);
                let mut loops = LoopTree::new();
                loops.compute(&cfg, &dom);

                for &block in unit.block_order() {
                    let Some(first) = unit.block_insns(block).next() else {
                        continue;
                    };
                    let pc = unit.insn_offset(first);
                    let mut heading = format!("\n;; {block} at 0x{pc:x}");
                    let mut label = block.to_string();
                    if let Some(lp) = loops.loop_of_block(block) {
                        let header = loops.loop_header(lp);
                        if block == header {
                            heading.push_str(" (loop header)");
                            label = format!("loop{}", block.0);
                        } else {
                            write!(heading, " (loop {header})").unwrap();
                        }
                    }
                    if labels.contains(&pc) && matches!(unit.vcode().insts[first], OpCode::JUMPDEST)
                    {
                        if index != 0 {
                            label = format!("f{index}_{label}");
                        }
                        result.names.insert(pc, label);
                    }
                    write_stack(
                        &mut heading,
                        function,
                        plan.alloc.entry_stacks[block]
                            .as_deref()
                            .unwrap_or_default(),
                    );
                    result.headings.insert(pc, heading);
                }
            });

            let code = unit.vcode();
            for &block in unit.block_order() {
                let mut run = Vec::new();
                for inst in unit.block_insns(block) {
                    let pc = unit.insn_offset(inst);
                    let op = code.insts[inst];
                    // A macro may neither hide a target nor capture a label
                    // from a different macro scope. Exclude jump tables too.
                    if let Some(name) = geas_mnemonic(op, fork)
                        && !labels.contains(&pc)
                        && code.fixups.get(inst).is_none()
                        && !ends_fallthrough(op)
                        && !matches!(op, OpCode::JUMPDEST | OpCode::JUMPI)
                    {
                        let immediate = code
                            .inst_imm_bytes
                            .get(inst)
                            .map_or(&[][..], |(_, bytes)| bytes.as_slice());
                        run.push(Instruction {
                            pc,
                            op,
                            name,
                            immediate,
                            source: code.inst_ir[inst].expand(),
                        });
                    } else if !run.is_empty() {
                        runs.push(std::mem::take(&mut run));
                    }
                }
                if !run.is_empty() {
                    runs.push(run);
                }
            }
        }
        result.factor(section, &runs);
        result
    }

    // Longest matches first, then earliest PC. Bound the window so a long
    // unrolled block cannot cause a quadratic search over substring lengths.
    fn factor(&mut self, section: SectionId, runs: &[Vec<Instruction<'_>>]) {
        const MIN: usize = 5;
        const MAX: usize = 24;

        for width in (MIN..=MAX).rev() {
            let mut groups = FxHashMap::default();
            for run in runs {
                for (start, window) in run.windows(width).enumerate() {
                    let first = &window[0];
                    let last = &window[width - 1];
                    // Do not split an instruction's lowering or leave the argument
                    // setup for the next operation inside the macro.
                    if (start > 0 && first.source == run[start - 1].source)
                        || run
                            .get(start + width)
                            .is_some_and(|next| last.source == next.source)
                        || !(OpCode::PUSH0 as u8..=OpCode::DUP16 as u8).contains(&(first.op as u8))
                        || (OpCode::PUSH0 as u8..=OpCode::SWAP16 as u8).contains(&(last.op as u8))
                    {
                        continue;
                    }
                    // Opcode identity includes the exact PUSH width.
                    let mut key = [0u8; MAX];
                    for (byte, inst) in key.iter_mut().zip(window) {
                        *byte = inst.op as u8;
                    }
                    groups.entry(key).or_insert_with(Vec::new).push(window);
                }
            }
            let mut repeated: Vec<_> = groups.into_values().filter(|g| g.len() > 1).collect();
            repeated.sort_unstable_by_key(|g| g[0][0].pc);
            for mut sites in repeated {
                let mut last = None;
                sites.retain(|site| {
                    if last.is_some_and(|pc| site[0].pc <= pc)
                        || site.iter().any(|i| self.replacements.contains_key(&i.pc))
                    {
                        return false;
                    }
                    last = Some(site[width - 1].pc);
                    true
                });
                // Count the definition, its closing brace, a blank line
                // and one call per site against the original instruction lines.
                if sites.len() * (width - 1) <= width + 3 {
                    continue;
                }
                let first = sites[0];
                let params: Vec<_> = (0..width)
                    .filter(|&i| sites.iter().any(|s| s[i].immediate != first[i].immediate))
                    .collect();
                // A long argument list obscures the common operations.
                if params.len() > 2 {
                    continue;
                }
                self.emit_macro(section, &sites, &params);
            }
        }
    }

    fn emit_macro(&mut self, section: SectionId, sites: &[&[Instruction<'_>]], params: &[usize]) {
        let first = sites[0];
        let op = first.last().unwrap().name;
        let name = format!(
            "{op}_{}_{}_at_{:x}",
            section.object.0, section.section, first[0].pc
        );
        let out = &mut self.definitions;
        write!(out, "#define %{name}(").unwrap();
        for n in 0..params.len() {
            if n > 0 {
                out.push_str(", ");
            }
            write!(out, "arg{n}").unwrap();
        }
        writeln!(out, ") {{").unwrap();
        for (i, inst) in first.iter().enumerate() {
            write!(out, "    {}", inst.name).unwrap();
            if let Some(n) = params.iter().position(|&p| p == i) {
                write!(out, " $arg{n}").unwrap();
            } else if !inst.immediate.is_empty() {
                out.push_str(" 0x");
                write_hex(out, inst.immediate).unwrap();
            }
            out.push('\n');
        }
        out.push_str("}\n\n");
        for site in sites {
            let mut call = format!("    %{name}(");
            for (n, &i) in params.iter().enumerate() {
                if n > 0 {
                    call.push_str(", ");
                }
                call.push_str("0x");
                write_hex(&mut call, site[i].immediate).unwrap();
            }
            call.push_str(")\n");
            self.replacements.insert(site[0].pc, call);
            for inst in &site[1..] {
                self.replacements.insert(inst.pc, String::new());
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::object::ObjectId;

    #[test]
    fn only_disjoint_sequences_of_equal_push_width_are_shared() {
        let id = SectionId {
            object: ObjectId(0),
            section: 0,
        };
        // One pair of stores is six instructions. Three stores give two
        // overlapping matches, which cannot be replaced by two calls.
        let stores = |count: u32| {
            (0..count)
                .flat_map(|i| {
                    let op = |offset: u32, op, name, immediate: &'static [u8]| Instruction {
                        pc: i * 5 + offset,
                        source: Some(sonatina_ir::InstId(i)),
                        op,
                        name,
                        immediate,
                    };
                    [
                        op(0, OpCode::PUSH1, "push1", &[1]),
                        op(2, OpCode::PUSH1, "push1", &[32]),
                        op(4, OpCode::MSTORE, "mstore", &[]),
                    ]
                })
                .collect::<Vec<_>>()
        };
        let mut structure = Structure::default();
        structure.factor(id, &[stores(3)]);
        assert!(structure.definitions.is_empty());

        let mut mixed = stores(4);
        mixed[9].op = OpCode::PUSH2;
        mixed[9].name = "push2";
        mixed[9].immediate = &[0, 1];
        structure.factor(id, &[mixed]);
        assert!(structure.definitions.is_empty());

        structure.factor(id, &[stores(4)]);
        assert_eq!(structure.definitions.matches("#define").count(), 1);
        assert_eq!(structure.replacements[&0], structure.replacements[&10]);
        assert!(structure.replacements[&0].ends_with("()\n"));
    }
}
