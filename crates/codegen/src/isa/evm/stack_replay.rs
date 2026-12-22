//! Replay of the emitted opcodes of a function, to find the operand stack before them.
//!
//! The operand stack records of [`stack_plan`](super::stack_plan) describe the code as it is
//! emitted, after every rewrite of the passes that run after lowering. They come from replays of
//! one step function over the code at three points:
//!
//! - Pass P ([`identify_words`]) runs on the code right after lowering, before any rewrite. There
//!   the allocator's own stack holds at the start of every instruction, so each word that an
//!   opcode produces can be matched with the machine value that the allocator says it holds. The
//!   result is stored in [`VCode::stack_words`](crate::machinst::vcode::VCode::stack_words) and
//!   [`VCode::stack_join_words`](crate::machinst::vcode::VCode::stack_join_words). Pass P also
//!   checks the allocator's stacks against the code. A block where they disagree has no records
//!   and is listed in [`VCode::stack_capture_faults`](crate::machinst::vcode::VCode::stack_capture_faults).
//! - The reference ([`capture_boundaries`]) is taken after the first peephole pass, before any
//!   pass that runs only above optimization level 0. It keeps, for each block, the stack at its
//!   start and the stack on each transfer that leaves it, in
//!   [`VCode::stack_boundaries`](crate::machinst::vcode::VCode::stack_boundaries).
//! - Pass F ([`emitted_stacks`]) runs on the code as emitted, at link time. It follows the
//!   control flow of the function from its entry. Each path carries a [`Context`]: which block of
//!   the reference the path stands for, and how. A transfer whose stack equals the stack of a
//!   transfer of that reference block re-establishes the allocator's stack at the target. The
//!   record at a point is what every path that reaches it agrees on.
//!
//! No pass changes the code or reads anything to make a code decision. None panics on any input.
//!
//! # The state of the replay
//!
//! At each point of a block the stack is [`State::Known`], or no execution reaches the point by
//! falling through ([`State::Unreachable`]: after a jump that is not a call, or a terminator), or
//! some execution reaches it with a stack that the replay does not know ([`State::Unknown`]:
//! after an underflow, an opcode that leaves the stack in a shape the replay does not follow, or
//! a join that [`meet`] cannot resolve). A record is given only in `Known`.
//!
//! # Joins
//!
//! [`meet`] is the only place that decides the stack at a point that several paths reach: the
//! words that every path holds are kept, and a word in which the paths differ is named by the
//! [`Source`], which for pass P is a new word that the next record of the allocator binds to a
//! machine value, and for pass F is that value, or a temporary.
//!
//! # Records above level 0
//!
//! A record is sound if, for every execution that reaches its opcode in an activation of its
//! function, it has as many entries as the activation has words, and each entry describes the
//! word at its depth: a value holds the number that the value has in the execution of the code as
//! planned that this execution stands for, the return address is the activation's, a call
//! continuation is the address that a callee returns to, and a temporary claims nothing. The
//! comparison is the code as planned, not the PC map: a record never claims a value because the
//! PC map attributes an opcode to an instruction, only because the path provably runs the planned
//! code that computes it.
//!
//! The derivation trusts the allocator's stacks (checked by pass P and the execution tests), the
//! tags of pass P, opcode semantics, and the calling convention. It also trusts two assumptions
//! about the passes after lowering.
//!
//! 1. An opcode that stays with the same operation computes the same value. This is an
//!    obligation on the passes: a pass that changes the value of a surviving opcode (for example
//!    an operand rewritten in place, the opcode staying in its block) must not keep that opcode's
//!    identity. The derivation compares operations and blocks only, so it cannot detect such a
//!    rewrite, and the record would list the machine value of the plan for a word that holds
//!    another number. The execution tests are the guard.
//! 2. A jump table word is followed through `BYTE`, `SHL` and `SHR` of its lanes, and through no
//!    other opcode, with a result that is one of the lanes or zero. This holds for the dispatch
//!    sequences that the compiler emits: absolute, `index; PUSH1 4; SHL; PUSH32 table; SWAP1;
//!    SHL; PUSH1 240; SHR; JUMP`, and relative, `PUSH32 table; index; BYTE; PC; ADD; JUMP` (the
//!    base can be a retained address instead of `PC`), with an index below the number of lanes.
//!    The shift amounts, the alignment and width of the extraction and the range of the index are
//!    not checked. A table extraction outside those sequences is not validated, and a record at a
//!    destination reached through one can differ from the stack of the path.
//!
//! Otherwise the derivation trusts nothing about the passes: a transfer is believed only when its
//! stack equals a transfer of the reference word for word, and borrowed code is believed to stand
//! for a reference block only when its operations equal that block's in order. A pass that
//! breaks one of the two assumptions can make a record wrong. A pass that breaks no assumption
//! costs records or identities.
//!
//! # Limits of the replay
//!
//! Two limits apply at every optimization level, level 0 included, and lose records:
//!
//! - The analysis of a function gives up after `MAX_VISITS` (200,000) node visits and then knows
//!   nothing, so the function has no records at all. A straight line of 200,001 successive
//!   `JUMPDEST` segments is an example.
//! - A point keeps at most `MAX_CONTEXTS` (64) contexts, the paths that reach it with different
//!   correspondences to the code as planned. Beyond that they are replaced by one lost context,
//!   and the identities of words computed afterwards on those paths can be lost until the
//!   function ends, even where the stacks have equal depth.
//!
//! Neither limit is reported as a capture fault. The records at level 0 are complete only for
//! functions within these limits.
//!
//! # Addresses as words
//!
//! A jump can be made by arithmetic on an address. `PC` pushes [`Word::Pc`], the address of that
//! opcode. A `Rel8` jump table word, or a byte selected from it, added to an address (a `PC`, or
//! the label of an opcode or a block) is a [`Word::Relative`]: the destination is the address
//! plus the byte, whatever `PC` the dispatch has. One table can be used by several dispatches
//! (retained literals share one between two ladders), and each reaches the lanes at its own
//! distance from its own address. A jump by such a word is followed to every `JUMPDEST` that its
//! bytes can reach, computed from the [`Layout`] of the code as emitted (`relative_targets`):
//! `base + (lane - origin)` for each lane, and `base` itself when the table has fewer than 32
//! lanes. An address that is not a `JUMPDEST` halts the execution and is no transfer; an address
//! beyond the function's code leaves it. Any other use of these words, or an addition of a table
//! to a word that is not an address, stops being followed: the labels of the table and the
//! targets of the relative word escape.
//!
//! # Jump targets that no label names
//!
//! A `JUMPDEST` that no relocation of the function names (no `Label::Insn` of it, no
//! `Label::Block` of the block it starts, and not the entry block) is reached only by address
//! arithmetic, by falling through, or by a transfer that the replay computes. Every `JUMPDEST`
//! starts a node. A jump that the replay cannot follow (to a temporary, a value, a constant, a
//! byte of a `Rel8` table used directly), a jump in code whose stack is not known, an escaped
//! `PC` or relative word, and the result of an opcode that computes from a label, table or
//! address word can reach any of them, so every such node is unknown from then on
//! ([`Node::Unnamed`]). Returns and jumps to other functions or units reach none. At level 0 no
//! `JUMPDEST` is unnamed.
//!
//! What is lost:
//!
//! - Dispatch into another unit: when retained literals place the shared steps in the entry
//!   function after its terminator and another function jumps into them by a number (the
//!   `direct` form), the steps run in the activation of the caller, but the PC map attributes
//!   them to the entry function, so a record there would describe the wrong activation. They
//!   have no records, and the code of the caller after the dispatch is not followed (the
//!   dispatch is a jump to a number). Recovering the caller's code needs a replay across units
//!   and a PC map that attributes the placed steps to their caller.
//! - Shared terminal code reached at several depths (exact block deduplication, tail merging):
//!   no record there. Paths rejoin with full records where the shared code jumps on.
//! - Words computed in shared code where the paths' values differ: temporaries there.
//! - Section units (outlined terminal code) belong to no function and have no records.
//! - Borrowed code that a later rewrite changed: the path becomes lost, and the identities of
//!   words computed afterwards on that path are lost until the function ends.
//! - Code that makes a label reachable by a jump the analysis does not see (a jump table word
//!   stored to memory, a computed jump, a block or table address that a path carries into code
//!   whose stack is not known or that a join or the collapse of many paths replaces by another
//!   word): the targets have no records.

use std::collections::VecDeque;

use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use sonatina_ir::{BlockId, InstId, U256, ValueId, module::FuncRef};
use tracing::warn;

use super::{
    emit::push_immediate_u256,
    late_block_merge::{is_non_fallthrough_terminal, may_fall_through, opcode_stack_summary},
    opcode::OpCode,
    stack_plan::{PlannedStacks, PlannedWord},
};
use crate::machinst::vcode::{
    BoundaryExit, BoundaryWord, JoinWords, JumpTableFixup, Label, OpcodeKey, ProducedWords,
    StackBoundaries, StackCaptureFault, VCode, VCodeFixup, VCodeInst,
};

fn is_push(op: OpCode) -> bool {
    (OpCode::PUSH0 as u8..=OpCode::PUSH32 as u8).contains(&(op as u8))
}

fn dup_depth(op: OpCode) -> Option<usize> {
    let byte = op as u8;
    (OpCode::DUP1 as u8..=OpCode::DUP16 as u8)
        .contains(&byte)
        .then(|| usize::from(byte - OpCode::DUP1 as u8) + 1)
}

fn swap_depth(op: OpCode) -> Option<usize> {
    let byte = op as u8;
    (OpCode::SWAP1 as u8..=OpCode::SWAP16 as u8)
        .contains(&byte)
        .then(|| usize::from(byte - OpCode::SWAP1 as u8) + 1)
}

fn is_op(op: OpCode, expected: OpCode) -> bool {
    op as u8 == expected as u8
}

/// The opcodes whose effect on the stack is exact and keeps the identity of every word: `PUSH`,
/// `DUP`, `SWAP` and `POP`. No record is given between two records of a block, where only these
/// occur. `JUMPDEST` is not one of them: a jump can bring a stack that the opcodes before it do
/// not show.
pub(crate) fn is_replayable(op: OpCode) -> bool {
    is_replayable_byte(op as u8)
}

/// [`is_replayable`] for the byte of an opcode, for code that reads emitted bytes.
pub(crate) fn is_replayable_byte(byte: u8) -> bool {
    (OpCode::PUSH0 as u8..=OpCode::PUSH32 as u8).contains(&byte)
        || (OpCode::DUP1 as u8..=OpCode::DUP16 as u8).contains(&byte)
        || (OpCode::SWAP1 as u8..=OpCode::SWAP16 as u8).contains(&byte)
        || byte == OpCode::POP as u8
}

/// Whether a tag made for an opcode with operation `old` still describes an opcode that now has
/// operation `new`: the same operation, a `PUSH` of another width (link-time fixups change
/// widths), or the `ISZERO` that the peephole pass makes of `PUSH0; EQ`, which keeps the value.
///
/// This is the single place that knows which in-place rewrites keep a value. An in-place rewrite
/// that is missing here costs identity. The check compares operations only: a pass that changes
/// the value that an opcode computes while the opcode keeps its operation and its block (an
/// operand rewritten in place) must not keep the opcode's tag, because this function cannot
/// tell.
fn same_output(old: OpCode, new: OpCode) -> bool {
    old as u8 == new as u8
        || (is_push(old) && is_push(new))
        || (is_op(old, OpCode::EQ) && is_op(new, OpCode::ISZERO))
}

/// A word on the replayed stack.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Word {
    /// A machine value.
    Value(ValueId),
    ReturnAddress,
    /// The address of opcode `j` of this function's code, pushed for a jump inside the function:
    /// the continuation of a call, or an in-block branch target.
    InsnLabel(VCodeInst),
    /// The address of a block of this function (a `PUSH` with a block label).
    BlockLabel(BlockId),
    /// A jump table word, or a word computed from one; the opcode is the `PUSH` of the table.
    Table(VCodeInst),
    /// The number that a `PUSH` without relocation pushes, when no tag names a value for it.
    Constant(U256),
    /// The word that opcode `PC` at `o` pushes: the address of `o`.
    Pc(VCodeInst),
    /// A byte of a `Rel8` table (the word of `table`, or a byte selected from it) added to a code
    /// address: the destination of a relative dispatch.
    Relative {
        table: VCodeInst,
        base: Address,
    },
    /// The address of a function or a section code unit, pushed by opcode `o`: a call or a jump
    /// that leaves the function.
    Unit(VCodeInst),
    /// Output `index` (0 is the top) of opcode `o`, not yet identified. Used only in pass P.
    Produced(VCodeInst, u8),
    /// The word at `depth` (0 is the top) of the stack at the label-target `JUMPDEST` `j`, where
    /// the paths into it hold different words, not yet identified. Used only in pass P.
    Joined(VCodeInst, u16),
    /// A word that holds no machine value. Used only in pass F.
    Temporary,
}

/// A code address of this function that a word holds: the offset of a known opcode.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Address {
    /// The address of the opcode `o`: a `PC`, or the origin of a `Rel8` table (which can be any
    /// opcode, the first shared step of an outlined dispatch).
    Pc(VCodeInst),
    /// The address of opcode `j`.
    Insn(VCodeInst),
    /// The address of the first opcode of a block.
    Block(BlockId),
}

/// The address that `word` holds, when it is one of the words whose number is the address of a
/// known opcode.
fn address_of(word: Word) -> Option<Address> {
    match word {
        Word::Pc(o) => Some(Address::Pc(o)),
        Word::InsnLabel(j) => Some(Address::Insn(j)),
        Word::BlockLabel(block) => Some(Address::Block(block)),
        _ => None,
    }
}

/// The state of the replay at one point of a block.
#[derive(Clone, Debug, PartialEq, Eq)]
enum State {
    /// The stack is known. Bottom first.
    Known(Vec<Word>),
    /// No execution reaches this point by falling through: the previous opcode was a `JUMP` that
    /// is not a call, or a terminator.
    Unreachable,
    /// Some execution reaches this point with a stack the replay does not know.
    Unknown,
}

/// A place that a jump of the analysed function can lead to: the start of a block, or a
/// label-target `JUMPDEST` inside one.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Node {
    Block(BlockId),
    Insn(VCodeInst),
    /// Every `JUMPDEST` of the function that no label names (see [`Analysis::unnamed`]): not a
    /// place, but what an address computation that the replay does not follow can reach.
    Unnamed,
}

impl Node {
    fn of_label(label: Label) -> Option<Self> {
        match label {
            Label::Block(block) => Some(Self::Block(block)),
            Label::Insn(j) => Some(Self::Insn(j)),
            Label::Function(_) | Label::SectionCodeUnit(_) => None,
        }
    }
}

/// Where the execution of an opcode goes besides the next opcode.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Transfer {
    /// A jump to a block of this function.
    Block(BlockId),
    /// A jump to a label-target `JUMPDEST` of this function.
    Insn(VCodeInst),
    /// A call returns to the `JUMPDEST`, with the results of the callee on the stack.
    CallReturn(VCodeInst),
    /// The function is left: a return, a jump to another function, a computed jump.
    Leave,
}

/// A transfer, with the stack that goes with it (bottom first, after the opcode took its
/// operands).
struct Event {
    /// The opcode that transfers.
    at: VCodeInst,
    transfer: Transfer,
    stack: Vec<Word>,
}

/// The number of references to each instruction label: the fixups that name `Label::Insn(j)`,
/// counting every label of a jump table.
fn label_refs(vcode: &VCode<OpCode>) -> FxHashMap<VCodeInst, usize> {
    let mut refs: FxHashMap<VCodeInst, usize> = FxHashMap::default();
    let mut count = |label: crate::machinst::vcode::LabelId| {
        if let Label::Insn(j) = vcode.labels[label] {
            *refs.entry(j).or_default() += 1;
        }
    };
    for (_, fixup) in vcode.fixups.values() {
        match fixup {
            VCodeFixup::Label(label) => count(*label),
            VCodeFixup::JumpTable(table) => table.labels().iter().for_each(|&label| count(label)),
            VCodeFixup::Sym(_) => {}
        }
    }
    refs
}

/// The blocks that a label of this function names (a `PUSH` or a jump table lane).
fn block_labels(vcode: &VCode<OpCode>) -> FxHashSet<BlockId> {
    let mut named = FxHashSet::default();
    let mut count = |label: crate::machinst::vcode::LabelId| {
        if let Label::Block(block) = vcode.labels[label] {
            named.insert(block);
        }
    };
    for (_, fixup) in vcode.fixups.values() {
        match fixup {
            VCodeFixup::Label(label) => count(*label),
            VCodeFixup::JumpTable(table) => table.labels().iter().for_each(|&label| count(label)),
            VCodeFixup::Sym(_) => {}
        }
    }
    named
}

/// The labels of the jump table that the `PUSH` `table` pushes.
fn table_labels(vcode: &VCode<OpCode>, table: VCodeInst) -> Vec<Label> {
    match vcode.fixups.get(table) {
        Some((_, VCodeFixup::JumpTable(table))) => table
            .labels()
            .iter()
            .map(|&label| vcode.labels[label])
            .collect(),
        _ => Vec::new(),
    }
}

/// The origin and the lanes of the `Rel8` jump table that the `PUSH` `table` pushes: the opcode
/// that the table's bytes are relative to, and the label of each lane.
fn rel8_table(vcode: &VCode<OpCode>, table: VCodeInst) -> Option<(VCodeInst, Vec<Label>)> {
    match vcode.fixups.get(table) {
        Some((_, VCodeFixup::JumpTable(JumpTableFixup::Rel8 { pc_inst, labels }))) => Some((
            *pc_inst,
            labels.iter().map(|&label| vcode.labels[label]).collect(),
        )),
        _ => None,
    }
}

/// Where the opcodes of one function are in the code as emitted, which is what an address
/// computation needs to be followed.
#[derive(Default)]
pub(crate) struct Layout {
    /// The offset of each opcode.
    offset: FxHashMap<VCodeInst, u32>,
    /// The opcode that starts at an offset. Offsets inside a `PUSH` immediate have none.
    at: FxHashMap<u32, VCodeInst>,
    /// The offset of the first opcode of each block, at or after the block's place in the layout.
    block_start: FxHashMap<BlockId, u32>,
    /// The block that each first opcode starts.
    first_of: FxHashMap<VCodeInst, BlockId>,
    /// The offsets of the first and of the last opcode of the function.
    span: Option<(u32, u32)>,
}

/// What an address of the code leads to, for a jump by it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Target {
    /// A `JUMPDEST` of this function: the start of a block, or one inside a block.
    Node(Node),
    /// An address beyond the code of this function: another unit.
    Outside,
    /// An address that is not a `JUMPDEST` (an opcode that is not one, or the inside of a `PUSH`
    /// immediate): the jump halts the execution.
    Invalid,
}

impl Layout {
    /// The layout of the opcodes of `block_order`, with `offset` the offset of each opcode in the
    /// section.
    pub(crate) fn new(
        vcode: &VCode<OpCode>,
        block_order: &[BlockId],
        offset: &dyn Fn(VCodeInst) -> u32,
    ) -> Self {
        let mut layout = Self::default();
        let mut next = None;
        for &block in block_order.iter().rev() {
            let ops: Vec<VCodeInst> = vcode.block_insns(block).collect();
            for &o in &ops {
                let at = offset(o);
                layout.offset.insert(o, at);
                layout.at.insert(at, o);
                layout.span = Some(
                    layout
                        .span
                        .map_or((at, at), |(lo, hi)| (lo.min(at), hi.max(at))),
                );
            }
            let start = ops.first().map(|o| layout.offset[o]).or(next);
            if let Some(&first) = ops.first() {
                layout.first_of.insert(first, block);
            }
            if let Some(start) = start {
                layout.block_start.insert(block, start);
                next = Some(start);
            }
        }
        layout
    }

    /// The number that a word holding `address` holds.
    fn address(&self, address: Address) -> Option<u32> {
        match address {
            Address::Pc(o) | Address::Insn(o) => self.offset.get(&o).copied(),
            Address::Block(block) => self.block_start.get(&block).copied(),
        }
    }

    fn label_address(&self, label: Label) -> Option<u32> {
        match label {
            Label::Block(block) => self.address(Address::Block(block)),
            Label::Insn(j) => self.address(Address::Insn(j)),
            Label::Function(_) | Label::SectionCodeUnit(_) => None,
        }
    }

    /// What a jump to `address` leads to.
    fn target(&self, vcode: &VCode<OpCode>, address: i64) -> Target {
        let Ok(address) = u32::try_from(address) else {
            return Target::Invalid;
        };
        match self.at.get(&address) {
            Some(&j) if is_op(vcode.insts[j], OpCode::JUMPDEST) => Target::Node(
                self.first_of
                    .get(&j)
                    .map_or(Node::Insn(j), |&block| Node::Block(block)),
            ),
            Some(_) => Target::Invalid,
            None => match self.span {
                Some((first, last)) if (first..=last).contains(&address) => Target::Invalid,
                _ => Target::Outside,
            },
        }
    }
}

/// The places that a jump by the word `Relative { table, base }` can lead to: the address `base`
/// plus each byte of the table, and `base` itself when the table has fewer than 32 lanes (the
/// bytes past the last one are zero). `None` when an address is not known.
fn relative_targets(
    vcode: &VCode<OpCode>,
    layout: &Layout,
    table: VCodeInst,
    base: Address,
) -> Option<Vec<Target>> {
    let (pc_inst, labels) = rel8_table(vcode, table)?;
    let base = i64::from(layout.address(base)?);
    let origin = i64::from(layout.address(Address::Pc(pc_inst))?);
    let mut addresses = Vec::with_capacity(labels.len() + 1);
    for label in &labels {
        addresses.push(base + i64::from(layout.label_address(*label)?) - origin);
    }
    if labels.len() < 32 {
        addresses.push(base);
    }
    addresses.sort_unstable();
    addresses.dedup();
    Some(
        addresses
            .into_iter()
            .map(|address| layout.target(vcode, address))
            .collect(),
    )
}

/// The places that the word `word` can lead to when the replay stops following it, as nodes: the
/// targets that a jump by it can reach. `Node::Unnamed` stands for every `JUMPDEST` that no
/// label names, which address arithmetic (`PC`, a `Rel8` table, a relative destination) can
/// reach. Empty for any other word.
fn escape_targets(vcode: &VCode<OpCode>, layout: &Layout, word: Word) -> Vec<Node> {
    match word {
        Word::BlockLabel(block) => vec![Node::Block(block)],
        Word::InsnLabel(j) => vec![Node::Insn(j)],
        Word::Table(table) => {
            let mut nodes: Vec<Node> = table_labels(vcode, table)
                .into_iter()
                .filter_map(Node::of_label)
                .collect();
            if rel8_table(vcode, table).is_some() {
                nodes.push(Node::Unnamed);
            }
            nodes
        }
        Word::Pc(_) => vec![Node::Unnamed],
        Word::Relative { table, base } => {
            let mut nodes = vec![Node::Unnamed];
            match relative_targets(vcode, layout, table, base) {
                Some(targets) => {
                    nodes.extend(targets.into_iter().filter_map(|target| match target {
                        Target::Node(node) => Some(node),
                        Target::Outside | Target::Invalid => None,
                    }))
                }
                None => nodes.extend(
                    table_labels(vcode, table)
                        .into_iter()
                        .filter_map(Node::of_label),
                ),
            }
            nodes
        }
        _ => Vec::new(),
    }
}

/// The words of `from` (bottom first) that a stack `kept` does not have at the same depth.
fn not_kept<'a>(kept: &'a [Word], from: &'a [Word]) -> impl Iterator<Item = Word> + 'a {
    from.iter()
        .enumerate()
        .filter(|&(index, word)| kept.get(index) != Some(word))
        .map(|(_, &word)| word)
}

/// Where the replay gets the words that opcodes produce, and the names of the words in which the
/// paths into a join differ.
trait Source {
    /// Called before the replay applies opcode `o` to a known stack.
    fn before(&mut self, _o: VCodeInst) {}
    /// Output `index` (0 is the top) of opcode `o`.
    fn produce(&mut self, o: VCodeInst, index: u8) -> Word;
    /// The number of results of the call whose continuation is the `JUMPDEST` `j`, when `j` is
    /// one.
    fn call_results(&mut self, j: VCodeInst) -> Option<usize>;
    /// The word at depth `depth` (0 is the top) after the join at the `JUMPDEST` `j`, where the
    /// paths that reach `j` hold different words. `height` is the number of words there.
    fn join_word(&mut self, j: VCodeInst, depth: usize, height: usize) -> Word;
}

/// The stack at the `JUMPDEST` `j`, from the stacks of the paths that reach it.
///
/// This is the only place that decides the stack at a point that several paths reach. `incoming`
/// holds one stack (bottom first) for each path whose stack is known, and `unknown_path` says
/// that some path reaches `j` with a stack that is not known. The rules, in order:
///
/// 1. With an unknown path the stack is unknown.
/// 2. With no path at all, no execution reaches `j` by a path that the replay sees.
/// 3. Paths of different heights give an unknown stack.
/// 4. Otherwise the stack is known. A word is the common word if every path has the same word
///    there, and `source.join_word` otherwise. Two temporaries are not the same word: each holds
///    some number, and nothing says that it is the same one.
fn meet(j: VCodeInst, incoming: &[&[Word]], unknown_path: bool, source: &mut dyn Source) -> State {
    if unknown_path {
        return State::Unknown;
    }
    let Some((first, rest)) = incoming.split_first() else {
        return State::Unreachable;
    };
    let height = first.len();
    if rest.iter().any(|stack| stack.len() != height) || height > usize::from(u16::MAX) {
        return State::Unknown;
    }
    State::Known(
        (0..height)
            .map(|index| {
                let word = first[index];
                if word != Word::Temporary && rest.iter().all(|stack| stack[index] == word) {
                    word
                } else {
                    source.join_word(j, height - 1 - index, height)
                }
            })
            .collect(),
    )
}

/// The step function: applies the opcodes of one block, in order.
struct Replay<'a> {
    vcode: &'a VCode<OpCode>,
    refs: &'a FxHashMap<VCodeInst, usize>,
    /// Where the opcodes are, to follow a relative destination.
    layout: &'a Layout,
    state: State,
    /// The stacks at jumps to labels of this block, per label.
    pending: FxHashMap<VCodeInst, Vec<Vec<Word>>>,
    /// How many references to each label were consumed in this block.
    consumed: FxHashMap<VCodeInst, usize>,
    /// Whether to note the transfers and escapes below.
    collect: bool,
    /// The transfers that opcodes made, in order, when `collect`.
    events: Vec<Event>,
    /// The places that a label or table word that the replay lost track of can lead to, when
    /// `collect`: a jump to them can come from anywhere.
    escapes: Vec<Node>,
    /// Whether an opcode left the replay without a stack that it could follow.
    died: bool,
}

/// Called for each opcode of a block with its position, the opcode and the state before it, after
/// the joins at the opcode have been resolved. Returns `false` to stop.
type Visit<'a> = &'a mut dyn FnMut(usize, VCodeInst, &mut State) -> bool;

impl<'a> Replay<'a> {
    fn new(
        vcode: &'a VCode<OpCode>,
        refs: &'a FxHashMap<VCodeInst, usize>,
        layout: &'a Layout,
        start: State,
    ) -> Self {
        Self {
            vcode,
            refs,
            layout,
            state: start,
            pending: FxHashMap::default(),
            consumed: FxHashMap::default(),
            collect: false,
            events: Vec::new(),
            escapes: Vec::new(),
            died: false,
        }
    }

    fn collecting(mut self) -> Self {
        self.collect = true;
        self
    }

    /// Resolves the join at a `JUMPDEST` that is the target of jumps of this function. The
    /// incoming stacks are the jumps that the replay saw and the fall-through if it is known; the
    /// join is unknown if the fall-through is unknown, or if some reference to the label was not
    /// consumed in this block with a known stack.
    fn arrive(&mut self, o: VCodeInst, source: &mut dyn Source) {
        if !is_op(self.vcode.insts[o], OpCode::JUMPDEST) {
            return;
        }
        let Some(&refs) = self.refs.get(&o) else {
            return;
        };
        let mut incoming = self.pending.remove(&o).unwrap_or_default();
        let mut unknown_path = self.consumed.get(&o).copied().unwrap_or(0) < refs;
        match std::mem::replace(&mut self.state, State::Unknown) {
            State::Known(stack) => incoming.push(stack),
            State::Unknown => unknown_path = true,
            State::Unreachable => {}
        }
        let incoming: Vec<&[Word]> = incoming.iter().map(Vec::as_slice).collect();
        self.state = meet(o, &incoming, unknown_path, source);
    }

    /// Applies opcode `o`. `next` is the opcode after it in the block.
    fn apply(&mut self, o: VCodeInst, next: Option<VCodeInst>, source: &mut dyn Source) {
        self.state = match std::mem::replace(&mut self.state, State::Unknown) {
            State::Known(stack) => {
                source.before(o);
                self.next_state(o, next, stack, source)
            }
            other => other,
        };
    }

    /// The word that `PUSH` opcode `o` pushes.
    fn pushed(&self, o: VCodeInst, source: &mut dyn Source) -> Word {
        match self.vcode.fixups.get(o) {
            Some((_, VCodeFixup::Label(label))) => match self.vcode.labels[*label] {
                Label::Insn(j) => Word::InsnLabel(j),
                Label::Block(block) => Word::BlockLabel(block),
                // A tagged push is the machine value that the allocator lists (a function
                // pointer); an untagged one is the address of a call or a tail jump.
                Label::Function(_) | Label::SectionCodeUnit(_) => match source.produce(o, 0) {
                    Word::Temporary => Word::Unit(o),
                    word => word,
                },
            },
            Some((_, VCodeFixup::JumpTable(_))) => Word::Table(o),
            Some((_, VCodeFixup::Sym(_))) => source.produce(o, 0),
            None => match source.produce(o, 0) {
                Word::Temporary => {
                    push_immediate_u256(self.vcode, o).map_or(Word::Temporary, Word::Constant)
                }
                word => word,
            },
        }
    }

    /// The state after `o`.
    fn next_state(
        &mut self,
        o: VCodeInst,
        next: Option<VCodeInst>,
        mut stack: Vec<Word>,
        source: &mut dyn Source,
    ) -> State {
        let op = self.vcode.insts[o];
        if is_op(op, OpCode::JUMPDEST) {
            return State::Known(stack);
        }
        if is_push(op) {
            stack.push(self.pushed(o, source));
            return State::Known(stack);
        }
        if let Some(depth) = dup_depth(op) {
            let Some(word) = stack
                .len()
                .checked_sub(depth)
                .and_then(|index| stack.get(index))
                .copied()
            else {
                return self.die(&stack);
            };
            stack.push(word);
            return State::Known(stack);
        }
        if let Some(depth) = swap_depth(op) {
            let len = stack.len();
            if len <= depth {
                return self.die(&stack);
            }
            stack.swap(len - 1, len - 1 - depth);
            return State::Known(stack);
        }
        if is_op(op, OpCode::POP) {
            return match stack.pop() {
                Some(_) => State::Known(stack),
                None => self.die(&stack),
            };
        }
        if is_op(op, OpCode::JUMPI) {
            let (Some(destination), Some(condition)) = (stack.pop(), stack.pop()) else {
                return self.die(&stack);
            };
            self.escape(condition);
            self.jump(o, destination, &stack);
            return State::Known(stack);
        }
        if is_op(op, OpCode::JUMP) {
            let Some(destination) = stack.pop() else {
                return self.die(&stack);
            };
            if let Some(j) = next
                && is_op(self.vcode.insts[j], OpCode::JUMPDEST)
                && let Some(results) = source.call_results(j)
                && let Some(position) = stack.iter().rposition(|word| *word == Word::InsnLabel(j))
            {
                // A call: the callee takes its arguments and the continuation, and leaves its
                // results, the first of them on top.
                self.escape(destination);
                for word in stack.split_off(position).into_iter().skip(1) {
                    self.escape(word);
                }
                for index in (0..results).rev() {
                    stack.push(source.produce(j, index as u8));
                }
                *self.consumed.entry(j).or_default() += 1;
                self.emit(o, Transfer::CallReturn(j), &stack);
                return State::Known(stack);
            }
            self.jump(o, destination, &stack);
            return State::Unreachable;
        }
        if is_non_fallthrough_terminal(op) {
            return State::Unreachable;
        }
        if is_op(op, OpCode::PC) {
            stack.push(Word::Pc(o));
            return State::Known(stack);
        }
        if is_op(op, OpCode::ADD)
            && let [.., x, y] = stack.as_slice()
            && let Some(word) = self.relative(*x, *y)
        {
            stack.truncate(stack.len() - 2);
            stack.push(word);
            return State::Known(stack);
        }
        let summary = opcode_stack_summary(op);
        let pops = usize::from(summary.min_before);
        let pushes = i32::from(summary.min_before) + i32::from(summary.delta);
        if !(0..=1).contains(&pushes) || stack.len() < pops {
            return self.die(&stack);
        }
        // A table word stays a table word only where the result is one of the table's lanes or
        // zero: `BYTE` with the table as the value (the second operand, the first is the index),
        // and `SHL` or `SHR` with the table as the shifted value (the second operand). Any other
        // label, table or address word that an opcode takes can be used from now on in ways that
        // the replay does not follow, and an opcode that computes a result from it makes an
        // address that can be any `JUMPDEST`, named or not.
        let keeps_lanes = matches!(op, OpCode::BYTE | OpCode::SHL | OpCode::SHR);
        let mut table = None;
        for (depth, word) in stack
            .split_off(stack.len() - pops)
            .into_iter()
            .rev()
            .enumerate()
        {
            match word {
                Word::Table(t) if keeps_lanes && depth == 1 && pushes == 1 => table = Some(t),
                other => self.consume(other, pushes == 1),
            }
        }
        if pushes == 1 {
            stack.push(match table {
                Some(table) => Word::Table(table),
                None => source.produce(o, 0),
            });
        }
        State::Known(stack)
    }

    /// The opcode `o` jumps to `destination`, with `stack` below it.
    fn jump(&mut self, o: VCodeInst, destination: Word, stack: &[Word]) {
        match destination {
            Word::BlockLabel(block) => self.emit(o, Transfer::Block(block), stack),
            Word::InsnLabel(j) => {
                self.record_jump(destination, stack);
                self.emit(o, Transfer::Insn(j), stack);
            }
            // The byte itself is the destination: an address below 256.
            Word::Table(table) if rel8_table(self.vcode, table).is_some() => {
                self.escape(destination);
                self.unknown_jump(o, stack);
            }
            Word::Relative { table, base } => self.jump_relative(o, table, base, stack),
            Word::Table(table) => {
                for label in table_labels(self.vcode, table) {
                    match label {
                        Label::Block(block) => self.emit(o, Transfer::Block(block), stack),
                        Label::Insn(j) => {
                            self.record_jump(Word::InsnLabel(j), stack);
                            self.emit(o, Transfer::Insn(j), stack);
                        }
                        Label::Function(_) | Label::SectionCodeUnit(_) => self.leave(o, stack),
                    }
                }
            }
            // A return, or a jump to another function or section unit.
            Word::ReturnAddress | Word::Unit(_) => self.leave(o, stack),
            // A jump to somewhere that the replay does not follow.
            _ => self.unknown_jump(o, stack),
        }
    }

    /// The opcode `o` jumps to `Relative { table, base }`, with `stack` below it: to the `JUMPDEST`
    /// at each address that the table's bytes can make (`relative_targets`).
    fn jump_relative(&mut self, o: VCodeInst, table: VCodeInst, base: Address, stack: &[Word]) {
        if !self.collect {
            return;
        }
        let Some(targets) = relative_targets(self.vcode, self.layout, table, base) else {
            self.escape(Word::Relative { table, base });
            return self.unknown_jump(o, stack);
        };
        for target in targets {
            match target {
                Target::Node(Node::Block(block)) => self.emit(o, Transfer::Block(block), stack),
                Target::Node(Node::Insn(j)) => self.emit(o, Transfer::Insn(j), stack),
                Target::Node(Node::Unnamed) | Target::Invalid => {}
                Target::Outside => self.leave(o, stack),
            }
        }
    }

    /// The opcode `o` jumps to an address that the replay does not know. It can reach any
    /// `JUMPDEST` that no label names, which only a computed address can reach.
    fn unknown_jump(&mut self, o: VCodeInst, stack: &[Word]) {
        self.escape_unnamed();
        self.leave(o, stack);
    }

    /// The sum of the words `x` and `y` when one is a table of `Rel8` bytes and the other an
    /// address: a destination at the address plus the byte.
    fn relative(&self, x: Word, y: Word) -> Option<Word> {
        let (table, address) = match (x, y) {
            (Word::Table(table), other) | (other, Word::Table(table)) => (table, other),
            _ => return None,
        };
        rel8_table(self.vcode, table)?;
        Some(Word::Relative {
            table,
            base: address_of(address)?,
        })
    }

    /// The function is left by `o`. Label words that stay on the stack can be used from then on.
    fn leave(&mut self, o: VCodeInst, stack: &[Word]) {
        self.emit(o, Transfer::Leave, stack);
        for &word in stack {
            self.escape(word);
        }
    }

    /// The replay lost the stack. Label words on it can be used from now on.
    fn die(&mut self, stack: &[Word]) -> State {
        self.died = true;
        for &word in stack {
            self.escape(word);
        }
        State::Unknown
    }

    fn emit(&mut self, at: VCodeInst, transfer: Transfer, stack: &[Word]) {
        if self.collect {
            self.events.push(Event {
                at,
                transfer,
                stack: stack.to_vec(),
            });
        }
    }

    /// An opcode takes `word` and computes `result` (or not) from it. The word escapes; and when
    /// it is an address and the opcode computes with it, the result can be any address, so every
    /// `JUMPDEST` that no label names can be reached.
    fn consume(&mut self, word: Word, result: bool) {
        if result && !escape_targets(self.vcode, self.layout, word).is_empty() {
            self.escape_unnamed();
        }
        self.escape(word);
    }

    /// Every `JUMPDEST` that no label names can be reached.
    fn escape_unnamed(&mut self) {
        if self.collect {
            self.escapes.push(Node::Unnamed);
        }
    }

    /// A label or table word is used in a way that the replay does not follow: every place that
    /// it can lead to can be reached by a jump that the replay does not see.
    fn escape(&mut self, word: Word) {
        if !self.collect {
            return;
        }
        self.escapes
            .extend(escape_targets(self.vcode, self.layout, word));
    }

    /// Notes the stack at a jump to a label of this function.
    fn record_jump(&mut self, destination: Word, stack: &[Word]) {
        if let Word::InsnLabel(j) = destination {
            self.pending.entry(j).or_default().push(stack.to_vec());
            *self.consumed.entry(j).or_default() += 1;
        }
    }
}

/// Replays the opcodes of `block`, starting from `start`. Calls `visit` with the position of each
/// opcode, the opcode and the state before it, after the joins at the opcode have been resolved.
/// `visit` returns `false` to stop, and the state is then `Unknown`. Returns the replay, whose
/// state is the state after the last opcode.
fn walk_block<'a>(
    mut replay: Replay<'a>,
    block: BlockId,
    source: &mut dyn Source,
    visit: Visit<'_>,
) -> Replay<'a> {
    let insts: Vec<VCodeInst> = replay.vcode.block_insns(block).collect();
    for (k, &o) in insts.iter().enumerate() {
        replay.arrive(o, source);
        if !visit(k, o, &mut replay.state) {
            replay.state = State::Unknown;
            return replay;
        }
        replay.apply(o, insts.get(k + 1).copied(), source);
    }
    replay
}

fn planned_word(word: PlannedWord) -> Option<Word> {
    match word {
        PlannedWord::Value { value, .. } => Some(Word::Value(value)),
        PlannedWord::ReturnAddress => Some(Word::ReturnAddress),
        PlannedWord::CallContinuation => None,
    }
}

/// The words of a planned stack, bottom first, or `None` when it lists a call continuation, which
/// no instruction starts with.
fn planned_stack(record: &[PlannedWord]) -> Option<Vec<Word>> {
    record
        .iter()
        .rev()
        .map(|&word| planned_word(word))
        .collect()
}

/// The number of blocks of `vcode` whose stack allocation pass P could not confirm.
pub(crate) fn unconfirmed_blocks(vcode: &VCode<OpCode>) -> u32 {
    let blocks: FxHashSet<BlockId> = vcode
        .stack_capture_faults
        .iter()
        .map(|&(block, ..)| block)
        .collect();
    u32::try_from(blocks.len()).unwrap_or(u32::MAX)
}

/// Pass P. Identifies the words that the opcodes of `vcode` produce, and the words in which the
/// paths into a join differ, on the code as the allocator planned it. It stores the result in
/// `vcode.stack_words` and `vcode.stack_join_words`, and the blocks whose start stack was checked
/// in `vcode.stack_checked_entries`.
///
/// Call this right after lowering, before any pass rewrites the code. On this code each
/// instruction's opcodes are contiguous in its block and the allocator's record holds at the
/// start of each instruction. A disagreement between the replay and a record is a defect of the
/// capture, never of the input: the block is listed in `vcode.stack_capture_faults`, a warning is
/// logged, and the block keeps no tag and no checked start, so it has no records. Nothing panics.
pub(crate) fn identify_words(
    vcode: &mut VCode<OpCode>,
    block_order: &[BlockId],
    planned: &PlannedStacks,
    func: FuncRef,
) {
    let refs = label_refs(vcode);

    let mut stack_words = FxHashMap::default();
    let mut join_words = FxHashMap::default();
    let mut checked = FxHashSet::default();
    let mut faults = Vec::new();
    for &block in block_order {
        let Some(insts) = planned.block_insts.get(&block) else {
            continue;
        };
        let identified = IdentifyBlock {
            vcode,
            refs: &refs,
            planned,
            block,
            insts,
        }
        .run();
        match identified {
            Ok(identified) => {
                stack_words.extend(identified.words);
                join_words.extend(identified.joins);
                checked.insert(block);
            }
            Err(fault) => {
                warn!(
                    func = ?func,
                    block = ?block,
                    inst = ?fault.inst,
                    kind = ?fault.kind,
                    "stack plan capture disagrees with the lowered code: {}",
                    fault.detail
                );
                faults.push((block, fault.inst, fault.kind));
            }
        }
    }
    vcode.stack_words = stack_words;
    vcode.stack_join_words = join_words;
    vcode.stack_checked_entries = checked;
    vcode.stack_capture_faults = faults;
}

/// What pass P found for one block that it could confirm.
struct Identified {
    words: Vec<(VCodeInst, ProducedWords<OpCode>)>,
    joins: Vec<(VCodeInst, JoinWords)>,
}

/// A disagreement between the allocator's stacks and the lowered code, in one block.
struct BlockFault {
    inst: Option<InstId>,
    kind: StackCaptureFault,
    detail: String,
}

impl BlockFault {
    fn new(inst: Option<InstId>, kind: StackCaptureFault, detail: impl Into<String>) -> Self {
        Self {
            inst,
            kind,
            detail: detail.into(),
        }
    }
}

/// What a binding of pass P is the binding of.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum WordKey {
    /// Output `index` of opcode `o`.
    Output(VCodeInst, u8),
    /// The word at `depth` after the join at `j`.
    Joined(VCodeInst, u16),
}

struct IdentifyBlock<'a> {
    vcode: &'a VCode<OpCode>,
    refs: &'a FxHashMap<VCodeInst, usize>,
    planned: &'a PlannedStacks,
    block: BlockId,
    /// The instructions of the block that have a record, in layout order. Not empty.
    insts: &'a [InstId],
}

impl IdentifyBlock<'_> {
    fn record(&self, index: usize) -> &[PlannedWord] {
        &self.planned.before[&self.insts[index]]
    }

    /// The `JUMPDEST`s of the block that a call returns to, with the number of results of the
    /// call. Their tags are registered before the replay, from the code alone, so that they exist
    /// whether or not the replay follows the call.
    fn continuations(&self) -> FxHashMap<VCodeInst, usize> {
        let ops: Vec<VCodeInst> = self.vcode.block_insns(self.block).collect();
        let mut continuations = FxHashMap::default();
        for pair in ops.windows(2) {
            let (jump, target) = (pair[0], pair[1]);
            if !is_op(self.vcode.insts[jump], OpCode::JUMP)
                || !is_op(self.vcode.insts[target], OpCode::JUMPDEST)
                || self.refs.get(&target).copied().unwrap_or(0) == 0
            {
                continue;
            }
            if let Some(call) = self.vcode.inst_ir[target].expand()
                && let Some(&results) = self.planned.call_results.get(&call)
                && results <= usize::from(u8::MAX)
            {
                continuations.insert(target, results);
            }
        }
        continuations
    }

    fn run(&self) -> Result<Identified, BlockFault> {
        let first = self.insts[0];
        let Some(start) = planned_stack(self.record(0)) else {
            return Err(BlockFault::new(
                Some(first),
                StackCaptureFault::ContinuationInRecord,
                "the block starts with a call continuation",
            ));
        };

        let vcode = self.vcode;
        let mut bindings: FxHashMap<WordKey, ValueId> = FxHashMap::default();
        let continuations = self.continuations();
        let mut source = IdentifySource {
            outputs: continuations
                .iter()
                .map(|(&j, &results)| (j, results as u8))
                .collect(),
            continuations,
            joins: FxHashMap::default(),
        };

        // The first instruction of the block that has not been synchronized with its record.
        let mut next = 0;
        let mut prefix_checked = false;
        let mut previous_owner: Option<InstId> = None;
        let mut fault: Option<BlockFault> = None;
        let mut visit = |_: usize, o: VCodeInst, state: &mut State| -> bool {
            let owner = vcode.inst_ir[o].expand();
            let starts_run = owner.is_some() && owner != previous_owner;
            previous_owner = owner;
            let Some(owner) = owner.filter(|_| starts_run) else {
                return true;
            };
            let Some(index) = self.insts.iter().position(|&inst| inst == owner) else {
                fault = Some(BlockFault::new(
                    Some(owner),
                    StackCaptureFault::InstWithoutRecord,
                    "an instruction that emits opcodes has no record",
                ));
                return false;
            };
            if index < next {
                fault = Some(BlockFault::new(
                    Some(owner),
                    StackCaptureFault::RunsNotContiguous,
                    "the opcodes of an instruction are not contiguous",
                ));
                return false;
            }
            for k in next..=index {
                if let Err(found) = self.synchronize(k, !prefix_checked, state, &mut bindings) {
                    fault = Some(found);
                    return false;
                }
                prefix_checked = true;
            }
            next = index + 1;
            true
        };

        // The code is as lowered: no `Rel8` table exists yet, so no address needs a layout.
        let layout = Layout::default();
        let mut end = walk_block(
            Replay::new(vcode, self.refs, &layout, State::Known(start)),
            self.block,
            &mut source,
            &mut visit,
        )
        .state;
        if let Some(fault) = fault {
            return Err(fault);
        }
        // The remaining instructions emit no opcode, and share the stack after the last opcode.
        for k in next..self.insts.len() {
            self.synchronize(k, !prefix_checked, &mut end, &mut bindings)?;
            prefix_checked = true;
        }

        let words = source
            .outputs
            .into_iter()
            .map(|(o, count)| {
                let values: SmallVec<[Option<ValueId>; 1]> = (0..count)
                    .map(|index| bindings.get(&WordKey::Output(o, index)).copied())
                    .collect();
                (
                    o,
                    ProducedWords {
                        op: vcode.insts[o],
                        block: self.block,
                        values,
                    },
                )
            })
            .collect();
        let joins = source
            .joins
            .into_iter()
            .map(|(j, (height, depths))| {
                let mut values: SmallVec<[(u16, Option<ValueId>); 2]> = depths
                    .into_iter()
                    .map(|depth| (depth, bindings.get(&WordKey::Joined(j, depth)).copied()))
                    .collect();
                values.sort_unstable_by_key(|&(depth, _)| depth);
                (
                    j,
                    JoinWords {
                        block: self.block,
                        height,
                        values,
                    },
                )
            })
            .collect();
        Ok(Identified { words, joins })
    }

    /// Compares the state that the replay has reached with the allocator's record `k`, the stack
    /// before the instruction `self.insts[k]`, and continues from the record. A word that an
    /// opcode produced, or that a join named, takes the value that the record lists at its
    /// place. Two values at one place must hold the same number.
    ///
    /// With `first`, the opcodes before the first instruction (the function entry sequence, a
    /// lazy frame setup) have run, and they must have left the block's start stack exactly as
    /// they found it: no word of the state may be unidentified.
    fn synchronize(
        &self,
        k: usize,
        first: bool,
        state: &mut State,
        bindings: &mut FxHashMap<WordKey, ValueId>,
    ) -> Result<(), BlockFault> {
        let inst = self.insts[k];
        let Some(words) = planned_stack(self.record(k)) else {
            return Err(BlockFault::new(
                Some(inst),
                StackCaptureFault::ContinuationInRecord,
                "a record lists a call continuation",
            ));
        };
        if first {
            if *state != State::Known(words.clone()) {
                return Err(BlockFault::new(
                    Some(inst),
                    StackCaptureFault::PrefixChangesStack,
                    "the opcodes before the first instruction change the stack, or the stack is not known there",
                ));
            }
        } else if let State::Known(stack) = &*state {
            self.compare(stack, &words, bindings)
                .map_err(|what| BlockFault::new(Some(inst), StackCaptureFault::Conflict, what))?;
        }
        *state = State::Known(words);
        Ok(())
    }

    /// Checks `stack`, the stack that the replay has reached, against `record`, the allocator's
    /// stack before an instruction, both bottom first. On success the words of the replay that
    /// were not identified take the values of the record.
    fn compare(
        &self,
        stack: &[Word],
        record: &[Word],
        bindings: &mut FxHashMap<WordKey, ValueId>,
    ) -> Result<(), String> {
        if stack.len() != record.len() {
            return Err(format!(
                "the replayed stack has {} words and the record {}",
                stack.len(),
                record.len()
            ));
        }
        let mut found: FxHashMap<WordKey, ValueId> = FxHashMap::default();
        let mut bind = |key: WordKey, want: ValueId| -> Result<(), String> {
            let earlier = bindings.get(&key).or_else(|| found.get(&key)).copied();
            match earlier {
                Some(earlier) if !self.planned.same_number(earlier, want) => Err(format!(
                    "{key:?} is {earlier:?} and the record has {want:?}"
                )),
                Some(_) => Ok(()),
                None => {
                    found.insert(key, want);
                    Ok(())
                }
            }
        };
        for (word, expected) in stack.iter().zip(record) {
            match (*word, *expected) {
                (Word::Value(have), Word::Value(want)) => {
                    if !self.planned.same_number(have, want) {
                        return Err(format!(
                            "{have:?} is replayed where the record has {want:?}"
                        ));
                    }
                }
                (Word::ReturnAddress, Word::ReturnAddress) => {}
                (Word::Produced(o, index), Word::Value(want)) => {
                    bind(WordKey::Output(o, index), want)?;
                }
                (Word::Joined(j, depth), Word::Value(want)) => {
                    bind(WordKey::Joined(j, depth), want)?;
                }
                (have, want) => {
                    return Err(format!(
                        "{have:?} is replayed where the record has {want:?}"
                    ));
                }
            }
        }
        bindings.extend(found);
        Ok(())
    }
}

/// The words of pass P: an opcode's output is `Produced`, a word in which the paths into a join
/// differ is `Joined`, and the identity of either is found later.
struct IdentifySource {
    /// How many outputs each opcode produced, for the opcodes that produced any. A call
    /// continuation has one output per result of the call from the start.
    outputs: FxHashMap<VCodeInst, u8>,
    /// The `JUMPDEST`s that a call returns to, with the number of results of the call.
    continuations: FxHashMap<VCodeInst, usize>,
    /// The height and the differing depths of each join that the replay resolved.
    joins: FxHashMap<VCodeInst, (usize, Vec<u16>)>,
}

impl Source for IdentifySource {
    fn produce(&mut self, o: VCodeInst, index: u8) -> Word {
        let count = self.outputs.entry(o).or_default();
        *count = (*count).max(index.saturating_add(1));
        Word::Produced(o, index)
    }

    fn call_results(&mut self, j: VCodeInst) -> Option<usize> {
        self.continuations.get(&j).copied()
    }

    fn join_word(&mut self, j: VCodeInst, depth: usize, height: usize) -> Word {
        let depth = u16::try_from(depth).unwrap_or(u16::MAX);
        self.joins
            .entry(j)
            .or_insert((height, Vec::new()))
            .1
            .push(depth);
        Word::Joined(j, depth)
    }
}

// ---- the reference and the code as emitted ---------------------------------------------------

/// The key of opcode `o`, for recognizing a copy of it, or `None` when it has none and never
/// equals any opcode: a relocation of a symbol or of a jump table, and `PC`, whose value depends
/// on where it is.
fn opcode_key(vcode: &VCode<OpCode>, o: VCodeInst) -> Option<OpcodeKey> {
    let op = vcode.insts[o];
    if is_op(op, OpCode::PC) {
        return None;
    }
    if !is_push(op) {
        return Some(OpcodeKey {
            op: op as u8,
            imm: SmallVec::new(),
            label: None,
        });
    }
    let push = OpCode::PUSH1 as u8;
    match vcode.fixups.get(o) {
        Some((_, VCodeFixup::Label(label))) => Some(OpcodeKey {
            op: push,
            imm: SmallVec::new(),
            label: Some(vcode.labels[*label]),
        }),
        Some(_) => None,
        None => {
            let be = push_immediate_u256(vcode, o)?.to_big_endian();
            let first = be.iter().position(|&byte| byte != 0).unwrap_or(be.len());
            Some(OpcodeKey {
                op: push,
                imm: be[first..].iter().copied().collect(),
                label: None,
            })
        }
    }
}

fn boundary_word(word: Word) -> Option<BoundaryWord> {
    match word {
        Word::Value(value) => Some(BoundaryWord::Value(value)),
        Word::ReturnAddress => Some(BoundaryWord::ReturnAddress),
        Word::Constant(number) => Some(BoundaryWord::Constant(number)),
        _ => None,
    }
}

fn word_of(word: BoundaryWord) -> Word {
    match word {
        BoundaryWord::Value(value) => Word::Value(value),
        BoundaryWord::ReturnAddress => Word::ReturnAddress,
        BoundaryWord::Constant(number) => Word::Constant(number),
    }
}

/// How a path relates to the reference code.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Mode {
    /// The path runs the anchor block's own code. `next` is one past the highest position in the
    /// anchor's code of an own opcode that has run.
    Attached { next: usize },
    /// The path runs a copy of the anchor block's code (from another block, a clone, or a folded
    /// duplicate). Each opcode must equal the reference opcode at `next`, and takes its tag.
    Borrowing { next: usize },
    /// The correspondence is not known. Words keep the identities that they carry, and new words
    /// are temporaries. A lost path never matches a transfer of the reference again.
    Lost,
}

/// One possible correspondence of a path with the reference code, and the stack on the path.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct Context {
    /// The reference block that the path stands for.
    anchor: Option<BlockId>,
    mode: Mode,
    /// Bottom first.
    stack: Vec<Word>,
}

/// The most contexts that one point keeps before they are replaced by one lost context. After the
/// replacement the identities of words computed on those paths can be lost, at every
/// optimization level, even where the stacks have equal depth.
const MAX_CONTEXTS: usize = 64;

/// Names the words that opcodes produce on one path, by the tags of pass P and the path's
/// correspondence with the reference.
struct ContextSource<'a> {
    vcode: &'a VCode<OpCode>,
    boundaries: &'a StackBoundaries,
    anchor: Option<BlockId>,
    mode: Mode,
    /// The reference opcode that the opcode being applied stands for, in `Borrowing`.
    aligned: Option<VCodeInst>,
}

impl<'a> ContextSource<'a> {
    fn new(
        vcode: &'a VCode<OpCode>,
        boundaries: &'a StackBoundaries,
        anchor: Option<BlockId>,
        mode: Mode,
    ) -> Self {
        Self {
            vcode,
            boundaries,
            anchor,
            mode,
            aligned: None,
        }
    }

    /// The tag of `reference`, if it is in the anchor block and the opcode `o` still has the
    /// operation that produced the words.
    fn tag(&self, reference: VCodeInst, o: VCodeInst) -> Option<&'a ProducedWords<OpCode>> {
        self.vcode.stack_words.get(&reference).filter(|tag| {
            Some(tag.block) == self.anchor && same_output(tag.op, self.vcode.insts[o])
        })
    }
}

impl Source for ContextSource<'_> {
    fn before(&mut self, o: VCodeInst) {
        self.aligned = None;
        let Some(anchor) = self.anchor else {
            return;
        };
        match self.mode {
            Mode::Attached { next } => {
                if let Some(&(block, k)) = self.boundaries.position.get(&o)
                    && block == anchor
                {
                    self.mode = Mode::Attached {
                        next: next.max(k + 1),
                    };
                }
            }
            Mode::Borrowing { next } => {
                if is_op(self.vcode.insts[o], OpCode::JUMPDEST) {
                    return;
                }
                let jumpdest = OpCode::JUMPDEST as u8;
                let aligned = self.boundaries.code.get(&anchor).and_then(|code| {
                    let at = (next..code.len())
                        .find(|&at| code[at].1.as_ref().is_none_or(|key| key.op != jumpdest))?;
                    let (reference, key) = &code[at];
                    (key.as_ref()? == &opcode_key(self.vcode, o)?).then_some((*reference, at))
                });
                match aligned {
                    Some((reference, at)) => {
                        self.aligned = Some(reference);
                        self.mode = Mode::Borrowing { next: at + 1 };
                    }
                    None => self.mode = Mode::Lost,
                }
            }
            Mode::Lost => {}
        }
    }

    fn produce(&mut self, o: VCodeInst, index: u8) -> Word {
        let tag = match self.mode {
            Mode::Attached { .. } => self.tag(o, o),
            Mode::Borrowing { next } => {
                let reference = if is_op(self.vcode.insts[o], OpCode::JUMPDEST) {
                    // The continuation of a call: the `JUMPDEST` that the reference has after the
                    // call's `JUMP`.
                    self.anchor
                        .and_then(|anchor| self.boundaries.code.get(&anchor))
                        .and_then(|code| code.get(next))
                        .map(|&(reference, _)| reference)
                } else {
                    self.aligned
                };
                reference.and_then(|reference| self.tag(reference, o))
            }
            Mode::Lost => None,
        };
        tag.and_then(|tag| tag.values.get(usize::from(index)).copied().flatten())
            .map_or(Word::Temporary, Word::Value)
    }

    fn call_results(&mut self, j: VCodeInst) -> Option<usize> {
        self.vcode
            .stack_words
            .get(&j)
            .filter(|tag| is_op(tag.op, OpCode::JUMPDEST))
            .map(|tag| tag.values.len())
    }

    /// The machine value that pass P found for the word, if the `JUMPDEST` is still in its block
    /// and the paths into it still arrive with the same height. The peephole pass treats a label
    /// target as a barrier and keeps the number that each path holds there, so a word that held
    /// one value on every path in the code as planned still does.
    ///
    /// No pass that runs after the first peephole pass changes the block of such a `JUMPDEST`, the
    /// `JUMPDEST` or the jumps into it while keeping the height. A pass that does makes this
    /// check fail, and the joined word is a temporary: a loss, never an error.
    fn join_word(&mut self, j: VCodeInst, depth: usize, height: usize) -> Word {
        self.vcode
            .stack_join_words
            .get(&j)
            .filter(|join| {
                Some(join.block) == self.anchor
                    && is_op(self.vcode.insts[j], OpCode::JUMPDEST)
                    && join.height == height
            })
            .and_then(|join| {
                join.values
                    .iter()
                    .find(|&&(at, _)| usize::from(at) == depth)
                    .and_then(|&(_, value)| value)
            })
            .map_or(Word::Temporary, Word::Value)
    }
}

/// Names no word: every word in which paths differ is a temporary.
struct Unnamed;

impl Source for Unnamed {
    fn produce(&mut self, _: VCodeInst, _: u8) -> Word {
        Word::Temporary
    }

    fn call_results(&mut self, _: VCodeInst) -> Option<usize> {
        None
    }

    fn join_word(&mut self, _: VCodeInst, _: usize, _: usize) -> Word {
        Word::Temporary
    }
}

/// The meet of the stacks of several paths that reach one point, with no name for a word in which
/// they differ.
fn meet_unnamed(stacks: &[&[Word]]) -> State {
    meet(VCodeInst::from_u32(0), stacks, false, &mut Unnamed)
}

/// Whether the word `w` of the code as emitted holds the number that the word `s` of the
/// reference holds. Never for a temporary.
fn same_word(planned: &PlannedStacks, w: Word, s: BoundaryWord) -> bool {
    match (w, s) {
        (Word::Value(a), BoundaryWord::Value(b)) => planned.same_number(a, b),
        (Word::Value(a), BoundaryWord::Constant(k))
        | (Word::Constant(k), BoundaryWord::Value(a)) => planned.immediates.get(&a) == Some(&k),
        (Word::Constant(a), BoundaryWord::Constant(b)) => a == b,
        (Word::ReturnAddress, BoundaryWord::ReturnAddress) => true,
        _ => false,
    }
}

/// Matches the stack `f` of a path (bottom first) with the stack `s` of a transfer of the
/// reference, allowing words in a band that the reference does not have (retained literals sit
/// there). Returns the split `x`: the bottom `x` words of `s` match the bottom of `f`, the rest
/// of `s` matches the top of `f`, and `f[x..x + extra]` is the band, with
/// `extra = f.len() - s.len()`. It is the largest split that works. Any split is sound: every
/// aligned word equals the reference's word, and every band word keeps its own identity.
fn band_match(planned: &PlannedStacks, f: &[Word], s: &[BoundaryWord]) -> Option<usize> {
    if f.len() < s.len() {
        return None;
    }
    let from_bottom = f
        .iter()
        .zip(s)
        .take_while(|&(&w, &b)| same_word(planned, w, b))
        .count();
    let from_top = f
        .iter()
        .rev()
        .zip(s.iter().rev())
        .take_while(|&(&w, &b)| same_word(planned, w, b))
        .count();
    let x = from_bottom.min(s.len());
    (s.len() - x <= from_top).then_some(x)
}

/// Whether the reference blocks `x` and `y` have the same operations in the same order.
fn same_code(boundaries: &StackBoundaries, x: BlockId, y: BlockId) -> bool {
    let (Some(code_x), Some(code_y)) = (boundaries.code.get(&x), boundaries.code.get(&y)) else {
        return false;
    };
    code_x.len() == code_y.len()
        && code_x
            .iter()
            .zip(code_y)
            .all(|((_, a), (_, b))| a.is_some() && a == b)
}

/// Whether `code[from..at]` of the reference block `block` is exactly `PUSH @target; JUMP`: a
/// jump that a later pass elided because `target` now follows.
fn elided_jump(
    boundaries: &StackBoundaries,
    block: BlockId,
    from: usize,
    at: usize,
    target: BlockId,
) -> bool {
    let Some(code) = boundaries.code.get(&block) else {
        return false;
    };
    at == from + 2
        && matches!(
            (code.get(from), code.get(from + 1)),
            (Some((_, Some(push))), Some((_, Some(jump))))
                if push.op == OpCode::PUSH1 as u8
                    && push.label == Some(Label::Block(target))
                    && jump.op == OpCode::JUMP as u8
        )
}

/// The contexts with which a path enters block `to` of the code as emitted, from the transfer
/// that `ctx` makes (the stack in `ctx` is the stack at the transfer).
///
/// Each transfer of the reference block that the path stands for is a candidate when it leads to
/// `to`, or to a block with the same code that a pass folded into `to` (one that `present` says is
/// no longer in the code); when the path has run the block's code up to the transfer (or up to a
/// jump that a pass elided); and when the stacks match word for word. A candidate re-establishes the allocator's stack at its target. With several
/// candidates all are kept. With none the path keeps its stack and loses its place: a path that
/// ran the block's own code now runs a copy of it.
fn transfer(
    ctx: &Context,
    to: BlockId,
    boundaries: &StackBoundaries,
    planned: &PlannedStacks,
    present: &dyn Fn(BlockId) -> bool,
) -> Vec<Context> {
    let mut out: Vec<Context> = Vec::new();
    if let (Some(q), false) = (ctx.anchor, ctx.mode == Mode::Lost) {
        for exit in boundaries.exits.get(&q).into_iter().flatten() {
            let target = exit.target;
            // A jump to a block other than the target stands for the transfer only if a pass
            // folded the target into it, which removes the target from the code. While the target
            // is still there, a jump to another block with the same code is that block's own
            // transfer: the two blocks can have different successors by falling through.
            if target != to
                && (present(target)
                    || !boundaries.entries.contains_key(&to)
                    || !same_code(boundaries, to, target))
            {
                continue;
            }
            let Some(entry) = boundaries.entries.get(&target) else {
                continue;
            };
            // The path has run the block's code up to `next`, so a transfer that it makes is the
            // one at that place, or at the end of a jump that a pass elided. A transfer that comes
            // earlier is one that the path passed without taking, and one that comes later is one
            // that it has not reached.
            let positioned = match ctx.mode {
                Mode::Attached { next } | Mode::Borrowing { next } => {
                    next == exit.at || elided_jump(boundaries, q, next, exit.at, target)
                }
                Mode::Lost => false,
            };
            if !positioned {
                continue;
            }
            let Some(split) = band_match(planned, &ctx.stack, &exit.stack) else {
                continue;
            };
            let extra = ctx.stack.len() - exit.stack.len();
            let entry: Vec<Word> = entry.iter().copied().map(word_of).collect();
            let stack = if extra == 0 {
                entry
            } else if entry.len() == exit.stack.len() {
                let mut stack = entry[..split].to_vec();
                stack.extend_from_slice(&ctx.stack[split..split + extra]);
                stack.extend_from_slice(&entry[split..]);
                stack
            } else {
                continue;
            };
            let found = Context {
                anchor: Some(target),
                mode: if target == to {
                    Mode::Attached { next: 0 }
                } else {
                    Mode::Borrowing { next: 0 }
                },
                stack,
            };
            if !out.contains(&found) {
                out.push(found);
            }
        }
    }
    if out.is_empty() {
        let mut kept = ctx.clone();
        if let Mode::Attached { next } = kept.mode {
            kept.mode = Mode::Borrowing { next };
        }
        out.push(kept);
    }
    out
}

/// Records the boundaries of the reference code in `vcode.stack_boundaries`: the opcodes of each
/// block with their keys, and, for each block whose start stack was checked, the stack at its
/// start and on each transfer that leaves it.
///
/// Call this right after the first peephole pass, before any pass that runs only above
/// optimization level 0, and only when stack plans are captured. Each block is replayed once
/// from its planned start with one context attached to it, so at level 0, where the emitted code
/// is this code, nothing changes.
pub(crate) fn capture_boundaries(
    vcode: &mut VCode<OpCode>,
    block_order: &[BlockId],
    planned: &PlannedStacks,
) {
    let refs = label_refs(vcode);
    // The reference is the code before the passes that make `PC` and relative destinations (the
    // `Rel8` compression and retained literals run after it), so no address needs a layout.
    let layout = Layout::default();
    let mut boundaries = StackBoundaries::default();
    for &block in block_order {
        let code: Vec<(VCodeInst, Option<OpcodeKey>)> = vcode
            .block_insns(block)
            .map(|o| (o, opcode_key(vcode, o)))
            .collect();
        for (k, &(o, _)) in code.iter().enumerate() {
            boundaries.position.insert(o, (block, k));
        }
        boundaries.code.insert(block, code);
    }

    let mut entries = FxHashMap::default();
    let mut exits: FxHashMap<BlockId, Vec<BoundaryExit>> = FxHashMap::default();
    let mut internal_jumps = FxHashSet::default();
    for (index, &block) in block_order.iter().enumerate() {
        if !vcode.stack_checked_entries.contains(&block) {
            continue;
        }
        let Some(start) = planned
            .block_insts
            .get(&block)
            .and_then(|insts| planned.before.get(insts.first()?))
            .and_then(|record| planned_stack(record))
        else {
            continue;
        };
        let Some(entry) = start
            .iter()
            .map(|&word| boundary_word(word))
            .collect::<Option<Vec<_>>>()
        else {
            continue;
        };
        entries.insert(block, entry);

        let mut source =
            ContextSource::new(vcode, &boundaries, Some(block), Mode::Attached { next: 0 });
        let replay = Replay::new(vcode, &refs, &layout, State::Known(start)).collecting();
        let replay = walk_block(replay, block, &mut source, &mut |_, _, _| true);

        let block_exits = exits.entry(block).or_default();
        for event in &replay.events {
            let at = boundaries
                .position
                .get(&event.at)
                .map_or(0, |&(_, k)| k + 1);
            match event.transfer {
                Transfer::Block(target) => {
                    if let Some(stack) = event
                        .stack
                        .iter()
                        .map(|&word| boundary_word(word))
                        .collect::<Option<Vec<_>>>()
                    {
                        block_exits.push(BoundaryExit { target, at, stack });
                    }
                }
                Transfer::Insn(j) | Transfer::CallReturn(j) => {
                    internal_jumps.insert((event.at, j));
                }
                Transfer::Leave => {}
            }
        }
        // The block falls into the next one of the layout when its last opcode lets it.
        let code = &boundaries.code[&block];
        if let (State::Known(stack), Some(&next)) = (&replay.state, block_order.get(index + 1))
            && code
                .last()
                .is_none_or(|&(o, _)| may_fall_through(vcode.insts[o]))
            && let Some(stack) = stack
                .iter()
                .map(|&word| boundary_word(word))
                .collect::<Option<Vec<_>>>()
        {
            block_exits.push(BoundaryExit {
                target: next,
                at: code.len(),
                stack,
            });
        }
    }
    boundaries.entries = entries;
    boundaries.exits = exits;
    boundaries.internal_jumps = internal_jumps;
    vcode.stack_boundaries = boundaries;
}

/// One word of an exported record.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum EmittedWord {
    Value(ValueId),
    ReturnAddress,
    /// The address that a callee being called returns to.
    CallContinuation,
    Temporary,
}

/// The stack before one opcode of the emitted code of a function.
pub(crate) struct EmittedStack {
    /// The opcode the stack is before.
    pub(crate) at: VCodeInst,
    /// The words, top first.
    pub(crate) words: Vec<EmittedWord>,
    /// The instruction whose liveness decides which words are dead here: the first of the
    /// instructions that still have opcodes to run at this point, in layout order. `None` when
    /// the point is not in a block of the reference or a path that reaches it is not in its own
    /// block's code: nothing is known to be dead there.
    pub(crate) pending_inst: Option<InstId>,
}

/// What the analysis knows about one node.
#[derive(Clone, Debug)]
enum NodeState {
    /// The contexts of the paths that reach the node.
    Contexts(Vec<Context>),
    /// More than `MAX_CONTEXTS` contexts, replaced by one lost context.
    Collapsed(Context),
    /// Some execution reaches the node with a stack that the analysis does not know.
    Unknown,
}

/// Where a segment goes when it ends without a transfer.
enum Following {
    Segment(Node),
    Block(BlockId),
    Nothing,
}

/// A run of opcodes of one block of the emitted code that starts at the block start or at a
/// label-target `JUMPDEST`, and ends before the next such `JUMPDEST` or at the block end.
#[derive(Clone, Copy)]
struct Segment {
    block: BlockId,
    start: usize,
    end: usize,
}

/// The analysis of the code as emitted of one function: the contexts that reach each segment.
struct Analysis<'a> {
    vcode: &'a VCode<OpCode>,
    planned: &'a PlannedStacks,
    boundaries: &'a StackBoundaries,
    refs: &'a FxHashMap<VCodeInst, usize>,
    layout: &'a Layout,
    /// The blocks in layout order.
    block_order: Vec<BlockId>,
    /// The nodes that start with a `JUMPDEST` that no label names, and whether they are unknown
    /// already. Only address arithmetic reaches them (see `Node::Unnamed`).
    unnamed: Vec<Node>,
    unnamed_unknown: bool,
    /// The opcodes of each block.
    ops: FxHashMap<BlockId, Vec<VCodeInst>>,
    /// The segments of each block, in order.
    nodes: FxHashMap<BlockId, Vec<Node>>,
    segments: FxHashMap<Node, Segment>,
    /// The node that starts at a label-target `JUMPDEST`.
    start_node: FxHashMap<VCodeInst, Node>,
    /// The block that follows each block in the layout.
    next_block: FxHashMap<BlockId, BlockId>,
    states: FxHashMap<Node, NodeState>,
    queue: VecDeque<Node>,
    queued: FxHashSet<Node>,
}

/// The most node visits one analysis makes before it gives up and knows nothing. Termination does
/// not depend on it; it keeps a defect from turning into a hang. A function that exceeds it has no
/// records, at every optimization level, and the compiler does not report that separately.
const MAX_VISITS: usize = 200_000;

impl<'a> Analysis<'a> {
    fn new(
        vcode: &'a VCode<OpCode>,
        block_order: &[BlockId],
        planned: &'a PlannedStacks,
        refs: &'a FxHashMap<VCodeInst, usize>,
        layout: &'a Layout,
    ) -> Self {
        let mut analysis = Self {
            vcode,
            planned,
            boundaries: &vcode.stack_boundaries,
            refs,
            layout,
            block_order: block_order.to_vec(),
            unnamed: Vec::new(),
            unnamed_unknown: false,
            ops: FxHashMap::default(),
            nodes: FxHashMap::default(),
            segments: FxHashMap::default(),
            start_node: FxHashMap::default(),
            next_block: FxHashMap::default(),
            states: FxHashMap::default(),
            queue: VecDeque::new(),
            queued: FxHashSet::default(),
        };
        for pair in block_order.windows(2) {
            analysis.next_block.insert(pair[0], pair[1]);
        }
        for &block in block_order {
            let ops: Vec<VCodeInst> = vcode.block_insns(block).collect();
            let mut starts = vec![0];
            starts.extend((1..ops.len()).filter(|&k| analysis.is_jump_target(ops[k])));
            let mut nodes = Vec::new();
            for (n, &start) in starts.iter().enumerate() {
                let end = starts.get(n + 1).copied().unwrap_or(ops.len());
                let node = if start == 0 {
                    Node::Block(block)
                } else {
                    Node::Insn(ops[start])
                };
                analysis
                    .segments
                    .insert(node, Segment { block, start, end });
                if start < ops.len() && analysis.is_jump_target(ops[start]) {
                    analysis.start_node.insert(ops[start], node);
                }
                nodes.push(node);
            }
            analysis.nodes.insert(block, nodes);
            analysis.ops.insert(block, ops);
        }
        analysis
    }

    /// Whether `o` is a `JUMPDEST` that a label of this function names.
    fn is_label_target(&self, o: VCodeInst) -> bool {
        is_op(self.vcode.insts[o], OpCode::JUMPDEST) && self.refs.get(&o).copied().unwrap_or(0) > 0
    }

    /// Whether `o` is a `JUMPDEST`: a place that a jump can lead to, named by a label or not.
    fn is_jump_target(&self, o: VCodeInst) -> bool {
        is_op(self.vcode.insts[o], OpCode::JUMPDEST)
    }

    /// The nodes that start with a `JUMPDEST` that no label of the function names. The entry
    /// block is named by its caller.
    fn find_unnamed(&mut self, entry: BlockId) {
        let named = block_labels(self.vcode);
        let mut unnamed = Vec::new();
        for &block in &self.block_order {
            for node in &self.nodes[&block] {
                let segment = self.segments[node];
                let Some(&o) = self.ops[&block].get(segment.start) else {
                    continue;
                };
                let by_label = if segment.start == 0 {
                    block == entry || named.contains(&block)
                } else {
                    false
                };
                if self.is_jump_target(o) && !self.is_label_target(o) && !by_label {
                    unnamed.push(*node);
                }
            }
        }
        self.unnamed = unnamed;
    }

    fn enqueue(&mut self, node: Node) {
        if self.queued.insert(node) {
            self.queue.push_back(node);
        }
    }

    /// Some execution reaches `node` with a stack that the analysis does not know. The contexts
    /// that the node held are not kept: their label and table words escape.
    fn set_top(&mut self, node: Node) {
        if node == Node::Unnamed {
            if !std::mem::replace(&mut self.unnamed_unknown, true) {
                for node in self.unnamed.clone() {
                    self.set_top(node);
                }
            }
            return;
        }
        if !self.segments.contains_key(&node) {
            return;
        }
        if !matches!(self.states.get(&node), Some(NodeState::Unknown)) {
            let held = self.states.insert(node, NodeState::Unknown);
            self.enqueue(node);
            let words: Vec<Word> = match held {
                Some(NodeState::Contexts(contexts)) => {
                    contexts.into_iter().flat_map(|c| c.stack).collect()
                }
                Some(NodeState::Collapsed(context)) => context.stack,
                _ => Vec::new(),
            };
            self.escape_words(&words);
        }
    }

    /// The analysis stops following the label and table words in `words`: every place that they
    /// can lead to can be reached by a jump that it does not see.
    fn escape_words(&mut self, words: &[Word]) {
        for &word in words {
            for node in escape_targets(self.vcode, self.layout, word) {
                let node = self.resolve(node);
                self.set_top(node);
            }
        }
    }

    /// The `JUMPDEST` that starts `node` when it is a label target, and the reference block that
    /// it was in.
    fn join_point(&self, node: Node) -> Option<(VCodeInst, BlockId)> {
        let segment = self.segments.get(&node)?;
        let j = *self.ops.get(&segment.block)?.get(segment.start)?;
        if !self.is_label_target(j) {
            return None;
        }
        let &(block, _) = self.boundaries.position.get(&j)?;
        Some((j, block))
    }

    /// Adds the context of a path that reaches `node`.
    ///
    /// Contexts that run a block's own code (`Attached`) and reach a label-target `JUMPDEST` of
    /// that block with equal heights are merged into one by [`meet`]: they are executions of that
    /// block's own code, and the peephole pass keeps the number that each holds at the label.
    /// Other contexts stay apart, up to `MAX_CONTEXTS`.
    fn add(&mut self, node: Node, ctx: Context) {
        if !self.segments.contains_key(&node) {
            return;
        }
        let join = self.join_point(node);
        let (vcode, boundaries) = (self.vcode, self.boundaries);
        // The words of stacks that the node does not keep as they are: an unknown node absorbs
        // the context, and a meet or the collapse replaces the words in which stacks differ.
        let mut dropped: Vec<Word> = Vec::new();
        let changed = match self.states.get_mut(&node) {
            None => {
                self.states.insert(node, NodeState::Contexts(vec![ctx]));
                true
            }
            Some(NodeState::Unknown) => {
                dropped.extend(&ctx.stack);
                false
            }
            Some(state @ NodeState::Collapsed(_)) => {
                let NodeState::Collapsed(lost) = &*state else {
                    return;
                };
                match meet_unnamed(&[lost.stack.as_slice(), ctx.stack.as_slice()]) {
                    State::Known(stack) if stack == lost.stack => {
                        dropped.extend(not_kept(&stack, &ctx.stack));
                        false
                    }
                    State::Known(stack) => {
                        dropped.extend(not_kept(&stack, &lost.stack));
                        dropped.extend(not_kept(&stack, &ctx.stack));
                        let mut lost = lost.clone();
                        lost.stack = stack;
                        *state = NodeState::Collapsed(lost);
                        true
                    }
                    _ => {
                        dropped.extend(&lost.stack);
                        dropped.extend(&ctx.stack);
                        *state = NodeState::Unknown;
                        true
                    }
                }
            }
            Some(state @ NodeState::Contexts(_)) => {
                let NodeState::Contexts(set) = &mut *state else {
                    return;
                };
                let merged = join.and_then(|(j, block)| {
                    let attached = |c: &Context| {
                        c.anchor == Some(block) && matches!(c.mode, Mode::Attached { .. })
                    };
                    if !attached(&ctx) {
                        return None;
                    }
                    let at = set
                        .iter()
                        .position(|c| attached(c) && c.stack.len() == ctx.stack.len())?;
                    let (Mode::Attached { next: a }, Mode::Attached { next: b }) =
                        (set[at].mode, ctx.mode)
                    else {
                        return None;
                    };
                    let mut source = ContextSource::new(
                        vcode,
                        boundaries,
                        Some(block),
                        Mode::Attached { next: 0 },
                    );
                    let State::Known(stack) = meet(
                        j,
                        &[set[at].stack.as_slice(), ctx.stack.as_slice()],
                        false,
                        &mut source,
                    ) else {
                        return None;
                    };
                    Some((
                        at,
                        Context {
                            anchor: Some(block),
                            mode: Mode::Attached { next: a.max(b) },
                            stack,
                        },
                    ))
                });
                match merged {
                    Some((at, context)) => {
                        dropped.extend(not_kept(&context.stack, &set[at].stack));
                        dropped.extend(not_kept(&context.stack, &ctx.stack));
                        if set[at] == context {
                            false
                        } else {
                            set[at] = context;
                            true
                        }
                    }
                    None if set.contains(&ctx) => false,
                    None => {
                        set.push(ctx);
                        if set.len() > MAX_CONTEXTS {
                            let stacks: Vec<&[Word]> =
                                set.iter().map(|c| c.stack.as_slice()).collect();
                            let met = meet_unnamed(&stacks);
                            let kept: &[Word] = match &met {
                                State::Known(stack) => stack,
                                _ => &[],
                            };
                            for stack in &stacks {
                                dropped.extend(not_kept(kept, stack));
                            }
                            *state = match met {
                                State::Known(stack) => NodeState::Collapsed(Context {
                                    anchor: None,
                                    mode: Mode::Lost,
                                    stack,
                                }),
                                _ => NodeState::Unknown,
                            };
                        }
                        true
                    }
                }
            }
        };
        self.escape_words(&dropped);
        if changed {
            self.enqueue(node);
        }
    }

    /// Sends the context of a path that enters block `to`, by a jump or by falling through.
    fn enter_block(&mut self, ctx: &Context, to: BlockId) {
        if !self.segments.contains_key(&Node::Block(to)) {
            return;
        }
        let present = |block| self.segments.contains_key(&Node::Block(block));
        for found in transfer(ctx, to, self.boundaries, self.planned, &present) {
            self.add(Node::Block(to), found);
        }
    }

    /// What follows `segment` when it is left by falling through.
    fn following(&self, segment: Segment) -> Following {
        let nodes = &self.nodes[&segment.block];
        let own = nodes
            .iter()
            .position(|node| self.segments[node].start == segment.start);
        match own.and_then(|n| nodes.get(n + 1)) {
            Some(&next) => Following::Segment(next),
            None => match self.next_block.get(&segment.block) {
                Some(&block) => Following::Block(block),
                None => Following::Nothing,
            },
        }
    }

    /// Sends the context of a path that falls off the end of the segment `segment`.
    fn fall_through(&mut self, segment: Segment, ctx: Context) {
        match self.following(segment) {
            // Into the next segment of the same block: the path is as it was.
            Following::Segment(next) => self.add(next, ctx),
            Following::Block(block) => self.enter_block(&ctx, block),
            Following::Nothing => {}
        }
    }

    /// The rest of the segment from position `from` runs with a stack that is not known: every
    /// label that it pushes is a place that a jump can reach from anywhere, and it falls through
    /// into an unknown stack.
    fn scan_unknown(&mut self, segment: Segment, from: usize) {
        let ops: Vec<VCodeInst> =
            self.ops[&segment.block][segment.start + from..segment.end].to_vec();
        for &o in &ops {
            // An address that this code makes from `PC` or from a `Rel8` table can be any
            // address, and a jump in code whose stack is not known goes to an address that is
            // not known.
            let op = self.vcode.insts[o];
            if is_op(op, OpCode::PC)
                || is_op(op, OpCode::JUMP)
                || is_op(op, OpCode::JUMPI)
                || rel8_table(self.vcode, o).is_some()
            {
                self.set_top(Node::Unnamed);
            }
            if !is_push(self.vcode.insts[o]) {
                continue;
            }
            let labels = match self.vcode.fixups.get(o) {
                Some((_, VCodeFixup::Label(label))) => vec![self.vcode.labels[*label]],
                Some((_, VCodeFixup::JumpTable(_))) => table_labels(self.vcode, o),
                _ => Vec::new(),
            };
            for node in labels.into_iter().filter_map(Node::of_label) {
                self.set_top(self.resolve(node));
            }
        }
        let falls = ops
            .last()
            .is_none_or(|&last| may_fall_through(self.vcode.insts[last]));
        if falls {
            match self.following(segment) {
                Following::Segment(next) => self.set_top(next),
                Following::Block(block) => self.set_top(Node::Block(block)),
                Following::Nothing => {}
            }
        }
    }

    /// The node that a label names: a label of a `JUMPDEST` that starts a block names the block's
    /// node.
    fn resolve(&self, node: Node) -> Node {
        match node {
            Node::Insn(j) => self.start_node.get(&j).copied().unwrap_or(node),
            Node::Block(_) | Node::Unnamed => node,
        }
    }

    /// Replays the opcodes of `segment` with `ctx` and passes on what leaves it.
    fn run_context(&mut self, segment: Segment, ctx: Context) {
        let block_ops = self.ops[&segment.block].clone();
        let ops = &block_ops[segment.start..segment.end];
        let (vcode, boundaries, refs, layout) =
            (self.vcode, self.boundaries, self.refs, self.layout);
        let mut source = ContextSource::new(vcode, boundaries, ctx.anchor, ctx.mode);
        let mut replay = Replay::new(vcode, refs, layout, State::Known(ctx.stack)).collecting();
        // The transfers, with the context of the path at the opcode that made them.
        let mut events: Vec<(Event, Option<BlockId>, Mode)> = Vec::new();
        let mut died_at = None;
        for (k, &o) in ops.iter().enumerate() {
            replay.apply(
                o,
                block_ops.get(segment.start + k + 1).copied(),
                &mut source,
            );
            events.extend(
                replay
                    .events
                    .drain(..)
                    .map(|event| (event, source.anchor, source.mode)),
            );
            if replay.died {
                died_at = Some(k);
                break;
            }
            if !matches!(replay.state, State::Known(_)) {
                break;
            }
        }

        for node in std::mem::take(&mut replay.escapes) {
            let node = self.resolve(node);
            self.set_top(node);
        }
        for (event, anchor, mode) in events {
            let at_event = Context {
                anchor,
                mode,
                stack: event.stack,
            };
            match event.transfer {
                Transfer::Block(to) => self.enter_block(&at_event, to),
                Transfer::Insn(j) => {
                    let Some(&node) = self.start_node.get(&j) else {
                        continue;
                    };
                    // A jump that the reference has inside the block keeps the path as it is.
                    let internal = matches!(at_event.mode, Mode::Attached { .. })
                        && boundaries.internal_jumps.contains(&(event.at, j));
                    let arriving = if internal {
                        at_event
                    } else {
                        Context {
                            anchor: None,
                            mode: Mode::Lost,
                            stack: at_event.stack,
                        }
                    };
                    self.add(node, arriving);
                }
                // The next opcode is the continuation, which starts the next segment.
                Transfer::CallReturn(_) | Transfer::Leave => {}
            }
        }
        match (died_at, replay.state) {
            (Some(k), _) => self.scan_unknown(segment, k),
            (None, State::Known(stack)) => {
                let end = Context {
                    anchor: source.anchor,
                    mode: source.mode,
                    stack,
                };
                self.fall_through(segment, end);
            }
            (None, _) => {}
        }
    }

    fn process(&mut self, node: Node) {
        let Some(&segment) = self.segments.get(&node) else {
            return;
        };
        match self.states.get(&node).cloned() {
            None => {}
            Some(NodeState::Unknown) => self.scan_unknown(segment, 0),
            Some(NodeState::Collapsed(ctx)) => self.run_context(segment, ctx),
            Some(NodeState::Contexts(contexts)) => {
                for ctx in contexts {
                    self.run_context(segment, ctx);
                }
            }
        }
    }

    /// Follows the control flow from the entry block until nothing changes.
    fn run(&mut self, entry: BlockId) {
        self.find_unnamed(entry);
        let node = Node::Block(entry);
        match self.boundaries.entries.get(&entry) {
            Some(words) => self.add(
                node,
                Context {
                    anchor: Some(entry),
                    mode: Mode::Attached { next: 0 },
                    stack: words.iter().copied().map(word_of).collect(),
                },
            ),
            None => self.set_top(node),
        }
        let mut visits = 0;
        while let Some(node) = self.queue.pop_front() {
            self.queued.remove(&node);
            visits += 1;
            if visits > MAX_VISITS {
                // Not reached by any program that the analysis was designed for. Know nothing.
                self.states = self
                    .segments
                    .keys()
                    .map(|&node| (node, NodeState::Unknown))
                    .collect();
                self.queue.clear();
                return;
            }
            self.process(node);
        }
    }

    /// The records: for each block in layout order, at each record point whose every path has a
    /// known stack of one height, the meet of the stacks of the paths.
    fn records(&self, block_order: &[BlockId]) -> Vec<EmittedStack> {
        let mut out = Vec::new();
        for &block in block_order {
            let ops = &self.ops[&block];
            let insts = self.planned.block_insts.get(&block);
            let pending = insts.map(|insts| pending_insts(self.vcode, ops, insts));
            for node in &self.nodes[&block] {
                let segment = self.segments[node];
                let contexts: Vec<&Context> = match self.states.get(node) {
                    Some(NodeState::Contexts(contexts)) => contexts.iter().collect(),
                    Some(NodeState::Collapsed(ctx)) => vec![ctx],
                    _ => continue,
                };
                let points: Vec<usize> = (segment.start..segment.end)
                    .filter(|&k| {
                        k == 0
                            || is_op(self.vcode.insts[ops[k]], OpCode::JUMPDEST)
                            || !is_replayable(self.vcode.insts[ops[k - 1]])
                    })
                    .collect();
                // The stack of each context before each record point, when it is known.
                let stacks: Vec<Vec<Option<Vec<Word>>>> = contexts
                    .iter()
                    .map(|ctx| self.stacks_at(segment, ctx, &points))
                    .collect();
                let own_code = contexts.iter().all(|ctx| {
                    ctx.anchor == Some(block) && matches!(ctx.mode, Mode::Attached { .. })
                });
                for (n, &k) in points.iter().enumerate() {
                    let Some(known): Option<Vec<&[Word]>> = stacks
                        .iter()
                        .map(|per_point| per_point[n].as_deref())
                        .collect()
                    else {
                        continue;
                    };
                    let State::Known(words) = meet_unnamed(&known) else {
                        continue;
                    };
                    out.push(EmittedStack {
                        at: ops[k],
                        words: words
                            .iter()
                            .rev()
                            .map(|&word| emitted_word(self.vcode, word))
                            .collect(),
                        pending_inst: if own_code {
                            pending.as_ref().and_then(|pending| pending[k])
                        } else {
                            None
                        },
                    });
                }
            }
        }
        out
    }

    /// The stack of `ctx` before each of the positions `points` of `segment`, when it is known.
    fn stacks_at(
        &self,
        segment: Segment,
        ctx: &Context,
        points: &[usize],
    ) -> Vec<Option<Vec<Word>>> {
        let ops = &self.ops[&segment.block];
        let mut source = ContextSource::new(self.vcode, self.boundaries, ctx.anchor, ctx.mode);
        let mut replay = Replay::new(
            self.vcode,
            self.refs,
            self.layout,
            State::Known(ctx.stack.clone()),
        );
        let mut out = Vec::with_capacity(points.len());
        for k in segment.start..segment.end {
            if points.contains(&k) {
                out.push(match &replay.state {
                    State::Known(stack) => Some(stack.clone()),
                    _ => None,
                });
            }
            replay.apply(ops[k], ops.get(k + 1).copied(), &mut source);
        }
        out
    }
}

/// Pass F. The records of the code as emitted, in block order: before the first opcode of each
/// block, before each `JUMPDEST`, and before each opcode that follows an opcode other than
/// `PUSH`, `DUP`, `SWAP` and `POP`, where the stack is known.
///
/// `vcode` is the code after every pass, `block_order` its layout order, `entry` its entry
/// block, and `offset` the offset of each of its opcodes in the section. The boundaries of the reference code come from [`capture_boundaries`], which must have
/// run on the same function. See the module documentation for what a record claims.
pub(crate) fn emitted_stacks(
    vcode: &VCode<OpCode>,
    block_order: &[BlockId],
    entry: BlockId,
    planned: &PlannedStacks,
    offset: &dyn Fn(VCodeInst) -> u32,
) -> Vec<EmittedStack> {
    let refs = label_refs(vcode);
    let layout = Layout::new(vcode, block_order, offset);
    let mut analysis = Analysis::new(vcode, block_order, planned, &refs, &layout);
    analysis.run(entry);
    analysis.records(block_order)
}

/// The exported form of a word of pass F. A label word is a call continuation if it names a
/// `JUMPDEST` that pass P tagged as the return point of a call.
fn emitted_word(vcode: &VCode<OpCode>, word: Word) -> EmittedWord {
    match word {
        Word::Value(value) => EmittedWord::Value(value),
        Word::ReturnAddress => EmittedWord::ReturnAddress,
        Word::InsnLabel(j)
            if is_op(vcode.insts[j], OpCode::JUMPDEST)
                && vcode
                    .stack_words
                    .get(&j)
                    .is_some_and(|tag| is_op(tag.op, OpCode::JUMPDEST)) =>
        {
            EmittedWord::CallContinuation
        }
        Word::InsnLabel(_)
        | Word::BlockLabel(_)
        | Word::Table(_)
        | Word::Pc(_)
        | Word::Relative { .. }
        | Word::Unit(_)
        | Word::Constant(_)
        | Word::Temporary
        | Word::Produced(..)
        | Word::Joined(..) => EmittedWord::Temporary,
    }
}

/// For each position of a block, the first instruction (in layout order) among those that have
/// opcodes at that position or later; the last instruction if there is none.
fn pending_insts(
    vcode: &VCode<OpCode>,
    ops: &[VCodeInst],
    insts: &[InstId],
) -> Vec<Option<InstId>> {
    let index: FxHashMap<InstId, usize> = insts
        .iter()
        .enumerate()
        .map(|(position, &inst)| (inst, position))
        .collect();
    let mut pending = vec![insts.last().copied(); ops.len()];
    let mut best: Option<usize> = None;
    for (k, &o) in ops.iter().enumerate().rev() {
        if let Some(&position) = vcode.inst_ir[o].expand().and_then(|inst| index.get(&inst)) {
            best = Some(best.map_or(position, |best| best.min(position)));
        }
        if let Some(best) = best {
            pending[k] = Some(insts[best]);
        }
    }
    pending
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{bitset::BitSet, isa::evm::emit::prune_redundant_opcode_sequences};
    use OpCode::*;
    use sonatina_ir::U256;

    const BLOCK: BlockId = BlockId(0);

    fn func() -> FuncRef {
        FuncRef::from_u32(0)
    }

    fn value(n: u32) -> ValueId {
        ValueId(n)
    }

    /// A word of an expected record, a machine value.
    fn v(n: u32) -> EmittedWord {
        EmittedWord::Value(value(n))
    }

    const T: EmittedWord = EmittedWord::Temporary;

    /// Machine code under test, with the instruction that owns each opcode.
    struct Code {
        vcode: VCode<OpCode>,
        planned: PlannedStacks,
        /// The block that `prefix` and `inst` add to.
        block: BlockId,
        /// The layout order of the blocks.
        order: Vec<BlockId>,
    }

    impl Code {
        fn new() -> Self {
            Self {
                vcode: VCode::default(),
                planned: PlannedStacks::default(),
                block: BLOCK,
                order: vec![BLOCK],
            }
        }

        /// Adds opcodes that no instruction owns, in block 0: the block prefix (the entry and
        /// frame code that comes before the first instruction).
        fn prefix(&mut self, ops: &[(OpCode, &[u8])]) -> Vec<VCodeInst> {
            ops.iter()
                .map(|&(op, imm)| {
                    let o = self.vcode.add_inst_to_block(op, None, self.block);
                    if !imm.is_empty() {
                        self.vcode.inst_imm_bytes.insert((o, imm.into()));
                    }
                    o
                })
                .collect()
        }

        /// Adds the opcodes of instruction `inst`, in block 0, with the stack before it (top
        /// first, every value live and none constant).
        fn inst(&mut self, inst: u32, before: &[u32], ops: &[(OpCode, &[u8])]) -> Vec<VCodeInst> {
            let inst = InstId(inst);
            let words: Vec<PlannedWord> = before
                .iter()
                .map(|&n| PlannedWord::Value {
                    value: value(n),
                    constant: false,
                })
                .collect();
            self.planned.before.insert(inst, words);
            self.planned.live.insert(
                inst,
                before.iter().map(|&n| value(n)).collect::<BitSet<_>>(),
            );
            self.planned
                .block_insts
                .entry(self.block)
                .or_default()
                .push(inst);
            ops.iter()
                .map(|&(op, imm)| {
                    let o = self.vcode.add_inst_to_block(op, Some(inst), self.block);
                    if !imm.is_empty() {
                        self.vcode.inst_imm_bytes.insert((o, imm.into()));
                    }
                    o
                })
                .collect()
        }

        /// As [`Self::inst`], with the values `constants` (value, number) of the record marked as
        /// constants that hold that number.
        fn constant_inst(
            &mut self,
            inst: u32,
            before: &[u32],
            ops: &[(OpCode, &[u8])],
            constants: &[(u32, u64)],
        ) -> Vec<VCodeInst> {
            let emitted = self.inst(inst, before, ops);
            for &(n, number) in constants {
                for word in self.planned.before.get_mut(&InstId(inst)).unwrap() {
                    if let PlannedWord::Value { value: v, constant } = word
                        && *v == value(n)
                    {
                        *constant = true;
                    }
                }
                self.planned.immediates.insert(value(n), U256::from(number));
            }
            emitted
        }

        /// Makes the `PUSH` at `push` push the address of the opcode `target`.
        fn label(&mut self, push: VCodeInst, target: VCodeInst) {
            let label = self.vcode.labels.push(Label::Insn(target));
            self.vcode.fixups.insert((push, VCodeFixup::Label(label)));
        }

        fn identify(&mut self) {
            identify_words(&mut self.vcode, &self.order, &self.planned, func());
        }

        fn prune(&mut self) {
            prune_redundant_opcode_sequences(&mut self.vcode, &self.order);
        }

        fn ops(&self) -> Vec<u8> {
            self.ops_of(BLOCK)
        }

        /// The opcodes of `block`.
        fn ops_of(&self, block: BlockId) -> Vec<u8> {
            self.vcode
                .block_insns(block)
                .map(|o| self.vcode.insts[o] as u8)
                .collect()
        }

        /// Makes `block` the block that `prefix` and `inst` add to, and puts it last in the layout
        /// order if it is not in it.
        fn at(&mut self, block: BlockId) {
            self.block = block;
            if !self.order.contains(&block) {
                self.order.push(block);
            }
        }

        /// Makes the `PUSH` at `push` push the address of block `target`.
        fn block_label(&mut self, push: VCodeInst, target: BlockId) {
            let label = self.vcode.labels.push(Label::Block(target));
            self.vcode.fixups.insert((push, VCodeFixup::Label(label)));
        }

        /// Records the boundaries of the reference code (after `identify` and `prune`).
        fn capture(&mut self) {
            capture_boundaries(&mut self.vcode, &self.order, &self.planned);
        }

        /// Runs the late block merge with `profile`, and the peephole pass after it.
        fn merge(&mut self, profile: crate::isa::evm::LateCleanupProfile) {
            let entry = self.order[0];
            super::super::late_block_merge::run_late_block_merge(
                &mut self.vcode,
                &mut self.order,
                entry,
                profile,
            );
            self.prune();
        }

        /// The offset of each opcode of the blocks in layout order: one byte for the opcode and
        /// the width of its `PUSH`. A relocated `PUSH` has the width of its opcode.
        fn offsets(&self) -> FxHashMap<VCodeInst, u32> {
            let mut at = 0;
            let mut offsets = FxHashMap::default();
            for &block in &self.order {
                for o in self.vcode.block_insns(block) {
                    offsets.insert(o, at);
                    let op = self.vcode.insts[o];
                    at += 1 + if is_push(op) {
                        u32::from(op as u8 - OpCode::PUSH0 as u8)
                    } else {
                        0
                    };
                }
            }
            offsets
        }

        /// The records of pass F on the code as it is.
        fn emitted(&self) -> Vec<EmittedStack> {
            let offsets = self.offsets();
            emitted_stacks(
                &self.vcode,
                &self.order,
                self.order[0],
                &self.planned,
                &|o| offsets[&o],
            )
        }

        /// The records, as the opcode that each is before and the words of the stack, top first.
        /// The boundaries are captured first unless the test did so.
        fn records(&mut self) -> Vec<(u8, Vec<EmittedWord>)> {
            if self.vcode.stack_boundaries.code.is_empty() {
                self.capture();
            }
            self.emitted()
                .into_iter()
                .map(|record| (self.vcode.insts[record.at] as u8, record.words))
                .collect()
        }

        /// Identifies the words and derives the records, without the peephole pass. The tests of
        /// joins use it: they are about the replay, and their input shapes are the emitter's own.
        fn records_unpruned(&mut self) -> Vec<(u8, Vec<EmittedWord>)> {
            self.identify();
            self.records()
        }

        fn faults(&self) -> Vec<StackCaptureFault> {
            self.vcode
                .stack_capture_faults
                .iter()
                .map(|&(_, _, kind)| kind)
                .collect()
        }
    }

    fn bytes(ops: &[OpCode]) -> Vec<u8> {
        ops.iter().map(|&op| op as u8).collect()
    }

    fn rec(op: OpCode, stack: &[EmittedWord]) -> (u8, Vec<EmittedWord>) {
        (op as u8, stack.to_vec())
    }

    #[test]
    fn a_copy_hoisted_before_the_previous_instruction_is_described() {
        // A: a = calldataload(0); B: b = calldataload(0x20); C: c = a + b, which copies a before
        // it adds. The peephole pass hoists the copy in front of B, so the `dup1` that belongs
        // to C comes before the opcodes of B.
        let mut code = Code::new();
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        code.inst(1, &[1], &[(PUSH1, &[0x20]), (CALLDATALOAD, &[])]);
        let c = code.inst(2, &[2, 1], &[(DUP2, &[]), (SWAP1, &[]), (ADD, &[])]);
        code.inst(3, &[3, 1], &[(STOP, &[])]);
        code.identify();
        code.prune();

        assert_eq!(
            code.ops(),
            bytes(&[PUSH0, CALLDATALOAD, DUP1, PUSH1, CALLDATALOAD, ADD, STOP])
        );
        let dup = code.vcode.block_insns(BLOCK).nth(2).unwrap();
        assert_eq!(
            code.vcode.inst_ir[dup].expand(),
            code.vcode.inst_ir[c[0]].expand()
        );

        // Values: a = v1, b = v2, c = v3.
        assert_eq!(code.faults(), []);
        assert_eq!(
            code.records(),
            vec![
                rec(PUSH0, &[]),
                rec(DUP1, &[v(1)]),
                rec(ADD, &[v(2), v(1), v(1)]),
                rec(STOP, &[v(3), v(1)]),
            ]
        );
    }

    #[test]
    fn a_deleted_copy_across_two_instructions_is_not_described() {
        // A leaves a copy that B pops at once. The peephole pass deletes both opcodes, which
        // belong to two instructions, so the record of B describes opcodes that no longer exist.
        let mut code = Code::new();
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[]), (DUP1, &[])]);
        code.inst(1, &[1, 1], &[(POP, &[]), (PUSH1, &[1]), (ADD, &[])]);
        code.inst(2, &[2], &[(STOP, &[])]);
        code.identify();
        code.prune();

        assert_eq!(code.ops(), bytes(&[PUSH0, CALLDATALOAD, PUSH1, ADD, STOP]));
        assert_eq!(code.faults(), []);
        assert_eq!(
            code.records(),
            vec![rec(PUSH0, &[]), rec(PUSH1, &[v(1)]), rec(STOP, &[v(2)]),]
        );
    }

    #[test]
    fn an_opcode_changed_in_place_keeps_its_value_only_when_the_change_keeps_it() {
        // A hypothetical rewrite changes an `add` into a `sub` in place: the word it produces has
        // no identity any more.
        let mut code = Code::new();
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        let b = code.inst(1, &[1], &[(PUSH1, &[1]), (ADD, &[])]);
        code.inst(2, &[2], &[(STOP, &[])]);
        code.identify();
        code.vcode.insts[b[1]] = SUB;
        assert_eq!(code.records().last().unwrap(), &rec(STOP, &[T]));

        // `PUSH0; EQ` becomes `ISZERO` in the peephole pass, which keeps the value.
        let mut code = Code::new();
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        code.inst(1, &[1], &[(PUSH0, &[]), (EQ, &[])]);
        code.inst(2, &[2], &[(STOP, &[])]);
        code.identify();
        code.prune();
        assert_eq!(code.ops(), bytes(&[PUSH0, CALLDATALOAD, ISZERO, STOP]));
        assert_eq!(
            code.records(),
            vec![rec(PUSH0, &[]), rec(ISZERO, &[v(1)]), rec(STOP, &[v(2)]),]
        );
    }

    #[test]
    fn an_unknown_jump_stops_the_records_of_the_block() {
        // A jump to another block leaves nothing that falls through, so no record follows it in
        // the block.
        let mut code = Code::new();
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        let jump = code.inst(1, &[1], &[(PUSH1, &[]), (JUMP, &[])]);
        let label = code.vcode.labels.push(Label::Block(BlockId(1)));
        code.vcode
            .fixups
            .insert((jump[0], VCodeFixup::Label(label)));
        code.inst(2, &[], &[(PUSH0, &[]), (STOP, &[])]);
        code.identify();

        assert_eq!(code.faults(), []);
        assert_eq!(code.records(), vec![rec(PUSH0, &[]), rec(PUSH1, &[v(1)])]);
    }

    /// The call shape of the emitter: A produces a value, B calls a function with it that leaves
    /// one result, and C reads the result. Returns the opcodes of B.
    fn call_code() -> (Code, Vec<VCodeInst>) {
        let mut code = Code::new();
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        let call = code.inst(
            1,
            &[1],
            &[
                (PUSH1, &[]),
                (SWAP1, &[]),
                (PUSH1, &[]),
                (JUMP, &[]),
                (JUMPDEST, &[]),
            ],
        );
        code.inst(2, &[2], &[(STOP, &[])]);
        code.planned.call_results.insert(InstId(1), 1);
        code.label(call[0], call[4]);
        let callee = code
            .vcode
            .labels
            .push(Label::Function(FuncRef::from_u32(1)));
        code.vcode
            .fixups
            .insert((call[2], VCodeFixup::Label(callee)));
        (code, call)
    }

    #[test]
    fn a_call_is_followed_through_its_continuation() {
        // The callee's code is elsewhere, so only the continuation tells what the call leaves.
        let (mut code, call) = call_code();
        code.identify();

        assert_eq!(code.faults(), []);
        assert_eq!(
            code.records(),
            vec![
                rec(PUSH0, &[]),
                rec(PUSH1, &[v(1)]),
                // After the call, the result is on the stack and the argument is gone.
                rec(JUMPDEST, &[v(2)]),
                // A `JUMPDEST` is not stepped over: the opcode after it has a record too.
                rec(STOP, &[v(2)]),
            ]
        );

        // The words of a call whose results are not tagged are not known after it.
        code.vcode.stack_words.remove(&call[4]);
        assert_eq!(code.records(), vec![rec(PUSH0, &[]), rec(PUSH1, &[v(1)])]);
    }

    // ---- joins -----------------------------------------------------------

    #[test]
    fn a_join_whose_paths_agree_keeps_the_stack() {
        // The shape of `init_slot`: a branch around a store, both paths holding the same stack.
        let mut code = Code::new();
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        let b = code.inst(
            1,
            &[1],
            &[
                (PUSH1, &[0x40]),
                (MLOAD, &[]),
                (PUSH1, &[]),
                (JUMPI, &[]),
                (PUSH4, &[0, 0, 1, 0]),
                (PUSH1, &[0x40]),
                (MSTORE, &[]),
                (JUMPDEST, &[]),
            ],
        );
        code.inst(2, &[1], &[(STOP, &[])]);
        code.label(b[2], b[7]);

        assert_eq!(
            code.records_unpruned(),
            vec![
                rec(PUSH0, &[]),
                rec(PUSH1, &[v(1)]),
                rec(PUSH1, &[T, v(1)]),
                rec(PUSH4, &[v(1)]),
                rec(JUMPDEST, &[v(1)]),
                rec(STOP, &[v(1)]),
            ]
        );
        assert_eq!(code.faults(), []);
        assert!(code.vcode.stack_join_words.is_empty());
    }

    /// Two values a and b (v1, v2), and then `max`: the opcodes of C compare them, jump over a
    /// swap and join. `after` follows the join.
    fn max_code(c_ops: &[(OpCode, &[u8])], c_after: &[u32]) -> (Code, Vec<VCodeInst>) {
        let mut code = Code::new();
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        code.inst(1, &[1], &[(PUSH1, &[0x20]), (CALLDATALOAD, &[])]);
        let c = code.inst(2, &[2, 1], c_ops);
        code.inst(3, c_after, &[(STOP, &[])]);
        (code, c)
    }

    #[test]
    fn a_join_whose_paths_differ_names_the_word_a_later_record_names() {
        // The shape of `max`: the paths into the join hold the two values in different order,
        // and the instruction's result is the word that a later record names.
        let c_ops: &[(OpCode, &[u8])] = &[
            (DUP2, &[]),
            (DUP2, &[]),
            (LT, &[]),
            (PUSH1, &[]),
            (JUMPI, &[]),
            (SWAP1, &[]),
            (JUMPDEST, &[]),
            (POP, &[]),
        ];
        let (mut code, c) = max_code(c_ops, &[3]);
        code.label(c[3], c[6]);
        let records = code.records_unpruned();
        assert_eq!(code.faults(), []);
        assert_eq!(
            records,
            vec![
                rec(PUSH0, &[]),
                rec(PUSH1, &[v(1)]),
                rec(DUP2, &[v(2), v(1)]),
                rec(PUSH1, &[T, v(2), v(1)]),
                rec(SWAP1, &[v(2), v(1)]),
                rec(JUMPDEST, &[T, v(3)]),
                rec(POP, &[T, v(3)]),
            ]
        );
        let join = &code.vcode.stack_join_words[&c[6]];
        assert_eq!(join.height, 2);
        assert_eq!(join.values.as_slice(), [(0, None), (1, Some(value(3)))]);

        // The same, with two jumps and no fall-through: an unreachable fall-through adds no
        // stack to the join.
        let c_ops: &[(OpCode, &[u8])] = &[
            (DUP2, &[]),
            (DUP2, &[]),
            (LT, &[]),
            (PUSH1, &[]),
            (JUMPI, &[]),
            (SWAP1, &[]),
            (PUSH1, &[]),
            (JUMP, &[]),
            (JUMPDEST, &[]),
            (POP, &[]),
        ];
        let (mut code, c) = max_code(c_ops, &[3]);
        code.label(c[3], c[8]);
        code.label(c[6], c[8]);
        let records = code.records_unpruned();
        assert_eq!(code.faults(), []);
        assert_eq!(
            records[records.len() - 2..],
            [rec(JUMPDEST, &[T, v(3)]), rec(POP, &[T, v(3)])]
        );
    }

    #[test]
    fn a_saturating_result_is_named_after_its_join() {
        let c_ops: &[(OpCode, &[u8])] = &[
            (ADD, &[]),
            (DUP1, &[]),
            (PUSH1, &[0xff]),
            (LT, &[]),
            (PUSH1, &[]),
            (JUMPI, &[]),
            (POP, &[]),
            (PUSH1, &[0xff]),
            (JUMPDEST, &[]),
        ];
        let (mut code, c) = max_code(c_ops, &[3]);
        code.label(c[4], c[8]);
        let records = code.records_unpruned();
        assert_eq!(code.faults(), []);
        assert_eq!(
            records,
            vec![
                rec(PUSH0, &[]),
                rec(PUSH1, &[v(1)]),
                rec(ADD, &[v(2), v(1)]),
                rec(DUP1, &[T]),
                rec(PUSH1, &[T, T]),
                rec(POP, &[T]),
                rec(JUMPDEST, &[v(3)]),
                rec(STOP, &[v(3)]),
            ]
        );
    }

    #[test]
    fn a_join_with_an_unknown_path_is_unknown() {
        // The `POP` underflows, so the fall-through into the label is not known, and the jump
        // alone does not make the stack at the label known.
        let mut code = Code::new();
        let a = code.inst(
            0,
            &[],
            &[
                (PUSH0, &[]),
                (CALLDATALOAD, &[]),
                (PUSH1, &[]),
                (JUMPI, &[]),
                (POP, &[]),
                (JUMPDEST, &[]),
            ],
        );
        code.inst(1, &[], &[(ADDRESS, &[]), (STOP, &[])]);
        code.label(a[2], a[5]);

        assert_eq!(
            code.records_unpruned(),
            vec![rec(PUSH0, &[]), rec(PUSH1, &[T]), rec(POP, &[])]
        );
        assert_eq!(code.faults(), []);
    }

    #[test]
    fn a_frame_entry_max_in_the_block_prefix_is_confirmed() {
        // The frame setup in the prefix of a block (`enter_frame_initialized`) computes a `max`
        // of two words with a join, and leaves the block's start stack as it found it.
        let mut code = Code::new();
        let prefix = code.prefix(&[
            (PUSH1, &[0x40]),
            (MLOAD, &[]),
            (DUP1, &[]),
            (PUSH1, &[0x80]),
            (MLOAD, &[]),
            (DUP2, &[]),
            (DUP2, &[]),
            (LT, &[]),
            (PUSH1, &[]),
            (JUMPI, &[]),
            (SWAP1, &[]),
            (JUMPDEST, &[]),
            (POP, &[]),
            (PUSH1, &[0x20]),
            (ADD, &[]),
            (DUP1, &[]),
            (PUSH1, &[0x40]),
            (MSTORE, &[]),
            (PUSH1, &[0x20]),
            (SWAP1, &[]),
            (SUB, &[]),
            (MSTORE, &[]),
        ]);
        code.label(prefix[8], prefix[11]);
        code.inst(0, &[1], &[(STOP, &[])]);

        let records = code.records_unpruned();
        assert_eq!(code.faults(), []);
        assert!(code.vcode.stack_checked_entries.contains(&BLOCK));
        assert_eq!(
            records,
            vec![
                rec(PUSH1, &[v(1)]),
                rec(DUP1, &[T, v(1)]),
                rec(DUP2, &[T, T, T, v(1)]),
                rec(PUSH1, &[T, T, T, T, v(1)]),
                rec(SWAP1, &[T, T, T, v(1)]),
                rec(JUMPDEST, &[T, T, T, v(1)]),
                rec(POP, &[T, T, T, v(1)]),
                rec(DUP1, &[T, T, v(1)]),
                rec(PUSH1, &[T, T, v(1)]),
                rec(MSTORE, &[T, T, v(1)]),
                rec(STOP, &[v(1)]),
            ]
        );
    }

    // ---- faults ----------------------------------------------------------

    #[test]
    fn a_prefix_that_changes_the_stack_leaves_the_block_unconfirmed() {
        let mut code = Code::new();
        code.prefix(&[(PUSH0, &[])]);
        code.inst(0, &[1], &[(STOP, &[])]);
        code.identify();

        assert_eq!(code.faults(), [StackCaptureFault::PrefixChangesStack]);
        assert!(!code.vcode.stack_checked_entries.contains(&BLOCK));
        assert!(code.vcode.stack_words.is_empty());
        assert_eq!(code.records(), vec![]);
        assert_eq!(unconfirmed_blocks(&code.vcode), 1);
    }

    #[test]
    fn a_record_that_contradicts_the_replay_leaves_the_block_unconfirmed() {
        // The record of C lists the words in the wrong order.
        let mut code = Code::new();
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        code.inst(1, &[1], &[(PUSH1, &[0x20]), (CALLDATALOAD, &[])]);
        code.inst(2, &[1, 2], &[(ADD, &[])]);
        code.inst(3, &[3], &[(STOP, &[])]);
        code.identify();
        assert_eq!(code.faults(), [StackCaptureFault::Conflict]);
        assert_eq!(code.records(), vec![]);
        assert!(code.vcode.stack_words.is_empty());
        assert_eq!(unconfirmed_blocks(&code.vcode), 1);

        // An instruction without opcodes does not relax the comparison: its record and the next
        // one are compared word for word.
        let mut code = Code::new();
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        code.inst(1, &[1], &[(PUSH1, &[0x20]), (CALLDATALOAD, &[])]);
        code.inst(2, &[2, 1], &[]);
        code.inst(3, &[1, 2], &[(ADD, &[])]);
        code.inst(4, &[3], &[(STOP, &[])]);
        code.identify();
        assert_eq!(code.faults(), [StackCaptureFault::Conflict]);
        assert_eq!(code.records(), vec![]);
    }

    #[test]
    fn an_instruction_that_emits_opcodes_without_a_record_is_a_fault() {
        let mut code = Code::new();
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        code.inst(1, &[1], &[(STOP, &[])]);
        // An opcode that belongs to an instruction with no record.
        code.vcode.add_inst_to_block(POP, Some(InstId(9)), BLOCK);
        code.identify();
        assert_eq!(code.faults(), [StackCaptureFault::InstWithoutRecord]);
        assert_eq!(code.records(), vec![]);
    }

    #[test]
    fn opcodes_of_one_instruction_that_are_not_contiguous_are_a_fault() {
        let mut code = Code::new();
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        code.inst(1, &[1], &[(PUSH1, &[1])]);
        code.inst(2, &[2, 1], &[(PUSH1, &[2])]);
        // More opcodes of instruction 1, after those of instruction 2.
        code.vcode.add_inst_to_block(POP, Some(InstId(1)), BLOCK);
        code.identify();
        assert_eq!(code.faults(), [StackCaptureFault::RunsNotContiguous]);
        assert_eq!(code.records(), vec![]);
    }

    #[test]
    fn a_record_that_lists_a_call_continuation_is_a_fault() {
        let mut code = Code::new();
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        code.inst(1, &[1], &[(POP, &[])]);
        code.planned.before.insert(
            InstId(1),
            vec![
                PlannedWord::Value {
                    value: value(1),
                    constant: false,
                },
                PlannedWord::CallContinuation,
            ],
        );
        code.identify();
        assert_eq!(code.faults(), [StackCaptureFault::ContinuationInRecord]);
        assert_eq!(code.records(), vec![]);
    }

    // ---- identity ----------------------------------------------------------

    #[test]
    fn black_box_with_a_live_operand_keeps_the_operands_name() {
        // `black_box` returns its operand, which stays live: the allocator copies it inside the
        // instruction, and the result is the copy.
        let build = |c_record: &[u32]| {
            let mut code = Code::new();
            code.planned.identities.insert(value(2), value(1));
            code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
            code.inst(1, &[1], &[(DUP1, &[])]);
            code.inst(2, c_record, &[(ADD, &[])]);
            code.inst(3, &[3], &[(STOP, &[])]);
            code
        };
        let mut code = build(&[2, 1]);
        code.identify();
        assert_eq!(code.faults(), []);
        assert_eq!(
            code.records(),
            vec![rec(PUSH0, &[]), rec(DUP1, &[v(1)]), rec(STOP, &[v(3)])]
        );

        // The record that the copy is compared with must still hold the same number.
        let mut code = build(&[9, 1]);
        code.identify();
        assert_eq!(code.faults(), [StackCaptureFault::Conflict]);

        // The result is read, the operand is not: the operand's word is still live.
        let mut code = build(&[2, 1]);
        code.planned.live.insert(
            InstId(2),
            [value(2)].into_iter().collect::<BitSet<ValueId>>(),
        );
        let results = code.planned.identity_results();
        assert!(code.planned.is_live(InstId(2), value(1), &results));
        assert!(code.planned.is_live(InstId(2), value(2), &results));
        assert!(!code.planned.is_live(InstId(2), value(3), &results));
    }

    #[test]
    fn a_word_renamed_by_an_instruction_without_opcodes_keeps_the_operands_name() {
        // Without the copy, `black_box` emits nothing and the operand is the result.
        let mut code = Code::new();
        code.planned.identities.insert(value(2), value(1));
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        code.inst(1, &[1], &[]);
        code.inst(2, &[2], &[(PUSH1, &[1]), (ADD, &[])]);
        code.inst(3, &[3], &[(STOP, &[])]);
        code.identify();

        assert_eq!(code.faults(), []);
        assert_eq!(
            code.records(),
            vec![rec(PUSH0, &[]), rec(PUSH1, &[v(1)]), rec(STOP, &[v(3)])]
        );
    }

    #[test]
    fn constants_are_the_same_word_only_with_the_same_number() {
        let build = |x: u32, number: u64| {
            let mut code = Code::new();
            code.inst(0, &[], &[(PUSH1, &[5])]);
            code.constant_inst(1, &[1], &[(ADDRESS, &[]), (POP, &[])], &[(1, 5)]);
            code.constant_inst(2, &[x], &[(STOP, &[])], &[(x, number)]);
            code
        };
        for (x, number) in [(1, 5), (2, 5)] {
            let mut code = build(x, number);
            code.identify();
            assert_eq!(code.faults(), [], "v{x} holds {number}");
            assert_eq!(code.records(), vec![rec(PUSH1, &[]), rec(POP, &[T, v(1)])]);
        }
        let mut code = build(3, 6);
        code.identify();
        assert_eq!(code.faults(), [StackCaptureFault::Conflict]);
        assert_eq!(code.records(), vec![]);
    }

    // ---- continuations -----------------------------------------------------

    #[test]
    fn a_call_continuation_is_tagged_when_the_stack_at_the_call_is_not_known() {
        // Two pops underflow before the call, so the replay does not follow it. The continuation
        // is still tagged, so that the tag does not depend on what the replay could follow.
        for results in [1, 0] {
            let mut code = Code::new();
            code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
            let call = code.inst(
                1,
                &[1],
                &[
                    (POP, &[]),
                    (POP, &[]),
                    (PUSH1, &[]),
                    (SWAP1, &[]),
                    (PUSH1, &[]),
                    (JUMP, &[]),
                    (JUMPDEST, &[]),
                ],
            );
            code.inst(2, &[], &[(STOP, &[])]);
            code.planned.call_results.insert(InstId(1), results);
            code.label(call[2], call[6]);
            code.identify();

            assert_eq!(code.faults(), []);
            let tag = &code.vcode.stack_words[&call[6]];
            assert!(is_op(tag.op, JUMPDEST));
            assert_eq!(tag.values.len(), results);
            assert_eq!(code.records(), vec![rec(PUSH0, &[]), rec(POP, &[v(1)])]);
        }
    }

    #[test]
    fn only_a_call_continuation_is_listed_as_one() {
        // The word that the call pushes for its callee to return to is a continuation.
        let mut code = Code::new();
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        let call = code.inst(
            1,
            &[1],
            &[
                (PUSH1, &[]),
                (SWAP1, &[]),
                (ADDRESS, &[]),
                (POP, &[]),
                (PUSH1, &[]),
                (JUMP, &[]),
                (JUMPDEST, &[]),
            ],
        );
        code.inst(2, &[2], &[(STOP, &[])]);
        code.planned.call_results.insert(InstId(1), 1);
        code.label(call[0], call[6]);
        code.identify();
        let record = code
            .records()
            .into_iter()
            .find(|(op, _)| *op == POP as u8)
            .unwrap();
        assert_eq!(record.1, [T, v(1), EmittedWord::CallContinuation]);

        // A label that is the target of a jump but not the continuation of a call is a
        // temporary.
        let mut code = Code::new();
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        let other = code.inst(
            1,
            &[1],
            &[
                (PUSH1, &[]),
                (ADDRESS, &[]),
                (POP, &[]),
                (PUSH1, &[]),
                (JUMP, &[]),
                (JUMPDEST, &[]),
            ],
        );
        code.label(other[0], other[5]);
        code.label(other[3], other[5]);
        code.identify();
        let record = code
            .records()
            .into_iter()
            .find(|(op, _)| *op == POP as u8)
            .unwrap();
        assert_eq!(record.1, [T, T, v(1)]);
    }

    #[test]
    fn jumpdest_is_not_replayable() {
        assert!(!is_replayable(JUMPDEST));
        for op in [PUSH0, PUSH1, PUSH32, DUP1, DUP16, SWAP1, SWAP16, POP] {
            assert!(is_replayable(op), "{op:?}");
        }
        for op in [ADD, JUMP, JUMPI, JUMPDEST, STOP, MSTORE] {
            assert!(!is_replayable(op), "{op:?}");
            assert!(!is_replayable_byte(op as u8), "{op:?}");
        }
        for byte in 0..=u8::MAX {
            let in_ranges = (PUSH0 as u8..=PUSH32 as u8).contains(&byte)
                || (DUP1 as u8..=DUP16 as u8).contains(&byte)
                || (SWAP1 as u8..=SWAP16 as u8).contains(&byte)
                || byte == POP as u8;
            assert_eq!(is_replayable_byte(byte), in_ranges, "byte {byte:#x}");
        }
    }

    #[test]
    fn a_join_of_paths_of_different_heights_is_unknown() {
        // The jump arrives with no word and the fall-through with one.
        let mut code = Code::new();
        let a = code.inst(
            0,
            &[],
            &[
                (PUSH0, &[]),
                (PUSH1, &[]),
                (JUMPI, &[]),
                (PUSH0, &[]),
                (JUMPDEST, &[]),
            ],
        );
        code.inst(1, &[], &[(STOP, &[])]);
        code.label(a[1], a[4]);
        let records = code.records_unpruned();
        assert_eq!(code.faults(), []);
        assert_eq!(records, vec![rec(PUSH0, &[]), rec(PUSH0, &[])]);
    }

    // ---- the code after the passes that run above level 0 ----------------

    use crate::isa::evm::LateCleanupProfile;

    const B0: BlockId = BlockId(0);
    const B1: BlockId = BlockId(1);
    const B2: BlockId = BlockId(2);
    const B3: BlockId = BlockId(3);

    /// Identifies the words, runs the peephole pass and captures the boundaries of the reference
    /// code, as the compiler does before the passes that run above level 0.
    fn reference(code: &mut Code) {
        code.identify();
        assert_eq!(code.faults(), []);
        code.prune();
        code.capture();
    }

    /// The ending that every block of the merge tests shares: `PUSH1 5 ADD` computes t from the
    /// phi result r, then `PUSH0 MSTORE` and a return. `first` is the first instruction id.
    fn tail_of_t(code: &mut Code, first: u32, r: u32, t: u32) {
        code.at(B3);
        code.inst(first, &[r], &[(PUSH1, &[5]), (ADD, &[])]);
        code.inst(first + 1, &[t], &[(PUSH0, &[]), (MSTORE, &[])]);
        code.inst(
            first + 2,
            &[],
            &[(PUSH1, &[0x20]), (PUSH0, &[]), (RETURN, &[])],
        );
    }

    #[test]
    fn a_folded_duplicate_block_stands_for_both_and_the_join_is_planned() {
        // b0 branches on a to b1, else falls into b2; b1 and b2 are equal and jump to b3, where r
        // (a phi) is added to a. Layout: b0, b2, b1, b3.
        let mut code = Code::new();
        code.order = vec![B0, B2, B1, B3];
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        let branch = code.inst(1, &[1], &[(DUP1, &[]), (PUSH1, &[]), (JUMPI, &[])]);
        code.block_label(branch[1], B1);
        code.at(B2);
        let d = code.inst(2, &[1], &[(PUSH1, &[7]), (PUSH1, &[]), (JUMP, &[])]);
        code.block_label(d[1], B3);
        code.at(B1);
        let c = code.inst(3, &[1], &[(PUSH1, &[7]), (PUSH1, &[]), (JUMP, &[])]);
        code.block_label(c[1], B3);
        code.at(B3);
        code.inst(4, &[2, 1], &[(ADD, &[])]);
        code.inst(5, &[3], &[(STOP, &[])]);
        reference(&mut code);

        // Values: a = v1, r = v2 (the phi of b3), e = v3.
        let level_zero = vec![
            rec(PUSH0, &[]),
            rec(DUP1, &[v(1)]),
            rec(PUSH1, &[v(1)]),
            rec(PUSH1, &[v(1)]),
            rec(ADD, &[v(2), v(1)]),
            rec(STOP, &[v(3)]),
        ];
        assert_eq!(code.records(), level_zero);

        code.merge(LateCleanupProfile::Speed);
        assert_eq!(code.order, [B0, B2, B3]);
        assert_eq!(
            code.ops_of(B0),
            bytes(&[PUSH0, CALLDATALOAD, DUP1, PUSH1, JUMPI])
        );
        assert_eq!(code.ops_of(B2), bytes(&[PUSH1]));
        assert_eq!(code.ops_of(B3), bytes(&[ADD, STOP]));
        // b2 stands for both blocks and the two paths agree on its start. The join at b3 is the
        // planned one.
        assert_eq!(
            code.records(),
            vec![
                rec(PUSH0, &[]),
                rec(DUP1, &[v(1)]),
                rec(PUSH1, &[v(1)]),
                rec(ADD, &[v(2), v(1)]),
                rec(STOP, &[v(3)]),
            ]
        );
    }

    /// A branch on b, with the arms A (b1, entered by falling through) and B (b2, entered by the
    /// jump) that end in the same code, which falls into T (b3). Layout: b0, b1, b2, b3.
    ///
    /// `shared` is the code that A and B both end with, before the jump to b3; the stack there is
    /// `[b, a]`, so `SWAP1 POP` leaves b. A first adds one to b, so A's path holds y = b + 1
    /// where B's holds b. Values: a = v1, b = v2, y = v3, and r = v10 (the phi of b3) with
    /// t = v11 computed in T. `computed` makes `shared` compute a word from the one that it holds
    /// (z1 = 2 * y, z2 = z1 + 3 on A's path; w1 = 2 * b, w2 = w1 + 3 on B's), and r is the phi of
    /// z2 and w2.
    fn arms(computed: bool) -> Code {
        let mut code = Code::new();
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        code.inst(1, &[1], &[(PUSH1, &[0x20]), (CALLDATALOAD, &[])]);
        let branch = code.inst(2, &[2, 1], &[(DUP1, &[]), (PUSH1, &[]), (JUMPI, &[])]);
        code.block_label(branch[1], B2);
        code.at(B1);
        code.inst(3, &[2, 1], &[(PUSH1, &[1]), (ADD, &[])]);
        let (a_jump, b_jump);
        if computed {
            code.inst(
                4,
                &[3, 1],
                &[(SWAP1, &[]), (POP, &[]), (PUSH1, &[2]), (MUL, &[])],
            );
            code.inst(5, &[4], &[(PUSH1, &[3]), (ADD, &[])]);
            a_jump = code.inst(6, &[5], &[(PUSH1, &[]), (JUMP, &[])]);
            code.at(B2);
            code.inst(
                7,
                &[2, 1],
                &[(SWAP1, &[]), (POP, &[]), (PUSH1, &[2]), (MUL, &[])],
            );
            code.inst(8, &[6], &[(PUSH1, &[3]), (ADD, &[])]);
            b_jump = code.inst(9, &[7], &[(PUSH1, &[]), (JUMP, &[])]);
            tail_of_t(&mut code, 10, 10, 11);
        } else {
            code.inst(4, &[3, 1], &[(SWAP1, &[]), (POP, &[])]);
            a_jump = code.inst(5, &[3], &[(PUSH1, &[]), (JUMP, &[])]);
            code.at(B2);
            code.inst(6, &[2, 1], &[(SWAP1, &[]), (POP, &[])]);
            b_jump = code.inst(7, &[2], &[(PUSH1, &[]), (JUMP, &[])]);
            tail_of_t(&mut code, 8, 10, 11);
        }
        code.block_label(a_jump[0], B3);
        code.block_label(b_jump[0], B3);
        code
    }

    #[test]
    fn a_borrowed_suffix_that_only_moves_words_rejoins_with_the_planned_stack() {
        let mut code = arms(false);
        reference(&mut code);
        code.merge(LateCleanupProfile::Speed);
        // A loses its copy of the shared code and its jump, and falls into B, which falls into T.
        assert_eq!(code.order, [B0, B1, B2, B3]);
        assert_eq!(code.ops_of(B1), bytes(&[PUSH1, ADD]));
        assert_eq!(code.ops_of(B2), bytes(&[SWAP1, POP]));
        assert_eq!(
            code.ops_of(B3),
            bytes(&[PUSH1, ADD, PUSH0, MSTORE, PUSH1, PUSH0, RETURN])
        );

        // A's path holds y where B's holds b: B's start lists a temporary, and T's start is the
        // planned one with its phi result.
        assert_eq!(
            code.records(),
            vec![
                rec(PUSH0, &[]),
                rec(PUSH1, &[v(1)]),
                rec(DUP1, &[v(2), v(1)]),
                rec(PUSH1, &[v(2), v(1)]),
                rec(SWAP1, &[T, v(1)]),
                rec(PUSH1, &[v(10)]),
                rec(PUSH0, &[v(11)]),
                rec(PUSH1, &[]),
            ]
        );
    }

    #[test]
    fn a_borrowed_suffix_that_computes_takes_the_lenders_values() {
        let mut code = arms(true);
        reference(&mut code);
        code.merge(LateCleanupProfile::Speed);
        assert_eq!(code.order, [B0, B1, B2, B3]);
        assert_eq!(code.ops_of(B1), bytes(&[PUSH1, ADD]));
        assert_eq!(
            code.ops_of(B2),
            bytes(&[SWAP1, POP, PUSH1, MUL, PUSH1, ADD])
        );

        // At B's `PUSH1 3`, B's own path holds w1 and A's holds z1: a temporary. T starts with
        // the planned stack.
        let records = code.records();
        assert!(
            records.contains(&rec(PUSH1, &[T])),
            "the shared code names no word that its paths disagree on: {records:?}"
        );
        assert!(
            records.contains(&rec(PUSH1, &[v(10)])),
            "T starts with its phi result: {records:?}"
        );
        assert_eq!(
            records[records.len() - 2..],
            [rec(PUSH0, &[v(11)]), rec(PUSH1, &[])]
        );

        // A rewrite of the borrowed code breaks the alignment: two new opcodes after B's `SWAP1`
        // make A's path lose its correspondence. T's start is a temporary where the paths differ,
        // and every word that T computes is one on B's path only.
        let mut code = arms(true);
        reference(&mut code);
        code.merge(LateCleanupProfile::Speed);
        let swap = code.vcode.block_insns(B2).next().unwrap();
        let mut ops: Vec<VCodeInst> = code.vcode.block_insns(B2).collect();
        let push = code.vcode.insts.push(PUSH0);
        let pop = code.vcode.insts.push(POP);
        ops.splice(1..1, [push, pop]);
        crate::isa::evm::late_block_merge::replace_block_insts(&mut code.vcode, B2, &ops);
        assert_eq!(code.vcode.insts[swap] as u8, SWAP1 as u8);
        let records = code.records();
        assert!(
            records.contains(&rec(PUSH1, &[T])) && !records.contains(&rec(PUSH1, &[v(10)])),
            "T starts with a temporary where A's path is lost: {records:?}"
        );
        assert_eq!(
            records[records.len() - 2..],
            [rec(PUSH0, &[T]), rec(PUSH1, &[])]
        );
    }

    /// The records whose opcode is in `block`.
    fn records_of(code: &mut Code, block: BlockId) -> Vec<(u8, Vec<EmittedWord>)> {
        if code.vcode.stack_boundaries.code.is_empty() {
            code.capture();
        }
        let ops: Vec<VCodeInst> = code.vcode.block_insns(block).collect();
        code.emitted()
            .into_iter()
            .filter(|record| ops.contains(&record.at))
            .map(|record| (code.vcode.insts[record.at] as u8, record.words))
            .collect()
    }

    /// The tail of two blocks that end in the same code, which `run_common_tail_merge` cannot
    /// reach from a whole block: d1 (b1) and d2 (b3) differ in their first opcodes, and e (b2)
    /// leads to d2 with one more word on the stack than d1 has. `e_pops_a`: e drops `a`, so d2
    /// has the same depth as d1.
    fn two_depths(e_pops_a: bool) -> Code {
        let tail: &[(OpCode, &[u8])] = &[
            (PUSH32, &[0x11; 32]),
            (PUSH0, &[]),
            (MSTORE, &[]),
            (PUSH1, &[0x20]),
            (PUSH0, &[]),
            (REVERT, &[]),
        ];
        let mut code = Code::new();
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        let branch = code.inst(1, &[1], &[(DUP1, &[]), (PUSH1, &[]), (JUMPI, &[])]);
        code.block_label(branch[1], B2);
        code.at(B1);
        code.inst(2, &[1], &[(PUSH1, &[1]), (SLOAD, &[]), (POP, &[])]);
        code.inst(3, &[1], tail);
        code.at(B2);
        code.inst(4, &[1], &[(PUSH1, &[0x20]), (CALLDATALOAD, &[])]);
        code.at(B3);
        if e_pops_a {
            code.at(B2);
            code.inst(5, &[2, 1], &[(SWAP1, &[]), (POP, &[])]);
            // The fall-through into d2 is an instruction that emits nothing.
            code.inst(8, &[2], &[]);
            code.at(B3);
            code.inst(6, &[2], &[(PUSH1, &[2]), (SLOAD, &[]), (POP, &[])]);
            code.inst(7, &[2], tail);
        } else {
            code.at(B2);
            code.inst(8, &[2, 1], &[]);
            code.at(B3);
            code.inst(6, &[2, 1], &[(PUSH1, &[2]), (SLOAD, &[]), (POP, &[])]);
            code.inst(7, &[2, 1], tail);
        }
        code
    }

    #[test]
    fn a_common_tail_at_two_depths_has_no_record_and_two_depths_agree_where_equal() {
        for e_pops_a in [false, true] {
            let mut code = two_depths(e_pops_a);
            reference(&mut code);
            code.merge(LateCleanupProfile::Size);
            let tail = *code.order.last().unwrap();
            assert_eq!(code.order.len(), 5, "{:?}", code.order);
            assert!(![B0, B1, B2, B3].contains(&tail));
            assert_eq!(
                code.ops_of(tail),
                bytes(&[PUSH32, PUSH0, MSTORE, PUSH1, PUSH0, REVERT])
            );
            assert_eq!(code.ops_of(B1), bytes(&[PUSH1, SLOAD, POP, PUSH0, JUMP]));
            assert_eq!(code.ops_of(B3), bytes(&[PUSH1, SLOAD, POP, PUSH0, JUMP]));

            // The blocks that lead to the tail have the records of level 0.
            assert_eq!(
                records_of(&mut code, B1),
                vec![rec(PUSH1, &[v(1)]), rec(POP, &[T, v(1)])]
            );
            let below: Vec<EmittedWord> = if e_pops_a {
                vec![v(2)]
            } else {
                vec![v(2), v(1)]
            };
            let popped: Vec<EmittedWord> = [T].into_iter().chain(below.clone()).collect();
            assert_eq!(
                records_of(&mut code, B3),
                vec![rec(PUSH1, &below), rec(POP, &popped)]
            );
            let in_tail = records_of(&mut code, tail);
            if e_pops_a {
                // Both paths hold one word below the tail, which differs: a temporary.
                assert_eq!(in_tail, vec![rec(PUSH32, &[T]), rec(PUSH1, &[T])]);
            } else {
                // One word and two words: no record in the tail.
                assert_eq!(in_tail, vec![]);
            }
        }
    }

    /// `b0` ends with the dispatch of an `Abs16` jump table on the selector s (v2), over a (v1),
    /// to `b1` and `b2`, which both start with `[a]`. `leaks` stores a copy of the table word.
    fn dispatch(leaks: bool) -> Code {
        let mut code = Code::new();
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        code.inst(1, &[1], &[(PUSH1, &[0x20]), (CALLDATALOAD, &[])]);
        let ops: Vec<(OpCode, &[u8])> = if leaks {
            vec![
                (PUSH1, &[4]),
                (SHL, &[]),
                (PUSH32, &[]),
                (DUP1, &[]),
                (PUSH0, &[]),
                (MSTORE, &[]),
                (SWAP1, &[]),
                (SHL, &[]),
                (PUSH1, &[240]),
                (SHR, &[]),
                (JUMP, &[]),
            ]
        } else {
            vec![
                (PUSH1, &[4]),
                (SHL, &[]),
                (PUSH32, &[]),
                (SWAP1, &[]),
                (SHL, &[]),
                (PUSH1, &[240]),
                (SHR, &[]),
                (JUMP, &[]),
            ]
        };
        let table = ops
            .iter()
            .position(|&(op, _)| op as u8 == PUSH32 as u8)
            .unwrap();
        let dispatch = code.inst(2, &[2, 1], &ops);
        let labels = [B1, B2]
            .iter()
            .map(|&block| code.vcode.labels.push(Label::Block(block)))
            .collect();
        code.vcode.fixups.insert((
            dispatch[table],
            VCodeFixup::JumpTable(crate::machinst::vcode::JumpTableFixup::Abs16(labels)),
        ));
        // The lanes start with the `JUMPDEST` that a jump to them needs.
        code.at(B1);
        code.inst(3, &[1], &[(JUMPDEST, &[]), (STOP, &[])]);
        code.at(B2);
        code.inst(4, &[1], &[(JUMPDEST, &[]), (STOP, &[])]);
        code
    }

    #[test]
    fn jump_tables_are_followed_to_every_target() {
        let mut code = dispatch(false);
        reference(&mut code);
        assert!(super::super::compress_rel8_jump_tables(
            &mut code.vcode,
            &code.order
        ));
        assert_eq!(
            code.ops_of(B0),
            bytes(&[
                PUSH0,
                CALLDATALOAD,
                PUSH1,
                CALLDATALOAD,
                PUSH32,
                SWAP1,
                BYTE,
                PC,
                ADD,
                JUMP
            ])
        );
        assert_eq!(
            code.records(),
            vec![
                rec(PUSH0, &[]),
                rec(PUSH1, &[v(1)]),
                rec(PUSH32, &[v(2), v(1)]),
                rec(PC, &[T, v(1)]),
                rec(ADD, &[T, T, v(1)]),
                rec(JUMP, &[T, v(1)]),
                rec(JUMPDEST, &[v(1)]),
                rec(STOP, &[v(1)]),
                rec(JUMPDEST, &[v(1)]),
                rec(STOP, &[v(1)]),
            ]
        );

        // The table word is stored before the dispatch: the table can be used from memory, so
        // its targets are reached by a jump that the analysis does not see.
        let mut code = dispatch(true);
        reference(&mut code);
        assert!(records_of(&mut code, B1).is_empty());
        assert!(records_of(&mut code, B2).is_empty());
        assert!(!records_of(&mut code, B0).is_empty());
    }

    /// Adds `ops` (no tag, no owner) to `block` of the emitted code, before position `at`.
    fn insert_opcodes(code: &mut Code, block: BlockId, at: usize, ops: &[(OpCode, &[u8])]) {
        let mut insts: Vec<VCodeInst> = code.vcode.block_insns(block).collect();
        let new: Vec<VCodeInst> = ops
            .iter()
            .map(|&(op, imm)| {
                let o = crate::isa::evm::late_block_merge::create_inst(&mut code.vcode, op);
                if !imm.is_empty() {
                    code.vcode.inst_imm_bytes.insert((o, imm.into()));
                }
                o
            })
            .collect();
        insts.splice(at..at, new);
        crate::isa::evm::late_block_merge::replace_block_insts(&mut code.vcode, block, &insts);
    }

    #[test]
    fn retained_words_in_the_middle_are_carried_and_matched() {
        // q computes x and jumps to T, which adds a to x. Retained literals put a word below
        // x and deepen T's read of a by one.
        let mut code = Code::new();
        let q = code.inst(0, &[1], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        let jump = code.inst(1, &[2, 1], &[(PUSH1, &[]), (JUMP, &[])]);
        code.block_label(jump[0], B1);
        code.at(B1);
        let t = code.inst(2, &[2, 1], &[(DUP2, &[]), (ADD, &[])]);
        code.inst(3, &[3, 1], &[(STOP, &[])]);
        let _ = q;
        reference(&mut code);

        assert_eq!(
            code.records(),
            vec![
                rec(PUSH0, &[v(1)]),
                rec(PUSH1, &[v(2), v(1)]),
                rec(DUP2, &[v(2), v(1)]),
                rec(STOP, &[v(3), v(1)]),
            ]
        );

        insert_opcodes(&mut code, B0, 0, &[(PUSH1, &[7])]);
        code.vcode.insts[t[0]] = DUP3;
        assert_eq!(
            code.ops_of(B0),
            bytes(&[PUSH1, PUSH0, CALLDATALOAD, PUSH1, JUMP])
        );
        assert_eq!(
            code.records(),
            vec![
                rec(PUSH1, &[v(1)]),
                rec(PUSH1, &[v(2), T, v(1)]),
                rec(DUP3, &[v(2), T, v(1)]),
                rec(STOP, &[v(3), T, v(1)]),
            ]
        );
    }

    #[test]
    fn a_return_through_shared_code_reaches_each_continuation_with_its_own_stack() {
        // Two sites with a and b on their stacks push the address of their continuation and jump
        // to one block that returns by that address.
        let b4 = BlockId(4);
        let mut code = Code::new();
        code.order = vec![B0, B1, B2, B3, b4];
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        let branch = code.inst(1, &[1], &[(DUP1, &[]), (PUSH1, &[]), (JUMPI, &[])]);
        code.block_label(branch[1], B2);
        code.at(B1);
        let s1 = code.inst(2, &[1], &[(PUSH1, &[]), (JUMP, &[])]);
        code.block_label(s1[0], B3);
        code.at(B2);
        let s2 = code.inst(3, &[2], &[(PUSH1, &[]), (JUMP, &[])]);
        code.block_label(s2[0], b4);
        code.at(B3);
        code.inst(4, &[1], &[(STOP, &[])]);
        code.at(b4);
        code.inst(5, &[2], &[(STOP, &[])]);
        reference(&mut code);

        // Hand edit: each site pushes its continuation, then the address of a new block S that
        // does nothing but return.
        let shared = BlockId(6);
        code.order.push(shared);
        for (site, target) in [(B1, B3), (B2, b4)] {
            let first = code.vcode.block_insns(site).next().unwrap();
            let _ = first;
            let mut insts: Vec<VCodeInst> = code.vcode.block_insns(site).collect();
            let jump = insts.pop().unwrap();
            let _ = jump;
            let push = crate::isa::evm::late_block_merge::create_inst(&mut code.vcode, PUSH1);
            let jump = crate::isa::evm::late_block_merge::create_inst(&mut code.vcode, JUMP);
            code.block_label(push, shared);
            insts.extend([push, jump]);
            crate::isa::evm::late_block_merge::replace_block_insts(&mut code.vcode, site, &insts);
            let _ = target;
        }
        let jumpdest = crate::isa::evm::late_block_merge::create_inst(&mut code.vcode, JUMPDEST);
        let ret = crate::isa::evm::late_block_merge::create_inst(&mut code.vcode, JUMP);
        crate::isa::evm::late_block_merge::replace_block_insts(
            &mut code.vcode,
            shared,
            &[jumpdest, ret],
        );

        let at_each = |code: &mut Code, block| records_of(code, block);
        assert_eq!(at_each(&mut code, B3), vec![rec(STOP, &[v(1)])]);
        assert_eq!(at_each(&mut code, b4), vec![rec(STOP, &[v(2)])]);
        assert_eq!(
            at_each(&mut code, shared),
            vec![rec(JUMPDEST, &[T, T]), rec(JUMP, &[T, T])]
        );
    }

    #[test]
    fn a_label_that_escapes_makes_its_target_unknown() {
        // b1 stores the address of b3, which another jump can then reach from memory. b2 jumps to
        // b3 normally. b4 follows b3 only.
        let (b4, b2, b3) = (BlockId(4), B2, B3);
        let mut code = Code::new();
        code.order = vec![B0, B1, b2, b3, b4];
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        let branch = code.inst(1, &[1], &[(DUP1, &[]), (PUSH1, &[]), (JUMPI, &[])]);
        code.block_label(branch[1], b2);
        code.at(B1);
        let store = code.inst(
            2,
            &[1],
            &[(PUSH1, &[]), (PUSH0, &[]), (MSTORE, &[]), (STOP, &[])],
        );
        code.block_label(store[0], b3);
        code.at(b2);
        let jump = code.inst(3, &[1], &[(PUSH1, &[]), (JUMP, &[])]);
        code.block_label(jump[0], b3);
        code.at(b3);
        let onward = code.inst(4, &[1], &[(PUSH1, &[]), (JUMP, &[])]);
        code.block_label(onward[0], b4);
        code.at(b4);
        code.inst(5, &[1], &[(STOP, &[])]);
        reference(&mut code);

        assert!(!records_of(&mut code, b2).is_empty());
        assert_eq!(records_of(&mut code, b3), vec![]);
        assert_eq!(records_of(&mut code, b4), vec![]);
    }

    #[test]
    fn a_label_carried_into_unknown_code_makes_its_target_unknown() {
        // b0 branches to b2 or falls into b1. Both go to b3, which stops, with `a` on the stack.
        // Hand edit: b1 pushes 9 and the address of b3, then jumps to a new block S that returns
        // by the address on the stack. S is known unless its address escapes, so the address of b3
        // reaches b3 by a path with a different stack than the other path's.
        let build = |store: bool| {
            let s = BlockId(4);
            let mut code = Code::new();
            code.order = vec![B0, B1, B2, B3];
            code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
            let branch = code.inst(1, &[1], &[(DUP1, &[]), (PUSH1, &[]), (JUMPI, &[])]);
            code.block_label(branch[1], B2);
            code.at(B1);
            let jump = code.inst(2, &[1], &[(PUSH1, &[]), (JUMP, &[])]);
            code.block_label(jump[0], B3);
            code.at(B2);
            let jump = code.inst(3, &[1], &[(PUSH1, &[]), (JUMP, &[])]);
            code.block_label(jump[0], B3);
            code.at(B3);
            code.inst(4, &[1], &[(STOP, &[])]);
            reference(&mut code);
            assert_eq!(records_of(&mut code, B3), vec![rec(STOP, &[v(1)])]);

            code.order.push(s);
            let jumpdest =
                crate::isa::evm::late_block_merge::create_inst(&mut code.vcode, JUMPDEST);
            let ret = crate::isa::evm::late_block_merge::create_inst(&mut code.vcode, JUMP);
            crate::isa::evm::late_block_merge::replace_block_insts(
                &mut code.vcode,
                s,
                &[jumpdest, ret],
            );
            insert_opcodes(&mut code, B1, 0, &[(PUSH1, &[9])]);
            insert_opcodes(&mut code, B1, 2, &[(PUSH1, &[])]);
            let push = code.vcode.block_insns(B1).nth(2).unwrap();
            code.block_label(push, s);
            if store {
                insert_opcodes(
                    &mut code,
                    B0,
                    0,
                    &[(PUSH1, &[]), (PUSH0, &[]), (MSTORE, &[])],
                );
                let push = code.vcode.block_insns(B0).next().unwrap();
                code.block_label(push, s);
            }
            code
        };

        // Without the store the path through b1 and S reaches b3 with `[9, a]`: the paths into b3
        // have two heights, and b3 has no record.
        assert_eq!(records_of(&mut build(false), B3), vec![]);
        // With the store S is unknown, and so is every address that a path carries into it.
        assert_eq!(records_of(&mut build(true), B3), vec![]);
    }

    // ---- retained literals: addresses as words ---------------------------------------------

    /// The dispatch of an `Abs16` table that `compress_rel8_jump_tables` compresses, on the
    /// selector on top of the stack.
    const DISPATCH: [(OpCode, &[u8]); 8] = [
        (PUSH1, &[4]),
        (SHL, &[]),
        (PUSH32, &[]),
        (SWAP1, &[]),
        (SHL, &[]),
        (PUSH1, &[240]),
        (SHR, &[]),
        (JUMP, &[]),
    ];

    fn jump_table_of(code: &Code, block: BlockId) -> VCodeInst {
        code.vcode
            .block_insns(block)
            .find(|&o| {
                matches!(
                    code.vcode.fixups.get(o),
                    Some((_, VCodeFixup::JumpTable(_)))
                )
            })
            .expect("a block with a jump table")
    }

    fn abs16(code: &mut Code, push: VCodeInst, blocks: &[BlockId]) {
        let labels = blocks
            .iter()
            .map(|&block| code.vcode.labels.push(Label::Block(block)))
            .collect();
        code.vcode.fixups.insert((
            push,
            VCodeFixup::JumpTable(crate::machinst::vcode::JumpTableFixup::Abs16(labels)),
        ));
    }

    /// Two ladders of two lanes. The first dispatch (b0, on `a`) leads to b1 and b2, which end in
    /// b3; b3 computes `b` and dispatches again to b4 and b5, which end in b6. Every lane starts
    /// with a `JUMPDEST` and keeps its stack. The two ladders have the same opcodes at the same
    /// distances from their dispatches. After the reference is captured the tables are compressed
    /// to `Rel8`, and the second dispatch uses the table of the first one.
    fn two_ladders() -> Code {
        let blocks: Vec<BlockId> = (0..7).map(BlockId).collect();
        let mut code = Code::new();
        code.order = blocks.clone();
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        code.inst(1, &[1], &[(PUSH1, &[0x20]), (CALLDATALOAD, &[])]);
        let first = code.inst(2, &[2, 1], &DISPATCH);
        abs16(&mut code, first[2], &[blocks[1], blocks[2]]);
        code.at(blocks[1]);
        let jump = code.inst(
            3,
            &[1],
            &[
                (JUMPDEST, &[]),
                (PUSH1, &[1]),
                (POP, &[]),
                (PUSH1, &[]),
                (JUMP, &[]),
            ],
        );
        code.block_label(jump[3], blocks[3]);
        code.at(blocks[2]);
        code.inst(4, &[1], &[(JUMPDEST, &[]), (PUSH1, &[2]), (POP, &[])]);
        code.at(blocks[3]);
        code.inst(5, &[1], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        code.inst(6, &[3, 1], &[(PUSH1, &[0x20]), (CALLDATALOAD, &[])]);
        let second = code.inst(7, &[4, 3, 1], &DISPATCH);
        abs16(&mut code, second[2], &[blocks[4], blocks[5]]);
        code.at(blocks[4]);
        let jump = code.inst(
            8,
            &[3, 1],
            &[
                (JUMPDEST, &[]),
                (PUSH1, &[1]),
                (POP, &[]),
                (PUSH1, &[]),
                (JUMP, &[]),
            ],
        );
        code.block_label(jump[3], blocks[6]);
        code.at(blocks[5]);
        code.inst(9, &[3, 1], &[(JUMPDEST, &[]), (PUSH1, &[2]), (POP, &[])]);
        code.at(blocks[6]);
        code.inst(10, &[3, 1], &[(STOP, &[])]);
        reference(&mut code);
        assert!(super::super::compress_rel8_jump_tables(
            &mut code.vcode,
            &code.order
        ));
        // The retained-literal pass keeps one table: the second dispatch pushes the first one's
        // word, and its own `PC` adds the byte of the lane.
        let first = jump_table_of(&code, blocks[0]);
        let second = jump_table_of(&code, blocks[3]);
        let table = code.vcode.fixups.get(first).unwrap().1.clone();
        code.vcode.fixups.insert((second, table));
        code
    }

    #[test]
    fn a_relative_table_used_at_another_pc_reaches_the_lanes_at_that_pc() {
        let mut code = two_ladders();
        assert_eq!(
            code.ops_of(B3),
            bytes(&[
                PUSH0,
                CALLDATALOAD,
                PUSH1,
                CALLDATALOAD,
                PUSH32,
                SWAP1,
                BYTE,
                PC,
                ADD,
                JUMP
            ])
        );
        // The lanes of the second ladder start blocks that no label names.
        let named = |code: &Code, block: BlockId| {
            code.vcode.fixups.values().any(|(_, fixup)| match fixup {
                VCodeFixup::JumpTable(table) => table
                    .labels()
                    .iter()
                    .any(|&label| code.vcode.labels[label] == Label::Block(block)),
                _ => false,
            })
        };
        assert!(named(&code, B1) && !named(&code, BlockId(4)));
        // Each lane has the stack of its own dispatch. The second ladder's lanes hold `b` above
        // `a`, which the first ladder's lanes do not.
        let (a, ba) = ([v(1)], [v(3), v(1)]);
        assert_eq!(
            records_of(&mut code, B1),
            vec![rec(JUMPDEST, &a), rec(PUSH1, &a)]
        );
        assert_eq!(records_of(&mut code, B2), vec![rec(JUMPDEST, &a)]);
        assert_eq!(
            records_of(&mut code, BlockId(4)),
            vec![rec(JUMPDEST, &ba), rec(PUSH1, &ba)]
        );
        assert_eq!(records_of(&mut code, BlockId(5)), vec![rec(JUMPDEST, &ba)]);
        assert_eq!(
            records_of(&mut code, BlockId(6)),
            vec![rec(STOP, &[v(3), v(1)])]
        );
    }

    /// Two sites with `a` and `b` return through one copy of two steps, as the relative outline
    /// of retained literals does: a site pushes the address of its continuation below its word,
    /// then dispatches with `PUSH @base ADD JUMP`, where `base` is the address of the first
    /// step, the origin of the table.
    fn outlined_sites() -> (Code, BlockId) {
        let (b4, shared) = (BlockId(4), BlockId(5));
        let mut code = Code::new();
        code.order = vec![B0, B1, B2, B3, b4];
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        let branch = code.inst(1, &[1], &[(DUP1, &[]), (PUSH1, &[]), (JUMPI, &[])]);
        code.block_label(branch[1], B2);
        code.at(B1);
        let s1 = code.inst(2, &[1], &[(PUSH1, &[]), (JUMP, &[])]);
        code.block_label(s1[0], B3);
        code.at(B2);
        let s2 = code.inst(3, &[2], &[(PUSH1, &[]), (JUMP, &[])]);
        code.block_label(s2[0], b4);
        code.at(B3);
        code.inst(4, &[1], &[(STOP, &[])]);
        code.at(b4);
        code.inst(5, &[2], &[(STOP, &[])]);
        reference(&mut code);

        // The shared steps: a step that keeps the stack, and the exit that returns by the word
        // below the top.
        code.order.push(shared);
        let make = |code: &mut Code, op| {
            crate::isa::evm::late_block_merge::create_inst(&mut code.vcode, op)
        };
        let ops: Vec<VCodeInst> = [JUMPDEST, PUSH1, POP, JUMPDEST, SWAP1, JUMP]
            .into_iter()
            .map(|op| make(&mut code, op))
            .collect();
        let (step, exit) = (ops[0], ops[3]);
        crate::isa::evm::late_block_merge::replace_block_insts(&mut code.vcode, shared, &ops);
        let labels = [step, exit]
            .iter()
            .map(|&target| code.vcode.labels.push(Label::Insn(target)))
            .collect();
        let table = crate::machinst::vcode::JumpTableFixup::Rel8 {
            pc_inst: step,
            labels,
        };
        for site in [B1, B2] {
            let mut insts: Vec<VCodeInst> = code.vcode.block_insns(site).collect();
            insts.pop();
            let tail: Vec<VCodeInst> = [SWAP1, PUSH32, PUSH0, BYTE, PUSH1, ADD, JUMP]
                .into_iter()
                .map(|op| make(&mut code, op))
                .collect();
            code.vcode
                .fixups
                .insert((tail[1], VCodeFixup::JumpTable(table.clone())));
            let base = code.vcode.labels.push(Label::Insn(step));
            code.vcode.fixups.insert((tail[4], VCodeFixup::Label(base)));
            insts.extend(tail);
            crate::isa::evm::late_block_merge::replace_block_insts(&mut code.vcode, site, &insts);
        }
        (code, shared)
    }

    #[test]
    fn a_relative_table_based_on_a_label_reaches_its_labels_without_escape() {
        let (mut code, shared) = outlined_sites();
        assert_eq!(
            code.ops_of(B1),
            bytes(&[PUSH1, SWAP1, PUSH32, PUSH0, BYTE, PUSH1, ADD, JUMP])
        );
        // Each continuation has the stack of its own site.
        assert_eq!(records_of(&mut code, B3), vec![rec(STOP, &[v(1)])]);
        assert_eq!(records_of(&mut code, BlockId(4)), vec![rec(STOP, &[v(2)])]);
        // The steps are known: the two sites differ in the word below the continuation, and in
        // the continuation.
        assert_eq!(
            records_of(&mut code, shared),
            vec![
                rec(JUMPDEST, &[T, T]),
                rec(PUSH1, &[T, T]),
                rec(JUMPDEST, &[T, T]),
                rec(SWAP1, &[T, T]),
            ]
        );
    }

    #[test]
    fn an_unknown_jump_makes_unnamed_jumpdests_unknown() {
        // b0 branches to b2 or falls into b1, which jumps to a computed address. b2 falls into
        // b3, which starts with a `JUMPDEST` that no label names, and goes on to b4. The
        // computed jump can land on b3, so b3 and b4 are unknown.
        let b4 = BlockId(4);
        let mut code = Code::new();
        code.order = vec![B0, B1, B2, B3, b4];
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        let branch = code.inst(1, &[1], &[(DUP1, &[]), (PUSH1, &[]), (JUMPI, &[])]);
        code.block_label(branch[1], B2);
        code.at(B1);
        code.inst(
            2,
            &[1],
            &[(PUSH1, &[0x40]), (PUSH1, &[0x20]), (ADD, &[]), (JUMP, &[])],
        );
        code.at(B2);
        code.inst(3, &[1], &[(PUSH0, &[]), (PUSH0, &[]), (MSTORE, &[])]);
        code.at(B3);
        let onward = code.inst(4, &[1], &[(JUMPDEST, &[]), (PUSH1, &[]), (JUMP, &[])]);
        code.block_label(onward[1], b4);
        code.at(b4);
        code.inst(5, &[1], &[(STOP, &[])]);
        reference(&mut code);

        assert!(!records_of(&mut code, B2).is_empty());
        assert_eq!(records_of(&mut code, B3), vec![]);
        assert_eq!(records_of(&mut code, b4), vec![]);
    }

    #[test]
    fn adding_a_table_to_a_word_that_is_not_an_address_escapes_the_table() {
        // b0 dispatches `PUSH32 table; PUSH0 CALLDATALOAD; ADD; JUMP`: a table plus a number from
        // the call data. The sum can be any address, so the lanes have no record. The same for
        // an `Abs16` table and a `Rel8` table.
        for relative in [false, true] {
            let mut code = Code::new();
            code.order = vec![B0, B1, B2];
            code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
            let pc = code.inst(1, &[1], &[(PC, &[]), (POP, &[])]);
            let dispatch = code.inst(
                2,
                &[1],
                &[
                    (PUSH32, &[]),
                    (PUSH0, &[]),
                    (CALLDATALOAD, &[]),
                    (ADD, &[]),
                    (JUMP, &[]),
                ],
            );
            if relative {
                let labels = [B1, B2]
                    .iter()
                    .map(|&block| code.vcode.labels.push(Label::Block(block)))
                    .collect();
                code.vcode.fixups.insert((
                    dispatch[0],
                    VCodeFixup::JumpTable(crate::machinst::vcode::JumpTableFixup::Rel8 {
                        pc_inst: pc[0],
                        labels,
                    }),
                ));
            } else {
                abs16(&mut code, dispatch[0], &[B1, B2]);
            }
            code.at(B1);
            code.inst(3, &[1], &[(JUMPDEST, &[]), (STOP, &[])]);
            code.at(B2);
            code.inst(4, &[1], &[(JUMPDEST, &[]), (STOP, &[])]);
            reference(&mut code);

            assert!(!records_of(&mut code, B0).is_empty());
            assert_eq!(records_of(&mut code, B1), vec![], "relative {relative}");
            assert_eq!(records_of(&mut code, B2), vec![], "relative {relative}");
        }
    }

    #[test]
    fn a_function_pointer_keeps_its_value() {
        // `get_function_ptr` pushes the address of a function and the allocator lists the result
        // as a value. A `PUSH` of a function label that carries a tag is that value: the block
        // keeps its records and no fault is raised. Only an untagged push of such a label is a
        // unit address (see `Word::Unit`).
        let mut code = Code::new();
        let pointer = code.inst(0, &[], &[(PUSH1, &[])]);
        let callee = code
            .vcode
            .labels
            .push(Label::Function(FuncRef::from_u32(1)));
        code.vcode
            .fixups
            .insert((pointer[0], VCodeFixup::Label(callee)));
        code.inst(
            1,
            &[1],
            &[(CALLVALUE, &[]), (POP, &[]), (PUSH0, &[]), (MSTORE, &[])],
        );
        code.inst(2, &[], &[(STOP, &[])]);
        code.identify();

        assert_eq!(code.faults(), []);
        assert_eq!(
            code.records(),
            vec![rec(PUSH1, &[]), rec(POP, &[T, v(1)]), rec(STOP, &[])]
        );
    }

    #[test]
    fn a_table_word_changed_by_another_opcode_is_not_followed() {
        // The compressed dispatch `PUSH32 table SWAP1 BYTE PC ADD JUMP` with `PUSH1 3 MUL`
        // after the `BYTE`: the destination is the `PC` plus three times a lane's byte, an
        // address that the table does not list. Selector 0 reaches b3, which no label names and
        // which b2 falls into with a different stack. None of the lanes or b3 has a record.
        let mut code = Code::new();
        code.order = vec![B0, B1, B2, B3];
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        code.inst(1, &[1], &[(PUSH1, &[0x20]), (CALLDATALOAD, &[])]);
        let dispatch = code.inst(2, &[2, 1], &DISPATCH);
        abs16(&mut code, dispatch[2], &[B1, B2]);
        code.at(B1);
        code.inst(3, &[1], &[(JUMPDEST, &[]), (STOP, &[])]);
        code.at(B2);
        code.inst(4, &[1], &[(JUMPDEST, &[]), (PUSH0, &[])]);
        code.inst(5, &[8, 1], &[(PUSH0, &[])]);
        code.inst(6, &[7, 8, 1], &[(PUSH0, &[])]);
        code.at(B3);
        code.inst(7, &[6, 7, 8, 1], &[(JUMPDEST, &[]), (STOP, &[])]);
        reference(&mut code);
        assert!(super::super::compress_rel8_jump_tables(
            &mut code.vcode,
            &code.order
        ));
        let byte = code
            .vcode
            .block_insns(B0)
            .position(|o| code.vcode.insts[o] as u8 == BYTE as u8)
            .unwrap();
        insert_opcodes(&mut code, B0, byte + 1, &[(PUSH1, &[3]), (MUL, &[])]);
        assert_eq!(
            code.ops_of(B0),
            bytes(&[
                PUSH0,
                CALLDATALOAD,
                PUSH1,
                CALLDATALOAD,
                PUSH32,
                SWAP1,
                BYTE,
                PUSH1,
                MUL,
                PC,
                ADD,
                JUMP
            ])
        );
        // `PC` is at 43, the lanes at 46 and 48 (bytes 3 and 5), and b3 at 52: selector 0
        // reaches 43 + 3 * 3.
        let offsets = code.offsets();
        let at = |block| offsets[&code.vcode.block_insns(block).next().unwrap()];
        assert_eq!((at(B1), at(B2), at(B3)), (46, 48, 52));

        assert_eq!(records_of(&mut code, B3), vec![]);
        assert_eq!(records_of(&mut code, B1), vec![]);
        assert_eq!(records_of(&mut code, B2), vec![]);
    }

    #[test]
    fn a_relative_target_that_is_not_a_jumpdest_is_no_transfer() {
        // The table has two lanes, so the byte of every other selector is zero: the destination
        // is the `PC` opcode itself, which halts the execution.
        let mut code = dispatch(false);
        reference(&mut code);
        assert!(super::super::compress_rel8_jump_tables(
            &mut code.vcode,
            &code.order
        ));
        let table = jump_table_of(&code, B0);
        let pc = code
            .vcode
            .block_insns(B0)
            .find(|&o| code.vcode.insts[o] as u8 == PC as u8)
            .unwrap();
        let offsets = code.offsets();
        let layout = Layout::new(&code.vcode, &code.order, &|o| offsets[&o]);
        let targets = relative_targets(&code.vcode, &layout, table, Address::Pc(pc)).unwrap();
        assert_eq!(
            targets,
            vec![
                Target::Invalid,
                Target::Node(Node::Block(B1)),
                Target::Node(Node::Block(B2)),
            ]
        );
        // The lanes are the only transfers: their records are those of any dispatch.
        for lane in [B1, B2] {
            assert_eq!(
                records_of(&mut code, lane),
                vec![rec(JUMPDEST, &[v(1)]), rec(STOP, &[v(1)])]
            );
        }
        // An address that the layout does not hold leaves the function, or is inside a `PUSH`
        // immediate.
        assert_eq!(layout.target(&code.vcode, 1 << 20), Target::Outside);
        assert_eq!(layout.target(&code.vcode, -1), Target::Invalid);
        let push = code.vcode.block_insns(B0).find(|&o| o == table).unwrap();
        assert_eq!(
            layout.target(&code.vcode, i64::from(offsets[&push]) + 1),
            Target::Invalid
        );
    }

    #[test]
    fn a_jump_back_into_its_own_block_does_not_use_its_tags() {
        let mut code = Code::new();
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        let stop = code.inst(1, &[1], &[(STOP, &[])]);
        reference(&mut code);
        assert_eq!(code.records(), vec![rec(PUSH0, &[]), rec(STOP, &[v(1)])]);

        // Replace the `STOP` by a jump back to the start of the block.
        let mut insts: Vec<VCodeInst> = code.vcode.block_insns(BLOCK).collect();
        assert_eq!(insts.pop(), Some(stop[0]));
        crate::isa::evm::late_block_merge::replace_block_insts(&mut code.vcode, BLOCK, &insts);
        insert_opcodes(
            &mut code,
            BLOCK,
            2,
            &[(PUSH1, &[1]), (PUSH1, &[]), (JUMP, &[])],
        );
        let push = code.vcode.block_insns(BLOCK).nth(3).unwrap();
        code.block_label(push, BLOCK);

        // The jump back has no matching exit. Its context borrows the block's code, and its
        // `PUSH0` is not the `STOP` that follows `CALLDATALOAD` there: the context is lost, and
        // the stack grows by two words each time round. No record can list `a`.
        assert_eq!(code.records(), vec![]);
    }

    // ---- matching a path with a transfer of the reference -----------------

    fn planned_with_immediates(immediates: &[(u32, u64)]) -> PlannedStacks {
        let mut planned = PlannedStacks::default();
        for &(n, number) in immediates {
            planned.immediates.insert(value(n), U256::from(number));
        }
        planned
    }

    fn val(n: u32) -> Word {
        Word::Value(value(n))
    }

    fn bval(n: u32) -> BoundaryWord {
        BoundaryWord::Value(value(n))
    }

    #[test]
    fn same_word_uses_the_one_relation_of_equal_numbers() {
        let mut planned = planned_with_immediates(&[(5, 7), (6, 7), (8, 9)]);
        // v2 is a `black_box` of v1.
        planned.identities.insert(value(2), value(1));

        // Equal values, values of one `black_box` chain, and immediates with one number.
        assert!(same_word(&planned, val(1), bval(1)));
        assert!(same_word(&planned, val(2), bval(1)));
        assert!(same_word(&planned, val(5), bval(6)));
        assert!(!same_word(&planned, val(5), bval(8)));
        assert!(!same_word(&planned, val(1), bval(3)));
        // An immediate and a constant.
        assert!(same_word(
            &planned,
            val(5),
            BoundaryWord::Constant(U256::from(7u64))
        ));
        assert!(same_word(
            &planned,
            Word::Constant(U256::from(7u64)),
            bval(6)
        ));
        assert!(!same_word(
            &planned,
            val(5),
            BoundaryWord::Constant(U256::from(8u64))
        ));
        assert!(!same_word(
            &planned,
            val(1),
            BoundaryWord::Constant(U256::from(7u64))
        ));
        assert!(same_word(
            &planned,
            Word::Constant(U256::from(3u64)),
            BoundaryWord::Constant(U256::from(3u64))
        ));
        assert!(!same_word(
            &planned,
            Word::Constant(U256::from(3u64)),
            BoundaryWord::Constant(U256::from(4u64))
        ));
        // The return address, and never a temporary or a label.
        assert!(same_word(
            &planned,
            Word::ReturnAddress,
            BoundaryWord::ReturnAddress
        ));
        assert!(!same_word(&planned, Word::Temporary, bval(1)));
        assert!(!same_word(
            &planned,
            Word::Temporary,
            BoundaryWord::ReturnAddress
        ));
        assert!(!same_word(&planned, Word::BlockLabel(BlockId(1)), bval(1)));
        assert!(!same_word(&planned, val(1), BoundaryWord::ReturnAddress));
    }

    #[test]
    fn band_match_finds_the_words_that_the_reference_does_not_have() {
        let planned = planned_with_immediates(&[]);
        let (a, b, c) = (val(1), val(2), val(3));
        let reference = [bval(1), bval(2)];

        // Equal stacks: no band.
        assert_eq!(band_match(&planned, &[a, b], &reference), Some(2));
        // A band in the middle: the bottom word and the top word match.
        assert_eq!(band_match(&planned, &[a, c, b], &reference), Some(1));
        // A band at the top and at the bottom.
        assert_eq!(band_match(&planned, &[a, b, c], &reference), Some(2));
        assert_eq!(band_match(&planned, &[c, a, b], &reference), Some(0));
        // No match when an aligned word differs, even with a band.
        assert_eq!(band_match(&planned, &[a, c], &reference), None);
        assert_eq!(band_match(&planned, &[c, a, c], &reference), None);
        assert_eq!(band_match(&planned, &[b, a], &reference), None);
        // No match when the path has fewer words, and a temporary never matches.
        assert_eq!(band_match(&planned, &[a], &reference), None);
        assert_eq!(
            band_match(&planned, &[a, Word::Temporary], &reference),
            None
        );
        // The empty stack matches the empty stack, and any stack is a band of it.
        assert_eq!(band_match(&planned, &[], &[]), Some(0));
        assert_eq!(band_match(&planned, &[a, b], &[]), Some(0));
    }

    #[test]
    fn a_block_with_the_same_code_as_a_block_that_is_still_there_is_not_taken_for_it() {
        // b1 and b2 have the same code and fall into different blocks, b3 and b4. A jump to b2
        // stands for b2, not for b1: b1 is still in the code, so no pass folded it into b2.
        let b4 = BlockId(4);
        let mut code = Code::new();
        code.order = vec![B0, B1, B3, B2, b4];
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        let branch = code.inst(1, &[1], &[(DUP1, &[]), (PUSH1, &[]), (JUMPI, &[])]);
        code.block_label(branch[1], B2);
        code.at(B1);
        code.inst(2, &[1], &[(PUSH1, &[1]), (ADD, &[])]);
        code.inst(3, &[2], &[]);
        code.at(B3);
        code.inst(4, &[2], &[(STOP, &[])]);
        code.at(B2);
        code.inst(5, &[1], &[(PUSH1, &[1]), (ADD, &[])]);
        code.inst(6, &[3], &[]);
        code.at(b4);
        code.inst(7, &[3], &[(STOP, &[])]);
        reference(&mut code);

        // y1 = v2 and y2 = v3.
        assert_eq!(
            code.records(),
            vec![
                rec(PUSH0, &[]),
                rec(DUP1, &[v(1)]),
                rec(PUSH1, &[v(1)]),
                rec(STOP, &[v(2)]),
                rec(PUSH1, &[v(1)]),
                rec(STOP, &[v(3)]),
            ]
        );
    }

    #[test]
    fn a_jump_matches_only_the_transfer_at_its_own_place_in_the_block() {
        // Two jumps from one block to one target, with the selector still on the stack at the
        // first and popped at the second. The target is planned with no word, so each jump gives
        // it the planned stack, and the second jump's transfer is not a candidate for the first.
        let mut code = Code::new();
        code.inst(0, &[], &[(PUSH0, &[]), (CALLDATALOAD, &[])]);
        let first = code.inst(1, &[1], &[(DUP1, &[]), (PUSH1, &[]), (JUMPI, &[])]);
        let second = code.inst(2, &[1], &[(POP, &[]), (PUSH1, &[]), (JUMP, &[])]);
        code.block_label(first[1], B1);
        code.block_label(second[1], B1);
        code.at(B1);
        code.inst(3, &[], &[(STOP, &[])]);
        reference(&mut code);

        assert_eq!(
            code.records(),
            vec![
                rec(PUSH0, &[]),
                rec(DUP1, &[v(1)]),
                rec(POP, &[v(1)]),
                rec(STOP, &[]),
            ]
        );
    }
}
