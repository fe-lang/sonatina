//! Replay of the emitted opcodes of a function, to find the operand stack before them.
//!
//! The operand stack records of [`stack_plan`](super::stack_plan) describe the code as it is
//! emitted, after every rewrite of the peephole pass. They come from two replays of the same
//! step function:
//!
//! - Pass P ([`identify_words`]) runs on the code right after lowering, before any rewrite. There
//!   the allocator's own stack holds at the start of every instruction, so each word that an
//!   opcode produces can be matched with the machine value that the allocator says it holds. The
//!   result is stored in [`VCode::stack_words`](crate::machinst::vcode::VCode::stack_words) and
//!   [`VCode::stack_join_words`](crate::machinst::vcode::VCode::stack_join_words). Pass P also
//!   checks the allocator's stacks against the code. A block where they disagree has no records
//!   and is listed in [`VCode::stack_capture_faults`](crate::machinst::vcode::VCode::stack_capture_faults).
//! - Pass F ([`emitted_stacks`]) runs on the code as emitted, at link time. It starts each block
//!   from the allocator's stack for the block, applies every emitted opcode, and names the word
//!   that an opcode produced by the tag that pass P stored for it, when the tag is still valid.
//!
//! Neither pass changes the code or reads anything to make a code decision. Neither panics on
//! any input.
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
//! [`meet`] is the only place that decides the stack at a `JUMPDEST` that several paths reach:
//! the words that every path holds are kept, and a word in which the paths differ is named by
//! the [`Source`], which for pass P is a new word that the next record of the allocator binds to a
//! machine value, and for pass F is that value, or a temporary.

use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use sonatina_ir::{BlockId, InstId, ValueId, module::FuncRef};
use tracing::warn;

use super::{
    late_block_merge::{is_non_fallthrough_terminal, opcode_stack_summary},
    opcode::OpCode,
    stack_plan::{PlannedStacks, PlannedWord},
};
use crate::machinst::vcode::{
    JoinWords, Label, ProducedWords, StackCaptureFault, VCode, VCodeFixup, VCodeInst,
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
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Word {
    /// A machine value.
    Value(ValueId),
    ReturnAddress,
    /// The address of opcode `j` of this function's code, pushed for a jump inside the function:
    /// the continuation of a call, or an in-block branch target.
    InsnLabel(VCodeInst),
    /// Output `index` (0 is the top) of opcode `o`, not yet identified. Used only in pass P.
    Produced(VCodeInst, u8),
    /// The word at `depth` (0 is the top) of the stack at the label-target `JUMPDEST` `j`, where
    /// the paths into it hold different words, not yet identified. Used only in pass P.
    Joined(VCodeInst, u16),
    /// A word that holds no machine value. Used only in pass F.
    Temporary,
}

/// The state of the replay at one point of a block.
#[derive(Clone, Debug, PartialEq, Eq)]
enum State {
    /// The stack is known. Bottom first.
    Known(Vec<Word>),
    /// No execution reaches this point by falling through: the previous opcode was a `JUMP` that
    /// is not a call, or a terminator.
    Unreachable,
    /// Some execution reaches this point with a stack that the replay does not know.
    Unknown,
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

/// Where the replay gets the words that opcodes produce, and the names of the words in which the
/// paths into a join differ.
trait Source {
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
    state: State,
    /// The stacks at jumps to labels of this function, per label.
    pending: FxHashMap<VCodeInst, Vec<Vec<Word>>>,
    /// How many references to each label were consumed in this block.
    consumed: FxHashMap<VCodeInst, usize>,
}

/// Called for each opcode of a block with its position, the opcode and the state before it, after
/// the joins at the opcode have been resolved. Returns `false` to stop.
type Visit<'a> = &'a mut dyn FnMut(usize, VCodeInst, &mut State) -> bool;

impl<'a> Replay<'a> {
    fn new(vcode: &'a VCode<OpCode>, refs: &'a FxHashMap<VCodeInst, usize>, start: State) -> Self {
        Self {
            vcode,
            refs,
            state: start,
            pending: FxHashMap::default(),
            consumed: FxHashMap::default(),
        }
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
            State::Known(stack) => self.next_state(o, next, stack, source),
            other => other,
        };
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
            let word = match self.vcode.fixups.get(o) {
                Some((_, VCodeFixup::Label(label))) => match self.vcode.labels[*label] {
                    Label::Insn(j) => Word::InsnLabel(j),
                    _ => source.produce(o, 0),
                },
                _ => source.produce(o, 0),
            };
            stack.push(word);
            return State::Known(stack);
        }
        if let Some(depth) = dup_depth(op) {
            let Some(word) = stack
                .len()
                .checked_sub(depth)
                .and_then(|index| stack.get(index))
                .copied()
            else {
                return State::Unknown;
            };
            stack.push(word);
            return State::Known(stack);
        }
        if let Some(depth) = swap_depth(op) {
            let len = stack.len();
            if len <= depth {
                return State::Unknown;
            }
            stack.swap(len - 1, len - 1 - depth);
            return State::Known(stack);
        }
        if is_op(op, OpCode::POP) {
            return match stack.pop() {
                Some(_) => State::Known(stack),
                None => State::Unknown,
            };
        }
        if is_op(op, OpCode::JUMPI) {
            let (Some(destination), Some(_)) = (stack.pop(), stack.pop()) else {
                return State::Unknown;
            };
            self.record_jump(destination, &stack);
            return State::Known(stack);
        }
        if is_op(op, OpCode::JUMP) {
            let Some(destination) = stack.pop() else {
                return State::Unknown;
            };
            if let Some(j) = next
                && is_op(self.vcode.insts[j], OpCode::JUMPDEST)
                && let Some(results) = source.call_results(j)
                && let Some(position) = stack.iter().rposition(|word| *word == Word::InsnLabel(j))
            {
                // A call: the callee takes its arguments and the continuation, and leaves its
                // results, the first of them on top.
                stack.truncate(position);
                for index in (0..results).rev() {
                    stack.push(source.produce(j, index as u8));
                }
                *self.consumed.entry(j).or_default() += 1;
                return State::Known(stack);
            }
            self.record_jump(destination, &stack);
            return State::Unreachable;
        }
        if is_non_fallthrough_terminal(op) {
            return State::Unreachable;
        }
        let summary = opcode_stack_summary(op);
        let pops = usize::from(summary.min_before);
        let pushes = i32::from(summary.min_before) + i32::from(summary.delta);
        if !(0..=1).contains(&pushes) || stack.len() < pops {
            return State::Unknown;
        }
        stack.truncate(stack.len() - pops);
        if pushes == 1 {
            stack.push(source.produce(o, 0));
        }
        State::Known(stack)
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
/// `visit` returns `false` to stop, and the result is then `Unknown`. Returns the state after the
/// last opcode.
fn walk_block(
    vcode: &VCode<OpCode>,
    refs: &FxHashMap<VCodeInst, usize>,
    block: BlockId,
    start: State,
    source: &mut dyn Source,
    visit: Visit<'_>,
) -> State {
    let insts: Vec<VCodeInst> = vcode.block_insns(block).collect();
    let mut replay = Replay::new(vcode, refs, start);
    for (k, &o) in insts.iter().enumerate() {
        replay.arrive(o, source);
        if !visit(k, o, &mut replay.state) {
            return State::Unknown;
        }
        replay.apply(o, insts.get(k + 1).copied(), source);
    }
    replay.state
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

        let mut end = walk_block(
            vcode,
            self.refs,
            self.block,
            State::Known(start),
            &mut source,
            &mut visit,
        );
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

/// The words of pass F: an opcode's output is the machine value that pass P identified for it,
/// when the tag is still valid, and a temporary otherwise.
struct EmittedSource<'a> {
    vcode: &'a VCode<OpCode>,
    block: BlockId,
}

impl EmittedSource<'_> {
    /// The tag of opcode `o`, if `o` is still in the block that was identified and still has the
    /// operation that produced the words.
    fn tag(&self, o: VCodeInst) -> Option<&ProducedWords<OpCode>> {
        self.vcode
            .stack_words
            .get(&o)
            .filter(|tag| tag.block == self.block && same_output(tag.op, self.vcode.insts[o]))
    }
}

impl Source for EmittedSource<'_> {
    fn produce(&mut self, o: VCodeInst, index: u8) -> Word {
        self.tag(o)
            .and_then(|tag| tag.values.get(usize::from(index)).copied().flatten())
            .map_or(Word::Temporary, Word::Value)
    }

    fn call_results(&mut self, j: VCodeInst) -> Option<usize> {
        self.tag(j).map(|tag| tag.values.len())
    }

    /// The machine value that pass P found for the word, if the `JUMPDEST` is still in its block
    /// and the paths into it still arrive with the same height. The peephole pass treats a label
    /// target as a barrier and keeps the number that each path holds there, so a word that held
    /// one value on every path in the code as planned still does.
    fn join_word(&mut self, j: VCodeInst, depth: usize, height: usize) -> Word {
        self.vcode
            .stack_join_words
            .get(&j)
            .filter(|join| {
                join.block == self.block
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
    /// instructions that still have opcodes to run at this point, in layout order.
    pub(crate) pending_inst: Option<InstId>,
}

/// Pass F. The records of the code as emitted, in block order: a record before the first opcode
/// of each block whose start stack was checked, before each `JUMPDEST`, and before each opcode
/// that follows an opcode other than `PUSH`, `DUP`, `SWAP` and `POP`, where the stack is known.
///
/// `vcode` is the code after every pass, and `block_order` its layout order.
pub(crate) fn emitted_stacks(
    vcode: &VCode<OpCode>,
    block_order: &[BlockId],
    planned: &PlannedStacks,
) -> Vec<EmittedStack> {
    let refs = label_refs(vcode);
    let mut out = Vec::new();
    for &block in block_order {
        let Some(insts) = planned.block_insts.get(&block) else {
            continue;
        };
        let start = match vcode
            .stack_checked_entries
            .contains(&block)
            .then(|| planned_stack(&planned.before[&insts[0]]))
            .flatten()
        {
            Some(words) => State::Known(words),
            None => State::Unknown,
        };

        let ops: Vec<VCodeInst> = vcode.block_insns(block).collect();
        let pending = pending_insts(vcode, &ops, insts);

        // A tag of opcode `o` is used only if `o` is still in the block that was identified and
        // still has the operation that produced the words.
        let mut source = EmittedSource { vcode, block };
        let mut visit = |k: usize, o: VCodeInst, state: &mut State| -> bool {
            let is_point = k == 0
                || is_op(vcode.insts[o], OpCode::JUMPDEST)
                || !is_replayable(vcode.insts[ops[k - 1]]);
            if is_point && let State::Known(stack) = &*state {
                let tags = EmittedSource { vcode, block };
                out.push(EmittedStack {
                    at: o,
                    words: stack
                        .iter()
                        .rev()
                        .map(|&word| emitted_word(&tags, word))
                        .collect(),
                    pending_inst: pending[k],
                });
            }
            true
        };
        walk_block(vcode, &refs, block, start, &mut source, &mut visit);
    }
    out
}

/// The exported form of a word of pass F. A label word is a call continuation if it names a
/// `JUMPDEST` that pass P tagged as the return point of a call.
fn emitted_word(tags: &EmittedSource<'_>, word: Word) -> EmittedWord {
    match word {
        Word::Value(value) => EmittedWord::Value(value),
        Word::ReturnAddress => EmittedWord::ReturnAddress,
        Word::InsnLabel(j)
            if tags
                .tag(j)
                .is_some_and(|tag| is_op(tag.op, OpCode::JUMPDEST)) =>
        {
            EmittedWord::CallContinuation
        }
        Word::InsnLabel(_) | Word::Temporary | Word::Produced(..) | Word::Joined(..) => {
            EmittedWord::Temporary
        }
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
    }

    impl Code {
        fn new() -> Self {
            Self {
                vcode: VCode::default(),
                planned: PlannedStacks::default(),
            }
        }

        /// Adds opcodes that no instruction owns, in block 0: the block prefix (the entry and
        /// frame code that comes before the first instruction).
        fn prefix(&mut self, ops: &[(OpCode, &[u8])]) -> Vec<VCodeInst> {
            ops.iter()
                .map(|&(op, imm)| {
                    let o = self.vcode.add_inst_to_block(op, None, BLOCK);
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
                .entry(BLOCK)
                .or_default()
                .push(inst);
            ops.iter()
                .map(|&(op, imm)| {
                    let o = self.vcode.add_inst_to_block(op, Some(inst), BLOCK);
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
            identify_words(&mut self.vcode, &[BLOCK], &self.planned, func());
        }

        fn prune(&mut self) {
            prune_redundant_opcode_sequences(&mut self.vcode, &[BLOCK]);
        }

        fn ops(&self) -> Vec<u8> {
            self.vcode
                .block_insns(BLOCK)
                .map(|o| self.vcode.insts[o] as u8)
                .collect()
        }

        /// The records, as the opcode that each is before and the words of the stack, top first.
        fn records(&self) -> Vec<(u8, Vec<EmittedWord>)> {
            emitted_stacks(&self.vcode, &[BLOCK], &self.planned)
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
}
