//! The operand stack of the emitted code of one function, at selected opcodes.
//!
//! A front end that wants to show where a source value lives while the program runs needs two
//! facts: which machine value holds it, and where that value sits on the EVM operand stack at a
//! given opcode. [`StackPlan`] is the second fact, stored structurally. The first is carried by
//! [`ValueLabel`]s, which a front end attaches to IR values and which each [`StackValue`] repeats.
//!
//! A plan is only produced when stack plan capture is requested, with
//! [`EvmCompiler::with_stack_plans`](crate::EvmCompiler::with_stack_plans). Capturing it observes
//! the allocation and never changes it. The compiler exports the plans in
//! [`SectionObservability::stack_plans`](crate::object::SectionObservability::stack_plans), keyed
//! by program counter. [`SectionObservability::stack_record`](crate::object::SectionObservability::stack_record)
//! returns the record at a program counter, and
//! [`SectionArtifact::stack_before`](crate::object::SectionArtifact::stack_before) returns the
//! stack before any opcode of a function that has a plan.
//!
//! # Scope
//!
//! Records are produced at every optimization level. Above [`OptLevel::O0`](crate::OptLevel::O0)
//! a record can be missing, or list temporaries where the passes that run after lowering make one
//! copy of code run on several paths (see "Records and the passes after lowering"). Where a
//! record is given, it is derived under the assumptions that "Records and the emitter's rewrites"
//! and "Records and the passes after lowering" state; they are obligations on the passes and on
//! the shape of jump table dispatch, and the execution tests are the guard. Records can also be
//! missing at level 0, where the limits in "Limits of the replay" are reached. The count of
//! blocks whose allocation the compiler could not confirm ([`StackPlan::unconfirmed_blocks`]) is
//! exported at every level. Code that is outlined into a shared unit belongs to no function and
//! has no records at any level.
//!
//! # What a stack word is
//!
//! A word on the stack is the machine representation of the value, as the EVM holds it. For a
//! narrow integer or an aggregate that representation can differ from the source value: an
//! aggregate that is passed by reference holds an address. A consumer decodes a word by the
//! source type of the value. The plan does not say whether the upper bits of a word that holds a
//! narrow integer are canonical.
//!
//! A value that the allocator keeps in memory is described by a plan only while a copy of it is
//! on the stack. A value that was spilled has no position at the points where it is not on the
//! stack, and memory places are not exported.
//!
//! A word that holds no machine value is a [`StackEntry::Temporary`]: an address being formed, a
//! part of a constant being built, the jump target of a branch, or an operand loaded for one
//! opcode whose identity the plan does not state.
//!
//! # Records and the emitter's rewrites
//!
//! After the allocator, the emitter runs a peephole pass over the opcodes of each block. It
//! deletes opcode sequences that have no effect, hoists a copy or a constant in front of the
//! opcodes of the instruction before it, and rewrites a few opcodes in place. The records are
//! therefore not the allocator's plan for an instruction. They are derived from the code as it is
//! emitted, after every rewrite, by one replay:
//!
//! 1. The stack at the start of each block is the allocator's plan for the first instruction of
//!    the block. The replay checks that the opcodes the emitter puts before that instruction (the
//!    function entry sequence, the lazy frame setup) leave the stack as they found it. A block for
//!    which the check fails has no records.
//! 2. Each emitted opcode is applied in order. A word that an opcode other than a stack opcode
//!    produces is the machine value that the same opcode produced in the code as the allocator
//!    planned it. The compiler identifies those words once, on the code right after lowering,
//!    where the allocator's own stack holds at every instruction boundary, and tags the opcodes.
//!
//! One property is needed from every pass that runs between the two points: an opcode that stays
//! in the code with the same operation computes the same value as before (it may read its
//! operands from other places). A pass that changes an opcode's operation in place, or creates an
//! opcode, gives it no identity, and the word it produces is listed as a temporary. The compiler
//! checks the operation of a tagged opcode before it uses the tag, and nothing else about it.
//!
//! The property is an obligation on the passes, and the compiler does not verify it. A pass that
//! changes the value that a surviving opcode computes, for example by rewriting an operand in
//! place while the opcode stays in its block with the same operation, must not keep that opcode's
//! identity. Otherwise the record lists the machine value of the plan, and the word holds another
//! number. The execution tests compare the record of every executed opcode with the real stack
//! at every optimization level, and are the guard against a pass that breaks the obligation. The
//! in-place rewrites that keep a value are the change of the width of a `PUSH` and the rewrite
//! of `PUSH0; EQ` to `ISZERO`.
//!
//! Where several paths reach a label target `JUMPDEST`, one rule decides the stack there: the
//! words that every path holds are kept, and a word in which the paths differ (the smaller word of
//! a `max` that the frame setup computes, the result of a saturating operation) is named by the
//! machine value that the next record of the allocator gives that position, which holds on every
//! path. A word that no record names is a temporary. Paths that arrive with different heights, or
//! one of which is not known, give no stack.
//!
//! The compiler also checks, for every function compiled with plans at every level, that the
//! allocator's stacks agree with the code it lowered. A block where they do not agree is counted
//! in [`StackPlan::unconfirmed_blocks`] and has no records. That happens only through a defect of
//! the compiler, and never panics.
//!
//! # Records and the passes after lowering
//!
//! A record is sound if, for every execution that reaches its opcode in an activation of its
//! function, it has as many entries as the activation has words, a value entry holds the number
//! that the value has in the execution of the code as planned that the execution stands for, the
//! return address is the activation's, and a call continuation is the address that a callee
//! returns to. A temporary claims nothing. The comparison is the code as planned, not the PC map:
//! a record never claims a value because the PC map attributes an opcode to an instruction, only
//! because the path provably runs the planned code that computes it.
//!
//! Above level 0, passes that run after lowering make one copy of code stand for several places
//! of the planned code: duplicate terminal blocks are folded into one, a shared suffix of two
//! blocks is kept once, the common tail of terminal blocks is outlined, a jump table is
//! compressed, and literals are retained below the planned words. The compiler keeps, for each
//! block of the code before those passes, the stack at its start and on each transfer that leaves
//! it. It follows the control flow of the emitted code from the function's entry, and a path is
//! believed to stand for a block of that code only when its stack equals a transfer of the block
//! word for word (words that the reference does not have, such as retained literals, are allowed
//! in one band), or when the code it runs has the same operations in the same order. Where
//! several paths reach one opcode, the record lists what they agree on: words in which they
//! differ are temporaries, and paths of different depths give no record.
//!
//! This is checked against the code and never assumed of a pass, except for two things: the
//! obligation on the value of a surviving opcode (see "Records and the emitter's rewrites"), and
//! one shape, a jump table word, which is followed through `BYTE`, `SHL` and `SHR` of its lanes.
//! The analysis relies on these exact dispatch sequences (`index` is the selector):
//!
//! - `Abs16` table, 16 lanes of 16 bits in one word: `index; PUSH1 4; SHL; PUSH32 table; SWAP1;
//!   SHL; PUSH1 240; SHR; JUMP`. The shift left by `16 * index` brings the lane to the top, and
//!   the shift right by 240 leaves that lane alone.
//! - `Rel8` table, 32 lanes of one byte: `PUSH32 table; index; BYTE; PC; ADD; JUMP` (the base
//!   can also be a retained address pushed before the `ADD`). The byte at `index`, or zero, is
//!   added to the base address.
//!
//! The replay takes the result of `BYTE`, `SHL` and `SHR` on a table to be one lane or zero. It
//! assumes that the dispatch is one of the sequences above with an index below the number of
//! lanes, which is what the compiler emits. It does not check the alignment or the amount of a
//! shift, the width of the final extraction, or the range of the index. A table extraction
//! outside these sequences is not validated: a destination reached through one can have a
//! record that is not the stack of the path. A pass that is added later costs records or names,
//! as long as it keeps the obligation above and computes with a table word only in the sequences
//! above. The execution tests at every optimization level compare the record of every executed
//! opcode with the real stack.
//!
//! What is lost above level 0:
//!
//! - Shared terminal code reached at several depths (folded duplicates, outlined common tails)
//!   has no record, and a word that it computes is a temporary where the paths' values differ.
//!   Paths rejoin with full records where the shared code jumps on.
//! - Section units (outlined terminal code) belong to no function and have no records.
//! - Code that a later pass rewrote after it was made to run on several paths makes those paths
//!   lose their identities until the function ends.
//! - Labels that the compiler cannot follow leave their targets without records: a jump table
//!   word stored to memory, a computed jump, and a block or table address that a path carries
//!   into code whose stack is not known or that a join or the collapse of many paths replaces by
//!   another word. After a jump to a computed address, the `JUMPDEST`s that no label names are
//!   unknown too.
//! - Retained literals keep their records where the dispatch is relative (the shared table and
//!   the shared outlined steps are followed by address). The shared steps that a pass places in
//!   the entry function and that another function jumps into by a number have no records, and
//!   neither has the caller's code after that jump: the steps run in another activation than the
//!   one the PC map names.
//!
//! # Limits of the replay
//!
//! Two limits of the replay (`stack_replay`) apply at every optimization level, level 0 included.
//! They lose records, never the other way, and neither is reported as a fault:
//!
//! - Visit budget. The analysis of one function gives up after 200,000 node visits and then knows
//!   nothing: the function has no records at all. A function of that size, such as a straight
//!   line of 200,001 successive `JUMPDEST` segments, is not covered.
//! - Context limit. A point keeps at most 64 contexts, the paths that reach it with different
//!   correspondences to the code as planned. Beyond that they are replaced by one lost context,
//!   and the identities of words computed afterwards on those paths can be lost, even at equal
//!   depth, until the function ends.
//!
//! So the records at level 0 are complete for functions within these limits and for jump tables
//! of the sequences above. They are not complete for every function.
//!
//! # What is lost
//!
//! Each item makes a word a temporary or lists it under another name for the same number. None
//! makes a record wrong.
//!
//! 1. A word that exists only inside one instruction's opcodes is a temporary: an operand that the
//!    instruction loads for its own operation (a spill reload, a calldata rebuild, a frame-slot
//!    load), and an intermediate that it computes (the unsaturated result of a saturating
//!    operation, the smaller word of a `max`). The allocator names a word only at instruction
//!    boundaries.
//! 2. A removed boolean idiom (a double `ISZERO` after a comparison, `PUSH1 1; AND` after a
//!    comparison): the remaining word is listed as the earlier value, which holds the same
//!    number. The removed value has no location, and `dead` describes the listed value.
//! 3. An identity instruction (`black_box`): the word that holds the result is listed under the
//!    operand's name, which holds the same number. The result's labels are not listed there.
//!    `dead` is false while the result is still read. The same holds for two immediates with the
//!    same number (the allocator treats them as one word): the word is listed under the first, and
//!    the labels of the other are not listed there.
//! 4. Where the stack is not known, there is no record: after an unconditional jump or a
//!    terminator (only a label target can follow), after an underflow, at a join whose paths have
//!    different heights or where some path's stack is not known, after a call whose continuation
//!    has no tag, and in a block whose stack allocation could not be confirmed. From such a point
//!    to the end of its block there is no record.

use rustc_hash::FxHashMap;
use sonatina_ir::{BlockId, InstId, U256, ValueId, ValueLabel};

use crate::bitset::BitSet;

/// The records of the emitted code of one function, as the compiler exports them.
///
/// The plan belongs to a function unit of the machine IR: the value ids in it are local to that
/// function's machine IR.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct StackPlan {
    /// The records of one function, in ascending `pc` order.
    pub stacks: Vec<OpcodeStack>,
    /// The number of blocks of this function that have no records because the compiler could not
    /// confirm its stack allocation against the code it emitted there. It is 0 unless the
    /// compiler has a defect; a block it counts has no record, never a wrong one.
    pub unconfirmed_blocks: u32,
}

impl StackPlan {
    /// The record at `pc`, if there is one.
    pub fn at(&self, pc: u32) -> Option<&OpcodeStack> {
        self.stacks
            .binary_search_by_key(&pc, |record| record.pc)
            .ok()
            .map(|idx| &self.stacks[idx])
    }
}

/// The operand stack before one opcode of a function.
///
/// `stack` is the state of the EVM operand stack immediately before the opcode at `pc`, in the
/// code as emitted, top of the stack first.
///
/// The compiler gives a record before the first opcode of every block of a function, before every
/// `JUMPDEST`, and before every opcode that follows, in the same block, an opcode other than
/// `PUSH0` to `PUSH32`, `DUP1` to `DUP16`, `SWAP1` to `SWAP16` and `POP` (so the opcode after a
/// `JUMPDEST` has one too). It omits a record only where it does not know the stack (see the
/// module documentation). Between two records of a block, therefore, only those four kinds of
/// opcode occur. Their effect on the stack is exact and keeps the identity of every word: `PUSH`
/// adds a word that holds no machine value, `DUP` copies a word, `SWAP` exchanges two words and
/// `POP` removes one. A `JUMPDEST` always has its own record when its stack is known, because a
/// jump can bring it a stack that the opcodes before it do not show. The stack before or after
/// any opcode follows from the nearest earlier record of its block without guessing, and
/// [`SectionArtifact::stack_before`](crate::object::SectionArtifact::stack_before) does that
/// step.
///
/// # Which words are listed
///
/// The list holds the words that the allocator planned with: the function's values and, in a
/// function that returns to a caller, the return address ([`StackEntry::ReturnAddress`]) as the
/// last entry. Temporaries and a call continuation can appear above the planned words. Words that
/// the caller left below the return address are not listed. A function that never returns has no
/// return address entry, and a caller may have left words below its listed words. Entry `i`
/// counted from the top is the word `i` places below the top of the real stack, with these
/// exceptions:
///
/// - A block from which every path ends the transaction (in `REVERT`, `RETURN`, `STOP`, `INVALID`
///   or `SELFDESTRUCT`) may be planned from a stack that lists only the words the block pushes
///   itself and the return address. Words that the function left on the stack before it entered
///   the block lie between the two and are not listed. In such a block the entries above the
///   return address are where they are listed, and the return address entry is not, so a frame
///   base derived from `stack.len()` is wrong. The activation does not return afterwards.
/// - A section's entry function that is also called from inside the section lists a return
///   address. The activation that the section starts has no such word.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpcodeStack {
    /// The program counter of the opcode, as `PcMapEntry::pc_start`.
    pub pc: u32,
    /// The stack before the opcode, top first. See the type documentation.
    pub stack: Vec<StackEntry>,
}

/// One word of a stack.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StackEntry {
    /// A machine value.
    Value(StackValue),
    /// The address that the function returns to, pushed by its caller. See [`OpcodeStack`] for
    /// the blocks in which its place is not the listed one.
    ReturnAddress,
    /// The address a callee being called returns to. It is on the stack between the opcode that
    /// pushes it and the call's jump, and is listed when a record falls in between.
    CallContinuation,
    /// A word that the record does not identify: it holds no machine value (an address being
    /// formed, a part of a constant being built, the jump target of a branch, an operand loaded
    /// for one opcode whose identity the plan does not state), or it holds different values on the
    /// paths that reach this opcode. A consumer must treat it as "no location known" for every
    /// label.
    Temporary,
}

/// A machine value on the stack, with the facts the allocator had about it.
///
/// A value that carries no label is not known to correspond to anything in the source program. A
/// consumer must treat it as "no location known" for every label, never as a location of its own.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StackValue {
    /// The machine value, local to the function's machine IR.
    pub value: ValueId,
    /// No instruction that still has opcodes to run at this point, and none after it, reads the
    /// listed value or a value that an identity instruction (`black_box`) made from it. The flag
    /// describes the listed value; a word kept for a removed boolean idiom can be listed as dead
    /// while the removed value is still read. The word is still on the stack and still holds the
    /// value. A dead value stays on the stack until the allocator pops it, which may be after this
    /// opcode. Never set for a constant. False when the compiler cannot tell for every path that
    /// reaches this opcode.
    pub dead: bool,
    /// The value is an immediate. The word on the stack is a copy of the constant, which the
    /// allocator may keep for later uses.
    pub constant: bool,
    /// The labels of the IR values that this machine value stands for, in ascending order. They
    /// are exactly the labels that a front end attached, plus the labels merged onto the value
    /// when a pass replaced an IR value by another one. A value with no labels is not known to
    /// correspond to any source value.
    pub labels: Vec<ValueLabel>,
}

/// One word of the stack that the allocator planned for an instruction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PlannedWord {
    Value { value: ValueId, constant: bool },
    ReturnAddress,
    CallContinuation,
}

/// What the allocator planned for one machine function. Captured with the stackify trace, used
/// to derive the exported records, and never read to make a code decision.
#[derive(Debug, Clone, Default)]
pub(crate) struct PlannedStacks {
    /// The allocator's stack before the first opcode of each planned (non-phi) instruction, in
    /// the code as lowered, top first. For the first instruction of a block with an entry
    /// shuffle it is the stack before the shuffle.
    pub(crate) before: FxHashMap<InstId, Vec<PlannedWord>>,
    /// Values that the instruction or a later one reads: `live_future` and `live_out` at its
    /// start.
    pub(crate) live: FxHashMap<InstId, BitSet<ValueId>>,
    /// Per block, the instructions that have a record, in layout order.
    pub(crate) block_insts: FxHashMap<BlockId, Vec<InstId>>,
    /// For each call instruction with a record, the number of its results.
    pub(crate) call_results: FxHashMap<InstId, usize>,
    /// For each result of an instruction whose result is its operand (today only `black_box`,
    /// `emit/insn.rs`), the operand. Capture only.
    pub(crate) identities: FxHashMap<ValueId, ValueId>,
    /// The number of each immediate value that a record lists, as lowering pushes it
    /// (`imm.as_i256().to_u256()`). Capture only.
    pub(crate) immediates: FxHashMap<ValueId, U256>,
}

impl PlannedStacks {
    /// The first value of the chain of identity instructions that `value` is the result of: the
    /// first operand that is not itself an identity result.
    fn root(&self, mut value: ValueId) -> ValueId {
        for _ in 0..self.identities.len() {
            match self.identities.get(&value) {
                Some(&operand) => value = operand,
                None => break,
            }
        }
        value
    }

    /// Whether `a` and `b` hold the same number wherever both are defined: they are equal, or
    /// related by [`Self::identities`] (they come from one chain of identity instructions), or they
    /// are immediates with equal numbers.
    ///
    /// This is the single home of value equivalence in the derivation of the records.
    pub(crate) fn same_number(&self, a: ValueId, b: ValueId) -> bool {
        if a == b {
            return true;
        }
        let (a, b) = (self.root(a), self.root(b));
        a == b
            || matches!(
                (self.immediates.get(&a), self.immediates.get(&b)),
                (Some(x), Some(y)) if x == y
            )
    }

    /// For each value, the results of identity instructions that stand for it (transitively).
    /// Computed once per function by whoever asks `is_live` for many values.
    pub(crate) fn identity_results(&self) -> FxHashMap<ValueId, Vec<ValueId>> {
        let mut results: FxHashMap<ValueId, Vec<ValueId>> = FxHashMap::default();
        for &result in self.identities.keys() {
            let mut ancestor = result;
            for _ in 0..self.identities.len() {
                let Some(&operand) = self.identities.get(&ancestor) else {
                    break;
                };
                results.entry(operand).or_default().push(result);
                ancestor = operand;
            }
        }
        results
    }

    /// Whether `value` is read by the instruction `inst` or a later one, or a value that an
    /// identity instruction made from it is (`results` is [`Self::identity_results`]). An
    /// instruction without a live set counts as reading everything, so no word is called dead.
    pub(crate) fn is_live(
        &self,
        inst: InstId,
        value: ValueId,
        results: &FxHashMap<ValueId, Vec<ValueId>>,
    ) -> bool {
        let Some(live) = self.live.get(&inst) else {
            return true;
        };
        live.contains(value)
            || results
                .get(&value)
                .is_some_and(|stand_ins| stand_ins.iter().any(|&other| live.contains(other)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn value(n: u32) -> ValueId {
        ValueId(n)
    }

    #[test]
    fn same_number_follows_identity_chains_and_equal_immediates() {
        let mut planned = PlannedStacks::default();
        // v2 = black_box v1, v3 = black_box v2, v5 = black_box v4.
        planned.identities.insert(value(2), value(1));
        planned.identities.insert(value(3), value(2));
        planned.identities.insert(value(5), value(4));
        planned.immediates.insert(value(6), U256::from(5u64));
        planned.immediates.insert(value(7), U256::from(5u64));
        planned.immediates.insert(value(8), U256::from(6u64));

        // A value, its identity results and the results of one chain among themselves.
        assert!(planned.same_number(value(1), value(1)));
        assert!(planned.same_number(value(1), value(3)));
        assert!(planned.same_number(value(3), value(1)));
        assert!(planned.same_number(value(2), value(3)));
        // Another chain, and a value that no identity relates, are other numbers.
        assert!(!planned.same_number(value(1), value(5)));
        assert!(!planned.same_number(value(1), value(9)));
        // Immediates are the same number when the numbers are equal.
        assert!(planned.same_number(value(6), value(7)));
        assert!(!planned.same_number(value(6), value(8)));
        assert!(!planned.same_number(value(6), value(9)));

        // The results that stand for a value, at every depth of a chain.
        let results = planned.identity_results();
        let mut of_v1 = results[&value(1)].clone();
        of_v1.sort_by_key(|result| result.0);
        assert_eq!(of_v1, [value(2), value(3)]);
        assert_eq!(results[&value(2)], [value(3)]);
    }

    #[test]
    fn a_cycle_of_identities_ends() {
        let mut planned = PlannedStacks::default();
        planned.identities.insert(value(1), value(2));
        planned.identities.insert(value(2), value(1));
        assert!(!planned.same_number(value(1), value(3)));
        assert_eq!(planned.identity_results().len(), 2);
    }
}
