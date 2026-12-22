//! The operand stack records against executed code.
//!
//! The compiler gives the operand stack before selected opcodes of each function, and
//! `SectionArtifact::stack_before` gives it before any other opcode of the function by applying
//! the `PUSH`, `DUP`, `SWAP` and `POP` opcodes between a record and the opcode. These tests run the
//! compiled code in REVM, record the program counter and the whole stack before every opcode, and
//! compare each step whose program counter has a stack with that stack. The comparison does not
//! depend on how the compiler derived the records, so it detects a record that lists the right
//! words in the wrong order, which a comparison with the emitted opcodes cannot.
//!
//! What is compared at such a step, with `real` the stack of the executing frame and `stack` the
//! known stack, entry 0 being the top:
//!
//! - The known stack is not longer than `real`.
//! - Entries above the return address are the words at the same distance from the top of
//!   `real`. Entries that name the same value hold equal words, and every sighting of one
//!   constant value in one run holds the same word. A temporary holds some word; it is counted
//!   and not compared.
//! - In a function that returns, the return address is the last entry, except at the opcodes of
//!   the return sequence, where the words that the function returns lie below it. At the first
//!   record of an activation the word is a `JUMPDEST` address. For the later records of the
//!   activation the word at the listed place is that same address and the number of words below
//!   the listed ones is the same, except in a block that never returns, where the plan does not
//!   list the words that the function left on the stack and the activation must not return
//!   afterwards.
//! - A call continuation is the address of a `JUMPDEST`.
//! - When the test supplies the value of a label, every entry that carries the label holds that
//!   value.
//!
//! The corpus tests also count the points at which the placement rule of `OpcodeStack` calls for
//! a record (the start of every block, every `JUMPDEST`, and the opcodes after an opcode other
//! than `PUSH`, `DUP`, `SWAP` and `POP`), the records that exist, the executed steps of a function
//! that have no stack, and the blocks that the compiler could not confirm (`unconfirmed_blocks`).
//! At every level the comparison with execution must find no disagreement and no unconfirmed
//! block. At level 0 every record point must have a record, and every block that has an opcode
//! attributed to a machine instruction must start with one, and every executed step of a function
//! must have a stack. That is a property of these fixtures, which stay within the limits of the
//! replay (its visit budget and context limit); a function beyond them has no or fewer records
//! at level 0 too. Above level 0 the passes after lowering make one copy of code run on several
//! paths: a point can lack a record, and a word can be a temporary where paths disagree. The
//! counts are kept in `Stats`, and the measurement of how many there are is taken from them.
//!
//! What is not confirmed by the comparison with execution:
//!
//! - The value of a constant is not known to the test, only that one constant holds one word.
//! - That a newly produced word holds the value that it is listed as. The comparison confirms
//!   positions, and the consistency of a value's words (twice in one record, across one pass
//!   through a block, constants, and the labelled values of the hand-written tests). The check
//!   that a newly produced word is the value listed for it is made inside the compiler, in the
//!   unification of the allocator's stacks with the replay of the lowered code, and its faults
//!   are asserted to be zero.
//! - Two fixtures are excluded or relaxed for the reasons given at their lists below.
//!
//! Fixtures with `evm.case` directives run at each optimization level (O0, O1, Os and O2) in two
//! ways: through `EvmCompile` (`CompileMode::Public`), and with the fixture's own `evm.config`
//! (its stack reach) on the backend that `test_evm` builds for that level
//! (`CompileMode::FixtureConfig`). The hand-written functions at the end label specific values
//! whose run-time values are known. The last test does so for a program in which retained literals
//! change the code (two ladders of jump table steps), at the runs targets where they do.

use std::collections::{BTreeMap, HashMap, HashSet};

use dir_test::{Fixture, dir_test};
use revm::{
    EvmContext, Inspector,
    interpreter::Interpreter,
    primitives::{ExecutionResult, Output, U256},
};
use sonatina_codegen::{
    EvmCompile, OptLevel,
    isa::evm::{
        EvmCostPolicy, PushWidthPolicy, RunsTarget, opcode::OpCode, stack_plan::StackEntry,
    },
    object::{
        CompileOptions, ObjectArtifact, PcMapEntry, PcMapUnit, SectionArtifact, compile_all_objects,
    },
};
use sonatina_ir::{BlockId, ValueId, ValueLabel, module::FuncRef};

use super::{
    EvmHarness, EvmOptPipeline, assert_case, calldata_words, evm_directives, evm_test_backend,
    parse_sona,
};

const JUMPDEST: u8 = OpCode::JUMPDEST as u8;

/// Whether `op` is one of the opcodes that `SectionArtifact::stack_before` replays: `PUSH`, `DUP`,
/// `SWAP` and `POP`. A `JUMPDEST` is not one, because a jump can bring another stack to it.
fn is_replayable(op: u8) -> bool {
    (OpCode::PUSH0 as u8..=OpCode::PUSH32 as u8).contains(&op)
        || (OpCode::DUP1 as u8..=OpCode::DUP16 as u8).contains(&op)
        || (OpCode::SWAP1 as u8..=OpCode::SWAP16 as u8).contains(&op)
        || op == OpCode::POP as u8
}

/// Whether nothing follows `op` in the same block except unreachable code.
fn is_terminator(op: u8) -> bool {
    [
        OpCode::STOP,
        OpCode::RETURN,
        OpCode::REVERT,
        OpCode::INVALID,
        OpCode::SELFDESTRUCT,
    ]
    .iter()
    .any(|&terminator| terminator as u8 == op)
}

/// The stack before an opcode, and where the opcode is.
struct Located {
    func: FuncRef,
    func_name: String,
    block: BlockId,
    stack: Vec<StackEntry>,
}

/// What the checker knows about one section: its bytes, and the stack before each opcode of a
/// function whose stack is known.
struct SectionPlans {
    code: Vec<u8>,
    stacks: HashMap<usize, Located>,
    /// The program counter of the first record of each function that has records, which is the
    /// start of its entry block.
    entry_pc: HashMap<FuncRef, usize>,
    /// The program counter of each opcode that belongs to a function unit.
    function_pcs: HashSet<usize>,
    /// The function and block that the PC map gives to each of those opcodes.
    function_of_pc: HashMap<usize, (String, BlockId)>,
    /// The opcodes of a function that follow a terminator of their block: code that another
    /// function's activation runs, which a pass placed there (entry-placed retained literals).
    placed: HashSet<usize>,
    /// Points at which the placement rule calls for a record: the first opcode of each function
    /// block, every `JUMPDEST`, and each opcode that follows an opcode other than `PUSH`, `DUP`,
    /// `SWAP` and `POP`, except after a `JUMP` and after a terminator.
    record_points: usize,
    /// The record points that have a record.
    records: usize,
    /// Function blocks that have an opcode attributed to a machine instruction and no record at
    /// their first opcode.
    blocks_without_start_record: usize,
    /// The first record points without a record, for the failure message.
    missing_points: Vec<String>,
    /// The number of blocks that the compiler could not confirm, over the function plans.
    unconfirmed_blocks: u32,
    /// The records that the function plans hold, and the sum of their lengths.
    exported_records: usize,
    record_words: usize,
}

impl SectionPlans {
    fn new(section: &SectionArtifact) -> Self {
        let obs = section.observability.as_ref().expect("observability");
        assert!(!obs.stack_plans.is_empty(), "plans were not captured");

        let mut stacks = HashMap::new();
        let mut entry_pc: HashMap<FuncRef, usize> = HashMap::new();
        let mut record_points = 0;
        let mut records = 0;
        let mut missing_points = Vec::new();
        let mut blocks_without_start_record = 0;
        let mut function_pcs = HashSet::new();
        let mut function_of_pc = HashMap::new();
        let mut placed = HashSet::new();

        let mut previous: Option<&PcMapEntry> = None;
        // Per function block: whether it has an attributed opcode, and the program counter of its
        // first opcode.
        let mut blocks: HashMap<(FuncRef, BlockId), (bool, u32)> = HashMap::new();
        for entry in &obs.pc_map {
            let PcMapUnit::Function(func) = &entry.unit else {
                continue;
            };
            let pc = entry.pc_start;
            let exact = obs.stack_record(pc).is_some();

            function_pcs.insert(pc as usize);
            function_of_pc.insert(pc as usize, (entry.func_name.clone(), entry.block));
            let op = section.bytes[pc as usize];
            if let Some(before) =
                previous.filter(|p| p.unit == entry.unit && p.block == entry.block)
                && (is_terminator(section.bytes[before.pc_start as usize])
                    || placed.contains(&(before.pc_start as usize)))
            {
                placed.insert(pc as usize);
            }
            let is_point = op == JUMPDEST
                || match previous.filter(|p| p.unit == entry.unit && p.block == entry.block) {
                    None => true,
                    Some(previous) => {
                        let before = section.bytes[previous.pc_start as usize];
                        !is_replayable(before)
                            && !is_terminator(before)
                            && before != OpCode::JUMP as u8
                    }
                };
            if is_point {
                record_points += 1;
                if exact {
                    records += 1;
                } else if missing_points.len() < 8 {
                    missing_points.push(format!(
                        "function `{}` block {:?} pc {pc} (opcode {op:#x})",
                        entry.func_name, entry.block
                    ));
                }
            }
            previous = Some(entry);

            let slot = blocks
                .entry((*func, entry.block))
                .or_insert((false, entry.pc_start));
            slot.0 |= entry.attribution.machine_inst().is_some();

            if let Some(before) = section.stack_before(pc) {
                if exact {
                    entry_pc
                        .entry(*func)
                        .and_modify(|min| *min = (*min).min(pc as usize))
                        .or_insert(pc as usize);
                }
                stacks.insert(
                    pc as usize,
                    Located {
                        func: *func,
                        func_name: entry.func_name.clone(),
                        block: entry.block,
                        stack: before.stack,
                    },
                );
            }
        }
        for &(attributed, first_pc) in blocks.values() {
            if attributed && obs.stack_record(first_pc).is_none() {
                blocks_without_start_record += 1;
                if missing_points.len() < 8 {
                    missing_points.push(format!("a block starting at pc {first_pc}"));
                }
            }
        }

        Self {
            code: section.bytes.clone(),
            stacks,
            entry_pc,
            function_pcs,
            function_of_pc,
            placed,
            record_points,
            records,
            blocks_without_start_record,
            missing_points,
            unconfirmed_blocks: obs
                .stack_plans
                .iter()
                .map(|function| function.plan.unconfirmed_blocks)
                .sum(),
            exported_records: obs
                .stack_plans
                .iter()
                .map(|function| function.plan.stacks.len())
                .sum(),
            record_words: obs
                .stack_plans
                .iter()
                .flat_map(|function| &function.plan.stacks)
                .map(|record| record.stack.len())
                .sum(),
        }
    }

    /// Asserts that every record point has a record, and every block that has an attributed
    /// opcode starts with one.
    fn assert_complete(&self, name: &str, level: OptLevel) {
        // Above level 0 a point can lack a record; the statistics count it.
        if level != OptLevel::O0 {
            return;
        }
        assert!(
            self.records == self.record_points && self.blocks_without_start_record == 0,
            "{name}: {} of {} record points have no record, and {} blocks have no record at \
             their start: {:#?}",
            self.record_points - self.records,
            self.record_points,
            self.blocks_without_start_record,
            self.missing_points
        );
    }
}

/// One activation of a function that has a plan.
struct Frame {
    func: FuncRef,
    /// The number of words below the function's own words.
    base: usize,
    return_address: Option<U256>,
    /// A record of the activation was taken in a block that never returns, with words that the
    /// plan does not list.
    leftover: bool,
    /// The block, program counter and value words of the activation's latest record.
    latest: Option<(BlockId, usize, HashMap<ValueId, U256>)>,
}

#[derive(Default, Debug, Clone)]
struct Stats {
    /// Steps of the top-level frame.
    steps: usize,
    /// Steps whose program counter has a stack, which were compared.
    checked_steps: usize,
    /// Words met in the compared stacks, the return address excluded.
    entries: usize,
    /// Of them, the words that name a value.
    value_entries: usize,
    /// Temporaries met in the compared stacks. They are counted and not compared.
    temporaries: usize,
    /// Call continuations met in the compared stacks, each the address of a `JUMPDEST`.
    continuations: usize,
    /// Stack words compared with the plan.
    words: usize,
    /// Pairs of entries of one record that name one value and were compared.
    duplicates: usize,
    /// Words of constants compared with an earlier sighting of the same constant.
    constants: usize,
    /// Return addresses compared.
    return_addresses: usize,
    /// Records of blocks that never return, for which the plan lists fewer words than are there.
    leftover_records: usize,
    /// Entries with a label whose value the test supplied.
    label_checks: usize,
    /// Values that appear in two consecutive records of one pass through a block, compared.
    pass_comparisons: usize,
    /// Transactions whose code was not the section's, and so were not compared.
    skipped_frames: usize,
    /// Points at which the placement rule calls for a record.
    record_points: usize,
    /// The record points that have a record.
    records: usize,
    /// Record points without a record.
    missing: usize,
    /// Function blocks with an attributed opcode and no record at their start.
    blocks_without_start_record: usize,
    /// Executed steps of a function whose stack `stack_before` does not give.
    steps_without_stack: usize,
    /// The program counters of those steps, with how often each ran.
    unstacked: BTreeMap<usize, usize>,
    /// Blocks that the compiler could not confirm, over the function plans.
    unconfirmed_blocks: usize,
    /// The records of the function plans, and the sum of their lengths.
    exported_records: usize,
    record_words: usize,
}

impl Stats {
    fn add(&mut self, other: &Stats) {
        self.steps += other.steps;
        self.checked_steps += other.checked_steps;
        self.entries += other.entries;
        self.value_entries += other.value_entries;
        self.temporaries += other.temporaries;
        self.continuations += other.continuations;
        self.words += other.words;
        self.duplicates += other.duplicates;
        self.constants += other.constants;
        self.return_addresses += other.return_addresses;
        self.leftover_records += other.leftover_records;
        self.label_checks += other.label_checks;
        self.pass_comparisons += other.pass_comparisons;
        self.skipped_frames += other.skipped_frames;
        self.record_points += other.record_points;
        self.records += other.records;
        self.missing += other.missing;
        self.blocks_without_start_record += other.blocks_without_start_record;
        self.steps_without_stack += other.steps_without_stack;
        for (&pc, &count) in &other.unstacked {
            *self.unstacked.entry(pc).or_default() += count;
        }
        self.unconfirmed_blocks += other.unconfirmed_blocks;
        self.exported_records += other.exported_records;
        self.record_words += other.record_words;
    }

    /// Adds what is known about a section before any code runs.
    fn add_section(&mut self, plans: &SectionPlans) {
        self.record_points += plans.record_points;
        self.records += plans.records;
        self.missing += plans.record_points - plans.records;
        self.blocks_without_start_record += plans.blocks_without_start_record;
        self.unconfirmed_blocks += plans.unconfirmed_blocks as usize;
        self.exported_records += plans.exported_records;
        self.record_words += plans.record_words;
    }
}

/// The inspector: compares the stack before each opcode with the known stack.
struct Checker<'a> {
    plans: &'a SectionPlans,
    /// The value of each label for this run, when the test knows it.
    label_words: &'a HashMap<u32, U256>,
    top_depth: Option<u64>,
    enabled: bool,
    frames: Vec<Frame>,
    constants: HashMap<(FuncRef, ValueId), U256>,
    observed_labels: HashSet<u32>,
    stats: Stats,
    failures: Vec<String>,
}

impl<'a> Checker<'a> {
    fn new(plans: &'a SectionPlans, label_words: &'a HashMap<u32, U256>) -> Self {
        Self {
            plans,
            label_words,
            top_depth: None,
            enabled: false,
            frames: Vec::new(),
            constants: HashMap::new(),
            observed_labels: HashSet::new(),
            stats: Stats::default(),
            failures: Vec::new(),
        }
    }

    fn fail(&mut self, at: &Located, pc: usize, real: &[U256], message: String) {
        if self.failures.len() >= 8 {
            return;
        }
        let top: Vec<String> = real
            .iter()
            .rev()
            .take(8)
            .map(|w| format!("{w:#x}"))
            .collect();
        self.failures.push(format!(
            "{message}\n  function `{}` block {:?} at pc {pc}\n  stack: {:?}\n  real stack ({} words), top first: {top:?}",
            at.func_name,
            at.block,
            at.stack,
            real.len(),
        ));
    }

    fn pop_frames_above(&mut self, index: usize, at: &Located, pc: usize, real: &[U256]) {
        while self.frames.len() > index + 1 {
            let frame = self.frames.pop().expect("frame");
            if frame.leftover {
                self.fail(
                    at,
                    pc,
                    real,
                    format!(
                        "an activation of {:?} returned after a record that was taken in a block that never returns",
                        frame.func
                    ),
                );
            }
        }
    }

    fn check(&mut self, pc: usize, at: &Located, real: &[U256]) {
        let plan = &at.stack;
        let len = plan.len();
        let n = real.len();
        self.stats.checked_steps += 1;
        if len > n {
            self.fail(
                at,
                pc,
                real,
                format!("the plan has {len} entries but the stack has {n} words"),
            );
            return;
        }
        let word = |i: usize| real[n - 1 - i];

        let return_index = plan
            .iter()
            .position(|entry| matches!(entry, StackEntry::ReturnAddress));

        let mut seen: HashMap<ValueId, U256> = HashMap::new();
        for (i, entry) in plan.iter().enumerate() {
            if matches!(entry, StackEntry::ReturnAddress) {
                continue;
            }
            self.stats.words += 1;
            self.stats.entries += 1;
            let value = match entry {
                StackEntry::Value(value) => {
                    self.stats.value_entries += 1;
                    value
                }
                StackEntry::Temporary => {
                    self.stats.temporaries += 1;
                    continue;
                }
                StackEntry::CallContinuation => {
                    self.stats.continuations += 1;
                    let address = word(i);
                    let valid = usize::try_from(address)
                        .ok()
                        .and_then(|address| self.plans.code.get(address))
                        == Some(&JUMPDEST);
                    if !valid {
                        self.fail(
                            at,
                            pc,
                            real,
                            format!("the call continuation {address:#x} is not a JUMPDEST"),
                        );
                    }
                    continue;
                }
                other => {
                    self.fail(at, pc, real, format!("entry {i} is {other:?}"));
                    continue;
                }
            };
            match seen.get(&value.value) {
                Some(&earlier) => {
                    self.stats.duplicates += 1;
                    if earlier != word(i) {
                        self.fail(
                            at,
                            pc,
                            real,
                            format!(
                                "{:?} is listed twice with different words {earlier:#x} and {:#x}",
                                value.value,
                                word(i)
                            ),
                        );
                    }
                }
                None => {
                    seen.insert(value.value, word(i));
                }
            }
            if value.constant {
                self.stats.constants += 1;
                match self.constants.get(&(at.func, value.value)) {
                    Some(&earlier) if earlier != word(i) => self.fail(
                        at,
                        pc,
                        real,
                        format!(
                            "the constant {:?} held {earlier:#x} before and holds {:#x} now",
                            value.value,
                            word(i)
                        ),
                    ),
                    Some(_) => {}
                    None => {
                        self.constants.insert((at.func, value.value), word(i));
                    }
                }
            }
            for label in &value.labels {
                self.observed_labels.insert(label.0);
                if let Some(&expected) = self.label_words.get(&label.0) {
                    self.stats.label_checks += 1;
                    if expected != word(i) {
                        self.fail(
                            at,
                            pc,
                            real,
                            format!(
                                "label {} at entry {i} should be {expected:#x} and the stack holds {:#x}",
                                label.0,
                                word(i)
                            ),
                        );
                    }
                }
            }
        }

        let Some(frame) =
            self.track_activation(pc, at, real, return_index.map(|index| n - 1 - index), len)
        else {
            return;
        };

        // A value is one word for as long as it is defined. Two records of one frame that are
        // taken in one pass through a block (the second at a higher program counter) must
        // show every value that they share as the same word.
        let latest = self.frames[frame].latest.take();
        if let Some((block, earlier_pc, earlier)) = latest
            && block == at.block
            && earlier_pc < pc
        {
            for (value, word) in &seen {
                if let Some(earlier_word) = earlier.get(value) {
                    self.stats.pass_comparisons += 1;
                    if earlier_word != word {
                        self.fail(
                            at,
                            pc,
                            real,
                            format!(
                                "{value:?} held {earlier_word:#x} at pc {earlier_pc} of the same pass and holds {word:#x} here"
                            ),
                        );
                    }
                }
            }
        }
        self.frames[frame].latest = Some((at.block, pc, seen));
    }

    /// Follows the activations of functions, to compare the words below the listed ones.
    fn track_activation(
        &mut self,
        pc: usize,
        at: &Located,
        real: &[U256],
        return_slot: Option<usize>,
        len: usize,
    ) -> Option<usize> {
        let base = real.len() - len;
        let return_address = return_slot.map(|slot| real[slot]);

        if self.plans.entry_pc.get(&at.func) == Some(&pc) {
            if let Some(address) = return_address {
                self.stats.return_addresses += 1;
                let valid = usize::try_from(address)
                    .ok()
                    .and_then(|address| self.plans.code.get(address))
                    == Some(&JUMPDEST);
                if !valid {
                    self.fail(
                        at,
                        pc,
                        real,
                        format!("the return address {address:#x} is not a JUMPDEST"),
                    );
                }
            }
            self.frames.push(Frame {
                func: at.func,
                base,
                return_address,
                leftover: false,
                latest: None,
            });
            return Some(self.frames.len() - 1);
        }

        if let Some(index) = self
            .frames
            .iter()
            .rposition(|frame| frame.func == at.func && frame.base == base)
        {
            self.pop_frames_above(index, at, pc, real);
            if let Some(address) = return_address {
                self.stats.return_addresses += 1;
                if self.frames[index].return_address != Some(address) {
                    self.fail(
                        at,
                        pc,
                        real,
                        format!("the return address at the listed place is {address:#x}, not the activation's"),
                    );
                }
            }
            return Some(index);
        }

        if let Some(index) = self
            .frames
            .iter()
            .rposition(|frame| frame.func == at.func && frame.base < base)
        {
            self.pop_frames_above(index, at, pc, real);
            self.frames[index].leftover = true;
            self.stats.leftover_records += 1;
            return Some(index);
        }

        self.fail(
            at,
            pc,
            real,
            format!(
                "no activation of this function with {base} words below the listed ones (frames: {:?})",
                self.frames
                    .iter()
                    .map(|frame| (frame.func, frame.base))
                    .collect::<Vec<_>>()
            ),
        );
        None
    }

    /// Panics with the failures, if any.
    fn finish(self, name: &str, what: &str) -> Stats {
        assert!(
            self.failures.is_empty(),
            "{name}: {what}: the stack plan disagrees with the executed stack:\n{}",
            self.failures.join("\n")
        );
        self.stats
    }
}

impl<DB: revm::Database> Inspector<DB> for Checker<'_> {
    fn initialize_interp(&mut self, interp: &mut Interpreter, context: &mut EvmContext<DB>) {
        if self.top_depth.is_none() {
            self.top_depth = Some(context.journaled_state.depth());
            self.enabled = interp.contract.bytecode.original_byte_slice() == self.plans.code;
            if !self.enabled {
                self.stats.skipped_frames += 1;
            }
        }
    }

    fn step(&mut self, interp: &mut Interpreter, context: &mut EvmContext<DB>) {
        if !self.enabled || Some(context.journaled_state.depth()) != self.top_depth {
            return;
        }
        self.stats.steps += 1;
        let plans = self.plans;
        let pc = interp.program_counter();
        if let Some(at) = plans.stacks.get(&pc) {
            self.check(pc, at, interp.stack().data());
        } else if plans.function_pcs.contains(&pc) {
            self.stats.steps_without_stack += 1;
            *self.stats.unstacked.entry(pc).or_default() += 1;
        }
    }
}

fn section<'a>(artifact: &'a ObjectArtifact, name: &str) -> Option<&'a SectionArtifact> {
    artifact
        .sections
        .iter()
        .find(|(section, _)| section.0.as_str() == name)
        .map(|(_, section)| section)
}

/// The optimization levels that the corpus runs at.
const LEVELS: [OptLevel; 4] = [OptLevel::O0, OptLevel::O1, OptLevel::Os, OptLevel::O2];

/// The backend pipeline that `tests/evm.rs` configures for `level`.
fn pipeline_of(level: OptLevel) -> EvmOptPipeline {
    match level {
        OptLevel::O0 => EvmOptPipeline::O0,
        OptLevel::O1 => EvmOptPipeline::O1,
        OptLevel::Os => EvmOptPipeline::Os,
        OptLevel::O2 => EvmOptPipeline::O2,
    }
}

/// How a fixture is compiled for the check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CompileMode {
    /// Through `EvmCompile` at the level with observability and plans, the way a front end
    /// compiles.
    Public,
    /// With the fixture's own `evm.config` (its stack reach), the backend and the compile options
    /// that `test_evm` uses at the level, and trace capture on. The fixture's `evm.opt` is not
    /// applied: the level is the one that the test names.
    FixtureConfig,
}

impl CompileMode {
    fn label(self) -> &'static str {
        match self {
            CompileMode::Public => "public",
            CompileMode::FixtureConfig => "fixture-config",
        }
    }
}

fn compile_with_plans(
    name: &str,
    module: sonatina_ir::Module,
    mode: CompileMode,
    stack_reach: Option<u8>,
    level: OptLevel,
) -> Vec<ObjectArtifact> {
    match mode {
        CompileMode::Public => EvmCompile::new(module)
            .with_opt_level(level)
            .with_observability(true)
            .with_stack_plans(true)
            .compile()
            .unwrap_or_else(|errors| panic!("{name}: does not compile: {errors:?}")),
        CompileMode::FixtureConfig => {
            let backend = evm_test_backend(pipeline_of(level), stack_reach.unwrap_or(16))
                .with_stackify_trace_capture(true);
            let opts = CompileOptions {
                fixup_policy: PushWidthPolicy::MinimalRelax,
                emit_observability: true,
                ..Default::default()
            };
            compile_all_objects(&module, &backend, &opts)
                .unwrap_or_else(|errors| panic!("{name}: does not compile: {errors:?}"))
        }
    }
}

/// Fixtures whose entry function is also called from inside the section. The plan of that
/// function lists a return address, which the activation that the section starts does not have.
const SECTION_ENTRY_ALSO_CALLED: &[&str] = &["heap_malloc_free_ptr_entry_reentry.sntn"];

/// Fixtures whose expected result depends on the optimization pipeline of their `evm.opt`
/// directive (a measurement of gas). They run at level 0 for the plan check only.
const RESULT_DEPENDS_ON_LEVEL: &[&str] = &["black_box_gas_measurement.sntn"];

/// Fixtures whose expected result does not hold at a level for a reason other than the records:
/// the stack check still runs there, and only the comparison of the result with the fixture's
/// `evm.case` is left out. `narrow_evm_results.sntn` returns the words `0xff`, `0x2ff` and `0x3ff`
/// where the case expects `0xff` three times, when it is compiled through `EvmCompile` at O1, Os
/// or O2. The section bytes are the same with plans on and off (the byte-identity tests), so the
/// records are not the reason.
const RESULT_DIFFERS_AT_LEVEL: &[(&str, &[OptLevel])] = &[(
    "narrow_evm_results.sntn",
    &[OptLevel::O1, OptLevel::Os, OptLevel::O2],
)];

/// Runs the `evm.case` directives of a fixture at `level` with plans captured, compiled as `mode`
/// says, and compares every step whose program counter has a stack with that stack. Returns `None`
/// for a fixture that has no cases or is meant to fail compiling, and, above level 0, for a
/// fixture whose result depends on the level.
fn check_fixture(name: &str, source: &str, mode: CompileMode, level: OptLevel) -> Option<Stats> {
    let parsed = parse_sona(source);
    let stack_reach = evm_directives::parse_evm_config(&parsed.debug.module_comments)
        .unwrap_or_else(|error| panic!("{name}: {error}"))
        .stack_reach;
    let cases = evm_directives::parse_evm_cases(&parsed.debug.module_comments)
        .unwrap_or_else(|error| panic!("{name}: {error}"));
    let expects_error = evm_directives::parse_evm_error(&parsed.debug.module_comments)
        .unwrap_or_else(|error| panic!("{name}: {error}"))
        .is_some();
    let result_depends_on_level = RESULT_DEPENDS_ON_LEVEL
        .iter()
        .any(|file| name.ends_with(file));
    if cases.is_empty()
        || expects_error
        || SECTION_ENTRY_ALSO_CALLED
            .iter()
            .any(|file| name.ends_with(file))
        || (result_depends_on_level && level != OptLevel::O0)
    {
        return None;
    }

    let artifacts = compile_with_plans(name, parsed.module, mode, stack_reach, level);
    let artifact = artifacts
        .iter()
        .find(|artifact| artifact.object.0.as_str() == "Contract")
        .unwrap_or_else(|| panic!("{name}: missing `Contract` object"));
    let runtime = section(artifact, "runtime").unwrap_or_else(|| panic!("{name}: no runtime"));
    let runtime_plans = SectionPlans::new(runtime);
    runtime_plans.assert_complete(name, level);
    let no_labels = HashMap::new();

    let mut total = Stats::default();
    total.add_section(&runtime_plans);
    let mut harness = match section(artifact, "init") {
        Some(init) => {
            let init_plans = SectionPlans::new(init);
            init_plans.assert_complete(name, level);
            total.add_section(&init_plans);
            let checker = Checker::new(&init_plans, &no_labels);
            let (res, checker, harness) = EvmHarness::deploy_with_inspector(&init.bytes, checker);
            assert!(
                matches!(res, ExecutionResult::Success { .. }),
                "{name}: deployment failed: {res:?}"
            );
            total.add(&checker.finish(name, "deployment"));
            harness
        }
        None => EvmHarness::from_runtime(&runtime.bytes),
    };

    for case in &cases {
        let checker = Checker::new(&runtime_plans, &no_labels);
        let (res, checker) = harness.call_with_inspector(&case.calldata, checker);
        let result_differs = RESULT_DIFFERS_AT_LEVEL.iter().any(|(file, levels)| {
            name.ends_with(file) && levels.contains(&level) && mode == CompileMode::Public
        });
        if !result_depends_on_level && !result_differs {
            assert_case(case, &res, name);
        }
        total.add(&checker.finish(name, &format!("case `{}`", case.name)));
    }
    Some(total)
}

fn record_stats(name: &str, mode: CompileMode, level: OptLevel, stats: &Stats) {
    // The comparison is not vacuous.
    assert!(
        stats.checked_steps > 0,
        "{name}: no step was compared: {stats:?}"
    );
    // A block whose allocation the compiler could not confirm has no records, at every level.
    assert!(
        stats.unconfirmed_blocks == 0,
        "{name} ({}, {level:?}): {stats:?}",
        mode.label()
    );
    // At level 0 every executed step of a function has a stack. Above it a point can lack one
    // where the passes after lowering make one copy of code run on several paths.
    if level == OptLevel::O0 {
        assert!(
            stats.steps_without_stack == 0,
            "{name} ({}): {stats:?}",
            mode.label()
        );
    }
}

/// Runs the corpus test of one family at one level.
fn corpus(fixture: &Fixture<&str>, mode: CompileMode, level: OptLevel, needs_cases: bool) {
    let stats = check_fixture(fixture.path(), fixture.content(), mode, level);
    match (stats, needs_cases) {
        (Some(stats), _) => record_stats(fixture.path(), mode, level, &stats),
        (None, true)
            if !RESULT_DEPENDS_ON_LEVEL
                .iter()
                .any(|file| fixture.path().ends_with(file)) =>
        {
            panic!("{}: has no evm.case directives", fixture.path())
        }
        (None, _) => {}
    }
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm",
    glob: "*.sntn"
)]
fn stack_plans_match_execution_of_evm_fixtures_at_o0(fixture: Fixture<&str>) {
    corpus(&fixture, CompileMode::Public, OptLevel::O0, false);
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm",
    glob: "*.sntn"
)]
fn stack_plans_match_execution_of_evm_fixtures_at_o1(fixture: Fixture<&str>) {
    corpus(&fixture, CompileMode::Public, OptLevel::O1, false);
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm",
    glob: "*.sntn"
)]
fn stack_plans_match_execution_of_evm_fixtures_at_os(fixture: Fixture<&str>) {
    corpus(&fixture, CompileMode::Public, OptLevel::Os, false);
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm",
    glob: "*.sntn"
)]
fn stack_plans_match_execution_of_evm_fixtures_at_o2(fixture: Fixture<&str>) {
    corpus(&fixture, CompileMode::Public, OptLevel::O2, false);
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm_execution",
    glob: "*.sntn"
)]
fn stack_plans_match_execution_of_evm_execution_fixtures_at_o0(fixture: Fixture<&str>) {
    corpus(&fixture, CompileMode::Public, OptLevel::O0, true);
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm_execution",
    glob: "*.sntn"
)]
fn stack_plans_match_execution_of_evm_execution_fixtures_at_o1(fixture: Fixture<&str>) {
    corpus(&fixture, CompileMode::Public, OptLevel::O1, true);
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm_execution",
    glob: "*.sntn"
)]
fn stack_plans_match_execution_of_evm_execution_fixtures_at_os(fixture: Fixture<&str>) {
    corpus(&fixture, CompileMode::Public, OptLevel::Os, true);
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm_execution",
    glob: "*.sntn"
)]
fn stack_plans_match_execution_of_evm_execution_fixtures_at_o2(fixture: Fixture<&str>) {
    corpus(&fixture, CompileMode::Public, OptLevel::O2, true);
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm",
    glob: "*.sntn"
)]
fn stack_plans_match_execution_of_evm_fixtures_with_their_config_at_o0(fixture: Fixture<&str>) {
    corpus(&fixture, CompileMode::FixtureConfig, OptLevel::O0, false);
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm",
    glob: "*.sntn"
)]
fn stack_plans_match_execution_of_evm_fixtures_with_their_config_at_o1(fixture: Fixture<&str>) {
    corpus(&fixture, CompileMode::FixtureConfig, OptLevel::O1, false);
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm",
    glob: "*.sntn"
)]
fn stack_plans_match_execution_of_evm_fixtures_with_their_config_at_os(fixture: Fixture<&str>) {
    corpus(&fixture, CompileMode::FixtureConfig, OptLevel::Os, false);
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm",
    glob: "*.sntn"
)]
fn stack_plans_match_execution_of_evm_fixtures_with_their_config_at_o2(fixture: Fixture<&str>) {
    corpus(&fixture, CompileMode::FixtureConfig, OptLevel::O2, false);
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm_execution",
    glob: "*.sntn"
)]
fn stack_plans_match_execution_of_evm_execution_fixtures_with_their_config_at_o0(
    fixture: Fixture<&str>,
) {
    corpus(&fixture, CompileMode::FixtureConfig, OptLevel::O0, true);
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm_execution",
    glob: "*.sntn"
)]
fn stack_plans_match_execution_of_evm_execution_fixtures_with_their_config_at_o1(
    fixture: Fixture<&str>,
) {
    corpus(&fixture, CompileMode::FixtureConfig, OptLevel::O1, true);
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm_execution",
    glob: "*.sntn"
)]
fn stack_plans_match_execution_of_evm_execution_fixtures_with_their_config_at_os(
    fixture: Fixture<&str>,
) {
    corpus(&fixture, CompileMode::FixtureConfig, OptLevel::Os, true);
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/evm_execution",
    glob: "*.sntn"
)]
fn stack_plans_match_execution_of_evm_execution_fixtures_with_their_config_at_o2(
    fixture: Fixture<&str>,
) {
    corpus(&fixture, CompileMode::FixtureConfig, OptLevel::O2, true);
}

/// A `black_box` whose operand is read again after it. The allocator copies the operand inside
/// the `black_box` run, so the word that holds the result is a copy of the operand.
const BLACK_BOX_LIVE_OPERAND: &str = r#"
#! evm.case: live_operand
#!   calldata: u256(5)
#!   expect: return u256(10)

target = "evm-ethereum-osaka"

func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i32;
    v1.i256 = black_box v0;
    v2.i256 = add v0 v1;
    mstore 0.i256 v2 i256;
    evm_return 0.i256 32.i256;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#;

#[test]
fn black_box_with_a_live_operand_has_records_that_match_execution() {
    for mode in [CompileMode::Public, CompileMode::FixtureConfig] {
        let stats = check_fixture(
            "black_box_live_operand",
            BLACK_BOX_LIVE_OPERAND,
            mode,
            OptLevel::O0,
        )
        .expect("the module has a case");
        record_stats("black_box_live_operand", mode, OptLevel::O0, &stats);
        assert_eq!(stats.missing, 0, "{stats:?}");
        assert_eq!(stats.blocks_without_start_record, 0, "{stats:?}");
    }
}

/// Fixtures whose own stack reach puts the frame entry of a function in the prefix of a block. The
/// entry computes the larger of two words with a branch (`JUMPI SWAP1 JUMPDEST POP`) and leaves
/// the block's stack as it found it.
const FRAME_ENTRY_FIXTURES: [(&str, &str); 2] = [
    (
        "dyn_frame_entry_block_loop.sntn",
        include_str!("../../test_files/evm/dyn_frame_entry_block_loop.sntn"),
    ),
    (
        "dyn_frame_prologue_arg_spill.sntn",
        include_str!("../../test_files/evm/dyn_frame_prologue_arg_spill.sntn"),
    ),
];

/// For each place in `section` where a `JUMPI SWAP1 JUMPDEST POP` of a function occurs, checks that
/// the `JUMPDEST` has a record and that the stack before the `POP` equals it. Returns how many
/// places there are.
fn check_branch_joins(name: &str, section: &SectionArtifact) -> usize {
    let obs = section.observability.as_ref().expect("observability");
    let starts_function_opcode = |pc: usize| {
        obs.pc_map
            .iter()
            .any(|entry| entry.pc_start as usize == pc && entry.unit.function().is_some())
    };
    let pattern = [
        OpCode::JUMPI as u8,
        OpCode::SWAP1 as u8,
        JUMPDEST,
        OpCode::POP as u8,
    ];
    let mut found = 0;
    for (at, window) in section.bytes.windows(4).enumerate() {
        if window != pattern || !(at..at + 4).all(starts_function_opcode) {
            continue;
        }
        let jumpdest = (at + 2) as u32;
        let (_, record) = obs
            .stack_record(jumpdest)
            .unwrap_or_else(|| panic!("{name}: the JUMPDEST at pc {jumpdest} has no record"));
        let after = section
            .stack_before(jumpdest + 1)
            .unwrap_or_else(|| panic!("{name}: no stack before the POP at pc {}", jumpdest + 1));
        assert_eq!(after.stack, record.stack, "{name}: pc {jumpdest}");
        found += 1;
    }
    found
}

#[test]
fn a_frame_entry_with_a_max_in_the_block_prefix_has_records() {
    let mode = CompileMode::FixtureConfig;
    let mut joins = 0;
    for (name, source) in FRAME_ENTRY_FIXTURES {
        let stats = check_fixture(name, source, mode, OptLevel::O0).expect("the fixture has cases");
        record_stats(name, mode, OptLevel::O0, &stats);
        assert_eq!(stats.missing, 0, "{name}: {stats:?}");
        assert_eq!(stats.blocks_without_start_record, 0, "{name}: {stats:?}");

        let parsed = parse_sona(source);
        let stack_reach = evm_directives::parse_evm_config(&parsed.debug.module_comments)
            .unwrap_or_else(|error| panic!("{name}: {error}"))
            .stack_reach;
        let artifacts = compile_with_plans(name, parsed.module, mode, stack_reach, OptLevel::O0);
        for artifact in &artifacts {
            for section in artifact.sections.values() {
                joins += check_branch_joins(name, section);
            }
        }
    }
    assert!(joins > 0, "no fixture has a frame entry with a branch");
}

// ---- values whose run-time values are known ------------------------------

/// A run of a hand-written function: the calldata words, the expected return word, and the value
/// that each label has in the run.
struct Run {
    calldata: [u64; 2],
    returns: u64,
    labels: Vec<(u32, u64)>,
}

/// Labels the named values of `source`, runs each of `runs` with the plans captured, and asserts
/// that wherever a plan lists a label the real word at that place is the label's value in the
/// run. Every label that a run supplies must be listed by some plan during the run.
fn check_labelled(
    name: &str,
    source: &str,
    labelled: &[(&str, &str, u32)],
    runs: &[Run],
    level: OptLevel,
) -> Stats {
    let parsed = parse_sona(source);
    for &(func, value, label) in labelled {
        let func = parsed
            .module
            .funcs()
            .into_iter()
            .find(|&f| parsed.module.ctx.func_sig(f, |sig| sig.name() == func))
            .unwrap_or_else(|| panic!("{name}: no function `{func}`"));
        let value = parsed
            .debug
            .value(func, value)
            .unwrap_or_else(|| panic!("{name}: no value `{value}`"));
        parsed.module.func_store.modify(func, |function| {
            function.dfg.add_value_label(value, ValueLabel(label));
        });
    }

    let artifacts = compile_with_plans(name, parsed.module, CompileMode::Public, None, level);
    let artifact = &artifacts[0];
    let runtime = section(artifact, "runtime").expect("runtime section");
    let plans = SectionPlans::new(runtime);

    let mut total = Stats::default();
    for (idx, run) in runs.iter().enumerate() {
        let label_words: HashMap<u32, U256> = run
            .labels
            .iter()
            .map(|&(label, value)| (label, U256::from(value)))
            .collect();
        let checker = Checker::new(&plans, &label_words);
        let mut harness = EvmHarness::from_runtime(&runtime.bytes);
        let (res, checker) = harness.call_with_inspector(&calldata_words(&run.calldata), checker);
        let ExecutionResult::Success {
            output: Output::Call(output),
            ..
        } = &res
        else {
            panic!("{name} run {idx}: unexpected result {res:?}");
        };
        assert_eq!(
            output.as_ref(),
            calldata_words(&[run.returns]).as_slice(),
            "{name} run {idx}: wrong result"
        );
        let missing: Vec<u32> = label_words
            .keys()
            .copied()
            .filter(|label| !checker.observed_labels.contains(label))
            .collect();
        // At level 0 every label that a run supplies is listed. Above it the passes of the
        // optimizer can merge or fold values, so the labels that were observed are printed.
        eprintln!(
            "{name} at {level:?}, run {idx}: labels observed {:?}, never listed {missing:?}",
            {
                let mut observed: Vec<_> = checker.observed_labels.iter().copied().collect();
                observed.sort_unstable();
                observed
            }
        );
        assert!(
            level != OptLevel::O0 || missing.is_empty(),
            "{name} run {idx}: labels {missing:?} were never listed by a plan\n{}",
            runtime
                .observability
                .as_ref()
                .expect("observability")
                .to_text()
        );
        total.add(&checker.finish(name, &format!("run {idx}")));
    }
    total
}

/// Values with several uses, so the allocator duplicates and reorders them.
const ARITHMETIC: &str = r#"
target = "evm-ethereum-osaka"

func public %runtime() {
    block0:
        v0.i256 = evm_calldata_load 0.i32;
        v1.i256 = evm_calldata_load 32.i32;
        v2.i256 = add v0 v1;
        v3.i256 = mul v2 v0;
        v4.i256 = sub v3 v1;
        v5.i256 = add v4 v2;
        mstore 0.i256 v5 i256;
        evm_return 0.i256 32.i256;
}

object @Contract {
  section runtime {
    entry %runtime;
  }
}
"#;

fn labelled_arithmetic_values(level: OptLevel) -> Stats {
    // a = 7, b = 5: sum 12, product 84, difference 79, total 91.
    check_labelled(
        "arithmetic",
        ARITHMETIC,
        &[
            ("runtime", "v0", 1),
            ("runtime", "v1", 2),
            ("runtime", "v2", 3),
            ("runtime", "v3", 4),
            ("runtime", "v4", 5),
            ("runtime", "v5", 6),
        ],
        &[Run {
            calldata: [7, 5],
            returns: 91,
            labels: vec![(1, 7), (2, 5), (3, 12), (4, 84), (5, 79), (6, 91)],
        }],
        level,
    )
}

#[test]
fn labelled_arithmetic_values_are_where_the_plan_lists_them() {
    for level in LEVELS {
        let stats = labelled_arithmetic_values(level);
        if level == OptLevel::O0 {
            assert!(stats.label_checks >= 6, "{stats:?}");
        }
    }
}

/// A call: the callee's plan lists the callee's own words above the return address.
const CALL: &str = r#"
target = "evm-ethereum-osaka"

func private %combine(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = mul v0 v1;
        v3.i256 = add v2 v0;
        v4.i256 = sub v3 v1;
        return v4;
}

func public %runtime() {
    block0:
        v0.i256 = evm_calldata_load 0.i32;
        v1.i256 = evm_calldata_load 32.i32;
        v2.i256 = call %combine v0 v1;
        v3.i256 = add v2 v0;
        mstore 0.i256 v3 i256;
        evm_return 0.i256 32.i256;
}

object @Contract {
  section runtime {
    entry %runtime;
  }
}
"#;

fn labelled_callee_and_caller_values(level: OptLevel) -> Stats {
    // a = 7, b = 5: the callee computes 35, 42 and 37, and the caller adds a: 44.
    check_labelled(
        "call",
        CALL,
        &[
            ("combine", "v0", 11),
            ("combine", "v1", 12),
            ("combine", "v2", 13),
            ("combine", "v3", 14),
            ("combine", "v4", 15),
            ("runtime", "v0", 21),
            ("runtime", "v1", 22),
            ("runtime", "v2", 23),
            ("runtime", "v3", 24),
        ],
        &[Run {
            calldata: [7, 5],
            returns: 44,
            labels: vec![
                (11, 7),
                (12, 5),
                (13, 35),
                (14, 42),
                (15, 37),
                (21, 7),
                (22, 5),
                (23, 37),
                (24, 44),
            ],
        }],
        level,
    )
}

#[test]
fn labelled_values_of_a_callee_and_its_caller_are_where_the_plans_list_them() {
    for level in LEVELS {
        let stats = labelled_callee_and_caller_values(level);
        if level == OptLevel::O0 {
            assert!(stats.label_checks >= 9, "{stats:?}");
            assert!(stats.return_addresses > 0, "{stats:?}");
        }
    }
}

/// A branch and a phi at a block with two predecessors.
const BRANCH: &str = r#"
target = "evm-ethereum-osaka"

func public %runtime() {
    block0:
        v0.i256 = evm_calldata_load 0.i32;
        v1.i256 = evm_calldata_load 32.i32;
        v2.i1 = lt v0 v1;
        br v2 block1 block2;
    block1:
        v3.i256 = sub v1 v0;
        jump block3;
    block2:
        v4.i256 = sub v0 v1;
        jump block3;
    block3:
        v5.i256 = phi (v3 block1) (v4 block2);
        v6.i256 = mul v5 v5;
        v7.i256 = add v6 v0;
        mstore 0.i256 v7 i256;
        evm_return 0.i256 32.i256;
}

object @Contract {
  section runtime {
    entry %runtime;
  }
}
"#;

fn labelled_values_across_a_branch(level: OptLevel) -> Stats {
    let labelled = [
        ("runtime", "v0", 1),
        ("runtime", "v1", 2),
        ("runtime", "v3", 3),
        ("runtime", "v4", 4),
        ("runtime", "v5", 5),
        ("runtime", "v6", 6),
        ("runtime", "v7", 7),
    ];
    check_labelled(
        "branch",
        BRANCH,
        &labelled,
        &[
            // a = 7, b = 5: a is not below b, so block2 computes 2, then 4 and 11. The difference
            // (label 4) is the phi input; its jump emits no opcode, so no step lists it.
            Run {
                calldata: [7, 5],
                returns: 11,
                labels: vec![(1, 7), (2, 5), (5, 2), (6, 4), (7, 11)],
            },
            // a = 3, b = 10: block1 computes 7, then 49 and 52.
            Run {
                calldata: [3, 10],
                returns: 52,
                labels: vec![(1, 3), (2, 10), (3, 7), (5, 7), (6, 49), (7, 52)],
            },
        ],
        level,
    )
}

#[test]
fn labelled_values_across_a_branch_and_a_phi_are_where_the_plans_list_them() {
    for level in LEVELS {
        let stats = labelled_values_across_a_branch(level);
        if level == OptLevel::O0 {
            assert!(stats.label_checks >= 12, "{stats:?}");
        }
    }
}

// ---- retained literals --------------------------------------------------

/// Two ladders of sixteen steps. The two low nibbles of the first calldata word select where the
/// steps of each ladder start, and each step feeds a phi in the next step. This is the program of
/// `repeated_switches_from_ir` in `retain_literals.rs`, which retained literals shorten when the
/// ladders are repeated and the runs target is low. With `wrapper` the ladders are in a private
/// function that the entry calls after a check, so that the entry has room for a direct table.
fn switch_ladders(wrapper: bool) -> String {
    use std::fmt::Write;
    let mut src = String::from(
        r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x100
func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
"#,
    );
    for base in [0, 16] {
        let word = base * 4 + 1;
        let digit = word + 1;
        writeln!(
            src,
            "    v{word}.i256 = evm_calldata_load {}.i256;",
            32 + base * 2
        )
        .unwrap();
        let shifted = 200 + base;
        writeln!(src, "    v{shifted}.i256 = shr {}.i256 v0;", base / 4).unwrap();
        writeln!(src, "    v{digit}.i256 = and v{shifted} 15.i256;").unwrap();
        write!(src, "    br_table v{digit} block{}", base + 16).unwrap();
        for n in 0..15 {
            write!(src, " ({n}.i256 block{})", base + n + 1).unwrap();
        }
        src.push_str(";\n");
        for n in 0..16 {
            let block = base + n + 1;
            let mut value = word;
            writeln!(src, "block{block}:").unwrap();
            if n != 0 {
                value = block * 4 - 1;
                writeln!(
                    src,
                    "    v{value}.i256 = phi (v{word} block{base}) (v{} block{});",
                    block * 4 - 4,
                    block - 1
                )
                .unwrap();
            }
            if n == 15 {
                writeln!(src, "    mstore {}.i256 v{value} i256;", base * 2 + 160).unwrap();
                break;
            }
            writeln!(src, "    evm_mstore8 11.i256 {n}.i256;").unwrap();
            writeln!(src, "    mstore 12.i256 v{value} i256;").unwrap();
            writeln!(
                src,
                "    v{}.i256 = evm_keccak256 0.i256 32.i256;",
                block * 4
            )
            .unwrap();
            writeln!(src, "    jump block{};", block + 1).unwrap();
        }
    }
    src.push_str(
        "    mstore 224.i256 v0 i256;\n    evm_return 160.i256 96.i256;\n}\n\
         object @Contract { section runtime { entry %entry; } }\n",
    );
    if wrapper {
        src = src.replace(
            "func public %entry() {",
            r#"func public %entry() {
block0:
    v0.i256 = evm_call_value;
    v1.i1 = eq v0 0.i256;
    br v1 block2 block1;
block1:
    evm_revert 0.i256 0.i256;
block2:
    call %chains;
    evm_stop;
}
func private %chains() {"#,
        );
    }
    src
}

/// What one form of the ladders did over the runs.
struct LadderForm {
    bytes: Vec<u8>,
    stats: Stats,
    plans: SectionPlans,
    /// The returned words of each run.
    outputs: Vec<Vec<u8>>,
}

/// How a form of the ladders is compiled: the pipeline, and the runs target of the cost policy
/// (none: the pipeline's own profile, which for `Os` is the size profile).
#[derive(Clone, Copy, Debug)]
struct LadderBuild {
    pipeline: EvmOptPipeline,
    runs: Option<RunsTarget>,
    wrapper: bool,
}

/// Compiles the ladders as `build` says, labels the calldata words of the function that holds them
/// (the first digit word by 1, the others by 2 and 3), and runs each of `digits` with the calldata
/// `[digit, 1111, 2222]`. Every step with a stack is compared, and every label is checked against
/// the word that the run supplied.
fn run_switch_ladders(build: LadderBuild, digits: &[u64]) -> LadderForm {
    let name = format!("switch ladders ({build:?})");
    let parsed = parse_sona(&switch_ladders(build.wrapper));
    let holder = if build.wrapper { "chains" } else { "entry" };
    let func = parsed
        .module
        .funcs()
        .into_iter()
        .find(|&f| parsed.module.ctx.func_sig(f, |sig| sig.name() == holder))
        .unwrap_or_else(|| panic!("{name}: no function `{holder}`"));
    for (value, label) in [("v0", 1), ("v1", 2), ("v65", 3)] {
        let value = parsed
            .debug
            .value(func, value)
            .unwrap_or_else(|| panic!("{name}: no value `{value}`"));
        parsed.module.func_store.modify(func, |function| {
            function.dfg.add_value_label(value, ValueLabel(label));
        });
    }

    let mut backend = evm_test_backend(build.pipeline, 16).with_stackify_trace_capture(true);
    if let Some(runs) = build.runs {
        backend = backend.with_cost_policy(EvmCostPolicy::for_target(runs));
    }
    let opts = CompileOptions {
        emit_observability: true,
        ..Default::default()
    };
    let artifacts = compile_all_objects(&parsed.module, &backend, &opts)
        .unwrap_or_else(|errors| panic!("{name}: does not compile: {errors:?}"));
    let runtime = section(&artifacts[0], "runtime").expect("runtime section");
    let plans = SectionPlans::new(runtime);

    let mut stats = Stats::default();
    stats.add_section(&plans);
    let mut outputs = Vec::new();
    for &digit in digits {
        let label_words: HashMap<u32, U256> = [(1, digit), (2, 1111), (3, 2222)]
            .into_iter()
            .map(|(label, word)| (label, U256::from(word)))
            .collect();
        let checker = Checker::new(&plans, &label_words);
        let mut harness = EvmHarness::from_runtime(&runtime.bytes);
        let (res, checker) =
            harness.call_with_inspector(&calldata_words(&[digit, 1111, 2222]), checker);
        let ExecutionResult::Success {
            output: Output::Call(output),
            ..
        } = &res
        else {
            panic!("{name} digit {digit:#x}: unexpected result {res:?}");
        };
        outputs.push(output.to_vec());
        stats.add(&checker.finish(&name, &format!("digit {digit:#x}")));
    }
    LadderForm {
        bytes: runtime.bytes.clone(),
        stats,
        plans,
        outputs,
    }
}

impl LadderForm {
    /// The executed steps without a stack, by function and block: the function name, the block,
    /// the opcode count and whether the PC map places the opcode after a terminator of its block.
    fn unstacked_by_block(&self) -> BTreeMap<(String, BlockId, bool), usize> {
        let mut by_block = BTreeMap::new();
        for (&pc, &count) in &self.stats.unstacked {
            let (func, block) = self.plans.function_of_pc[&pc].clone();
            *by_block
                .entry((func, block, self.plans.placed.contains(&pc)))
                .or_default() += count;
        }
        by_block
    }
}

/// The ladders compiled with and without retained literals: the plans of every form agree with
/// every executed step, the labelled words of the calldata are where the plans list them, and the
/// forms return what the plain form returns. The corpus supplies no label, so it cannot tell a
/// record that names the wrong value from a right one; this program gives records at the entries
/// of blocks that several paths reach, in code that the passes after lowering rewrote.
///
/// The `Os` pipeline compiles this program, and its wrapper, to the same bytes as the `O2` forms
/// with `Finite(200)` (243 and 251 bytes, the same plans), so it is not listed: a form that is the
/// same program would add no coverage. The list holds one form per distinct program.
///
/// Every executed step of the plain form, of the compact form (one shared relative table) and of
/// the outlined forms (one copy of the steps of both ladders, by a relative dispatch) has a stack.
/// In the direct form the shared steps are placed in the entry function after its terminator
/// and `%chains` jumps into them by a number: the steps themselves have no sound record, and the
/// code of `%chains` after the jump is not followed (see the module documentation of
/// `stack_plan.rs`). Exactly these steps lack a stack: the placed steps in the entry function, and
/// the two blocks of `%chains` that follow the jumps (one after each ladder), none elsewhere.
#[test]
fn labelled_values_of_switch_ladders_are_where_the_plans_list_them() {
    let digits = [0, 1, 7, 15, 16, 0x1f, 0x5a, 0xf0, 0xff];
    let build = |pipeline, runs, wrapper| LadderBuild {
        pipeline,
        runs,
        wrapper,
    };
    let o2 = EvmOptPipeline::O2;
    let plain = run_switch_ladders(build(o2, Some(RunsTarget::MaxRuntime), false), &digits);
    assert!(plain.stats.label_checks > 0, "{:?}", plain.stats);
    assert_eq!(plain.stats.unconfirmed_blocks, 0);
    assert_eq!(plain.stats.steps_without_stack, 0, "plain form");
    eprintln!(
        "switch ladders, plain: {} steps, {} without a stack, {} label checks",
        plain.stats.steps, plain.stats.steps_without_stack, plain.stats.label_checks
    );

    let mut sizes = HashMap::new();
    for (name, form, direct) in [
        (
            "compact (O2, Finite(1000))",
            build(o2, Some(RunsTarget::Finite(1000)), false),
            false,
        ),
        (
            "outlined (O2, Finite(200))",
            build(o2, Some(RunsTarget::Finite(200)), false),
            false,
        ),
        (
            "direct (O2, Finite(200), wrapper)",
            build(o2, Some(RunsTarget::Finite(200)), true),
            true,
        ),
    ] {
        let result = run_switch_ladders(form, &digits);
        assert_ne!(
            result.bytes, plain.bytes,
            "{name}: retained literals did not change the code"
        );
        assert!(result.stats.label_checks > 0, "{name}: {:?}", result.stats);
        assert_eq!(result.stats.unconfirmed_blocks, 0, "{name}");
        assert_eq!(result.outputs, plain.outputs, "{name}: a different result");
        let by_block = result.unstacked_by_block();
        eprintln!(
            "switch ladders, {name}: {} bytes, {} steps, {} without a stack, {} label checks; \
             without a stack by (function, block, placed): {by_block:?}",
            result.bytes.len(),
            result.stats.steps,
            result.stats.steps_without_stack,
            result.stats.label_checks
        );
        if direct {
            // The placed steps, and the code of `%chains` after the jumps into them: the block
            // that follows each ladder (blocks 31 and 62 of `%chains`, after the first and the
            // second dispatch). A step without a stack anywhere else in `%chains` is a new loss.
            let chains: Vec<BlockId> = by_block
                .keys()
                .filter(|(func, _, _)| func == "chains")
                .map(|&(_, block, _)| block)
                .collect();
            assert_eq!(chains, [BlockId(31), BlockId(62)], "{name}: {by_block:?}");
            for (func, _, placed) in by_block.keys() {
                assert!(
                    (func == "entry" && *placed) || (func == "chains" && !*placed),
                    "{name}: steps of `{func}` have no stack: {by_block:?}"
                );
            }
        } else {
            assert_eq!(result.stats.steps_without_stack, 0, "{name}: {by_block:?}");
        }
        sizes.insert(name, result.bytes.len());
    }
    // Outlining makes the code smaller than the compact form.
    assert!(
        sizes["outlined (O2, Finite(200))"] < sizes["compact (O2, Finite(1000))"],
        "{sizes:?}"
    );
}
