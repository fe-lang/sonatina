//! The steps a pass reports while it transforms a function, for the record
//! of the machine stage (`object::lowering::MachineSteps`).

use std::{collections::BTreeMap, mem};

use sonatina_ir::{Function, Module, ir_writer::FuncWriter, module::FuncRef};

use super::pipeline::Pass;
use crate::{
    analysis::func_behavior,
    isa::evm::LateCleanupProfile,
    object::lowering::{
        FuncSnap, FuncStep, FuncSummary, MachinePass, MachinePassKind, MachineStep, MachineSteps,
        StepFacts, StepKind,
    },
};

impl FuncSnap {
    pub(crate) fn capture(func_ref: FuncRef, func: &Function) -> Self {
        Self {
            func: func.ctx().func_sig(func_ref, |sig| sig.name().to_string()),
            func_ref,
            text: FuncWriter::new(func_ref, func).dump_string(),
            insts: func
                .layout
                .iter_block()
                .map(|block| func.layout.iter_inst(block).collect())
                .collect(),
        }
    }
}

/// The steps of one pass on one function.
pub(crate) struct StepLog {
    /// The function as the last step left it.
    pub(crate) snap: FuncSnap,
    /// Each step as `(kind, phase, round, step)`, with `step` only if it
    /// changed the function.
    pub(crate) steps: Vec<(StepKind, usize, usize, Option<FuncStep>)>,
}

impl StepLog {
    pub(crate) fn new(snap: FuncSnap) -> Self {
        Self {
            snap,
            steps: Vec::new(),
        }
    }

    /// Records, if `log` records, a step of `kind` that left `func` as it
    /// is, relying on `facts`.
    ///
    /// `phase` numbers the steps of a pass in the order a pass may take them,
    /// so a function that skips some still lines up with the others; the
    /// steps of a phase in a row are its rounds.
    pub(crate) fn step(
        log: &mut Option<&mut Self>,
        phase: usize,
        kind: StepKind,
        func: &Function,
        facts: Option<StepFacts>,
    ) {
        let Some(log) = log else {
            return;
        };
        let round = match log.steps.last() {
            Some(&(_, last, round, _)) if last == phase => round + 1,
            _ => 0,
        };
        let out = FuncSnap::capture(log.snap.func_ref, func);
        let step = (out != log.snap).then(|| {
            log.snap = out.clone();
            FuncStep {
                out,
                facts: facts.unwrap_or_default(),
            }
        });
        log.steps.push((kind, phase, round, step));
    }
}

/// Records the passes over a section's functions (`MachineSteps`) as they
/// run.
pub(crate) struct StepRecorder {
    lowered: Vec<FuncSnap>,
    passes: Vec<MachinePass>,
    /// Each function as the last pass left it, in the section's order.
    current: Vec<FuncSnap>,
    /// The pass running, and the function behavior it reads.
    running: Option<(MachinePassKind, Option<Vec<FuncSummary>>)>,
}

impl StepRecorder {
    /// Starts the record of `funcs` of `module` as they are.
    pub(crate) fn new(module: &Module, funcs: &[FuncRef]) -> Self {
        let lowered: Vec<_> = funcs
            .iter()
            .map(|&func| {
                module
                    .func_store
                    .view(func, |function| FuncSnap::capture(func, function))
            })
            .collect();
        Self {
            current: lowered.clone(),
            lowered,
            passes: Vec::new(),
            running: None,
        }
    }

    pub(crate) fn finish(self, profile: LateCleanupProfile) -> MachineSteps {
        MachineSteps {
            profile,
            lowered: self.lowered,
            passes: self.passes,
        }
    }

    /// Starts the pass `kind` over `module`: the log of each function, in
    /// the section's order.
    pub(crate) fn begin_pass(&mut self, module: &Module, kind: MachinePassKind) -> Vec<StepLog> {
        // The passes that read function effects, of calls in particular.
        let reads_behavior = matches!(
            kind,
            MachinePassKind::CfgCleanup
                | MachinePassKind::ScalarCanonicalize
                | MachinePassKind::Sccp
                | MachinePassKind::Gvn
                | MachinePassKind::Adce
        );
        self.running = Some((kind, reads_behavior.then(|| func_behavior::export(module))));
        mem::take(&mut self.current)
            .into_iter()
            .map(StepLog::new)
            .collect()
    }

    /// Ends the running pass with the logs of the functions, in the
    /// section's order: the steps of a phase and round of every function
    /// are one step.
    pub(crate) fn end_pass(&mut self, logs: Vec<StepLog>) {
        let (kind, func_behavior) = self.running.take().expect("a pass is running");
        let mut steps = BTreeMap::<_, MachineStep>::new();
        for log in logs {
            for (step_kind, phase, round, step) in log.steps {
                let merged = steps.entry((phase, round)).or_insert_with(|| MachineStep {
                    kind: step_kind,
                    funcs: Vec::new(),
                });
                assert_eq!(
                    merged.kind, step_kind,
                    "{kind:?}: functions disagree on the kind of a step"
                );
                merged.funcs.extend(step);
            }
            self.current.push(log.snap);
        }
        self.passes.push(MachinePass {
            kind,
            func_behavior,
            steps: steps
                .into_values()
                .filter(|step| !step.funcs.is_empty())
                .collect(),
        });
    }

    /// Runs `run` on each of `funcs` of `module` in turn, recorded, if
    /// `recorder` records, as the pass `kind` of one step of kind `step`.
    pub(crate) fn run_pass(
        recorder: Option<&mut Self>,
        module: &Module,
        funcs: &[FuncRef],
        kind: (MachinePassKind, StepKind),
        run: impl Fn(&mut Function),
    ) {
        Self::run_pass_with_ref(recorder, module, funcs, kind, |_, function| run(function));
    }

    pub(crate) fn run_pass_with_ref(
        recorder: Option<&mut Self>,
        module: &Module,
        funcs: &[FuncRef],
        (kind, step): (MachinePassKind, StepKind),
        run: impl Fn(FuncRef, &mut Function),
    ) {
        let Some(recorder) = recorder else {
            for &func in funcs {
                module
                    .func_store
                    .modify(func, |function| run(func, function));
            }
            return;
        };
        let logs = recorder
            .begin_pass(module, kind)
            .into_iter()
            .map(|mut log| {
                let func = log.snap.func_ref;
                module.func_store.modify(func, |function| {
                    run(func, function);
                    StepLog::step(&mut Some(&mut log), 0, step, function, None);
                });
                log
            })
            .collect();
        recorder.end_pass(logs);
    }
}

impl From<Pass> for MachinePassKind {
    fn from(pass: Pass) -> Self {
        match pass {
            Pass::CfgCleanup => Self::CfgCleanup,
            Pass::BranchCanonicalize => Self::BranchCanonicalize,
            Pass::ScalarCanonicalize => Self::ScalarCanonicalize,
            Pass::KnownBitsSimplify => Self::KnownBitsSimplify,
            Pass::Sccp => Self::Sccp,
            Pass::Gvn => Self::Gvn,
            Pass::Adce => Self::Adce,
            _ => unreachable!("{pass:?} reports no steps"),
        }
    }
}

#[cfg(test)]
mod tests {
    use sonatina_parser::parse_module;

    use super::StepRecorder;
    use crate::{
        isa::evm::LateCleanupProfile,
        object::lowering::StepKind,
        optim::pipeline::{Pass, PassScope, run_function_pass_round},
    };

    #[test]
    fn guarded_shift_folding_is_independent_of_machine_recording() {
        use sonatina_ir::ir_writer::FuncWriter;

        let run = |machine: bool, record: bool| {
            let parsed = parse_module(
                r#"
target = "evm-ethereum-osaka"

func public %guarded(v0.i256) -> i256 {
    block0:
        v1.i256 = shl 32.i256 v0;
        v2.i1 = is_zero v1;
        br v2 block1 block2;
    block1:
        v3.i256 = shr 224.i256 v0;
        v4.i256 = shl 224.i256 v3;
        return v4;
    block2:
        return 0.i256;
}
"#,
            )
            .unwrap();
            let module = &parsed.module;
            let funcs = module.funcs();
            let mut recorder = record.then(|| StepRecorder::new(module, &funcs));
            let scope = if machine {
                PassScope::Machine(&funcs, recorder.as_mut())
            } else {
                PassScope::Functions(&funcs)
            };
            run_function_pass_round(module, &[Pass::KnownBitsSimplify], &mut true, scope);
            if let Some(recorder) = recorder {
                let steps = recorder.finish(LateCleanupProfile::Speed);
                assert!(steps.passes[0].steps.is_empty());
            }
            module
                .func_store
                .view(funcs[0], |f| FuncWriter::new(funcs[0], f).dump_string())
        };
        assert!(run(false, false).contains("return v0;"));
        let machine = run(true, false);
        assert!(machine.contains("return v4;"));
        assert_eq!(machine, run(true, true));
    }

    /// SCCP returns right after its first cleanup for `%g`, which has no
    /// body, and then `Pass::Sccp` cleans up: `%f`'s prune, and its cleanup
    /// merging the blocks the prune left, still line up with nothing of
    /// `%g`'s.
    #[test]
    fn steps_of_a_function_that_skips_phases_line_up_by_phase() {
        let parsed = parse_module(
            r#"
target = "evm-ethereum-osaka"

declare external %g();

func public %f(v0.i256) -> i256 {
    block0:
        br 1.i1 block1 block2;

    block1:
        return v0;

    block2:
        return 0.i256;
}
"#,
        )
        .unwrap();
        let funcs = parsed.module.funcs();
        let mut recorder = StepRecorder::new(&parsed.module, &funcs);
        run_function_pass_round(
            &parsed.module,
            &[Pass::Sccp],
            &mut true,
            PassScope::Machine(&funcs, Some(&mut recorder)),
        );
        let steps = recorder.finish(LateCleanupProfile::Speed);
        let kinds: Vec<_> = steps.passes[0].steps.iter().map(|step| step.kind).collect();
        assert_eq!(kinds, [StepKind::SccpPrune, StepKind::CfgCleanup]);
    }
}
