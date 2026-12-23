use sonatina_ir::{
    BlockId, ControlFlowGraph, Function, InstId, Type, ValueId,
    inst::{
        BinaryInstKind, InstClassKind,
        control_flow::{Br, BranchKind},
    },
};

use crate::{
    cfg_edit::CfgEditor,
    domtree::DomTree,
    loop_analysis::LoopTree,
    range_analysis::{RangeAnalysis, RangeEnv, fact_for_value},
};

#[derive(Default)]
pub struct RangeBranchSimplify {
    plans: Vec<RewritePlan>,
}

#[derive(Clone, Copy)]
struct RewritePlan {
    block: BlockId,
    term: InstId,
    keep_mask: [bool; 2],
}

impl RangeBranchSimplify {
    pub fn new() -> Self {
        Self { plans: Vec::new() }
    }

    pub fn run(
        &mut self,
        func: &mut Function,
        cfg: &ControlFlowGraph,
        dom: &DomTree,
        lpt: &LoopTree,
    ) -> bool {
        if !has_conditional_branch(func) {
            return false;
        }

        self.plans.clear();
        let mut conditions = Vec::new();

        let mut analysis = RangeAnalysis::default();
        analysis.compute(func, cfg, dom, lpt);

        let blocks: Vec<_> = func.layout.iter_block().collect();
        for block in blocks {
            if !analysis.is_reachable(block) {
                continue;
            }

            let mut env = analysis.entry_env(block).clone();
            let insts: Vec<_> = func.layout.iter_inst(block).collect();
            for inst in insts {
                if func.dfg.is_phi(inst) {
                    continue;
                }

                if let Some(plan) = plan_branch(func, &analysis, block, &env, inst) {
                    self.plans.push(plan);
                } else if let Some(br) = func.dfg.downcast::<&Br>(inst)
                    && let Some(cond) = simplify_condition(func, &analysis, &env, *br.cond())
                {
                    conditions.push((inst, cond, *br.nz_dest(), *br.z_dest()));
                }

                analysis.transfer_inst(func, &mut env, inst);
            }
        }

        let changed = !conditions.is_empty();
        for (term, cond, nz, z) in conditions {
            func.dfg.replace_inst(
                term,
                Box::new(Br::new_unchecked(func.inst_set(), cond, nz, z)),
            );
        }
        (!self.plans.is_empty() && apply_plans(func, &self.plans)) || changed
    }
}

// Only rewrite the branch. Its range facts may not hold at other uses.
fn simplify_condition(
    func: &Function,
    analysis: &RangeAnalysis,
    env: &RangeEnv,
    cond: ValueId,
) -> Option<ValueId> {
    // Boolean identities such as true & x = x require a one-bit value.
    if func.dfg.value_ty(cond) != Type::I1 {
        return None;
    }
    let inst = func.dfg.inst(func.dfg.value_inst(cond)?);
    let identity = match inst.kind() {
        InstClassKind::Binary(BinaryInstKind::Or) => false,
        InstClassKind::Binary(BinaryInstKind::And) => true,
        _ => return None,
    };
    let values = inst.collect_values();
    let [a, b] = values.as_slice() else {
        return None;
    };
    for (known, other) in [(*a, *b), (*b, *a)] {
        if analysis.condition_truth(func, env, known) == Some(identity) {
            return Some(other);
        }
    }
    if matches!(inst.kind(), InstClassKind::Binary(BinaryInstKind::And)) {
        return None;
    }

    // For (x > a) | (x > b), only the smaller unsigned upper bound matters.
    let bound = |c| match super::branch_canonicalize::compare_value(func, c)? {
        (_, BinaryInstKind::Gt, x, y) | (_, BinaryInstKind::Lt, y, x) => Some((x, y)),
        _ => None,
    };
    let (x, u) = bound(*a)?;
    let (y, v) = bound(*b)?;
    if x != y {
        return None;
    }
    let u = fact_for_value(func, env, u).unsigned;
    let v = fact_for_value(func, env, v).unsigned;
    if u.hi <= v.lo {
        Some(*a)
    } else if v.hi <= u.lo {
        Some(*b)
    } else {
        None
    }
}

pub(crate) fn has_conditional_branch(func: &Function) -> bool {
    func.layout.iter_block().any(|block| {
        func.layout.last_inst_of(block).is_some_and(|term| {
            func.dfg
                .branch_info(term)
                .is_some_and(|branch| matches!(branch.branch_kind(), BranchKind::Br(_)))
        })
    })
}

fn plan_branch(
    func: &Function,
    analysis: &RangeAnalysis,
    block: BlockId,
    env: &RangeEnv,
    term: InstId,
) -> Option<RewritePlan> {
    let branch = func.dfg.branch_info(term)?;
    let BranchKind::Br(br) = branch.branch_kind() else {
        return None;
    };

    let truth = analysis.condition_truth(func, env, *br.cond())?;
    Some(RewritePlan {
        block,
        term,
        keep_mask: if truth { [true, false] } else { [false, true] },
    })
}

fn apply_plans(func: &mut Function, plans: &[RewritePlan]) -> bool {
    let mut editor = CfgEditor::new(func);
    let mut changed = false;

    for plan in plans {
        if !editor.func().layout.is_block_inserted(plan.block) {
            continue;
        }

        let Some(term) = editor.func().layout.last_inst_of(plan.block) else {
            continue;
        };
        if term != plan.term {
            continue;
        }

        let is_br = editor
            .func()
            .dfg
            .branch_info(term)
            .is_some_and(|branch| matches!(branch.branch_kind(), BranchKind::Br(_)));
        if !is_br {
            continue;
        }

        changed |= editor.retain_out_edges(plan.block, &plan.keep_mask);
    }

    if changed {
        let unreachable: Vec<_> = {
            let reachable = editor.cfg().reachable_blocks();
            editor
                .func()
                .layout
                .iter_block()
                .filter(|block| !reachable[*block])
                .collect()
        };
        changed |= editor.delete_blocks_unreachable(&unreachable);
    }

    changed
}
