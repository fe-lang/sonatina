//! Look through two empty arms without freezing their merge or speculating on spills.
use cranelift_entity::SecondaryMap;
use smallvec::SmallVec;
use sonatina_ir::{BlockId, ValueId, inst::control_flow::BranchKind};

use super::{
    super::{
        StackifyContext,
        entry::{EntryKind, EntryTable},
        sym_stack::{StackItem, SymStack},
        templates::project_transfer,
    },
    normalize_search::{Step, StepList, build_star_swap_plan},
};
use crate::{
    bitset::BitSet,
    liveness::phi_args_for_edge,
    stackalloc::{Action, Actions},
};

/// Minimize swaps in the head and on both edges. Only the condition preparation
/// can change. The ordinary entry and edge planners still do all normalization.
pub(in super::super) fn align_diamond(
    ctx: &StackifyContext<'_>,
    entries: &EntryTable,
    carry_in: &SecondaryMap<BlockId, BitSet<ValueId>>,
    arms: [BlockId; 2],
    stack: &mut SymStack,
    actions: &mut Actions,
    start: usize,
) -> Option<()> {
    let jump = |arm| {
        if entries.kind(arm) != EntryKind::Inherited || entries.is_frozen(arm) {
            return None;
        }
        let term = ctx.func.layout.first_inst_of(arm)?;
        let BranchKind::Jump(jump) = ctx.func.dfg.branch_info(term)?.branch_kind() else {
            return None;
        };
        Some(*jump.dest())
    };
    let [nz, z] = arms;
    let join = jump(nz)?;
    if nz == z
        || jump(z)? != join
        || ctx.cfg.pred_num_of(join) != 2
        || entries.kind(join) != EntryKind::Merge
        || ctx.phi_results[join].is_empty()
        || entries.pending_params(join)? != ctx.phi_results[join].as_slice()
        || stack.len_above_func_ret() > ctx.reach.swap_max
    {
        return None;
    }

    // Undo only a pure last-use swap. Keep a required DUP (and its copy)
    // intact. Never discard a load, spill decision, rescue or prologue.
    let undo = match &actions[start..] {
        [Action::StackSwap(depth)] => usize::from(*depth),
        [] | [Action::StackDup(_)] => 0,
        _ => return None,
    };
    let mut post = stack.clone();
    post.pop_operand();
    // Project from the ordinary plan on purpose. Each alternative must
    // reproduce this exact suffix, so changing the head cannot increase
    // downstream costs by silently reordering the join transfer.
    let transfer = project_transfer(&post, &carry_in[join]);
    if transfer.len() != carry_in[join].len() {
        return None;
    }
    // Both goals must be permutations of the entire post-branch stack.
    // Every value must be live on both jumps, so dead-prefix cleanup is a
    // no-op. Exclude phi sources also needed in the transfer.
    let values: SmallVec<[ValueId; 17]> = stack
        .iter()
        .take(stack.len_above_func_ret())
        .map(|item| match item {
            StackItem::Value(v) => Some(*v),
            _ => None,
        })
        .collect::<Option<_>>()?;
    let (_, post_values) = values.split_first()?;
    let key = |v: ValueId| values.iter().position(|&x| x == v).map(|i| i as u8);
    let mut current: Vec<_> = values.iter().map(|&v| key(v).unwrap()).collect();
    let goal = |arm: BlockId| {
        let sources = phi_args_for_edge(ctx.func, arm, join);
        if sources.len() != ctx.phi_results[join].len()
            || post_values.iter().any(|&v| {
                !ctx.liveness.block_live_outs(arm).contains(v)
                    && !ctx.phi_out_sources[arm].contains(v)
            })
        {
            return None;
        }
        let mut goal = vec![current[0]];
        for v in sources.into_iter().map(|v| ctx.canonicalize_value(v)) {
            if carry_in[join].contains(v) {
                return None;
            }
            goal.push(key(v)?);
        }
        for &v in &transfer {
            goal.push(key(v)?);
        }
        Some(goal)
    };
    let goals = [goal(nz)?, goal(z)?];
    let swaps =
        |from: &[u8], to: &[u8]| build_star_swap_plan(&mut from.to_vec(), to, ctx.reach.swap_max);
    let edge = |i: usize| swaps(&current[1..], &goals[i][1..]).map(|s| s.len());
    let (a, b) = (edge(0)?, edge(1)?);
    if a == 0 || b == 0 {
        return None;
    }
    let cross = swaps(&goals[0][1..], &goals[1][1..])?.len();
    let baseline = usize::from(undo != 0);
    current.swap(0, undo);
    // Use equal arm probabilities. Credit at most half a PUSH/JUMP for
    // eliminating a trampoline, and charge inversion on the zero arm.
    // Both gas (doubled) and bytes must improve or stay equal.
    let mut best = (6 * baseline + 3 * (a + b) + 11, baseline + a + b + 3);
    let mut winner: Option<StepList> = None;
    for (i, goal) in goals.iter().enumerate() {
        let Some(plan) = swaps(&current, goal) else {
            continue;
        };
        let score = (6 * plan.len() + 3 * cross + 6 * i, plan.len() + cross + i);
        if score.0 <= best.0 && score.1 <= best.1 && score != best {
            best = score;
            winner = Some(plan);
        }
    }
    let winner = winner?;
    if undo != 0 {
        stack.swap(undo, actions);
        actions.truncate(start);
    }
    for step in winner {
        let Step::Swap(depth) = step else {
            unreachable!()
        };
        stack.swap(usize::from(depth), actions);
    }
    Some(())
}
