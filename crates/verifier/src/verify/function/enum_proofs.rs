//! Forward enum verification over guarded references, value snapshots, mutable
//! objects, and exposure. Local typing and SSA availability are prerequisites.
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet, VecDeque},
    ops::Deref,
};

use rustc_hash::{FxHashMap, FxHashSet};
use sonatina_ir::{
    BlockId, Type,
    inst::{control_flow, data, downcast},
    module::ModuleCtx,
    types::CompoundType,
};

use super::FunctionVerifier;
use crate::diagnostic::{Diagnostic, DiagnosticCode};
use objects::State;
use transfer::Outcome;
use value_state::ValueState;
use views::{Anchor, References};

mod imports;
mod objects;
#[cfg(test)]
mod tests;
mod transfer;
mod value_state;
mod view_index;
mod views;

/// The module, with facts about the types of cells that no value state
/// stores, computed once per type.
pub(super) struct Ctx<'a> {
    module: &'a ModuleCtx,
    types: RefCell<FxHashMap<Type, TypeFacts>>,
}

#[derive(Clone, Copy, Default)]
struct TypeFacts {
    reference: bool,
    data: bool,
}

impl Deref for Ctx<'_> {
    type Target = ModuleCtx;

    fn deref(&self) -> &ModuleCtx {
        self.module
    }
}

impl<'a> Ctx<'a> {
    pub fn new(module: &'a ModuleCtx) -> Self {
        Self {
            module,
            types: RefCell::default(),
        }
    }

    fn facts(&self, ty: Type) -> TypeFacts {
        if let Some(&facts) = self.types.borrow().get(&ty) {
            return facts;
        }
        let (mut facts, fields) = match ty.resolve_compound(self.module) {
            Some(CompoundType::Struct(record)) => (TypeFacts::default(), record.fields),
            Some(CompoundType::Array { elem, len }) => (
                TypeFacts::default(),
                if len == 0 { vec![] } else { vec![elem] },
            ),
            // The tag is a cell of its own.
            Some(CompoundType::Enum(enumeration)) => (
                TypeFacts {
                    reference: false,
                    data: true,
                },
                enumeration
                    .variants
                    .into_iter()
                    .flat_map(|variant| variant.fields)
                    .collect(),
            ),
            compound => (
                TypeFacts {
                    reference: matches!(compound, Some(CompoundType::ObjRef(_))),
                    data: true,
                },
                vec![],
            ),
        };
        for field in fields {
            let field = self.facts(field);
            facts.reference |= field.reference;
            facts.data |= field.data;
        }
        self.types.borrow_mut().insert(ty, facts);
        facts
    }

    /// Whether a value of `ty` can hold an object reference: as itself, or in
    /// a field, an element or a payload of any variant.
    pub fn holds_reference(&self, ty: Type) -> bool {
        self.facts(ty).reference
    }

    /// Whether a value of `ty` has a cell that can be uninitialized. An empty
    /// struct or array has none.
    pub fn holds_data(&self, ty: Type) -> bool {
        self.facts(ty).data
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Proof {
    NoLocalEnumObligation,
    Proven,
    Unproved(&'static str),
}

fn read(state: &State, ctx: &Ctx, refs: &References, ty: Type, tag_only: bool) -> Proof {
    if refs.unknown || refs.views.is_empty() {
        Proof::Unproved("unknown local reference provenance")
    } else if refs.views.iter().all(|view| view.guards.is_empty()) {
        Proof::NoLocalEnumObligation
    } else if !state.guards_hold(ctx, refs) {
        Proof::Unproved("an ancestor enum variant is not proven active")
    } else {
        let initialized = |value: &ValueState| {
            if tag_only {
                value.tag_initialized
            } else {
                value.readable(ctx)
            }
        };
        let value = state.contents(ctx, refs, ty);
        let mut guarded = refs.clone();
        guarded.views.retain(|view| {
            !view.guards.is_empty() && !view.guards.iter().any(|guard| guard.assumed)
        });
        guarded.cache = None;
        // An imported, unguarded alternative has no local payload obligation,
        // and an assumed guard asserts its whole payload readable. The
        // symbolic view can prove all alternatives at once; otherwise only the
        // other guarded candidates demand a subtree proof.
        if guarded.views.is_empty()
            || initialized(&value)
            || initialized(&state.contents(ctx, &guarded, ty))
        {
            Proof::Proven
        } else {
            Proof::Unproved("the demanded enum payload subtree is not proven initialized")
        }
    }
}

pub(super) fn verify(verifier: &mut FunctionVerifier<'_>) {
    // Eligibility is type-based, not tied to the producer of a later read.
    // Raw loads, calls and future carriers can recover guarded references
    // without any local enum projection. All DFG value types were validated.
    let mut types: Vec<_> = verifier
        .func
        .dfg
        .values_iter()
        .map(|(id, _)| verifier.func.dfg.value_ty(id))
        .collect();
    let mut seen = FxHashSet::default();
    let mut enumeration = false;
    while let Some(ty) = types.pop() {
        if !seen.insert(ty) {
            continue;
        }
        match ty.resolve_compound(verifier.ctx) {
            Some(CompoundType::Enum(_)) => {
                enumeration = true;
                break;
            }
            Some(CompoundType::Struct(record)) => types.extend(record.fields),
            Some(CompoundType::ObjRef(elem) | CompoundType::Array { elem, .. }) => {
                types.push(elem);
            }
            _ => {}
        }
    }
    if !enumeration {
        return;
    }
    // Only these operands can become symbolic paths in `transfer::index`.
    // Read the validated instructions directly: Standard verification does not
    // require a valid cached DFG user list.
    verifier.enum_index_bindings.clear();
    for &id in verifier.block_to_insts.values().flatten() {
        let inst = verifier.func.dfg.inst(id);
        let is = verifier.ctx.inst_set;
        if let Some(proj) = downcast::<&data::ObjProj>(is, inst) {
            verifier
                .enum_index_bindings
                .extend(proj.values().iter().skip(1));
        } else if let Some(proj) = downcast::<&data::ObjIndex>(is, inst) {
            verifier.enum_index_bindings.insert(*proj.index());
        } else if let Some(insert) = downcast::<&data::InsertValue>(is, inst) {
            verifier.enum_index_bindings.insert(*insert.idx());
        } else if let Some(extract) = downcast::<&data::ExtractValue>(is, inst) {
            verifier.enum_index_bindings.insert(*extract.idx());
        }
    }
    let ctx = &Ctx::new(verifier.ctx);
    let mut entries = solve(verifier, ctx);
    for block in verifier.block_order.clone() {
        let Some(mut state) = entries.remove(&block) else {
            continue;
        };
        for inst in verifier.block_to_insts[&block].clone() {
            let (reason, stop) = match transfer::instruction(verifier, ctx, &mut state, inst) {
                Outcome::Continue(Proof::Unproved(reason)) => (Some(reason), false),
                Outcome::Continue(_) => (None, false),
                Outcome::Stop(reason) => (reason, true),
            };
            if let Some(reason) = reason {
                verifier.emit(Diagnostic::error(
                    DiagnosticCode::InstOperandTypeMismatch,
                    reason,
                    verifier.inst_location(inst),
                ));
            }
            if stop {
                break;
            }
        }
    }
}

fn solve(verifier: &FunctionVerifier<'_>, ctx: &Ctx) -> BTreeMap<BlockId, State> {
    let cfg = &verifier.analysis_cfg;
    let mut entries = BTreeMap::new();
    let mut pending = VecDeque::new();
    let mut queued = BTreeSet::new();
    for &block in &cfg.blocks {
        if cfg.entries.contains(&block) {
            let mut boundary = State::boundary(verifier, ctx);
            // A virtual entry has no predecessor from which a phi can import
            // facts. This is reachable unknown state, distinct from NoFlow.
            phis(verifier, &mut boundary, None, block);
            entries.insert(block, boundary);
            pending.push_back(block);
            queued.insert(block);
        }
    }
    'worklist: while let Some(block) = pending.pop_front() {
        queued.remove(&block);
        let mut state = entries[&block].clone();
        for &inst in &verifier.block_to_insts[&block] {
            if !transfer::instruction(verifier, ctx, &mut state, inst).continues() {
                continue 'worklist;
            }
        }
        let succs = cfg.succs.get(&block).map_or(&[][..], Vec::as_slice);
        let mut state = Some(state);
        for (index, &succ) in succs.iter().enumerate() {
            // The last successor takes the block's exit state instead of a copy.
            let exit = if index + 1 == succs.len() {
                state.take()
            } else {
                state.clone()
            };
            let Some(mut edge) = edge(verifier, ctx, exit.expect("block exit state"), block, succ)
            else {
                continue;
            };
            phis(verifier, &mut edge, Some(block), succ);
            let next = match entries.get(&succ) {
                Some(old) => {
                    let next = old.join(ctx, &edge);
                    if *old == next {
                        continue;
                    }
                    next
                }
                None => edge,
            };
            entries.insert(succ, next);
            if queued.insert(succ) {
                pending.push_back(succ);
            }
        }
    }
    entries
}

fn phis(verifier: &FunctionVerifier<'_>, state: &mut State, pred: Option<BlockId>, block: BlockId) {
    let ctx = verifier.ctx;
    let mut incoming = vec![];
    for &inst in &verifier.block_to_insts[&block] {
        let Some(phi) = downcast::<&control_flow::Phi>(ctx.inst_set, verifier.func.dfg.inst(inst))
        else {
            continue;
        };
        let id = verifier.func.dfg.inst_results(inst)[0];
        let ty = verifier.func.dfg.value_ty(id);
        let source =
            pred.and_then(|pred| phi.args().iter().find(|(_, b)| *b == pred).map(|(v, _)| *v));
        let value = source.map_or_else(|| ValueState::new(ty, false), |v| state.value(verifier, v));
        let fact = verifier
            .objref_ty(ty)
            .map(|elem| state.fact(ctx, &value.references, elem));
        incoming.push((id, source, value, fact));
    }
    let mut observations = vec![];
    let mut value_observations = vec![];
    for &(id, source, _, _) in &incoming {
        if let Some(refs) = source.and_then(|v| state.observations.get(&v)) {
            let mapped = incoming
                .iter()
                .find(|(_, _, _, fact)| {
                    fact.as_ref()
                        .is_some_and(|fact| refs.same_location(&fact.references))
                })
                .map(|(id, ..)| *id);
            observations.push((id, refs.clone(), mapped));
        }
        if let Some(&(value, predicate)) = source.and_then(|v| state.value_observations.get(&v)) {
            let mapped = incoming
                .iter()
                .find(|(_, source, ..)| *source == Some(value))
                .map(|(id, ..)| *id);
            if mapped.is_some() || incoming.iter().all(|(id, ..)| *id != value) {
                value_observations.push((id, (mapped.unwrap_or(value), predicate)));
            }
        }
    }
    // Read and substitute every operand against the predecessor's names, then
    // retire all old bindings before installing any of the new phi bindings.
    let ids: BTreeSet<_> = incoming.iter().map(|(id, ..)| *id).collect();
    let aliases: Vec<_> = incoming
        .iter()
        .filter_map(|(id, _, _, fact)| fact.as_ref().map(|fact| (*id, fact.references.clone())))
        .collect();
    let named = state
        .views
        .iter()
        .map(|(&id, fact)| (id, fact.references.clone()))
        .collect();
    for (_, _, value, fact) in &mut incoming {
        for &old in &ids {
            value.forget_index(ctx, old);
        }
        value.visit_references(ctx, &mut |refs| {
            let mut rewritten = refs.clone();
            rewritten.substitute(&ids, &aliases, &named);
            (rewritten != *refs).then_some(rewritten)
        });
        if let Some(fact) = fact {
            for &old in &ids {
                fact.value.forget_index(ctx, old);
            }
            fact.value.visit_references(ctx, &mut |refs| {
                let mut rewritten = refs.clone();
                rewritten.substitute(&ids, &aliases, &named);
                (rewritten != *refs).then_some(rewritten)
            });
        }
    }
    for (_, refs, _) in &mut observations {
        refs.substitute(&ids, &aliases, &named);
    }
    for &id in &ids {
        state.prepare_binding(verifier, id);
    }
    for (id, _, mut value, fact) in incoming {
        if fact.is_some() {
            value.references.anchors.insert(Anchor {
                value: id,
                path: vec![],
            });
        }
        state.install(id, value, fact);
    }
    for (id, mut refs, mapped) in observations {
        if let Some(mapped) = mapped {
            refs = state.values[&mapped].references.clone();
        }
        state.observations.insert(id, refs);
    }
    state.value_observations.extend(value_observations);
}

fn edge(
    verifier: &FunctionVerifier<'_>,
    ctx: &Ctx,
    mut next: State,
    pred: BlockId,
    succ: BlockId,
) -> Option<State> {
    let inst = verifier
        .func
        .dfg
        .inst(verifier.func.layout.last_inst_of(pred)?);
    let table = downcast::<&control_flow::BrTable>(verifier.ctx.inst_set, inst);
    let branch = downcast::<&control_flow::Br>(verifier.ctx.inst_set, inst);
    let scrutinee = table
        .map(|b| *b.scrutinee())
        .or_else(|| branch.map(|b| *b.cond()));
    let Some(scrutinee) = scrutinee else {
        return Some(next);
    };
    let refs = next.observations.get(&scrutinee).cloned();
    let immutable = next.value_observations.get(&scrutinee).copied();
    let value = if let Some(refs) = &refs {
        let Type::EnumTag(ty) = verifier.func.dfg.value_ty(scrutinee) else {
            unreachable!("object tag observation")
        };
        next.contents(verifier.ctx, refs, Type::Compound(ty))
    } else if let Some((value, _)) = immutable {
        next.value(verifier, value)
    } else {
        return Some(next);
    };
    let Some(CompoundType::Enum(enumeration)) = value.ty.resolve_compound(verifier.ctx) else {
        unreachable!("enum observation")
    };
    let tags: BTreeSet<_> = enumeration
        .variants
        .iter()
        .enumerate()
        .filter_map(|(index, _)| {
            let case_index = immutable
                .and_then(|(_, predicate)| predicate)
                .map_or(index, |variant| usize::from(index as u32 == variant));
            let reaches = if let Some(table) = table {
                let mut explicit = false;
                let mut reaches = false;
                for &(case, dest) in table.table() {
                    if verifier
                        .value_imm(case)
                        .and_then(|n| n.to_nonnegative_usize())
                        == Some(case_index)
                    {
                        explicit = true;
                        reaches |= dest == succ;
                    }
                }
                reaches || !explicit && *table.default() == Some(succ)
            } else if let Some(branch) = branch
                && let Some((_, Some(variant))) = immutable
            {
                (index as u32 == variant && *branch.nz_dest() == succ)
                    || (index as u32 != variant && *branch.z_dest() == succ)
            } else {
                true
            };
            (reaches && value.possible(index as u32)).then_some(index as u32)
        })
        .collect();
    if tags.is_empty() {
        return None;
    }
    let refine = |value: &mut ValueState| {
        value.tags = Some(tags.clone());
        value.tag_initialized = true;
    };
    if let Some(refs) = &refs {
        next.write(ctx, refs, value.ty, true, refine);
    } else if let Some((id, _)) = immutable {
        let mut value = value;
        refine(&mut value);
        next.values.insert(id, value);
    }
    Some(next)
}
