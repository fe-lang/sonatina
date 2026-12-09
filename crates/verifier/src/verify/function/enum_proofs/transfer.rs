use sonatina_ir::{
    InstId, ValueId,
    effects::{AccessKind, AccessLoc},
    inst::{control_flow, data, downcast},
    types::CompoundType,
};

use super::{
    Ctx, FunctionVerifier, Proof,
    imports::{ImportSources, Source},
    objects::{State, ViewFact},
    read,
    value_state::ValueState,
    views::{Index, Root, Step},
};
use crate::verify::function::refs::collect_inst_refs;

fn index(verifier: &FunctionVerifier<'_>, value: ValueId) -> Step {
    Step::Index(
        verifier
            .value_imm(value)
            .and_then(|n| n.to_nonnegative_usize())
            .map_or(Index::Symbol(value), Index::Constant),
    )
}

fn project(
    verifier: &FunctionVerifier<'_>,
    state: &mut State,
    result: ValueId,
    object: ValueId,
    steps: impl IntoIterator<Item = Step>,
) {
    let mut refs = state.reference(verifier, object);
    let ty = verifier
        .objref_ty(verifier.func.dfg.value_ty(object))
        .expect("validated object reference");
    let mut value = state.contents(verifier.ctx, &refs, ty);
    let mut guards = state.guards_hold(verifier.ctx, &refs);
    for step in steps {
        if let Step::Payload(variant, _) = step {
            guards &= value.active(variant);
        }
        value = value.child(verifier.ctx, step);
        refs = refs.project(step);
    }
    let fact = ViewFact {
        references: refs.clone(),
        value,
        guards,
    };
    state.bind(
        verifier,
        result,
        ValueState::reference(verifier.func.dfg.value_ty(result), refs),
        Some(fact),
    );
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Outcome {
    /// The path continues; the final pass reports an unproved obligation.
    Continue(Proof),
    /// NoFlow: no admissible execution reaches the next instruction. `Some`
    /// is a diagnostic for the final pass; `None` a contradicted assumption.
    Stop(Option<&'static str>),
}

impl Outcome {
    pub fn continues(self) -> bool {
        matches!(self, Self::Continue(_))
    }
}

// A strict use of a null object reference, which names no location, has
// no defined continuation. Ending the path keeps the transfer monotone: an
// empty write would leave the pre-write state in a later join.
const UNDEFINED_REFERENCE: &str = "object reference operand is undefined";

pub(super) fn instruction(
    verifier: &FunctionVerifier<'_>,
    ctx: &Ctx,
    state: &mut State,
    id: InstId,
) -> Outcome {
    let inst = verifier.func.dfg.inst(id);
    let is = ctx.inst_set;
    let results = verifier.func.dfg.inst_results(id);
    let result = results.first().copied();
    let mut proof = Proof::NoLocalEnumObligation;
    if downcast::<&control_flow::Phi>(is, inst).is_some() {
        // Phis were simultaneously substituted on the predecessor edge.
    } else if let Some(alloc) = downcast::<&data::ObjAlloc>(is, inst) {
        let result = result.expect("validated allocation result");
        let refs = state.allocate(ctx, result, *alloc.ty());
        state.bind(
            verifier,
            result,
            ValueState::reference(verifier.func.dfg.value_ty(result), refs),
            None,
        );
    } else if let Some(proj) = downcast::<&data::EnumProj>(is, inst) {
        project(
            verifier,
            state,
            result.unwrap(),
            *proj.object(),
            [Step::Payload(
                proj.variant().index(),
                verifier
                    .value_imm(*proj.field())
                    .unwrap()
                    .to_nonnegative_usize()
                    .unwrap(),
            )],
        );
    } else if let Some(proj) = downcast::<&data::ObjProj>(is, inst) {
        project(
            verifier,
            state,
            result.unwrap(),
            proj.values()[0],
            proj.values()[1..].iter().map(|&v| index(verifier, v)),
        );
    } else if let Some(proj) = downcast::<&data::ObjIndex>(is, inst) {
        project(
            verifier,
            state,
            result.unwrap(),
            *proj.object(),
            [index(verifier, *proj.index())],
        );
    } else if let Some(load) = downcast::<&data::ObjLoad>(is, inst) {
        let result = result.unwrap();
        let ty = verifier.func.dfg.value_ty(result);
        let refs = state.reference(verifier, *load.object());
        if refs.undefined {
            return Outcome::Stop(Some(UNDEFINED_REFERENCE));
        }
        proof = read(state, ctx, &refs, ty, false);
        let mut value = state.contents(ctx, &refs, ty).read(ctx);
        if !matches!(
            ty.resolve_compound(ctx),
            Some(CompoundType::Struct(_) | CompoundType::Array { .. } | CompoundType::Enum(_))
        ) {
            // Scalar SSA definedness is outside the enum contract. The load's
            // guarded read was checked above; aggregate copies retain their
            // source subtree facts, including unwritten nested enum payloads.
            value.complete = true;
        }
        state.bind(verifier, result, value, None);
    } else if let Some(tag) = downcast::<&data::EnumGetTag>(is, inst) {
        let result = result.unwrap();
        let ty = verifier
            .objref_ty(verifier.func.dfg.value_ty(*tag.object()))
            .unwrap();
        let refs = state.reference(verifier, *tag.object());
        if refs.undefined {
            return Outcome::Stop(Some(UNDEFINED_REFERENCE));
        }
        proof = read(state, ctx, &refs, ty, true);
        state.bind(
            verifier,
            result,
            ValueState::new(verifier.func.dfg.value_ty(result), true),
            None,
        );
        state.observations.insert(result, refs);
    } else if let Some(assertion) = downcast::<&data::EnumAssertVariantRef>(is, inst) {
        let refs = state.reference(verifier, *assertion.object());
        let ty = verifier
            .objref_ty(verifier.func.dfg.value_ty(*assertion.object()))
            .unwrap();
        if refs.undefined
            || !state
                .contents(ctx, &refs, ty)
                .possible(assertion.variant().index())
        {
            return Outcome::Stop(None);
        }
        state.write(ctx, &refs, ty, true, |value| {
            value.assert_variant(ctx, assertion.variant().index())
        });
        let mut refs = refs;
        refs.asserted = Some(assertion.variant().index());
        state.bind(
            verifier,
            result.unwrap(),
            ValueState::reference(verifier.func.dfg.value_ty(result.unwrap()), refs),
            None,
        );
    } else if let Some(store) = downcast::<&data::ObjStore>(is, inst) {
        let refs = state.reference(verifier, *store.object());
        if refs.undefined {
            return Outcome::Stop(Some(UNDEFINED_REFERENCE));
        }
        let value = state.value(verifier, *store.value());
        state.write(ctx, &refs, value.ty, false, |target| {
            *target = value.clone()
        });
    } else if let Some(tag) = downcast::<&data::EnumSetTag>(is, inst) {
        let refs = state.reference(verifier, *tag.object());
        if refs.undefined {
            return Outcome::Stop(Some(UNDEFINED_REFERENCE));
        }
        let ty = verifier
            .objref_ty(verifier.func.dfg.value_ty(*tag.object()))
            .unwrap();
        state.write(ctx, &refs, ty, false, |value| {
            value.set_tag(ctx, tag.variant().index())
        });
    } else if let Some(write) = downcast::<&data::EnumWriteVariant>(is, inst) {
        let refs = state.reference(verifier, *write.object());
        if refs.undefined {
            return Outcome::Stop(Some(UNDEFINED_REFERENCE));
        }
        let ty = verifier
            .objref_ty(verifier.func.dfg.value_ty(*write.object()))
            .unwrap();
        let fields: Vec<_> = write
            .values()
            .iter()
            .map(|&v| state.value(verifier, v))
            .collect();
        state.write(ctx, &refs, ty, false, |value| {
            value.refine(write.variant().index());
            for (i, field) in fields.iter().enumerate() {
                value.update(
                    ctx,
                    &[Step::Payload(write.variant().index(), i)],
                    true,
                    &|target| *target = field.clone(),
                );
            }
        });
    } else if let Some(make) = downcast::<&data::EnumMake>(is, inst) {
        let mut value = ValueState::new(*make.ty(), false);
        value.refine(make.variant().index());
        for (i, &field) in make.values().iter().enumerate() {
            value.insert_child(
                Step::Payload(make.variant().index(), i),
                state.value(verifier, field),
            );
        }
        state.bind(verifier, result.unwrap(), value, None);
    } else if let Some(extract) = downcast::<&data::EnumExtract>(is, inst) {
        let value = state.value(verifier, *extract.value());
        let field = value.child(
            ctx,
            Step::Payload(
                extract.variant().index(),
                verifier
                    .value_imm(*extract.field())
                    .unwrap()
                    .to_nonnegative_usize()
                    .unwrap(),
            ),
        );
        proof = if !value.active(extract.variant().index()) {
            Proof::Unproved("enum.extract requires a proven active variant at the use site")
        } else if !field.readable(ctx) {
            Proof::Unproved("enum.extract requires an initialized payload subtree")
        } else {
            Proof::Proven
        };
        state.bind(verifier, result.unwrap(), field.read(ctx), None);
    } else if let Some(tag) = downcast::<&data::EnumTag>(is, inst) {
        let result = result.unwrap();
        state.bind(
            verifier,
            result,
            ValueState::new(verifier.func.dfg.value_ty(result), true),
            None,
        );
        state
            .value_observations
            .insert(result, (*tag.value(), None));
    } else if let Some(test) = downcast::<&data::EnumIsVariant>(is, inst) {
        let result = result.unwrap();
        state.bind(
            verifier,
            result,
            ValueState::new(verifier.func.dfg.value_ty(result), true),
            None,
        );
        state
            .value_observations
            .insert(result, (*test.value(), Some(test.variant().index())));
    } else if let Some(assertion) = downcast::<&data::EnumAssertVariant>(is, inst) {
        let mut value = state.value(verifier, *assertion.value());
        if !value.possible(assertion.variant().index()) {
            return Outcome::Stop(None);
        }
        value.assert_variant(ctx, assertion.variant().index());
        state.values.insert(*assertion.value(), value);
    } else if let Some(make) = downcast::<&data::AggMake>(is, inst) {
        // Every field is written.
        let mut value = ValueState::new(*make.ty(), true);
        for (index, &field) in make.values().iter().enumerate() {
            let field = state.value(verifier, field);
            value.update(
                ctx,
                &[Step::Index(Index::Constant(index))],
                true,
                &|target| *target = field.clone(),
            );
        }
        state.bind(verifier, result.unwrap(), value, None);
    } else if let Some(insert) = downcast::<&data::InsertValue>(is, inst) {
        let mut value = state.value(verifier, *insert.dest());
        let field = state.value(verifier, *insert.value());
        value.update(ctx, &[index(verifier, *insert.idx())], true, &|target| {
            *target = field.clone()
        });
        state.bind(verifier, result.unwrap(), value, None);
    } else if let Some(extract) = downcast::<&data::ExtractValue>(is, inst) {
        let value = state
            .value(verifier, *extract.dest())
            .child(ctx, index(verifier, *extract.idx()))
            .read(ctx);
        state.bind(verifier, result.unwrap(), value, None);
    } else if let Some(mat) = downcast::<&data::ObjMaterializeStack>(is, inst) {
        let refs = state.reference(verifier, *mat.object());
        if refs.undefined {
            return Outcome::Stop(Some(UNDEFINED_REFERENCE));
        }
        state.expose(ctx, &refs);
        state.bind(
            verifier,
            result.unwrap(),
            ValueState::new(verifier.func.dfg.value_ty(result.unwrap()), true),
            None,
        );
    } else if downcast::<&data::ObjFromPtr>(is, inst).is_some() {
        // Like a reference loaded from memory, a view of the memory at a
        // pointer reaches an object outside this function or an exposed one.
        // Only the payloads of local objects keep their guards: a payload of
        // an object outside the function's control is imported memory to the
        // view, as it is to a callee viewing the same pointer.
        let result = result.unwrap();
        let sources = ImportSources::new(ctx, state, &state.exposed, std::iter::empty());
        let root = Root::Imported(result);
        let mut value =
            Source::RawLoad(&sources).value(ctx, root, verifier.func.dfg.value_ty(result));
        value.references.views = std::mem::take(&mut value.references.views)
            .into_iter()
            .map(|mut view| {
                view.guards.retain(|guard| guard.place.root.is_local());
                view
            })
            .collect();
        state.bind(verifier, result, value, None);
        state.exposed.insert(root);
        state.close_exposure(ctx);
    } else {
        let call = downcast::<&control_flow::Call>(is, inst);
        let raw_load = downcast::<&data::Mload>(is, inst).is_some_and(|load| {
            matches!(
                load.ty().resolve_compound(ctx),
                Some(
                    CompoundType::ObjRef(_)
                        | CompoundType::Struct(_)
                        | CompoundType::Array { .. }
                        | CompoundType::Enum(_)
                )
            )
        });
        let clobber = call.is_some() || raw_write(verifier, id);
        let publish = call.is_some()
            || downcast::<&control_flow::Return>(is, inst).is_some()
            || inst.declared_effect_hint().has_write_effect();
        let nocapture: Vec<_> = call.map_or_else(Vec::new, |call| {
            ctx.func_sig(*call.callee(), |sig| sig.nocapture_args().collect())
        });
        let nocapture = nocapture.as_slice();
        let mut lent = vec![];
        if publish {
            // A call's operands are its arguments, in order.
            for (index, value) in collect_inst_refs(inst).values.into_iter().enumerate() {
                let captured = state.value(verifier, value).captured(ctx);
                if nocapture.contains(&index) {
                    lent.push(captured);
                } else {
                    state.expose(ctx, &captured);
                }
            }
        }
        // A call lends its `nocapture` arguments: they are exposed during it,
        // but no reference to them outlives it, in an object or a result.
        let mut kept = (!lent.is_empty()).then(|| state.exposed.clone());
        for refs in &lent {
            state.expose(ctx, refs);
        }
        kept = kept.filter(|kept| *kept != state.exposed);
        // Snapshot capabilities before mutation. Both raw writes and calls can
        // replace reference cells with aliases derived from accessible roots.
        let args = |lent: bool| {
            call.into_iter()
                .flat_map(|call| call.args().iter().enumerate())
                .filter(move |(index, _)| lent || !nocapture.contains(index))
                .map(|(_, &arg)| state.value(verifier, arg))
        };
        let sources = (clobber || raw_load)
            .then(|| ImportSources::new(ctx, state, &state.exposed, args(true)));
        let kept_sources = kept
            .as_ref()
            .map(|kept| ImportSources::new(ctx, state, kept, args(false)));
        if clobber {
            state.havoc(
                ctx,
                sources.as_ref().unwrap(),
                kept.as_ref().zip(kept_sources.as_ref()),
            );
        }
        if let Some(kept) = kept {
            state.exposed = kept;
            state.close_exposure(ctx);
        }
        // A callee is trusted to write the objects it is passed, so an
        // unwritten field can be passed to an initializing helper. An argument
        // names its object on every path, so the write goes through it: to the
        // argument's view, and to an object only where it names no other.
        // Nothing writes through a `readonly` argument.
        if let Some(call) = call {
            for (index, &arg) in call.args().iter().enumerate() {
                if let Some(ty) = verifier.objref_ty(verifier.func.dfg.value_ty(arg))
                    && !ctx.func_sig(*call.callee(), |sig| sig.is_readonly_arg(index))
                {
                    let refs = state.reference(verifier, arg);
                    state.write(ctx, &refs, ty, true, ValueState::mark_written);
                }
            }
        }
        let source = match sources.as_ref() {
            Some(sources) if call.is_some() => {
                Source::Call(kept_sources.as_ref().unwrap_or(sources))
            }
            Some(sources) if raw_load => Source::RawLoad(sources),
            _ => Source::Unsupported,
        };
        for &result in results {
            let root = Root::Imported(result);
            let value = source.value(ctx, root, verifier.func.dfg.value_ty(result));
            let imported =
                !matches!(source, Source::Unsupported) && !value.captured(ctx).views.is_empty();
            state.bind(verifier, result, value, None);
            if imported {
                // The external alternative is accessible, but computing the
                // result does not publish any unrelated local allocation.
                state.exposed.insert(root);
                state.close_exposure(ctx);
            }
        }
    }
    Outcome::Continue(proof)
}

fn raw_write(verifier: &FunctionVerifier<'_>, id: InstId) -> bool {
    let separate = |addr, bytes| {
        bytes == 0
            || verifier
                .func
                .dfg
                .value_inst(addr)
                .and_then(|id| {
                    downcast::<&data::Alloca>(verifier.ctx.inst_set, verifier.func.dfg.inst(id))
                })
                .and_then(|alloc| verifier.type_size(*alloc.ty()))
                .is_some_and(|size| bytes <= size)
    };
    let inst = verifier.func.dfg.inst(id);
    if let Some(store) = downcast::<&data::Mstore>(verifier.ctx.inst_set, inst) {
        return !verifier
            .type_size(*store.ty())
            .is_some_and(|bytes| separate(*store.addr(), bytes));
    }
    inst.declared_effect_hint().has_write_effect()
        && verifier.func.dfg.effects(id).accesses.iter().any(|access| {
            if access.kind != AccessKind::Write
                || access.space != verifier.ctx.address_spaces().default_space()
            {
                return false;
            }
            let range = match &access.loc {
                AccessLoc::LinearExact { addr, bytes, .. } => Some((*addr, *bytes as usize)),
                AccessLoc::LinearRange { addr, len } => verifier
                    .value_imm(*len)
                    .and_then(|len| len.to_nonnegative_usize())
                    .map(|len| (*addr, len)),
                _ => None,
            };
            !range.is_some_and(|(addr, bytes)| separate(addr, bytes))
        })
}
