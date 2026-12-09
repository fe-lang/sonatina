use std::collections::BTreeSet;

use super::{Ctx, FunctionVerifier, imports::Source, objects::State, solve, transfer};
use crate::VerifierConfig;
use sonatina_ir::{
    Type, ValueId,
    inst::{data, downcast},
    types::CompoundType,
};
use sonatina_parser::parse_module;

use super::{
    value_state::ValueState,
    view_index::ViewIndex,
    views::{Anchor, Guard, Index, Place, References, Root, Step, View},
};

#[test]
fn value_joins_obey_lattice_laws_and_tag_transfers_are_monotone() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"
type @E = enum { #None, #Some(i256) };
func private %entry(v0.@E) {
block0:
 return;
}
"#,
    )
    .unwrap();
    let ctx = &Ctx::new(&parsed.module.ctx);
    let ty = ctx.func_sig(parsed.module.funcs()[0], |sig| sig.args()[0]);
    let mut cases = vec![ValueState::new(ty, false), ValueState::new(ty, true)];
    for initialized in [false, true] {
        for tag in [0, 1] {
            let mut value = ValueState::new(ty, initialized);
            value.set_tag(ctx, tag);
            cases.push(value.clone());
            value.insert_child(
                Step::Payload(1, 0),
                ValueState::new(Type::I256, initialized),
            );
            cases.push(value);
        }
    }
    // Compare observables under possible variants, plus physical containment.
    let equivalent = |a: &ValueState, b: &ValueState| {
        assert_eq!(a.tags, b.tags);
        assert_eq!(a.tag_initialized, b.tag_initialized);
        assert_eq!(a.readable(ctx), b.readable(ctx));
        for tag in [0, 1] {
            assert_eq!(a.active(tag), b.active(tag));
            if a.possible(tag) && tag == 1 {
                assert_eq!(
                    a.child(ctx, Step::Payload(tag, 0)).readable(ctx),
                    b.child(ctx, Step::Payload(tag, 0)).readable(ctx)
                );
            }
        }
        assert_eq!(a.captured(ctx), b.captured(ctx));
    };
    for a in &cases {
        equivalent(a, &a.join(ctx, a));
        for b in &cases {
            let joined = a.join(ctx, b);
            equivalent(&joined, &b.join(ctx, a));
            for c in &cases {
                equivalent(&joined.join(ctx, c), &a.join(ctx, &b.join(ctx, c)));
            }
            for tag in [0, 1] {
                let mut after_a = a.clone();
                after_a.set_tag(ctx, tag);
                let mut after_join = joined.clone();
                after_join.set_tag(ctx, tag);
                equivalent(&after_join, &after_a.join(ctx, &after_join));
            }
        }
    }
}

// Joins of reference-holding values, compared by what reads observe at every
// cell rather than by which cells a value stores. A join must also be an upper
// bound of each side under every observation a transfer makes.
#[test]
fn reference_joins_obey_lattice_laws_by_meaning() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"
type @Pair = { objref<i256>, i256 };
type @Outer = enum { #None, #Some(@Pair) };
type @List = enum { #None, #Some([objref<i256>; 2]) };
type @Nest = enum { #None, #Some(@Outer) };
func private %entry(v0.@Outer, v1.@List, v2.objref<i256>, v3.@Nest) {
block0:
 return;
}
"#,
    )
    .unwrap();
    let ctx = &Ctx::new(&parsed.module.ctx);
    let [outer, list, reference, nest] = ctx.func_sig(parsed.module.funcs()[0], |sig| {
        [0, 1, 2, 3].map(|i| sig.args()[i])
    });
    let Type::Compound(reference_ref) = reference else {
        unreachable!()
    };
    let some = Step::Payload(1, 0);
    let cell = |index| Step::Index(Index::Constant(index));
    let recent = |id| References::root(Root::Recent(ValueId::from_u32(id)));
    let anchored = {
        let mut refs = recent(2);
        refs.cache = Some(ValueId::from_u32(20));
        refs.anchors.insert(Anchor {
            value: ValueId::from_u32(21),
            path: vec![],
        });
        refs
    };
    // As `agg.make` builds it, with every field written.
    let made = |ty: Type, fields: &[ValueState]| {
        let mut value = ValueState::new(ty, true);
        for (index, field) in fields.iter().enumerate() {
            value.update(ctx, &[cell(index)], true, &|target| *target = field.clone());
        }
        value
    };
    // As `enum.make` builds it.
    let variant = |ty: Type, tag: u32, payload: Option<ValueState>| {
        let mut value = ValueState::new(ty, false);
        value.refine(tag);
        if let Some(payload) = payload {
            value.insert_child(Step::Payload(tag, 0), payload);
        }
        value
    };
    let with = |value: &ValueState, change: &dyn Fn(&mut ValueState)| {
        let mut value = value.clone();
        change(&mut value);
        value
    };
    let pair_ty = ValueState::new(outer, false).child_ty(ctx, some);
    let array_ty = ValueState::new(list, false).child_ty(ctx, some);
    let pair = |field: ValueState| made(pair_ty, &[field, ValueState::new(Type::I256, true)]);
    let array = |element: ValueState| made(array_ty, &[element.clone(), element]);
    let written = |refs| ValueState::reference(reference, refs);
    let unwritten = ValueState::new(reference, false);
    let common = |ty: Type| {
        let zero = ValueState::zero(ty);
        let fresh = ValueState::new(ty, false);
        vec![
            zero.clone(),
            fresh.clone(),
            ValueState::new(ty, true),
            variant(ty, 0, None),
            with(&zero, &|value| value.refine(0)),
            with(&zero, &|value| value.set_tag(ctx, 1)),
            with(&zero, &|value| value.forget(ctx)),
            with(&fresh, &|value| value.assert_variant(ctx, 1)),
        ]
    };
    let mut outers = common(outer);
    // A null reference, an unwritten one before and after an assertion
    // certifies it readable, and one of unresolved provenance, as a load of an
    // unwritten one reads.
    for field in [
        written(recent(0)),
        written(anchored.clone()),
        written(References::undefined()),
        unwritten.clone(),
        with(&unwritten, &|value| value.complete = true),
        written(References::unknown()),
    ] {
        let value = variant(outer, 1, Some(pair(field)));
        outers.push(with(&value, &|value| value.set_tag(ctx, 0)));
        outers.push(value);
    }
    // `enum.make` of an unwritten pair, before and after an assertion.
    let made_unwritten = variant(outer, 1, Some(ValueState::new(pair_ty, false)));
    outers.push(with(&made_unwritten, &|value| value.assert_variant(ctx, 1)));
    outers.push(made_unwritten);
    // A store through a view of `#Some`'s field after `set_tag #None` writes
    // a payload no path holds, which claims no write.
    let stray = with(&variant(outer, 0, None), &|value| {
        value.update(ctx, &[some, cell(0)], true, &|target| {
            *target = written(recent(0))
        })
    });
    assert_eq!(
        with(&stray, &|value| value.narrow(BTreeSet::from([0]))),
        stray
    );
    outers.push(stray);
    let mut lists = common(list);
    let mut imported = ValueState::new(array_ty, true);
    imported.insert_child(
        Step::Index(Index::Unknown),
        ValueState::reference(
            reference,
            References::root(Root::IncomingNested(ValueId::from_u32(9), reference_ref)),
        ),
    );
    lists.push(variant(list, 1, Some(imported.clone())));
    // An argument, as `State::boundary` imports it, and refined to `#None`.
    let argument = with(&ValueState::new(list, true), &|value| {
        value.insert_child(some, imported.clone())
    });
    lists.push(with(&argument, &|value| value.refine(0)));
    lists.push(argument);
    for element in [written(recent(0)), written(anchored), unwritten.clone()] {
        let value = variant(list, 1, Some(array(element)));
        lists.push(with(&value, &|value| value.set_tag(ctx, 0)));
        lists.push(value);
    }
    let mut partial = ValueState::new(array_ty, false);
    partial.insert_child(cell(0), written(recent(1)));
    lists.push(variant(list, 1, Some(partial)));
    // A payload with its own payload, which only some paths write.
    let mut nests = common(nest);
    for payload in [
        variant(outer, 0, None),
        variant(outer, 1, Some(pair(written(recent(0))))),
        variant(outer, 1, Some(pair(unwritten))),
    ] {
        let value = variant(nest, 1, Some(payload));
        nests.push(with(&value, &|value| value.set_tag(ctx, 0)));
        nests.push(value);
    }

    // Each transfer that changes an enum in place takes a join to an upper
    // bound of what it takes either side to. An observation or assumption of a
    // variant leaves an object a reference only may name in its own variants.
    let transfers: [&dyn Fn(&mut ValueState); 8] = [
        &|value| value.assert_variant(ctx, 1),
        &|value| value.narrow(BTreeSet::from([0])),
        &|value| value.narrow(BTreeSet::from([1])),
        &|value| value.set_tag(ctx, 0),
        &|value| value.set_tag(ctx, 1),
        &|value| value.forget(ctx),
        &|value| {
            let source = Source::Unsupported.value(ctx, Root::External, value.ty);
            value.havoc(ctx, &source)
        },
        &|value| value.mark_written(),
    ];
    for cases in [outers, lists, nests] {
        for a in &cases {
            assert!(canonical(a), "{a:?}");
            assert_eq!(meaning(ctx, &a.join(ctx, a)), meaning(ctx, a), "{a:?}");
            for b in &cases {
                let joined = a.join(ctx, b);
                assert!(canonical(&joined), "{a:?}\n{b:?}");
                assert!(below(ctx, a, &joined), "{a:?}\n{b:?}");
                for (i, transfer) in transfers.iter().enumerate() {
                    let after = with(a, transfer);
                    assert!(canonical(&after), "{i}: {a:?}");
                    assert!(
                        below(ctx, &after, &with(&joined, transfer)),
                        "{i}: {a:?}\n{b:?}"
                    );
                }
                assert_eq!(
                    meaning(ctx, &joined),
                    meaning(ctx, &b.join(ctx, a)),
                    "{a:?}\n{b:?}"
                );
                for c in &cases {
                    assert_eq!(
                        meaning(ctx, &joined.join(ctx, c)),
                        meaning(ctx, &a.join(ctx, &b.join(ctx, c))),
                        "{a:?}\n{b:?}\n{c:?}"
                    );
                }
            }
        }
    }
}

/// A cell by path, with the facts a read of it observes, and whether each
/// enum on the path can be in the variant the path selects. A scalar load,
/// `enum.extract` and `extract_value` of a loaded aggregate yield a cell as
/// `read` does; a call captures what `captured` collects.
#[derive(Debug, PartialEq)]
struct Cell {
    path: Vec<Step>,
    possible: bool,
    complete: bool,
    tag_initialized: bool,
    tags: Option<BTreeSet<u32>>,
    readable: bool,
    written: bool,
    captured: References,
    references: Option<References>,
    read: Option<References>,
}

fn meaning(ctx: &Ctx, value: &ValueState) -> Vec<Cell> {
    let mut cells = vec![];
    let mut pending = vec![(vec![], true, value.clone())];
    while let Some((path, possible, node)) = pending.pop() {
        let steps: Vec<_> = match node.ty.resolve_compound(ctx) {
            Some(CompoundType::Struct(record)) => (0..record.fields.len())
                .map(|i| Step::Index(Index::Constant(i)))
                .collect(),
            Some(CompoundType::Array { len, .. }) => (0..len)
                .map(|i| Step::Index(Index::Constant(i)))
                .chain([
                    Step::Index(Index::Unknown),
                    Step::Index(Index::Symbol(ValueId::from_u32(30))),
                ])
                .collect(),
            Some(CompoundType::Enum(enumeration)) => enumeration
                .variants
                .iter()
                .enumerate()
                .flat_map(|(v, variant)| {
                    (0..variant.fields.len()).map(move |i| Step::Payload(v as u32, i))
                })
                .collect(),
            _ => vec![],
        };
        for step in steps {
            let mut path = path.clone();
            path.push(step);
            let possible = possible
                && match step {
                    Step::Payload(variant, _) => node.possible(variant),
                    Step::Index(_) => true,
                };
            pending.push((path, possible, node.child(ctx, step)));
        }
        let reference = node.ty.is_obj_ref(ctx);
        cells.push(Cell {
            possible,
            complete: node.complete,
            tag_initialized: node.tag_initialized,
            tags: node.tags.clone(),
            readable: node.readable(ctx),
            written: node.written,
            captured: node.captured(ctx),
            references: reference.then(|| node.references.clone()),
            read: reference.then(|| node.clone().read(ctx).references.clone()),
            path,
        });
    }
    cells
}

/// The reference alternatives of every stored cell, which calls collect from
/// exposed values.
fn stored(ctx: &Ctx, value: &ValueState) -> BTreeSet<View> {
    let mut views = BTreeSet::new();
    let mut pending = vec![value.clone()];
    while let Some(node) = pending.pop() {
        if node.ty.is_obj_ref(ctx) {
            views.extend(node.references.views.iter().cloned());
        }
        pending.extend(node.children.values().cloned());
    }
    views
}

// Whether `b` represents every state `a` does, as each transfer observes them:
// alternatives, captures and possible tags only grow, while initialization,
// writes, readability and equalities only shrink. A null reference is the
// bottom. Below a variant `a` cannot be in, only the retained reference
// alternatives remain to observe.
fn alternatives_below(a: &References, b: &References) -> bool {
    a.undefined || !b.undefined && a.views.is_subset(&b.views) && (!a.unknown || b.unknown)
}

fn references_below(a: &References, b: &References) -> bool {
    alternatives_below(a, b)
        && (a.undefined
            || b.cache.is_none_or(|cache| a.cache == Some(cache))
                && b.anchors.is_subset(&a.anchors)
                && b.asserted.is_none_or(|variant| a.asserted == Some(variant)))
}

fn below(ctx: &Ctx, a: &ValueState, b: &ValueState) -> bool {
    stored(ctx, a).is_subset(&stored(ctx, b))
        && meaning(ctx, a)
            .into_iter()
            .zip(meaning(ctx, b))
            .all(|(a, b)| {
                a.path == b.path
                    && alternatives_below(&a.captured, &b.captured)
                    && a.references
                        .as_ref()
                        .zip(b.references.as_ref())
                        .is_none_or(|(a, b)| alternatives_below(a, b))
                    && (!a.possible
                        || (a.complete || !b.complete)
                            && (a.tag_initialized || !b.tag_initialized)
                            && b.tags.is_none_or(|b_tags| {
                                a.tags.is_some_and(|tags| tags.is_subset(&b_tags))
                            })
                            && (a.readable || !b.readable)
                            && (a.written || !b.written)
                            && a.references
                                .zip(b.references)
                                .is_none_or(|(a, b)| references_below(&a, &b))
                            && a.read
                                .zip(b.read)
                                .is_none_or(|(a, b)| references_below(&a, &b)))
            })
}

/// Whether no stored payload of a variant the tag rules out, or a cell below
/// it, claims a write.
fn canonical(value: &ValueState) -> bool {
    let mut pending = vec![(value.clone(), true)];
    while let Some((node, held)) = pending.pop() {
        if !held && node.written {
            return false;
        }
        for (&step, child) in &node.children {
            let held = held && !matches!(step, Step::Payload(v, _) if !node.possible(v));
            pending.push((child.clone(), held));
        }
    }
    true
}

#[test]
fn may_targets_do_not_establish_view_equality() {
    let a = References::root(Root::Recent(ValueId::from_u32(1)));
    let b = References::root(Root::Recent(ValueId::from_u32(2)));
    let ambiguous = a.join(&b);
    assert!(a.same_location(&a));
    assert!(!ambiguous.same_location(&ambiguous));
    let summary = References::root(Root::Summary(ValueId::from_u32(1)));
    assert!(!summary.same_location(&summary));
    let unknown = a.project(Step::Index(Index::Unknown));
    assert!(!unknown.same_location(&unknown));
}

#[test]
fn worklist_order_does_not_change_the_solution() {
    for source in [
        include_str!("../../../../tests/fixtures/enum_contract/phi-unwritten-scalar.sntn"),
        include_str!("../../../../tests/fixtures/enum_contract/private-container.sntn"),
        include_str!("../../../../tests/fixtures/enum_contract/assertion-revisit.sntn"),
        include_str!("../../../../tests/fixtures/enum_contract/undefined-merge-strict-write.sntn"),
        include_str!("../../../../tests/fixtures/enum_contract/undefined-merge-guarded-view.sntn"),
        include_str!("../../../../tests/fixtures/enum_contract/nested-enum-phi-chain.sntn"),
        include_str!("../../../../tests/fixtures/enum_contract/nested-enum-tuple-phi-chain.sntn"),
        include_str!("../../../../tests/fixtures/enum_contract/zero-payload-merge-three.sntn"),
        include_str!("../../../../tests/fixtures/enum_contract/zero-payload-merge-left.sntn"),
        include_str!("../../../../tests/fixtures/enum_contract/zero-payload-merge-right.sntn"),
        include_str!(
            "../../../../tests/fixtures/enum_contract/imported-array-payload-merge-left.sntn"
        ),
        include_str!(
            "../../../../tests/fixtures/enum_contract/imported-array-payload-merge-right.sntn"
        ),
        include_str!("../../../../tests/fixtures/enum_contract/zero-field-merge-left.sntn"),
        include_str!("../../../../tests/fixtures/enum_contract/zero-field-merge-right.sntn"),
        include_str!("../../../../tests/fixtures/enum_contract/agg-make-array-phi.sntn"),
        include_str!(
            "../../../../tests/fixtures/enum_contract/asserted-unwritten-payload-call-left.sntn"
        ),
        include_str!(
            "../../../../tests/fixtures/enum_contract/asserted-unwritten-payload-call-right.sntn"
        ),
        include_str!("../../../../tests/fixtures/enum_contract/unwritten-holder-load-left.sntn"),
        include_str!("../../../../tests/fixtures/enum_contract/unwritten-holder-load-right.sntn"),
        include_str!(
            "../../../../tests/fixtures/enum_contract/partly-exposed-holder-call-left.sntn"
        ),
        include_str!(
            "../../../../tests/fixtures/enum_contract/partly-exposed-holder-call-right.sntn"
        ),
        r#"
target = "evm-ethereum-osaka"
type @E = enum { #None, #Some(i256) };
func private %entry(v100.i1) -> i256 {
block0:
 br v100 block1 block2;
block1:
 v0.objref<@E> = obj.alloc @E;
 enum.write_variant v0 #Some (17.i256);
 jump block3;
block2:
 v1.objref<@E> = obj.alloc @E;
 enum.write_variant v1 #Some (31.i256);
 jump block3;
block3:
 v2.objref<@E> = phi (v0 block1) (v1 block2);
 v3.objref<i256> = enum.proj v2 #Some 0.i8;
 v4.i256 = obj.load v3;
 return v4;
}
"#,
    ] {
        let parsed = parse_module(source).unwrap();
        let cfg = VerifierConfig::default();
        for func in parsed.module.funcs() {
            parsed.module.func_store.view(func, |body| {
                let ctx = &Ctx::new(&parsed.module.ctx);
                let mut verifier = FunctionVerifier::new(ctx, func, body, &cfg, None);
                verifier.run();
                let forward = solve(&verifier, ctx);
                verifier.analysis_cfg.blocks.reverse();
                for successors in verifier.analysis_cfg.succs.values_mut() {
                    successors.reverse();
                }
                assert_eq!(forward, solve(&verifier, ctx), "{source}");
            });
        }
    }
}

#[test]
fn sparse_array_joins_and_writes_are_monotone() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"
func private %entry(v0.[i256; 3]) {
block0:
 return;
}
"#,
    )
    .unwrap();
    let ctx = &Ctx::new(&parsed.module.ctx);
    let ty = ctx.func_sig(parsed.module.funcs()[0], |sig| sig.args()[0]);
    let steps = [
        Step::Index(Index::Constant(0)),
        Step::Index(Index::Constant(1)),
        Step::Index(Index::Symbol(ValueId::from_u32(10))),
        Step::Index(Index::Unknown),
    ];
    let mut cases = vec![];
    for initialized in [false, true] {
        let value = ValueState::new(ty, initialized);
        cases.push(value.clone());
        for &step in &steps {
            for write_initialized in [false, true] {
                let mut value = value.clone();
                value.update(ctx, &[step], step != Step::Index(Index::Unknown), &|v| {
                    *v = ValueState::new(Type::I256, write_initialized)
                });
                cases.push(value);
            }
        }
    }
    let equivalent = |a: &ValueState, b: &ValueState| {
        assert_eq!(a.readable(ctx), b.readable(ctx), "{a:?}\n{b:?}");
        for step in steps.into_iter().chain([Step::Index(Index::Constant(2))]) {
            assert_eq!(
                a.child(ctx, step).readable(ctx),
                b.child(ctx, step).readable(ctx),
                "{step:?}: {a:?}\n{b:?}"
            );
        }
    };
    for a in &cases {
        equivalent(a, &a.join(ctx, a));
        for b in &cases {
            let joined = a.join(ctx, b);
            equivalent(&joined, &b.join(ctx, a));
            for c in &cases {
                equivalent(&joined.join(ctx, c), &a.join(ctx, &b.join(ctx, c)));
            }
            for &step in &steps {
                let mut after_a = a.clone();
                let mut after_join = joined.clone();
                let write = |value: &mut ValueState| *value = ValueState::new(Type::I256, true);
                after_a.update(ctx, &[step], step != Step::Index(Index::Unknown), &write);
                after_join.update(ctx, &[step], step != Step::Index(Index::Unknown), &write);
                equivalent(&after_join, &after_join.join(ctx, &after_a));
            }
        }
    }
}

#[test]
fn assertion_reachability_is_monotone() {
    for variant in ["#None", "#Some"] {
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
type @E = enum {{ #None, #Some(i256) }};
func private %entry(v0.@E, v1.objref<@E>) {{
block0:
 enum.assert_variant v0 {variant};
 v2.objref<@E> = enum.assert_variant_ref v1 {variant};
 return;
}}
"#
        );
        let parsed = parse_module(&source).unwrap();
        let ctx = &Ctx::new(&parsed.module.ctx);
        let cfg = VerifierConfig::default();
        let func = parsed.module.funcs()[0];
        parsed.module.func_store.view(func, |body| {
            let mut verifier = FunctionVerifier::new(ctx, func, body, &cfg, None);
            verifier.run();
            let ty = body.dfg.value_ty(body.arg_values[0]);
            let states: Vec<_> = [false, true]
                .into_iter()
                .flat_map(|complete| {
                    [None, Some(vec![0]), Some(vec![1]), Some(vec![0, 1])]
                        .into_iter()
                        .map(|tags| {
                            let mut value = ValueState::new(ty, complete);
                            value.tags = tags.map(|tags| tags.into_iter().collect());
                            let mut state = State::boundary(&verifier, ctx);
                            state.values.insert(body.arg_values[0], value.clone());
                            let refs = state.reference(&verifier, body.arg_values[1]);
                            state.write(ctx, &refs, ty, false, |target| *target = value.clone());
                            state
                        })
                        .collect::<Vec<_>>()
                })
                .collect();
            for a in &states {
                for b in &states {
                    for &inst in verifier.block_to_insts[&verifier.block_order[0]]
                        .iter()
                        .take(2)
                    {
                        let mut lower = a.clone();
                        let mut upper = a.join(ctx, b);
                        let lower_flows =
                            transfer::instruction(&verifier, ctx, &mut lower, inst).continues();
                        let upper_flows =
                            transfer::instruction(&verifier, ctx, &mut upper, inst).continues();
                        assert!(
                            !lower_flows || upper_flows,
                            "joining cannot turn a feasible assertion into NoFlow"
                        );
                    }
                }
            }
        });
    }
}

// Each transfer that exposes objects or acts on the exposed ones takes a join
// of two states to an upper bound of what it takes either state to. The states
// are block 0's followed by up to two of blocks 1 to 7, which expose, write
// and initialize objects in different combinations; blocks 8 to 14 are the
// transfers: calls without arguments, with one and lending one, a raw write, a
// materialization, a store into a published holder and a view of raw memory.
#[test]
fn exposure_transfers_are_monotone() {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"
type @E = enum { #A, #B(objref<i256>) };
type @Holder = { objref<i256> };
func private %ignore() {
block0:
 return;
}
func private %init(v0.objref<@Holder>) {
block0:
 return;
}
func private %lend(nocapture v0.objref<@Holder>) {
block0:
 return;
}
func private %entry(v100.*i256, v101.*@Holder) {
block0:
 v0.objref<@Holder> = obj.alloc @Holder;
 v1.objref<objref<i256>> = obj.proj v0 0.i8;
 v2.objref<i256> = obj.alloc i256;
 v3.objref<@E> = obj.alloc @E;
 v4.objref<@Holder> = obj.alloc @Holder;
 v5.objref<objref<i256>> = obj.proj v4 0.i8;
 jump block1;
block1:
 jump block2;
block2:
 v10.*@Holder = obj.materialize.stack v0;
 jump block3;
block3:
 obj.store v1 v2;
 jump block4;
block4:
 enum.write_variant v3 #B v2;
 jump block5;
block5:
 v11.*@E = obj.materialize.stack v3;
 jump block6;
block6:
 call %init v0;
 jump block7;
block7:
 v12.*@Holder = obj.materialize.stack v4;
 jump block8;
block8:
 call %ignore;
 jump block9;
block9:
 call %init v0;
 jump block10;
block10:
 call %lend v0;
 jump block11;
block11:
 mstore v100 0.i256 i256;
 jump block12;
block12:
 v13.*@Holder = obj.materialize.stack v0;
 jump block13;
block13:
 obj.store v5 v2;
 jump block14;
block14:
 v14.objref<@Holder> = obj.from_ptr v101;
 return;
}
"#,
    )
    .unwrap();
    let ctx = &Ctx::new(&parsed.module.ctx);
    let cfg = VerifierConfig::default();
    let func = parsed.module.funcs()[3];
    parsed.module.func_store.view(func, |body| {
        let mut verifier = FunctionVerifier::new(ctx, func, body, &cfg, None);
        verifier.run();
        let blocks: Vec<_> = body.layout.iter_block().collect();
        let run = |block, mut state: State| {
            verifier.block_to_insts[&block]
                .iter()
                .all(|&inst| transfer::instruction(&verifier, ctx, &mut state, inst).continues())
                .then_some(state)
        };
        let start = run(blocks[0], State::boundary(&verifier, ctx)).unwrap();
        let prefixes = &blocks[1..8];
        let mut states = vec![];
        for (i, &first) in prefixes.iter().enumerate() {
            let state = run(first, start.clone()).unwrap();
            for &second in &prefixes[i + 1..] {
                states.push(run(second, state.clone()).unwrap());
            }
            states.push(state);
        }
        for a in &states {
            for b in &states {
                let joined = a.join(ctx, b);
                assert!(state_below(ctx, a, &joined));
                for &block in &blocks[8..] {
                    let Some(lower) = run(block, a.clone()) else {
                        continue;
                    };
                    let upper = run(block, joined.clone()).expect("a join keeps the path");
                    assert!(state_below(ctx, &lower, &upper), "{block:?}\n{a:?}\n{b:?}");
                }
            }
        }
    });
}

/// Whether `b` represents every state `a` does: its objects as `below`
/// compares values, its SSA values and views (which `b` may lack), its
/// exposure and its saved observations.
fn state_below(ctx: &Ctx, a: &State, b: &State) -> bool {
    a.exposed.is_subset(&b.exposed)
        && a.objects
            .iter()
            .all(|(root, a)| b.objects.get(root).is_some_and(|b| below(ctx, a, b)))
        && b.values
            .iter()
            .all(|(id, b)| a.values.get(id).is_some_and(|a| below(ctx, a, b)))
        && b.views.iter().all(|(id, b)| {
            a.views.get(id).is_some_and(|a| {
                below(ctx, &a.value, &b.value)
                    && references_below(&a.references, &b.references)
                    && (a.guards || !b.guards)
            })
        })
        && b.observations.iter().all(|(id, b)| {
            a.observations
                .get(id)
                .is_some_and(|a| alternatives_below(a, b))
        })
}

#[test]
fn rebinding_a_reference_does_not_retarget_a_stored_alias() {
    let source = r#"
target = "evm-ethereum-osaka"
type @E = enum { #None, #Some(i256) };
type @Holder = { objref<@E> };
func private %entry() {
block0:
 v0.objref<@E> = obj.alloc @E;
 enum.write_variant v0 #Some (17.i256);
 v1.objref<@E> = obj.alloc @E;
 enum.set_tag v1 #None;
 v20.objref<@Holder> = obj.alloc @Holder;
 v2.objref<objref<@E>> = obj.proj v20 0.i8;
 v30.objref<@Holder> = obj.alloc @Holder;
 v3.objref<objref<@E>> = obj.proj v30 0.i8;
 obj.store v2 v0;
 v4.objref<@E> = obj.load v2;
 obj.store v3 v4;
 obj.store v2 v1;
 return;
}
"#;
    let parsed = parse_module(source).unwrap();
    let ctx = &Ctx::new(&parsed.module.ctx);
    let cfg = VerifierConfig::default();
    let func = parsed.module.funcs()[0];
    parsed.module.func_store.view(func, |body| {
        let mut verifier = FunctionVerifier::new(ctx, func, body, &cfg, None);
        verifier.run();
        assert!(verifier.report.is_ok(), "{}", verifier.report);
        let mut state = State::boundary(&verifier, ctx);
        let insts = &verifier.block_to_insts[&verifier.block_order[0]];
        for &inst in insts {
            assert!(transfer::instruction(&verifier, ctx, &mut state, inst).continues());
        }
        // Reexecute the load, as on a loop revisit: it now returns the second
        // object. The reference captured in v3 must still denote the first.
        let load = insts
            .iter()
            .copied()
            .find(|&inst| downcast::<&data::ObjLoad>(ctx.inst_set, body.dfg.inst(inst)).is_some())
            .unwrap();
        let result = body.dfg.inst_results(load)[0];
        let old = state.reference(&verifier, result);
        let ty = verifier.objref_ty(body.dfg.value_ty(result)).unwrap();
        assert!(state.contents(ctx, &old, ty).active(1));
        assert!(transfer::instruction(&verifier, ctx, &mut state, load).continues());
        let current = state.reference(&verifier, result);
        assert!(state.contents(ctx, &current, ty).active(0));
        let holder = insts
            .iter()
            .find_map(|&inst| {
                let store = downcast::<&data::ObjStore>(ctx.inst_set, body.dfg.inst(inst))?;
                (*store.value() == result).then_some(*store.object())
            })
            .unwrap();
        let holder = state.reference(&verifier, holder);
        let captured = state
            .contents(ctx, &holder, body.dfg.value_ty(result))
            .references
            .clone();
        assert!(state.contents(ctx, &captured, ty).active(1));
    });
}

#[test]
fn retiring_a_binding_preserves_unrelated_roots_and_invalidates_each_proof_position() {
    let root = Root::Recent(ValueId::from_u32(29));
    let mut refs = References::root(root);
    let mut view = refs.views.pop_first().unwrap();
    view.place
        .path
        .push(Step::Index(Index::Symbol(ValueId::from_u32(33))));
    view.guards.insert(Guard {
        place: Place {
            root,
            path: vec![Step::Index(Index::Symbol(ValueId::from_u32(34)))],
        },
        variant: 1,
        assumed: false,
        witness: Some(ValueId::from_u32(35)),
        anchor: Some(Anchor {
            value: ValueId::from_u32(36),
            path: vec![Step::Index(Index::Symbol(ValueId::from_u32(37)))],
        }),
    });
    refs.views.insert(view);
    refs.anchors.insert(Anchor {
        value: ValueId::from_u32(38),
        path: vec![Step::Index(Index::Symbol(ValueId::from_u32(39)))],
    });
    refs.cache = Some(ValueId::from_u32(40));
    assert_eq!(refs.bindings(), (33..=40).map(ValueId::from_u32).collect());
    let owner = ValueId::from_u32(50);
    let mut index = ViewIndex::default();
    index.update(owner, &refs, true);
    assert!(index.binding_candidates(ValueId::from_u32(29)).is_empty());
    // Allocation identities survive SSA rebinding; allocation itself handles
    // recent-to-summary promotion. An absent proof name needs no new snapshot.
    assert!(refs.without_binding(ValueId::from_u32(29)).is_none());
    assert!(refs.without_binding(ValueId::from_u32(41)).is_none());
    for id in [33, 34, 35, 36, 37, 38, 39, 40] {
        let mut expected = refs.clone();
        let mut view = expected.views.pop_first().unwrap();
        let mut guard = view.guards.pop_first().unwrap();
        match id {
            33 => view.place.path = vec![Step::Index(Index::Unknown)],
            34 => guard.place.path = vec![Step::Index(Index::Unknown)],
            35 => guard.witness = None,
            36 => guard.anchor = None,
            37 => guard.anchor.as_mut().unwrap().path = vec![Step::Index(Index::Unknown)],
            38 | 39 => expected.anchors.clear(),
            40 => expected.cache = None,
            _ => unreachable!(),
        }
        view.guards = BTreeSet::from([guard]);
        expected.views = BTreeSet::from([view]);
        let id = ValueId::from_u32(id);
        assert_eq!(index.binding_candidates(id), BTreeSet::from([owner]));
        let rewritten = refs.without_binding(id).unwrap();
        assert_eq!(rewritten, expected, "binding {id:?}");
        assert!(rewritten.without_binding(id).is_none());
        let mut updated = index.clone();
        updated.update(owner, &refs, false);
        updated.update(owner, &rewritten, true);
        assert!(updated.binding_candidates(id).is_empty());
        updated.update(owner, &rewritten, false);
        assert_eq!(updated, ViewIndex::default());
    }
}

#[test]
fn undefined_references_are_the_join_identity() {
    let anchored = |refs: References, value: u32| {
        let value = ValueId::from_u32(value);
        References {
            anchors: BTreeSet::from([Anchor {
                value,
                path: vec![],
            }]),
            cache: Some(value),
            ..refs
        }
    };
    let root = References::root(Root::Recent(ValueId::from_u32(0)));
    let cases = [
        References::undefined(),
        anchored(References::undefined(), 1),
        anchored(References::undefined(), 2),
        References::default(),
        References::unknown(),
        root.clone(),
        anchored(root.clone(), 1),
        anchored(References::root(Root::External), 2),
    ];
    for a in &cases {
        assert_eq!(a.join(a), *a);
        for b in &cases {
            assert_eq!(a.join(b), b.join(a), "{a:?} {b:?}");
            if !a.undefined && b.undefined {
                assert_eq!(a.join(b), *a, "undefined is the identity");
            }
            if a.unknown {
                assert!(a.join(b).unknown, "unknown absorbs");
            }
            for c in &cases {
                assert_eq!(a.join(b).join(c), a.join(&b.join(c)));
            }
        }
    }
    // An unwritten cell's empty references are not the identity: they drop
    // the other side's equalities.
    let equal = anchored(root, 1);
    assert_ne!(References::default().join(&equal), equal);

    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"
type @E = enum { #None, #Some(i256) };
func private %entry(v0.objref<@E>) {
block0:
 return;
}
"#,
    )
    .unwrap();
    let ctx = &Ctx::new(&parsed.module.ctx);
    let ty = ctx.func_sig(parsed.module.funcs()[0], |sig| sig.args()[0]);
    let undefined = ValueState::reference(ty, References::undefined());
    assert_eq!(undefined.captured(ctx), References::default());
    // A forgotten cell may have been replaced, so it is no longer undefined.
    let mut forgotten = undefined.clone();
    forgotten.forget(ctx);
    assert!(forgotten.references.unknown && !forgotten.references.undefined);
}
