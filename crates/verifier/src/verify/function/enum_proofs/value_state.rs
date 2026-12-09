#[cfg(test)]
use std::cell::Cell;
use std::{
    collections::BTreeSet,
    mem,
    ops::{Bound, Deref, DerefMut, RangeBounds},
    sync::{
        Arc,
        atomic::{AtomicU8, Ordering},
    },
};

use rpds::RedBlackTreeMapSync;
use sonatina_ir::{Type, ValueId, module::ModuleCtx, types::CompoundType};

use super::{
    Ctx,
    views::{Index, References, Step},
};

const NO_REFERENCES: u8 = 1;
const NO_SYMBOLIC_INDICES: u8 = 2;
const NO_CAPTURED_REFERENCES: u8 = 4;

#[cfg(test)]
thread_local! {
    /// The nodes built on this thread, which tests use to bound the work of
    /// an operation.
    static BUILT: Cell<usize> = const { Cell::new(0) };
}

/// A whole-subtree certificate plus sparse typed overrides. References carry
/// locations/guards; they never recursively contain their mutable pointee state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct ValueState(Arc<ValueStateData>);

// Snapshots share unchanged subtrees. Mutating a node copies only its own facts
// and shares the persistent child map; only affected map paths and value paths
// are copied. Retaining a chain of aggregate inserts must not copy every prefix.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct ValueStateFacts {
    pub ty: Type,
    /// Whether this node is initialized, and with it every cell below it that
    /// no child stores.
    pub complete: bool,
    pub tag_initialized: bool,
    pub tags: Option<BTreeSet<u32>>,
    pub children: RedBlackTreeMapSync<Step, ValueState>,
    /// A reference's provenance.
    pub references: References,
    /// Whether every path wrote this node, and with it every cell below it
    /// that no child stores. Independent of `complete`: an assertion certifies
    /// readability without a write.
    pub written: bool,
    /// What the reference cells below this node that no child stores hold,
    /// independent of `complete` and `written`.
    unstored: Unstored,
}

/// The contents of reference cells that no node stores. A join takes the
/// greater.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Unstored {
    /// No reference: null, as in `zero`, or nothing where unwritten. The
    /// bottom of reference alternatives.
    Null,
    /// Any reference.
    Unknown,
}

impl Unstored {
    fn references(self) -> References {
        match self {
            Self::Null => References::undefined(),
            Self::Unknown => References::unknown(),
        }
    }
}

#[derive(Debug)]
struct ValueStateData {
    facts: ValueStateFacts,
    // Stored-node absence and captured-reference absence are distinct: capture
    // also inspects implicit typed children, including inactive enum payloads.
    subtree_absences: AtomicU8,
}

impl ValueStateData {
    fn facts_mut(&mut self) -> &mut ValueStateFacts {
        *self.subtree_absences.get_mut() = 0;
        &mut self.facts
    }
}

impl Clone for ValueStateData {
    fn clone(&self) -> Self {
        Self {
            facts: self.facts.clone(),
            subtree_absences: AtomicU8::new(0),
        }
    }
}

impl PartialEq for ValueStateData {
    fn eq(&self, other: &Self) -> bool {
        self.facts == other.facts
    }
}

impl Eq for ValueStateData {}

impl Deref for ValueState {
    type Target = ValueStateFacts;

    fn deref(&self) -> &Self::Target {
        &self.0.facts
    }
}

impl DerefMut for ValueState {
    fn deref_mut(&mut self) -> &mut Self::Target {
        Arc::make_mut(&mut self.0).facts_mut()
    }
}

impl ValueState {
    /// An initialized value, whose reference cells may hold any reference, or
    /// an unwritten one.
    pub fn new(ty: Type, complete: bool) -> Self {
        Self::without_children(
            ty,
            complete,
            complete,
            if complete {
                Unstored::Unknown
            } else {
                Unstored::Null
            },
        )
    }

    /// The value `zero`, whose reference cells are all null.
    pub fn zero(ty: Type) -> Self {
        Self::without_children(ty, true, true, Unstored::Null)
    }

    fn without_children(ty: Type, complete: bool, written: bool, unstored: Unstored) -> Self {
        #[cfg(test)]
        BUILT.with(|built| built.set(built.get() + 1));
        Self(Arc::new(ValueStateData {
            facts: ValueStateFacts {
                ty,
                complete,
                tag_initialized: complete,
                tags: None,
                children: RedBlackTreeMapSync::new_sync(),
                references: unstored.references(),
                written,
                unstored,
            },
            subtree_absences: AtomicU8::new(
                NO_SYMBOLIC_INDICES
                    | if unstored == Unstored::Unknown {
                        0
                    } else {
                        NO_CAPTURED_REFERENCES
                    }
                    | if matches!(ty, Type::Compound(_)) {
                        0
                    } else {
                        NO_REFERENCES | NO_CAPTURED_REFERENCES
                    },
            ),
        }))
    }

    pub fn reference(ty: Type, references: References) -> Self {
        let mut value = Self::new(ty, true);
        value.references = references;
        value
    }

    /// Stores `child` at `step`. A payload of a variant the tag rules out
    /// claims no write, as no path holds it.
    pub fn insert_child(&mut self, step: Step, mut child: Self) {
        if matches!(step, Step::Payload(v, _) if !self.possible(v)) {
            child.unwrite();
        }
        // Rebuilding an equal entry discards sharing between SSA snapshots.
        // Keep absent keys distinct from explicit default facts.
        if self.children.get(&step) != Some(&child) {
            // Keep proven absence across scalar-array inserts instead of
            // rescanning all retained prefixes after every new element.
            // Inserting a child requires an aggregate. Before its first child
            // it has no stored reference nodes, regardless of implicit fields.
            let mut absences = (self.0.subtree_absences.load(Ordering::Relaxed)
                | if self.children.is_empty() {
                    NO_REFERENCES
                } else {
                    0
                })
                & child.0.subtree_absences.load(Ordering::Relaxed);
            if matches!(step, Step::Index(Index::Symbol(_))) {
                absences &= !NO_SYMBOLIC_INDICES;
            }
            let data = Arc::make_mut(&mut self.0);
            data.facts_mut().children.insert_mut(step, child);
            *data.subtree_absences.get_mut() = absences;
        }
    }

    /// Includes uninitialized and inactive reference nodes, but does not
    /// materialize implicit typed children.
    pub fn has_stored_references(&self, ctx: &ModuleCtx) -> bool {
        if self.0.subtree_absences.load(Ordering::Relaxed) & NO_REFERENCES != 0 {
            false
        } else if self.ty.is_obj_ref(ctx)
            || self
                .children
                .values()
                .any(|child| child.has_stored_references(ctx))
        {
            true
        } else {
            // Shared facts are immutable. Concurrent readers only publish
            // independently proven absence bits; no other data is published.
            self.0
                .subtree_absences
                .fetch_or(NO_REFERENCES, Ordering::Relaxed);
            false
        }
    }

    fn has_symbolic_indices(&self) -> bool {
        if self.0.subtree_absences.load(Ordering::Relaxed) & NO_SYMBOLIC_INDICES != 0 {
            false
        } else if self.children.iter().any(|(step, child)| {
            matches!(step, Step::Index(Index::Symbol(_))) || child.has_symbolic_indices()
        }) {
            true
        } else {
            self.0
                .subtree_absences
                .fetch_or(NO_SYMBOLIC_INDICES, Ordering::Relaxed);
            false
        }
    }

    pub fn child_ty(&self, ctx: &ModuleCtx, step: Step) -> Type {
        match (self.ty.resolve_compound(ctx), step) {
            (Some(CompoundType::Struct(record)), Step::Index(Index::Constant(index))) => {
                record.fields[index]
            }
            (Some(CompoundType::Array { elem, .. }), Step::Index(_)) => elem,
            (Some(CompoundType::Enum(enumeration)), Step::Payload(variant, index)) => {
                enumeration.variants[variant as usize].fields[index]
            }
            _ => unreachable!("validated typed path"),
        }
    }

    /// The cell at `step`, which no child stores: as complete and written as
    /// this node, except that no path writes a payload of a variant the tag
    /// rules out, and its reference cells hold what this node's unstored
    /// cells hold.
    fn implicit(&self, ctx: &ModuleCtx, step: Step) -> Self {
        let held = !matches!(step, Step::Payload(v, _) if !self.possible(v));
        Self::without_children(
            self.child_ty(ctx, step),
            self.complete,
            self.written && held,
            self.unstored,
        )
    }

    /// Whether a child stores each of an array's `len` cells, which leaves
    /// none for the default to stand for.
    fn stores_every_cell(&self, len: usize) -> bool {
        self.children
            .range(Step::Index(Index::Constant(0))..Step::Index(Index::Constant(len)))
            .count()
            == len
    }

    fn array_default(&self, ctx: &ModuleCtx) -> Self {
        self.children
            .get(&Step::Index(Index::Unknown))
            .cloned()
            .unwrap_or_else(|| self.implicit(ctx, Step::Index(Index::Unknown)))
    }

    pub fn child(&self, ctx: &ModuleCtx, step: Step) -> Self {
        if let Some(CompoundType::Array { len, .. }) = self.ty.resolve_compound(ctx) {
            if step != Step::Index(Index::Unknown)
                && let Some(child) = self.children.get(&step)
            {
                return child.clone();
            }
            if matches!(step, Step::Index(Index::Constant(_))) {
                return self.array_default(ctx);
            }
            // Symbolic entries are guarantees about selected views, not write
            // footprints. The default summary and constant cells describe the
            // physical array; treating another symbol's failed query as a write
            // would make joins depend on when that query was materialized. The
            // default stands for the cells no constant child stores, if any.
            let mut constants = self
                .children
                .range(Step::Index(Index::Constant(0))..Step::Index(Index::Constant(len)))
                .map(|(_, child)| child);
            let first = if self.stores_every_cell(len)
                && let Some(first) = constants.next()
            {
                first.clone()
            } else {
                self.array_default(ctx)
            };
            return constants.fold(first, |value, child| value.join(ctx, child));
        }
        self.children
            .get(&step)
            .cloned()
            .unwrap_or_else(|| self.implicit(ctx, step))
    }

    pub fn at(&self, ctx: &ModuleCtx, path: &[Step]) -> Self {
        path.iter()
            .fold(self.clone(), |node, &step| node.child(ctx, step))
    }

    /// The value a read of this cell yields. On a path that may not have
    /// written a reference cell, the reference is whatever the memory held:
    /// unresolved, beside the references the other paths wrote, and with
    /// none of their guarantees. An aggregate keeps its cells' facts until a
    /// read of each.
    pub fn read(mut self, ctx: &ModuleCtx) -> Self {
        if !self.written && self.ty.is_obj_ref(ctx) {
            self.written = true;
            self.references = References {
                views: mem::take(&mut self.references.views),
                ..References::unknown()
            };
        }
        self
    }

    pub fn update(&mut self, ctx: &Ctx, path: &[Step], strong: bool, write: &impl Fn(&mut Self)) {
        let Some((&step, rest)) = path.split_first() else {
            if strong {
                write(self);
            } else {
                let mut after = self.clone();
                write(&mut after);
                *self = self.join(ctx, &after);
            }
            return;
        };
        if self.children.is_empty() {
            // Certify implicit cells before insertions retain SSA prefixes.
            // A negative result can then follow unchanged scalar-array writes.
            self.captured(ctx);
        }
        let mut child = self.child(ctx, step);
        child.update(ctx, rest, strong, write);
        if matches!(
            self.ty.resolve_compound(ctx),
            Some(CompoundType::Array { .. })
        ) {
            if !matches!(step, Step::Index(Index::Constant(_))) {
                let mut default = self.array_default(ctx);
                default.update(ctx, rest, false, write);
                self.insert_child(Step::Index(Index::Unknown), default);
            }
            // A known index only overlaps symbolic views. The default covers
            // other physical cells, and distinct constant cells are disjoint.
            let bounds = if matches!(step, Step::Index(Index::Constant(_))) {
                (
                    Bound::Excluded(Step::Index(Index::Constant(usize::MAX))),
                    Bound::Excluded(Step::Index(Index::Unknown)),
                )
            } else {
                (Bound::Unbounded, Bound::Unbounded)
            };
            self.update_children(bounds, |other, node| {
                if other != step && other != Step::Index(Index::Unknown) && !step.disjoint(other) {
                    node.update(ctx, rest, false, write);
                }
            });
            if step != Step::Index(Index::Unknown) {
                self.insert_child(step, child);
            }
            return;
        }
        // Symbolic indices can alias other indices. Update overlapping children
        // weakly, while the exact symbolic view receives the strong postcondition.
        self.update_children(.., |other, node| {
            if other != step && !step.disjoint(other) {
                if matches!((other, step), (Step::Payload(a, _), Step::Payload(b, _)) if a != b) {
                    node.clear_readability();
                } else {
                    node.update(ctx, rest, false, write);
                }
            }
        });
        self.insert_child(step, child);
    }

    pub fn possible(&self, variant: u32) -> bool {
        self.tags
            .as_ref()
            .is_none_or(|tags| tags.contains(&variant))
    }

    pub fn active(&self, variant: u32) -> bool {
        self.tag_initialized
            && self
                .tags
                .as_ref()
                .is_some_and(|tags| tags.len() == 1 && tags.contains(&variant))
    }

    /// Selects `variant`, as a write of the tag does.
    pub fn refine(&mut self, variant: u32) {
        self.select(BTreeSet::from([variant]));
    }

    /// Restricts the tag to `tags`, as an observation or assumption of it
    /// does. A variant this node cannot be in stays impossible: an object a
    /// reference only may name keeps its own tags.
    pub fn narrow(&mut self, tags: BTreeSet<u32>) {
        let tags = tags.into_iter().filter(|&v| self.possible(v)).collect();
        self.select(tags);
    }

    /// Sets the possible tags to `tags`. The payloads of the variants this
    /// rules out keep what their cells may contain, and are stored again so
    /// that they claim no write.
    fn select(&mut self, tags: BTreeSet<u32>) {
        self.tags = Some(tags);
        self.tag_initialized = true;
        let payloads: Vec<_> = self
            .children
            .iter()
            .filter(|(step, _)| matches!(step, Step::Payload(..)))
            .map(|(&step, child)| (step, child.clone()))
            .collect();
        for (step, child) in payloads {
            self.insert_child(step, child);
        }
    }

    fn unwrite(&mut self) {
        if self.written {
            self.written = false;
        }
        self.update_children(.., |_, child| child.unwrite());
    }

    /// Every cell is written, except the payloads of the variants the tag
    /// rules out.
    pub fn mark_written(&mut self) {
        if !self.written {
            self.written = true;
        }
        self.update_children(.., |_, child| child.mark_written());
    }

    pub fn set_tag(&mut self, ctx: &ModuleCtx, variant: u32) {
        if !self.active(variant) {
            let Some(CompoundType::Enum(enumeration)) = self.ty.resolve_compound(ctx) else {
                unreachable!("validated enum type");
            };
            for (index, &ty) in enumeration.variants[variant as usize]
                .fields
                .iter()
                .enumerate()
            {
                let step = Step::Payload(variant, index);
                let mut child = self.child(ctx, step);
                child.clear_readability();
                debug_assert_eq!(child.ty, ty);
                self.insert_child(step, child);
            }
        }
        self.refine(variant);
    }

    pub fn assert_variant(&mut self, ctx: &ModuleCtx, variant: u32) {
        self.narrow(BTreeSet::from([variant]));
        if !self.possible(variant) {
            return;
        }
        let Some(CompoundType::Enum(enumeration)) = self.ty.resolve_compound(ctx) else {
            unreachable!("validated enum type");
        };
        for (index, &ty) in enumeration.variants[variant as usize]
            .fields
            .iter()
            .enumerate()
        {
            let step = Step::Payload(variant, index);
            let mut certified = self.child(ctx, step);
            debug_assert_eq!(certified.ty, ty);
            certified.certify();
            self.insert_child(step, certified);
        }
    }

    /// An assumption establishes readability. It writes no cell, and the
    /// cells keep their references and nested tags.
    fn certify(&mut self) {
        if !self.complete || !self.tag_initialized {
            self.complete = true;
            self.tag_initialized = true;
        }
        self.update_children(.., |_, child| child.certify());
    }

    pub fn readable(&self, ctx: &Ctx) -> bool {
        // A cell no child stores is as complete as this node.
        let cell = |step, ty| {
            self.children.get(&step).map_or_else(
                || self.complete || !ctx.holds_data(ty),
                |child| child.readable(ctx),
            )
        };
        match self.ty.resolve_compound(ctx) {
            Some(CompoundType::Struct(record)) => record
                .fields
                .iter()
                .enumerate()
                .all(|(i, &ty)| cell(Step::Index(Index::Constant(i)), ty)),
            Some(CompoundType::Array { elem, len }) => {
                (self.stores_every_cell(len) || cell(Step::Index(Index::Unknown), elem))
                    && self
                        .children
                        .range(Step::Index(Index::Constant(0))..Step::Index(Index::Constant(len)))
                        .all(|(_, value)| value.readable(ctx))
            }
            Some(CompoundType::Enum(enumeration)) => {
                self.tag_initialized
                    && enumeration.variants.iter().enumerate().all(|(v, variant)| {
                        !self.possible(v as u32)
                            || variant
                                .fields
                                .iter()
                                .enumerate()
                                .all(|(i, &ty)| cell(Step::Payload(v as u32, i), ty))
                    })
            }
            _ => self.complete,
        }
    }

    pub fn join(&self, ctx: &ModuleCtx, other: &Self) -> Self {
        debug_assert_eq!(self.ty, other.ty);
        if Arc::ptr_eq(&self.0, &other.0) {
            return self.clone();
        }
        let mut result = self.clone();
        let complete = self.complete && other.complete;
        let written = self.written && other.written;
        let tag_initialized = self.tag_initialized && other.tag_initialized;
        let tags = match (&self.tags, &other.tags) {
            (Some(a), Some(b)) => Some(a.union(b).copied().collect()),
            _ => None,
        };
        let references = self.references.join(&other.references);
        let unstored = self.unstored.max(other.unstored);
        if result.complete != complete
            || result.written != written
            || result.tag_initialized != tag_initialized
            || result.tags != tags
            || result.references != references
            || result.unstored != unstored
        {
            let data = Arc::make_mut(&mut result.0).facts_mut();
            data.complete = complete;
            data.written = written;
            data.tag_initialized = tag_initialized;
            data.tags = tags;
            data.references = references;
            data.unstored = unstored;
        }
        // A child equal on both sides joins and merges its own references
        // unchanged, so it is already the result's child. Fixpoint passes
        // re-derive equal children in new allocations, and joins of large
        // aggregates usually differ in a few; walk both sorted maps together
        // rather than looking up every step.
        let mut keys = Vec::new();
        let mut theirs = other.children.iter().peekable();
        for (&step, a) in &self.children {
            while let Some((&their, _)) = theirs.next_if(|&(&their, _)| their < step) {
                keys.push(their);
            }
            if theirs
                .next_if(|&(&their, _)| their == step)
                .is_none_or(|(_, b)| a != b)
            {
                keys.push(step);
            }
        }
        keys.extend(theirs.map(|(&step, _)| step));
        // A payload neither side stores needs no child: the result's implicit
        // cell joins both sides' implicit cells. Only where one side alone can
        // be in the variant does the payload take that side's completeness
        // and writes alone, which needs a child where that side has them.
        if let Some(CompoundType::Enum(enumeration)) = self.ty.resolve_compound(ctx) {
            for (v, variant) in enumeration.variants.iter().enumerate() {
                let v = v as u32;
                let alone = match (self.possible(v), other.possible(v)) {
                    (true, false) => {
                        self.complete && !other.complete || self.written && !other.written
                    }
                    (false, true) => {
                        other.complete && !self.complete || other.written && !self.written
                    }
                    _ => false,
                };
                if alone {
                    keys.extend(
                        variant
                            .fields
                            .iter()
                            .enumerate()
                            .map(|(i, _)| Step::Payload(v, i))
                            .filter(|step| {
                                !self.children.contains_key(step)
                                    && !other.children.contains_key(step)
                            }),
                    );
                }
            }
        }
        for step in keys {
            let (a, b) = if step == Step::Index(Index::Unknown) {
                (self.array_default(ctx), other.array_default(ctx))
            } else {
                (self.child(ctx, step), other.child(ctx, step))
            };
            // Conditional readability cannot discard references in physically
            // retained inactive payload cells. Reference alternatives always
            // join by union.
            let child = match step {
                Step::Payload(v, _) if !self.possible(v) && other.possible(v) => {
                    let mut child = b;
                    child.merge_references(ctx, &a);
                    child
                }
                Step::Payload(v, _) if self.possible(v) && !other.possible(v) => {
                    let mut child = a;
                    child.merge_references(ctx, &b);
                    child
                }
                _ => a.join(ctx, &b),
            };
            // Keep the finite union of queried cells, selected-view guarantees
            // and physical default summaries distinct through the join.
            result.insert_child(step, child);
        }
        result
    }

    // Visit without copying shared map entries unless their values change.
    fn update_children(
        &mut self,
        range: impl RangeBounds<Step>,
        mut update: impl FnMut(Step, &mut Self),
    ) {
        let changed: Vec<_> = self
            .children
            .range(range)
            .filter_map(|(&step, child)| {
                let mut next = child.clone();
                update(step, &mut next);
                (!Arc::ptr_eq(&child.0, &next.0)).then_some((step, next))
            })
            .collect();
        for (step, child) in changed {
            self.insert_child(step, child);
        }
    }

    /// The cells keep the references they may hold, but are unreadable and
    /// claim no write: they may hold another variant's bytes, or none.
    fn clear_readability(&mut self) {
        if self.complete || self.tag_initialized || self.tags.is_some() || self.written {
            self.complete = false;
            self.tag_initialized = false;
            self.tags = None;
            self.written = false;
        }
        self.update_children(.., |_, child| child.clear_readability());
    }

    /// Every cell, the unstored ones too, may now hold any reference, and each
    /// enum any variant, as after a write through an unknown reference. None
    /// claims a write: the write may have selected a variant without writing
    /// its payload.
    pub fn forget(&mut self, ctx: &ModuleCtx) {
        self.replace(ctx, false);
    }

    /// Every cell may now hold any of `source`'s references, and each enum
    /// any variant, as code outside this function may leave them. That code
    /// may leave a cell as it was, so each keeps its write record. It selects
    /// a variant only with its payload written, as in an imported object, so
    /// a payload of a variant no path was in is written.
    pub fn havoc(&mut self, ctx: &ModuleCtx, source: &Self) {
        self.replace(ctx, true);
        self.copy_references(ctx, source);
    }

    /// Drops every fact a replaced cell loses: readability, tags and the
    /// reference's equalities, and the write record unless `external`.
    fn replace(&mut self, ctx: &ModuleCtx, external: bool) {
        let excluded: Vec<_> = match (&self.tags, self.ty.resolve_compound(ctx)) {
            (Some(tags), Some(CompoundType::Enum(enumeration))) if external => enumeration
                .variants
                .iter()
                .enumerate()
                .filter(|&(v, _)| !tags.contains(&(v as u32)))
                .flat_map(|(v, variant)| {
                    (0..variant.fields.len()).map(move |i| Step::Payload(v as u32, i))
                })
                .collect(),
            _ => vec![],
        };
        let reference = self.ty.is_obj_ref(ctx);
        if self.complete
            || self.tag_initialized
            || self.tags.is_some()
            || self.written && !external
            || self.unstored != Unstored::Unknown
            || reference
                && (!self.references.unknown
                    || self.references.cache.is_some()
                    || !self.references.anchors.is_empty()
                    || self.references.asserted.is_some())
        {
            self.complete = false;
            self.tag_initialized = false;
            self.tags = None;
            self.written &= external;
            self.unstored = Unstored::Unknown;
            if reference {
                // A replaced null cell may now hold any reference.
                self.references.unknown = true;
                self.references.undefined = false;
                self.references.cache = None;
                self.references.anchors.clear();
                self.references.asserted = None;
            }
        }
        for step in excluded {
            let mut payload = self.child(ctx, step);
            payload.mark_written();
            self.insert_child(step, payload);
        }
        self.update_children(.., |_, child| child.replace(ctx, external));
    }

    fn copy_references(&mut self, ctx: &ModuleCtx, source: &Self) {
        self.combine_references(ctx, source, false);
    }

    fn merge_references(&mut self, ctx: &ModuleCtx, source: &Self) {
        self.combine_references(ctx, source, true);
    }

    /// Replaces the references every cell may hold with `source`'s, or with
    /// `merge` joins both sides'. Each cell keeps this side's write record.
    /// The cells neither side stores combine as both sides' unstored cells
    /// do, so only stored cells need a walk.
    fn combine_references(&mut self, ctx: &ModuleCtx, source: &Self, merge: bool) {
        // A sparse source summary replaces reference provenance in existing
        // concrete/symbolic cells too; stale overrides must not shadow it.
        let keys: BTreeSet<_> = self
            .children
            .keys()
            .chain(source.children.keys())
            .copied()
            .collect();
        // Read every cell before this node's unstored cells change.
        let cells: Vec<_> = keys
            .into_iter()
            .map(|step| {
                let (mut target, child) = if step == Step::Index(Index::Unknown) {
                    (self.array_default(ctx), source.array_default(ctx))
                } else {
                    (self.child(ctx, step), source.child(ctx, step))
                };
                target.combine_references(ctx, &child, merge);
                (step, target)
            })
            .collect();
        for (step, target) in cells {
            self.insert_child(step, target);
        }
        let (references, unstored) = if merge {
            (
                self.references.join(&source.references),
                self.unstored.max(source.unstored),
            )
        } else {
            (source.references.clone(), source.unstored)
        };
        if self.ty.is_obj_ref(ctx) && self.references != references {
            self.references = references;
        }
        if self.unstored != unstored {
            self.unstored = unstored;
        }
    }

    // None preserves the original shared facts without cloning reference sets.
    pub fn visit_references(
        &mut self,
        ctx: &ModuleCtx,
        f: &mut impl FnMut(&References) -> Option<References>,
    ) {
        if !self.has_stored_references(ctx) {
            return;
        }
        if self.ty.is_obj_ref(ctx)
            && let Some(references) = f(&self.references)
        {
            self.references = references;
        }
        self.update_children(.., |_, child| child.visit_references(ctx, f));
    }

    pub fn forget_index(&mut self, ctx: &ModuleCtx, id: ValueId) {
        if !self.has_symbolic_indices() {
            return;
        }
        let symbol = Step::Index(Index::Symbol(id));
        if let Some(old) = self.children.get(&symbol) {
            let summary = self.array_default(ctx).join(ctx, old);
            self.children.remove_mut(&symbol);
            self.insert_child(Step::Index(Index::Unknown), summary);
        }
        self.update_children(.., |_, child| child.forget_index(ctx, id));
    }

    pub fn captured(&self, ctx: &Ctx) -> References {
        if self.0.subtree_absences.load(Ordering::Relaxed) & NO_CAPTURED_REFERENCES != 0 {
            return References::default();
        }
        let mut references = References::default();
        // A cell no child stores holds a reference only if its type can.
        let mut cell = |child: Option<&Self>, ty| match child {
            Some(child) => references.join_with(&child.captured(ctx)),
            None => {
                references.unknown |= self.unstored == Unstored::Unknown && ctx.holds_reference(ty);
            }
        };
        match self.ty.resolve_compound(ctx) {
            // An undefined reference names no location and captures nothing.
            Some(CompoundType::ObjRef(_)) if !self.references.undefined => {
                references = self.references.clone();
            }
            Some(CompoundType::Struct(record)) => {
                for (i, &ty) in record.fields.iter().enumerate() {
                    cell(self.children.get(&Step::Index(Index::Constant(i))), ty);
                }
            }
            Some(CompoundType::Enum(enumeration)) => {
                for (v, variant) in enumeration.variants.iter().enumerate() {
                    for (i, &ty) in variant.fields.iter().enumerate() {
                        cell(self.children.get(&Step::Payload(v as u32, i)), ty);
                    }
                }
            }
            Some(CompoundType::Array { elem, len }) => {
                // The default stands for the cells no constant child stores.
                let default = Step::Index(Index::Unknown);
                for (&step, child) in &self.children {
                    if step != default {
                        cell(Some(child), elem);
                    }
                }
                if !self.stores_every_cell(len) {
                    cell(self.children.get(&default), elem);
                }
            }
            _ => {}
        }
        if references == References::default() {
            // This proves the result including implicit typed children. Facts
            // are immutable while shared; every mutation invalidates the bit.
            self.0
                .subtree_absences
                .fetch_or(NO_CAPTURED_REFERENCES, Ordering::Relaxed);
        }
        references
    }
}

#[cfg(test)]
mod tests {
    use std::{iter, ptr};

    use super::*;
    use crate::verify::function::enum_proofs::views::{Anchor, Root};
    use sonatina_parser::parse_module;

    #[test]
    fn joins_store_a_payload_only_where_one_side_alone_completes_it() {
        let parsed = parse_module(
            r#"
target = "evm-ethereum-osaka"
type @Inner = enum { #None, #Some(objref<i256>) };
type @Outer = enum { #None, #Some(@Inner) };
type @Pair = { i256, objref<i256> };
func private %entry(v0.@Outer, v1.@Pair) {
block0:
 return;
}
"#,
        )
        .unwrap();
        let ctx = &Ctx::new(&parsed.module.ctx);
        let args = ctx.func_sig(parsed.module.funcs()[0], |sig| sig.args().to_vec());
        let some = Step::Payload(1, 0);
        let complete = ValueState::new(args[0], true);
        let incomplete = ValueState::new(args[0], false);
        assert!(Arc::ptr_eq(&complete.0, &complete.join(ctx, &complete).0));
        assert_eq!(
            complete.join(ctx, &ValueState::new(args[0], true)),
            complete
        );

        // Cells neither side stores join as both sides' implicit cells do:
        // unknown provenance absorbs unwritten, in payloads and fields alike.
        for (ty, path) in [
            (args[0], vec![some, some]),
            (args[1], vec![Step::Index(Index::Constant(1))]),
        ] {
            let complete = ValueState::new(ty, true);
            let incomplete = ValueState::new(ty, false);
            for joined in [
                complete.join(ctx, &incomplete),
                incomplete.join(ctx, &complete),
            ] {
                assert!(joined.children.is_empty());
                let cell = joined.at(ctx, &path);
                assert!(!cell.complete && cell.references.unknown);
            }
        }

        // A payload only one side can hold keeps that side's completeness.
        for (alone, other) in [(&complete, &incomplete), (&incomplete, &complete)] {
            let mut alone = alone.clone();
            alone.refine(1);
            let mut other = other.clone();
            other.refine(0);
            for joined in [alone.join(ctx, &other), other.join(ctx, &alone)] {
                let payload = joined.child(ctx, some);
                assert_eq!(payload.readable(ctx), alone.complete);
                assert!(payload.children.is_empty());
                assert_eq!(joined.children.contains_key(&some), alone.complete);
            }
        }
    }

    #[test]
    fn assertions_and_joins_leave_nested_payloads_unstored() {
        // `@T1` holds a reference in either variant, and `@Tk` a `@Tk-1`. A
        // `@T16` has 2^16 reference cells by path, in a layout linear in 16.
        const DEPTH: usize = 16;
        let mut source = String::from(
            "target = \"evm-ethereum-osaka\"\ntype @T1 = enum { #A(objref<i256>), #B(objref<i256>) };\n",
        );
        for k in 2..=DEPTH {
            let inner = k - 1;
            source.push_str(&format!(
                "type @T{k} = enum {{ #A(@T{inner}), #B(@T{inner}) }};\n"
            ));
        }
        source.push_str(&format!(
            "type @Inner = enum {{ #None, #Some(@T{DEPTH}) }};
type @Outer = enum {{ #None, #Some(@Inner) }};
func private %entry(v0.@Outer) {{
block0:
 return;
}}
"
        ));
        let parsed = parse_module(&source).unwrap();
        let ctx = &Ctx::new(&parsed.module.ctx);
        let some = Step::Payload(1, 0);
        let path: Vec<_> = [some, some]
            .into_iter()
            .chain(iter::repeat_n(Step::Payload(0, 0), DEPTH))
            .collect();
        let mut types = vec![ctx.func_sig(parsed.module.funcs()[0], |sig| sig.args()[0])];
        for &step in &path {
            let parent = ValueState::new(*types.last().unwrap(), false);
            types.push(parent.child_ty(ctx, step));
        }
        let stored = |value: &ValueState| {
            let mut pending = vec![value.clone()];
            let mut count = 0;
            while let Some(node) = pending.pop() {
                count += 1;
                pending.extend(node.children.values().cloned());
            }
            count
        };
        // As `enum.make` builds them: `#Some(#None)`, and `#Some(#Some(#A(...
        // #A(r))))` with a reference `r`.
        let mut inner = ValueState::new(types[1], false);
        inner.refine(0);
        let mut none = ValueState::new(types[0], false);
        none.refine(1);
        none.insert_child(some, inner);
        let reference = References::root(Root::Recent(ValueId::from_u32(7)));
        let held = types[..path.len()].iter().zip(&path).rev().fold(
            ValueState::reference(types[path.len()], reference.clone()),
            |payload, (&ty, &step)| {
                let Step::Payload(variant, _) = step else {
                    unreachable!()
                };
                let mut value = ValueState::new(ty, false);
                value.refine(variant);
                value.insert_child(step, payload);
                value
            },
        );
        let other_leaf: Vec<_> = [some, some]
            .into_iter()
            .chain(iter::repeat_n(Step::Payload(1, 0), DEPTH))
            .collect();

        // Certifying `#Some(#None)` stores no inactive payload, and leaves its
        // reference cells readable but unwritten.
        let mut asserted = none.clone();
        asserted.assert_variant(ctx, 1);
        assert_eq!(stored(&asserted), 2);
        let leaf = asserted.at(ctx, &other_leaf);
        assert!(leaf.complete && !leaf.written && leaf.references == References::undefined());

        // A phi of both, the phi asserted, and the asserted state merged with
        // the unasserted one, as at a loop head, store the path to `r` and at
        // most one cell beside each node on it.
        let joined = none.join(ctx, &held);
        let mut asserted = joined.clone();
        asserted.assert_variant(ctx, 1);
        let merged = asserted.join(ctx, &joined);
        for value in [&joined, &asserted, &merged] {
            assert!(stored(value) <= 2 * path.len(), "{}", stored(value));
        }
        let leaf = asserted.at(ctx, &path);
        assert!(leaf.complete && leaf.references == reference);
        let leaf = asserted.at(ctx, &other_leaf);
        assert!(leaf.complete && !leaf.written && leaf.references == References::undefined());

        let complete = ValueState::new(types[2], true);
        let incomplete = ValueState::new(types[2], false);
        let joined = complete.join(ctx, &incomplete);
        assert_eq!(stored(&joined), 1);
        let leaf = joined.at(ctx, &path[2..]);
        assert!(!leaf.complete && leaf.references.unknown);
    }

    #[test]
    fn implicit_cells_answer_without_building_their_subtrees() {
        // `@T0` holds a reference and `@R0` none; `@Tk` and `@Rk` hold two of
        // the previous. A `@T16` has 2^16 reference cells by path.
        const DEPTH: usize = 16;
        let mut source = String::from(
            "target = \"evm-ethereum-osaka\"\ntype @T0 = { objref<i256>, i256 };\ntype @R0 = { i256, i256 };\n",
        );
        for k in 1..=DEPTH {
            let inner = k - 1;
            source.push_str(&format!(
                "type @T{k} = {{ @T{inner}, @T{inner} }};\ntype @R{k} = {{ @R{inner}, @R{inner} }};\n"
            ));
        }
        source.push_str(&format!(
            "type @Outer = enum {{ #None, #Some(@T{DEPTH}) }};
type @Plain = enum {{ #None, #Some(@R{DEPTH}) }};
func private %entry(v0.@Outer, v1.@Plain) {{
block0:
 return;
}}
"
        ));
        let parsed = parse_module(&source).unwrap();
        let ctx = &Ctx::new(&parsed.module.ctx);
        let args = ctx.func_sig(parsed.module.funcs()[0], |sig| sig.args().to_vec());
        let built = || BUILT.with(Cell::get);
        let bounded = |what: &str, operation: &dyn Fn()| {
            let before = built();
            operation();
            let count = built() - before;
            assert!(count <= 4 * DEPTH, "{what} built {count} nodes");
        };
        // The scalar in the first field of every level.
        let path: Vec<_> = iter::once(Step::Payload(1, 0))
            .chain(iter::repeat_n(Step::Index(Index::Constant(0)), DEPTH))
            .chain([Step::Index(Index::Constant(1))])
            .collect();
        for ty in args {
            let complete = ValueState::new(ty, true);
            // The join of a complete and an incomplete side is incomplete,
            // with unknown provenance in the cells neither side stores, as is
            // a forgotten value.
            let joined = complete.join(ctx, &ValueState::new(ty, false));
            let mut forgotten = ValueState::zero(ty);
            forgotten.forget(ctx);
            for value in [&complete, &joined, &forgotten] {
                bounded("captured", &|| {
                    value.captured(ctx);
                });
                bounded("readable", &|| {
                    value.readable(ctx);
                });
                bounded("update", &|| {
                    value.clone().update(ctx, &path, true, &|cell| {
                        *cell = ValueState::new(cell.ty, true)
                    });
                });
            }
        }
    }

    #[test]
    fn join_walks_both_children_and_keeps_equal_unshared_ones() {
        let parsed = parse_module(
            r#"
target = "evm-ethereum-osaka"
func private %entry(v0.[i256; 8]) {
block0:
 return;
}
"#,
        )
        .unwrap();
        let ctx = &Ctx::new(&parsed.module.ctx);
        let ty = ctx.func_sig(parsed.module.funcs()[0], |sig| sig.args()[0]);
        let cell = |index| Step::Index(Index::Constant(index));
        // Each side builds its own cells, as a fixpoint pass re-deriving an
        // insert chain does: equal children, distinct allocations.
        let build = |cells: &[(usize, bool)]| {
            let mut value = ValueState::new(ty, false);
            for &(index, complete) in cells {
                value.insert_child(cell(index), ValueState::new(Type::I256, complete));
            }
            value
        };
        let ours = build(&[(0, true), (2, true), (4, true), (6, false)]);
        let theirs = build(&[(1, true), (2, true), (4, false), (6, false), (7, true)]);
        let joined = ours.join(ctx, &theirs);

        for index in [2, 6] {
            assert!(ptr::eq(
                ours.children.get(&cell(index)).unwrap(),
                joined.children.get(&cell(index)).unwrap()
            ));
        }
        assert_eq!(
            joined.children.keys().copied().collect::<Vec<_>>(),
            [0, 1, 2, 4, 6, 7].map(cell)
        );
        // Cells absent on one side join with its incomplete default.
        for index in [0, 1, 4, 6, 7] {
            assert!(!joined.child(ctx, cell(index)).complete);
        }
        assert!(joined.child(ctx, cell(2)).complete);
        assert_eq!(joined, theirs.join(ctx, &ours));
    }

    #[test]
    fn aggregate_insert_snapshots_share_unchanged_map_entries() {
        let parsed = parse_module(
            r#"
target = "evm-ethereum-osaka"
func private %entry(v0.[i256; 256]) {
block0:
 return;
}
"#,
        )
        .unwrap();
        let ctx = &Ctx::new(&parsed.module.ctx);
        let ty = ctx.func_sig(parsed.module.funcs()[0], |sig| sig.args()[0]);
        let mut value = ValueState::new(ty, false);
        assert!(!value.has_symbolic_indices());
        let mut snapshots = vec![value.clone()];
        // Retain every intermediate aggregate, as the verifier does for SSA
        // insert_value results. Copying each map would retain a quadratic
        // number of entries even if the entries' values shared allocations.
        for index in 0..256 {
            let step = Step::Index(Index::Constant(index));
            value.update(ctx, &[step], true, &|child| {
                *child = ValueState::new(Type::I256, true);
            });
            // Known absence must survive insertion: recomputing a summary
            // for every retained prefix would reintroduce quadratic scans.
            assert_eq!(
                value.0.subtree_absences.load(Ordering::Relaxed),
                NO_REFERENCES | NO_SYMBOLIC_INDICES | NO_CAPTURED_REFERENCES
            );
            let previous = snapshots.last().unwrap();
            assert!(!previous.child(ctx, step).readable(ctx));
            assert!(value.child(ctx, step).readable(ctx));
            for (key, child) in &previous.children {
                assert!(ptr::eq(child, value.children.get(key).unwrap()));
            }
            snapshots.push(value.clone());
        }
        assert!(value.readable(ctx));
        assert!(snapshots[..256].iter().all(|value| !value.readable(ctx)));
        for snapshot in &snapshots {
            let joined = snapshot.join(ctx, snapshot);
            assert!(Arc::ptr_eq(&snapshot.0, &joined.0));
            let mut copied = snapshot.clone();
            copied.copy_references(ctx, snapshot);
            assert!(Arc::ptr_eq(&snapshot.0, &copied.0));
        }

        let first = Step::Index(Index::Constant(0));
        value.update(ctx, &[first], true, &|child| child.forget(ctx));
        assert!(!value.readable(ctx));
        assert!(snapshots.last().unwrap().readable(ctx));
        let joined = snapshots.last().unwrap().join(ctx, &value);
        assert!(!joined.readable(ctx));
        for (key, child) in &snapshots.last().unwrap().children {
            if *key != first {
                assert!(ptr::eq(child, value.children.get(key).unwrap()));
                assert!(ptr::eq(child, joined.children.get(key).unwrap()));
            }
        }
        let mut complete = ValueState::new(ty, true);
        for &step in value.children.keys() {
            complete.update(ctx, &[step], true, &|child| {
                *child = ValueState::new(Type::I256, true);
            });
            assert_ne!(
                complete.0.subtree_absences.load(Ordering::Relaxed) & NO_CAPTURED_REFERENCES,
                0,
                "implicit scalar cells remain capture-free across every prefix"
            );
        }
        assert_eq!(complete.captured(ctx), References::default());
    }

    #[test]
    fn reference_summaries_preserve_implicit_and_inactive_uninitialized_cells() {
        let parsed = parse_module(
            r#"
target = "evm-ethereum-osaka"
type @E = enum { #None, #Some(objref<i256>) };
func private %entry(v0.@E) {
block0:
 return;
}
"#,
        )
        .unwrap();
        let ctx = &Ctx::new(&parsed.module.ctx);
        let ty = ctx.func_sig(parsed.module.funcs()[0], |sig| sig.args()[0]);
        let payload = Step::Payload(1, 0);
        let mut value = ValueState::new(ty, false);
        assert_eq!(value.captured(ctx), References::default());
        assert_ne!(
            value.0.subtree_absences.load(Ordering::Relaxed) & NO_CAPTURED_REFERENCES,
            0
        );
        let uncaptured = value.clone();
        value.unstored = Unstored::Unknown;
        value.refine(0);
        assert!(!value.has_stored_references(ctx));
        // An absent stored reference does not prove absence in implicit typed
        // payloads, even when the payload is currently inactive.
        assert!(value.captured(ctx).unknown);
        assert_eq!(uncaptured.captured(ctx), References::default());
        assert_eq!(
            value.0.subtree_absences.load(Ordering::Relaxed) & NO_CAPTURED_REFERENCES,
            0
        );
        let mut same_facts = ValueState::new(ty, false);
        same_facts.unstored = Unstored::Unknown;
        same_facts.refine(0);
        assert_eq!(value, same_facts, "absence caches do not affect equality");
        let sparse = value.clone();
        let reference = ValueState::new(value.child_ty(ctx, payload), false);
        value.insert_child(payload, reference);
        assert!(value.has_stored_references(ctx));
        assert!(!sparse.has_stored_references(ctx));
        assert!(value.active(0));
        assert!(!value.child(ctx, payload).complete);

        let id = ValueId::from_u32(12);
        let mut visited = 0;
        value.visit_references(ctx, &mut |refs| {
            visited += 1;
            let mut rewritten = refs.clone();
            rewritten.cache = Some(id);
            Some(rewritten)
        });
        assert_eq!(
            visited, 1,
            "uninitialized inactive cells still get callbacks"
        );
        assert_eq!(value.child(ctx, payload).references.cache, Some(id));

        let retained = value.clone();
        value.children.remove_mut(&payload);
        assert!(!value.has_stored_references(ctx));
        assert!(retained.has_stored_references(ctx));
        let absent = value.clone();
        // Direct fact mutations must invalidate the certificate as well as
        // writes through insert_child; the old snapshot keeps its own facts.
        value
            .children
            .insert_mut(payload, retained.child(ctx, payload));
        assert!(value.has_stored_references(ctx));
        assert!(!absent.has_stored_references(ctx));
        assert_eq!(value, retained, "cache state is not semantic equality");
    }

    #[test]
    fn captured_arrays_preserve_reference_unions_and_implicit_cells() {
        let parsed = parse_module(
            r#"
target = "evm-ethereum-osaka"
func private %entry(v0.[objref<i256>; 3]) {
block0:
 return;
}
"#,
        )
        .unwrap();
        let ctx = &Ctx::new(&parsed.module.ctx);
        let ty = ctx.func_sig(parsed.module.funcs()[0], |sig| sig.args()[0]);
        let mut value = ValueState::new(ty, false);
        assert_eq!(value.captured(ctx), References::default());
        let empty = value.clone();
        let mut expected = References::default();
        for (index, raw_id) in [0, 1, 2].into_iter().enumerate() {
            let id = ValueId::from_u32(raw_id);
            let mut references = References::root(Root::Incoming(id));
            references.cache = Some(id);
            references.anchors.insert(Anchor {
                value: id,
                path: vec![],
            });
            let step = Step::Index(Index::Constant(index));
            value.insert_child(
                step,
                ValueState::reference(value.child_ty(ctx, step), references.clone()),
            );
            assert_eq!(value.child(ctx, step).captured(ctx), references);
            expected.views.extend(references.views);
            assert_eq!(value.captured(ctx), expected);
        }
        assert_eq!(empty.captured(ctx), References::default());
        let full = value.clone();
        value.unstored = Unstored::Unknown;
        assert_eq!(value.captured(ctx), expected, "all cells are explicit");
        let first = Step::Index(Index::Constant(0));
        value.children.remove_mut(&first);
        expected
            .views
            .retain(|view| view.place.root != Root::Incoming(ValueId::from_u32(0)));
        expected.unknown = true;
        assert_eq!(
            value.captured(ctx),
            expected,
            "implicit cells still capture"
        );
        assert!(!full.captured(ctx).unknown);
    }

    #[test]
    fn array_writes_preserve_disjoint_cells_and_weaken_symbolic_views() {
        let parsed = parse_module(
            r#"
target = "evm-ethereum-osaka"
func private %entry(v0.[i256; 4]) {
block0:
 return;
}
"#,
        )
        .unwrap();
        let ctx = &Ctx::new(&parsed.module.ctx);
        let ty = ctx.func_sig(parsed.module.funcs()[0], |sig| sig.args()[0]);
        let symbols = [ValueId::from_u32(10), ValueId::from_u32(11)];
        let indices = [
            Index::Constant(0),
            Index::Constant(2),
            Index::Symbol(symbols[0]),
            Index::Symbol(symbols[1]),
            Index::Unknown,
        ];
        for first in indices {
            for second in indices {
                for strong in [false, true] {
                    for written in [false, true] {
                        let mut value = ValueState::new(ty, true);
                        let mut physical = [true, false, true, false];
                        let mut symbolic = [true, false];
                        let mut default = true;
                        for (index, complete) in physical.iter().copied().enumerate() {
                            value.insert_child(
                                Step::Index(Index::Constant(index)),
                                ValueState::new(Type::I256, complete),
                            );
                        }
                        for (id, complete) in symbols.into_iter().zip(symbolic) {
                            value.insert_child(
                                Step::Index(Index::Symbol(id)),
                                ValueState::new(Type::I256, complete),
                            );
                        }
                        for index in [first, second] {
                            let snapshot = value.clone();
                            let before = physical;
                            value.update(ctx, &[Step::Index(index)], strong, &|child| {
                                *child = ValueState::new(Type::I256, written);
                            });
                            match index {
                                Index::Constant(index) => {
                                    physical[index] = written && (strong || physical[index]);
                                    for complete in &mut symbolic {
                                        *complete &= written;
                                    }
                                }
                                Index::Symbol(id) => {
                                    for complete in &mut physical {
                                        *complete &= written;
                                    }
                                    for (symbol, complete) in symbols.into_iter().zip(&mut symbolic)
                                    {
                                        *complete =
                                            written && (strong && symbol == id || *complete);
                                    }
                                    default &= written;
                                }
                                Index::Unknown => {
                                    for complete in physical.iter_mut().chain(&mut symbolic) {
                                        *complete &= written;
                                    }
                                    default &= written;
                                }
                            }
                            for (index, complete) in physical.iter().copied().enumerate() {
                                let step = Step::Index(Index::Constant(index));
                                assert_eq!(value.child(ctx, step).complete, complete);
                                assert_eq!(snapshot.child(ctx, step).complete, before[index]);
                            }
                            for (id, complete) in symbols.into_iter().zip(symbolic) {
                                assert_eq!(
                                    value.child(ctx, Step::Index(Index::Symbol(id))).complete,
                                    complete
                                );
                            }
                            assert_eq!(value.array_default(ctx).complete, default);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn symbolic_index_summaries_follow_nested_changes_and_preserve_snapshots() {
        let parsed = parse_module(
            r#"
target = "evm-ethereum-osaka"
type @Pair = { [i256; 4], [i256; 4] };
func private %entry(v0.@Pair) {
block0:
 return;
}
"#,
        )
        .unwrap();
        let ctx = &Ctx::new(&parsed.module.ctx);
        let ty = ctx.func_sig(parsed.module.funcs()[0], |sig| sig.args()[0]);
        let left = Step::Index(Index::Constant(0));
        let first = ValueId::from_u32(10);
        let second = ValueId::from_u32(11);
        let mut value = ValueState::new(ty, true);
        assert!(!value.has_symbolic_indices());
        let empty = value.clone();
        let mut array = value.child(ctx, left);
        for (id, complete) in [(first, false), (second, true)] {
            array.insert_child(
                Step::Index(Index::Symbol(id)),
                ValueState::new(Type::I256, complete),
            );
        }
        value.insert_child(left, array);
        assert!(value.has_symbolic_indices());
        assert!(!empty.has_symbolic_indices());
        let retained = value.clone();
        assert!(retained.child(ctx, left).child(ctx, left).complete);

        value.forget_index(ctx, first);
        let array = value.child(ctx, left);
        assert!(
            !array
                .children
                .contains_key(&Step::Index(Index::Symbol(first)))
        );
        assert!(
            array
                .children
                .contains_key(&Step::Index(Index::Symbol(second)))
        );
        assert!(
            !array.child(ctx, left).complete,
            "forgotten symbolic facts join the default"
        );
        assert!(value.has_symbolic_indices());
        value.forget_index(ctx, second);
        assert!(!value.has_symbolic_indices());
        assert!(retained.has_symbolic_indices());
        assert!(retained.child(ctx, left).child(ctx, left).complete);
        let no_symbols = value.clone();
        value.forget_index(ctx, first);
        assert!(Arc::ptr_eq(&value.0, &no_symbols.0));

        value.children.insert_mut(left, retained.child(ctx, left));
        assert!(value.has_symbolic_indices());
        assert!(!no_symbols.has_symbolic_indices());

        let mut unique = ValueState::new(ty, true);
        assert!(!unique.has_symbolic_indices());
        unique.children.insert_mut(left, retained.child(ctx, left));
        assert!(
            unique.has_symbolic_indices(),
            "unique mutations invalidate too"
        );
    }

    #[test]
    fn snapshots_isolate_nested_writes_and_share_unchanged_subtrees() {
        let parsed = parse_module(
            r#"
target = "evm-ethereum-osaka"
type @E = enum { #None, #Some(objref<i256>) };
type @Pair = { @E, @E };
func private %entry(v0.@Pair) {
block0:
 return;
}
"#,
        )
        .unwrap();
        let ctx = &Ctx::new(&parsed.module.ctx);
        let ty = ctx.func_sig(parsed.module.funcs()[0], |sig| sig.args()[0]);
        let left = Step::Index(Index::Constant(0));
        let right = Step::Index(Index::Constant(1));
        let payload = Step::Payload(1, 0);
        let old_refs = References::root(Root::Recent(ValueId::from_u32(10)));
        let new_refs = References::root(Root::Recent(ValueId::from_u32(11)));
        let mut original = ValueState::new(ty, false);
        for step in [left, right] {
            original.update(ctx, &[step], true, &|value| value.refine(1));
            original.update(ctx, &[step, payload], true, &|value| {
                *value = ValueState::reference(value.ty, old_refs.clone());
            });
        }
        let mut unchanged = original.clone();
        unchanged.forget_index(ctx, ValueId::from_u32(12));
        let mut visited = 0;
        unchanged.visit_references(ctx, &mut |refs| {
            visited += 1;
            refs.without_binding(ValueId::from_u32(12))
        });
        assert_eq!(visited, 2);
        assert!(Arc::ptr_eq(&original.0, &unchanged.0));

        let mut forgotten = original.clone();
        forgotten.forget(ctx);
        assert!(!forgotten.readable(ctx));
        assert!(original.readable(ctx));
        let mut forgotten_again = forgotten.clone();
        forgotten_again.forget(ctx);
        assert!(Arc::ptr_eq(&forgotten.0, &forgotten_again.0));
        assert!(forgotten.at(ctx, &[left, payload]).references.unknown);
        assert_eq!(original.at(ctx, &[left, payload]).references, old_refs);

        let mut cleared = original.clone();
        cleared.clear_readability();
        let mut cleared_again = cleared.clone();
        cleared_again.clear_readability();
        assert!(Arc::ptr_eq(&cleared.0, &cleared_again.0));
        assert!(!cleared.readable(ctx));
        assert_eq!(cleared.at(ctx, &[left, payload]).references, old_refs);

        let mut updated = original.clone();
        assert!(Arc::ptr_eq(&original.0, &updated.0));
        let read = updated.at(ctx, &[left, payload]);
        assert!(Arc::ptr_eq(
            &read.0,
            &original
                .children
                .get(&left)
                .unwrap()
                .children
                .get(&payload)
                .unwrap()
                .0
        ));

        updated.update(ctx, &[left, payload], true, &|value| {
            value.references = new_refs.clone();
        });
        assert_eq!(original.at(ctx, &[left, payload]).references, old_refs);
        assert_eq!(updated.at(ctx, &[left, payload]).references, new_refs);
        assert!(Arc::ptr_eq(
            &original.children.get(&right).unwrap().0,
            &updated.children.get(&right).unwrap().0
        ));
        updated.update(ctx, &[left], true, &|value| value.set_tag(ctx, 0));
        assert!(original.child(ctx, left).active(1));
        assert!(updated.child(ctx, left).active(0));
        assert!(original.readable(ctx));
        assert!(updated.readable(ctx));

        let scalar = ValueState::new(Type::I256, true);
        let mut copy = scalar.clone();
        copy.forget_index(ctx, ValueId::from_u32(10));
        copy.visit_references(ctx, &mut |_| panic!("scalar has no references"));
        assert!(Arc::ptr_eq(&scalar.0, &copy.0));
    }
}
