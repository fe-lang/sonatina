use std::{io, sync::Arc};

use cranelift_entity::SecondaryMap;
use rustc_hash::FxHashMap;

use smallvec::SmallVec;

use super::{BlockId, DataFlowGraph, InstId, Layout, Type, ValueId};
use crate::{InstSetBase, Linkage, ir_writer::IrWrite, module::ModuleCtx};

/// Optimization hint attached to a loop header block.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum LoopUnrollHint {
    #[default]
    Auto,
    /// Request full unrolling up to the generalized unroller's hard caps.
    Always,
    /// Prevent automatic loop unrolling.
    Never,
}

#[derive(Clone, Debug, Default)]
pub struct InstAttribution {
    frontend_origin: Option<Arc<str>>,
    provenance: Option<Arc<str>>,
}

#[derive(Clone)]
pub struct Function {
    pub arg_values: smallvec::SmallVec<[ValueId; 8]>,
    pub dfg: DataFlowGraph,
    pub layout: Layout,
    inst_attribution: SecondaryMap<InstId, InstAttribution>,
    /// Object reference arguments marked `noalias`; see [`Self::is_noalias_arg`].
    noalias_args: SmallVec<[ValueId; 4]>,
    /// Per-block loop unroll hints keyed by loop header block.
    loop_unroll_hints: FxHashMap<BlockId, LoopUnrollHint>,
}

impl Function {
    pub fn new(ctx: &ModuleCtx, sig: &Signature) -> Self {
        let mut dfg = DataFlowGraph::new(ctx.clone());
        let arg_values = sig
            .args()
            .iter()
            .enumerate()
            .map(|(idx, arg_ty)| {
                let value = dfg.make_arg_value(*arg_ty, idx);
                dfg.make_value(value)
            })
            .collect();

        Self {
            arg_values,
            dfg,
            layout: Layout::default(),
            inst_attribution: SecondaryMap::new(),
            noalias_args: SmallVec::new(),
            loop_unroll_hints: FxHashMap::default(),
        }
    }

    pub fn loop_unroll_hint(&self, block: BlockId) -> LoopUnrollHint {
        self.loop_unroll_hints
            .get(&block)
            .copied()
            .unwrap_or(LoopUnrollHint::Auto)
    }

    pub fn set_loop_unroll_hint(&mut self, block: BlockId, hint: LoopUnrollHint) {
        if hint == LoopUnrollHint::Auto {
            self.loop_unroll_hints.remove(&block);
        } else {
            self.loop_unroll_hints.insert(block, hint);
        }
    }

    pub fn clear_loop_unroll_hint(&mut self, block: BlockId) {
        self.loop_unroll_hints.remove(&block);
    }

    pub fn has_loop_unroll_hints(&self) -> bool {
        !self.loop_unroll_hints.is_empty()
    }

    /// Moves any loop unroll hint from `from` to `to`, overwriting any stale
    /// hint on `to` (e.g. when `LoopRotate` promotes `body` to become the loop's
    /// new header).
    pub fn move_loop_unroll_hint(&mut self, from: BlockId, to: BlockId) {
        match self.loop_unroll_hints.remove(&from) {
            Some(hint) => {
                self.loop_unroll_hints.insert(to, hint);
            }
            None => {
                self.loop_unroll_hints.remove(&to);
            }
        }
    }

    /// Merges any non-`Auto` loop unroll hint from a multi-predecessor bridge
    /// header `from` into `to`. If both blocks carry conflicting hints, `Never`
    /// wins so a conservative suppression is never overridden.
    pub fn merge_loop_unroll_hint(&mut self, from: BlockId, to: BlockId) {
        if let Some(hint) = self.loop_unroll_hints.remove(&from) {
            match self.loop_unroll_hints.get(&to).copied() {
                None => {
                    self.loop_unroll_hints.insert(to, hint);
                }
                Some(existing) if existing != hint => {
                    self.loop_unroll_hints.insert(to, LoopUnrollHint::Never);
                }
                Some(_) => {}
            }
        }
    }

    pub fn import_loop_unroll_hint_from(&mut self, source: &Function, from: BlockId, to: BlockId) {
        let hint = source.loop_unroll_hint(from);
        if hint != LoopUnrollHint::Auto {
            self.set_loop_unroll_hint(to, hint);
        }
    }

    pub fn ctx(&self) -> &ModuleCtx {
        &self.dfg.ctx
    }

    /// Whether `value` is a `noalias` object reference argument: while the
    /// function runs, its object is accessed only through references derived
    /// from it, unless no access writes. Like LLVM's `noalias`, this binds the
    /// caller; a transformation that rebuilds an argument drops the mark.
    pub fn is_noalias_arg(&self, value: ValueId) -> bool {
        self.noalias_args.contains(&value)
    }

    /// Marks argument `value` `noalias`; see [`Self::is_noalias_arg`].
    pub fn set_noalias_arg(&mut self, value: ValueId) {
        debug_assert!(self.arg_values.contains(&value));
        if !self.noalias_args.contains(&value) {
            self.noalias_args.push(value);
        }
    }

    pub fn set_inst_frontend_origin(&mut self, inst: InstId, origin: Arc<str>) {
        self.inst_attribution[inst].frontend_origin = Some(origin);
    }

    pub fn inst_frontend_origin(&self, inst: InstId) -> Option<&str> {
        self.inst_attribution
            .get(inst)
            .and_then(|attribution| attribution.frontend_origin.as_deref())
    }

    pub fn set_inst_provenance(&mut self, inst: InstId, provenance: String) {
        self.inst_attribution[inst].provenance = Some(Arc::from(provenance));
    }

    pub fn inst_provenance(&self, inst: InstId) -> Option<&str> {
        self.inst_attribution
            .get(inst)
            .and_then(|attribution| attribution.provenance.as_deref())
    }

    fn clear_inst_attribution(&mut self, inst: InstId) {
        self.inst_attribution[inst] = InstAttribution::default();
    }

    pub fn inst_attribution(&self, inst: InstId) -> InstAttribution {
        self.inst_attribution.get(inst).cloned().unwrap_or_default()
    }

    pub fn apply_inst_attribution(&mut self, inst: InstId, attribution: &InstAttribution) {
        self.inst_attribution[inst] = attribution.clone();
    }

    pub fn propagate_inst_attribution(&mut self, new_inst: InstId, source_inst: InstId) {
        let attribution = self.inst_attribution(source_inst);
        self.apply_inst_attribution(new_inst, &attribution);
    }

    pub fn import_inst_attribution_from(&mut self, source: &Function, from: InstId, to: InstId) {
        let attribution = source.inst_attribution(from);
        self.apply_inst_attribution(to, &attribution);
    }

    pub fn import_inst_frontend_origin_from(
        &mut self,
        source: &Function,
        from: InstId,
        to: InstId,
    ) {
        if let Some(origin) = source
            .inst_attribution
            .get(from)
            .and_then(|attribution| attribution.frontend_origin.clone())
        {
            self.inst_attribution[to].frontend_origin = Some(origin);
        }
    }

    pub fn inst_set(&self) -> &'static dyn InstSetBase {
        self.dfg.inst_set()
    }

    pub fn erase_inst(&mut self, inst: InstId) {
        assert!(self.layout.has_inst_slot(inst));
        assert!(
            !self.layout.is_inst_inserted(inst),
            "instruction {inst:?} must be detached before erase"
        );
        // Some transformations detach instructions without keeping `dfg.users` up-to-date.
        // Rebuild on-demand so deletion does not spuriously panic on stale users.
        if inst_results_have_stale_users(self, &[inst]) {
            self.rebuild_users();
        }
        self.clear_inst_attribution(inst);
        self.dfg.delete_inst(inst);
    }

    pub fn erase_insts(&mut self, insts: &[InstId]) {
        for &inst in insts {
            assert!(self.layout.has_inst_slot(inst));
            assert!(
                !self.layout.is_inst_inserted(inst),
                "instruction {inst:?} must be detached before erase"
            );
        }

        if inst_results_have_stale_users(self, insts) {
            self.rebuild_users();
        }

        for &inst in insts {
            self.dfg.untrack_inst(inst);
        }

        for &inst in insts {
            self.clear_inst_attribution(inst);
            self.dfg.delete_inst(inst);
        }
    }

    pub fn erase_block(&mut self, block: BlockId) {
        assert!(self.layout.has_block_slot(block));
        assert!(
            !self.layout.is_block_inserted(block),
            "block {block:?} must be detached before erase"
        );
        assert!(
            self.layout.try_first_inst_of(block) == Some(None),
            "block {block:?} must be empty before erase"
        );
        self.loop_unroll_hints.remove(&block);
        self.dfg.delete_block(block);
    }

    /// Recompute `dfg.users` from scratch using all live DFG instructions.
    ///
    /// Call this after passes that may leave stale user entries.
    pub fn rebuild_users(&mut self) {
        self.dfg.clear_users();
        let insts: Vec<_> = self.dfg.inst_ids().collect();
        for inst in insts {
            self.dfg.attach_user(inst);
        }
    }
}

fn inst_results_have_stale_users(func: &Function, insts: &[InstId]) -> bool {
    fn inst_uses_value(func: &Function, user: InstId, value: ValueId) -> bool {
        let mut uses = false;
        func.dfg.inst(user).for_each_value(&mut |v| {
            uses |= v == value;
        });
        uses
    }

    insts.iter().copied().any(|inst| {
        func.dfg.inst_results(inst).iter().copied().any(|value| {
            func.dfg
                .users(value)
                .copied()
                .any(|user| !func.dfg.has_inst(user) || !inst_uses_value(func, user, value))
        })
    })
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use crate::{
        Immediate, Linkage, Signature, Type, builder::test_util::test_module_builder,
        func_cursor::InstInserter, inst::arith::Add,
    };

    #[test]
    fn erase_inst_rebuilds_stale_users_from_mutated_instructions() {
        let mb = test_module_builder();
        let sig = Signature::new_unit("test_func", Linkage::Public, &[]);
        let func_ref = mb.declare_function(sig).unwrap();

        let mut builder = mb.func_builder::<InstInserter>(func_ref);
        let entry = builder.append_block();
        builder.switch_to_block(entry);

        let lhs = builder.make_imm_value(Immediate::I32(1));
        let rhs = builder.make_imm_value(Immediate::I32(2));
        let has_add = builder.inst_set().has_add().unwrap();

        let produced = builder.insert_inst(Add::new(has_add, lhs, rhs), Type::I32);
        let producer_inst = builder.func.dfg.value_inst(produced).unwrap();

        let consumed = builder.insert_inst(Add::new(has_add, produced, lhs), Type::I32);
        let consumer_inst = builder.func.dfg.value_inst(consumed).unwrap();

        builder.insert_return_unit();
        builder.seal_all();

        // Rewrite the consumer to stop using the producer without repairing `dfg.users`.
        builder
            .func
            .dfg
            .inst_mut(consumer_inst)
            .for_each_value_mut(&mut |value| {
                if *value == produced {
                    *value = lhs;
                }
            });

        builder.func.layout.remove_inst(producer_inst);

        // Previously this would panic in `DataFlowGraph::delete_inst` because the producer result
        // still had a stale tracked user entry for the mutated consumer.
        builder.func.erase_inst(producer_inst);

        assert!(!builder.func.dfg.has_inst(producer_inst));
    }

    #[test]
    #[should_panic(expected = "with live result users")]
    fn erase_inst_keeps_detached_live_users_tracked() {
        let mb = test_module_builder();
        let sig = Signature::new_unit("test_func", Linkage::Public, &[]);
        let func_ref = mb.declare_function(sig).unwrap();

        let mut builder = mb.func_builder::<InstInserter>(func_ref);
        let entry = builder.append_block();
        builder.switch_to_block(entry);

        let lhs = builder.make_imm_value(Immediate::I32(1));
        let rhs = builder.make_imm_value(Immediate::I32(2));
        let has_add = builder.inst_set().has_add().unwrap();

        let produced = builder.insert_inst(Add::new(has_add, lhs, rhs), Type::I32);
        let producer_inst = builder.func.dfg.value_inst(produced).unwrap();

        let consumed = builder.insert_inst(Add::new(has_add, produced, lhs), Type::I32);
        let consumer_inst = builder.func.dfg.value_inst(consumed).unwrap();

        builder.insert_return_unit();
        builder.seal_all();

        builder.func.layout.remove_inst(consumer_inst);
        builder.func.layout.remove_inst(producer_inst);

        builder.func.erase_inst(producer_inst);
    }

    #[test]
    fn erase_insts_untracks_batch_before_delete() {
        let mb = test_module_builder();
        let sig = Signature::new_unit("test_func", Linkage::Public, &[]);
        let func_ref = mb.declare_function(sig).unwrap();

        let mut builder = mb.func_builder::<InstInserter>(func_ref);
        let entry = builder.append_block();
        builder.switch_to_block(entry);

        let lhs = builder.make_imm_value(Immediate::I32(1));
        let rhs = builder.make_imm_value(Immediate::I32(2));
        let has_add = builder.inst_set().has_add().unwrap();

        let produced = builder.insert_inst(Add::new(has_add, lhs, rhs), Type::I32);
        let producer_inst = builder.func.dfg.value_inst(produced).unwrap();

        let consumed = builder.insert_inst(Add::new(has_add, produced, lhs), Type::I32);
        let consumer_inst = builder.func.dfg.value_inst(consumed).unwrap();

        builder.insert_return_unit();
        builder.seal_all();

        builder.func.layout.remove_inst(consumer_inst);
        builder.func.layout.remove_inst(producer_inst);
        builder.func.erase_insts(&[producer_inst, consumer_inst]);

        assert!(!builder.func.dfg.has_inst(producer_inst));
        assert!(!builder.func.dfg.has_inst(consumer_inst));
    }

    #[test]
    fn attribution_is_shared_and_cleared_with_the_instruction() {
        let mb = test_module_builder();
        let sig = Signature::new_unit("test_func", Linkage::Public, &[]);
        let func_ref = mb.declare_function(sig).unwrap();

        let mut builder = mb.func_builder::<InstInserter>(func_ref);
        let entry = builder.append_block();
        builder.switch_to_block(entry);

        let lhs = builder.make_imm_value(Immediate::I32(1));
        let rhs = builder.make_imm_value(Immediate::I32(2));
        let has_add = builder.inst_set().has_add().unwrap();
        let first = builder.insert_inst(Add::new(has_add, lhs, rhs), Type::I32);
        let first_inst = builder.func.dfg.value_inst(first).unwrap();
        let second = builder.insert_inst(Add::new(has_add, first, lhs), Type::I32);
        let second_inst = builder.func.dfg.value_inst(second).unwrap();

        let origin: Arc<str> = Arc::from("fake-dsl://module::expr@7");
        builder
            .func
            .set_inst_frontend_origin(first_inst, Arc::clone(&origin));
        builder
            .func
            .propagate_inst_attribution(second_inst, first_inst);

        assert_eq!(
            builder.func.inst_frontend_origin(second_inst),
            Some("fake-dsl://module::expr@7")
        );
        assert!(Arc::ptr_eq(
            builder.func.inst_attribution[first_inst]
                .frontend_origin
                .as_ref()
                .unwrap(),
            builder.func.inst_attribution[second_inst]
                .frontend_origin
                .as_ref()
                .unwrap()
        ));

        builder.func.layout.remove_inst(second_inst);
        builder.func.erase_inst(second_inst);
        assert_eq!(builder.func.inst_frontend_origin(second_inst), None);
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Signature {
    /// Name of the function.
    name: String,

    /// Linkage of the function.
    linkage: Linkage,

    args: SmallVec<[Type; 8]>,
    ret_tys: SmallVec<[Type; 2]>,

    /// The sorted indices of the arguments marked `nocapture`; see
    /// [`Self::is_nocapture_arg`].
    nocapture_args: SmallVec<[usize; 4]>,

    /// The sorted indices of the arguments marked `readonly`; see
    /// [`Self::is_readonly_arg`].
    readonly_args: SmallVec<[usize; 4]>,

    /// Whether calls may pass arguments after `args`; see
    /// [`Self::is_variadic`].
    variadic: bool,
}

impl Signature {
    pub fn new(name: &str, linkage: Linkage, args: &[Type], ret_tys: &[Type]) -> Self {
        Self {
            name: name.to_string(),
            linkage,
            args: args.into(),
            ret_tys: ret_tys.into(),
            nocapture_args: SmallVec::new(),
            readonly_args: SmallVec::new(),
            variadic: false,
        }
    }

    /// This signature with argument types `args` and return types `ret_tys`,
    /// for a rewrite that keeps each argument in place, so its `nocapture`
    /// and `readonly` marks too.
    pub fn with_types(&self, args: &[Type], ret_tys: &[Type]) -> Self {
        debug_assert_eq!(args.len(), self.args.len());
        Self {
            args: args.into(),
            ret_tys: ret_tys.into(),
            ..self.clone()
        }
    }

    pub fn new_unit(name: &str, linkage: Linkage, args: &[Type]) -> Self {
        Self::new(name, linkage, args, &[])
    }

    pub fn new_single(name: &str, linkage: Linkage, args: &[Type], ret_ty: Type) -> Self {
        Self::new(name, linkage, args, &[ret_ty])
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn linkage(&self) -> Linkage {
        self.linkage
    }

    pub fn update_linkage(&mut self, linkage: Linkage) {
        self.linkage = linkage;
    }

    pub fn args(&self) -> &[Type] {
        &self.args
    }

    /// Whether this is the signature of a C variadic function: a call passes
    /// `args` and may pass more arguments after them, each an `i32`, an `i64`
    /// or a pointer. Only an external function can be variadic.
    pub fn is_variadic(&self) -> bool {
        self.variadic
    }

    /// Makes this signature variadic or not; see [`Self::is_variadic`].
    pub fn set_variadic(&mut self, variadic: bool) {
        self.variadic = variadic;
    }

    /// Whether argument `idx` is a `nocapture` object reference: no reference
    /// to its object, or to an object reached through it, outlives the call,
    /// whether kept in memory, as a raw address or in a result. Like
    /// `noalias`, the mark is trusted; it binds the callee, and a
    /// transformation that rebuilds an argument drops it.
    pub fn is_nocapture_arg(&self, idx: usize) -> bool {
        self.nocapture_args.binary_search(&idx).is_ok()
    }

    /// The indices of the `nocapture` arguments, in order.
    pub fn nocapture_args(&self) -> impl Iterator<Item = usize> + '_ {
        self.nocapture_args.iter().copied()
    }

    /// Marks argument `idx` `nocapture`; see [`Self::is_nocapture_arg`].
    pub fn set_nocapture_arg(&mut self, idx: usize) {
        debug_assert!(idx < self.args.len());
        if let Err(pos) = self.nocapture_args.binary_search(&idx) {
            self.nocapture_args.insert(pos, idx);
        }
    }

    /// Whether argument `idx` is a `readonly` object reference: while the
    /// call runs, nothing writes its object through it or through a reference
    /// or raw pointer derived from it, whether the callee or a function it
    /// calls. The object may still change through another alias, such as
    /// another argument or memory it was published to, and objects reached
    /// through references held in it are not covered. Like `nocapture`, the
    /// mark is trusted; it binds the callee, and a transformation that
    /// rebuilds an argument drops it.
    pub fn is_readonly_arg(&self, idx: usize) -> bool {
        self.readonly_args.binary_search(&idx).is_ok()
    }

    /// The indices of the `readonly` arguments, in order.
    pub fn readonly_args(&self) -> impl Iterator<Item = usize> + '_ {
        self.readonly_args.iter().copied()
    }

    /// Marks argument `idx` `readonly`; see [`Self::is_readonly_arg`].
    pub fn set_readonly_arg(&mut self, idx: usize) {
        debug_assert!(idx < self.args.len());
        if let Err(pos) = self.readonly_args.binary_search(&idx) {
            self.readonly_args.insert(pos, idx);
        }
    }

    /// Marks this signature's arguments as `other`'s are, each mark of
    /// `other`'s argument `idx` on argument `new_arg(idx)`, for a rewrite
    /// that passes that argument on unchanged there. A mark of an argument
    /// it passes on nowhere is dropped.
    pub fn mark_args_as(&mut self, other: &Signature, new_arg: impl Fn(usize) -> Option<usize>) {
        for idx in other.nocapture_args().filter_map(&new_arg) {
            self.set_nocapture_arg(idx);
        }
        for idx in other.readonly_args().filter_map(&new_arg) {
            self.set_readonly_arg(idx);
        }
    }

    /// Writes the marks of argument `idx`, each followed by a space.
    pub(crate) fn write_arg_marks(&self, w: &mut impl io::Write, idx: usize) -> io::Result<()> {
        if self.is_nocapture_arg(idx) {
            write!(w, "nocapture ")?;
        }
        if self.is_readonly_arg(idx) {
            write!(w, "readonly ")?;
        }
        Ok(())
    }

    pub fn ret_tys(&self) -> &[Type] {
        &self.ret_tys
    }

    pub fn returns_unit(&self) -> bool {
        self.ret_tys.is_empty()
    }

    pub fn returns_single(&self) -> bool {
        self.ret_tys.len() == 1
    }

    pub fn single_ret_ty(&self) -> Option<Type> {
        (self.ret_tys.len() == 1).then(|| self.ret_tys[0])
    }

    pub fn ret_ty(&self) -> Type {
        match self.ret_tys.as_slice() {
            [] => Type::Unit,
            [ret_ty] => *ret_ty,
            _ => panic!("ret_ty called on multi-return signature {}", self.name),
        }
    }

    pub fn func_ptr_type(&self, ctx: &ModuleCtx) -> Type {
        ctx.with_ty_store_mut(|s| {
            let func_ty = s.make_func(&self.args, &self.ret_tys);
            s.make_ptr(func_ty)
        })
    }
}

impl<Ctx> IrWrite<Ctx> for Signature
where
    Ctx: AsRef<ModuleCtx>,
{
    fn write<W>(&self, w: &mut W, ctx: &Ctx) -> io::Result<()>
    where
        W: io::Write,
    {
        self.linkage.write(w, ctx)?;
        write!(w, " %{}(", self.name)?;
        for (idx, arg) in self.args.iter().enumerate() {
            if idx > 0 {
                write!(w, ", ")?;
            }
            self.write_arg_marks(w, idx)?;
            arg.write(w, ctx)?;
        }
        if self.variadic {
            if !self.args.is_empty() {
                write!(w, ", ")?;
            }
            write!(w, "...")?;
        }
        write!(w, ")")?;

        match self.ret_tys.as_slice() {
            [] => {}
            [ret_ty] => {
                write!(w, " -> ")?;
                ret_ty.write(w, ctx)?;
            }
            ret_tys => {
                write!(w, " -> (")?;
                ret_tys.write_with_delim(w, ", ", ctx)?;
                write!(w, ")")?;
            }
        }

        Ok(())
    }
}
