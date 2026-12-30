mod abi;
mod black_box;
mod carry;
mod division;
mod enums;
mod fold;
mod frame;
mod globals;
mod i256;
mod memory;
mod ownership;
mod parts;
mod phi;
mod prediction;
mod scalar;
mod sha256;
mod tail;
mod values;

use std::collections::{HashMap, HashSet};

use cranelift_codegen::{
    Context,
    control::ControlPlane,
    ir::{
        self as clif, ArgumentPurpose, InstBuilder, MemFlagsData, TrapCode,
        condcodes::{FloatCC, IntCC},
    },
    isa::CallConv,
    settings,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Switch};
use cranelift_module::{
    DataDescription, DataId, FuncId, Linkage, Module as ClifModule, ModuleReloc,
};

use sonatina_codegen::analysis::{arg_writes::ArgWrites, known_bits::KnownBitsQuery};
use sonatina_ir::{
    BlockId, ControlFlowGraph, Function, Immediate, Linkage as SonatinaLinkage, Module, Type, U256,
    Value, ValueId,
    inst::{
        InstId, control_flow,
        data::{ObjIndex, ObjProj, SymbolRef},
        inst_set::InstSetExt,
        native::inst_set::NativeInstKind,
    },
    isa::native::inst_set as native_inst_set,
    module::{FuncHints, FuncRef},
    parallel,
};
use sonatina_triple::TargetTriple;

use self::{
    abi::*,
    black_box::BlackBoxBarrier,
    carry::CarryChains,
    division::{Divider, DividerCall, Numerator, addmod, div_rem, div_rem_i128, mulmod},
    enums::{store_tag, store_variant, tag_clif_type, variant_field_offset},
    frame::{CallFacts, FrameSlots},
    globals::*,
    i256::*,
    memory::*,
    ownership::Ownership,
    parts::*,
    phi::Edges,
    prediction::{BranchPrediction, propagate_cold_blocks},
    scalar::*,
    sha256::Sha256Words,
    tail::{TailCalls, tail_call_args},
    values::*,
};

/// The host allocator, which dynamic allocations call.
const HOST_ALLOCATOR: &str = "malloc";
/// Native runtime hooks synthesized by the Cranelift backend when referenced.
const NATIVE_FRAME_POINTER_HOOK: &str = "__fe_native_frame_pointer";
const NATIVE_SYMTAB_ENTRIES_HOOK: &str = "__fe_native_symtab_entries";
const NATIVE_SYMTAB_LEN_HOOK: &str = "__fe_native_symtab_len";
const NATIVE_SYMTAB_NAMES_HOOK: &str = "__fe_native_symtab_names";

#[derive(Clone, Copy, PartialEq, Eq)]
enum NativeRuntimeHook {
    FramePointer,
    SymtabEntries,
    SymtabLen,
    SymtabNames,
}

impl NativeRuntimeHook {
    fn from_name(name: &str) -> Option<Self> {
        match name {
            NATIVE_FRAME_POINTER_HOOK => Some(Self::FramePointer),
            NATIVE_SYMTAB_ENTRIES_HOOK => Some(Self::SymtabEntries),
            NATIVE_SYMTAB_LEN_HOOK => Some(Self::SymtabLen),
            NATIVE_SYMTAB_NAMES_HOOK => Some(Self::SymtabNames),
            _ => None,
        }
    }

    fn symbol(self) -> &'static str {
        match self {
            Self::FramePointer => NATIVE_FRAME_POINTER_HOOK,
            Self::SymtabEntries => NATIVE_SYMTAB_ENTRIES_HOOK,
            Self::SymtabLen => NATIVE_SYMTAB_LEN_HOOK,
            Self::SymtabNames => NATIVE_SYMTAB_NAMES_HOOK,
        }
    }

    fn is_symtab(self) -> bool {
        matches!(
            self,
            Self::SymtabEntries | Self::SymtabLen | Self::SymtabNames
        )
    }
}

/// The flags of a load that Sonatina IR performs. Sonatina IR defines no
/// trapping memory access and nothing handles memory faults, so no load traps.
/// Saying so lets Cranelift move a load past other loads to its use.
const LOAD_FLAGS: MemFlagsData = MemFlagsData::new().with_notrap();

/// The object symbols of a module's functions and globals.
///
/// An object has one namespace, and resolves a call the backend makes on its
/// own (Cranelift's libcalls and the host allocator) to any symbol of that
/// name it defines, private ones included. A private function or global keeps
/// its name only if nothing else in the object needs it, and otherwise takes
/// another one.
struct ObjectSymbols {
    /// Every name in the module, and each new one, which a new one must avoid.
    names: HashSet<String>,
    /// The names no further private symbol can take.
    occupied: HashSet<String>,
}

impl ObjectSymbols {
    fn new(module: &Module) -> Self {
        let libcall_names = cranelift_module::default_libcall_names();
        let mut occupied = clif::LibCall::all_libcalls()
            .iter()
            .map(|&libcall| libcall_names(libcall))
            .chain([
                HOST_ALLOCATOR.to_string(),
                NATIVE_FRAME_POINTER_HOOK.to_string(),
                NATIVE_SYMTAB_ENTRIES_HOOK.to_string(),
                NATIVE_SYMTAB_LEN_HOOK.to_string(),
                NATIVE_SYMTAB_NAMES_HOOK.to_string(),
            ])
            .collect::<HashSet<_>>();
        let mut names = occupied.clone();
        for func_ref in module.funcs() {
            let name = module.ctx.func_sig(func_ref, |sig| sig.name().to_string());
            if module.ctx.func_linkage(func_ref) != SonatinaLinkage::Private {
                occupied.insert(name.clone());
            }
            names.insert(name);
        }
        module.ctx.with_gv_store(|globals| {
            for global in globals.all_gv_refs() {
                let data = globals.gv_data(global);
                if data.linkage != SonatinaLinkage::Private {
                    occupied.insert(data.symbol.clone());
                }
                names.insert(data.symbol.clone());
            }
        });
        Self { names, occupied }
    }

    fn symbol(&mut self, name: &str, linkage: Linkage) -> String {
        if linkage != Linkage::Local || self.occupied.insert(name.to_string()) {
            return name.to_string();
        }
        let symbol = (1..)
            .map(|suffix| format!("{name}.{suffix}"))
            .find(|symbol| !self.names.contains(symbol))
            .expect("some suffix is free");
        self.names.insert(symbol.clone());
        symbol
    }
}

pub(super) fn translate_module(
    module: &Module,
    clif_module: &mut impl ClifModule,
) -> Result<HashMap<String, FuncId>, String> {
    let mut symbols = ObjectSymbols::new(module);
    let data_ids = define_globals(&module.ctx, &mut symbols, clif_module)?;

    let funcs = module.funcs();
    let referenced_funcs = collect_referenced_funcs(module);
    let mut divider = Divider::default();
    let mut black_box = BlackBoxBarrier::default();
    let tail_calls = TailCalls::new(module);
    let ownership = Ownership::new(module, &tail_calls);
    let arg_writes = ArgWrites::new(module);
    let mut function_tables = HashMap::new();
    let signatures = funcs
        .iter()
        .map(|&func_ref| {
            clif_signature(module, func_ref, &tail_calls, clif_module).map(|sig| (func_ref, sig))
        })
        .collect::<Result<HashMap<_, _>, _>>()?;

    let mut translated = Vec::new();
    let mut cold = Vec::new();
    for &func_ref in &funcs {
        let name = module.ctx.func_sig(func_ref, |sig| sig.name().to_string());
        let ctx =
            module
                .func_store
                .try_view(func_ref, |function| -> Result<Option<Context>, String> {
                    if module.ctx.func_linkage(func_ref).is_external() {
                        return Ok(None);
                    }
                    if function.layout.entry_block().is_none() {
                        return Ok(None);
                    }
                    divider.start_function();
                    black_box.start_function();
                    translate_function(
                        module,
                        function,
                        func_ref,
                        &tail_calls,
                        &ownership,
                        &arg_writes,
                        &mut function_tables,
                        &signatures,
                        &data_ids,
                        &mut divider,
                        &mut black_box,
                        clif_module,
                    )
                    .map(Some)
                });
        match ctx {
            Some(Ok(Some(ctx))) => {
                let function = (
                    format!("function {name}"),
                    Definition::Function(func_ref),
                    ctx,
                );
                if module.ctx.func_hints(func_ref).contains(FuncHints::COLD) {
                    cold.push(function);
                } else {
                    translated.push(function);
                }
            }
            Some(Ok(None)) | None => {}
            Some(Err(error)) => {
                return Err(format!("failed to translate function {name}: {error}"));
            }
        }
    }
    translated.extend(
        divider
            .finish(clif_module)
            .into_iter()
            .map(|(func_id, ctx)| ("the divider".to_string(), Definition::Helper(func_id), ctx)),
    );
    translated.extend(
        black_box
            .finish(clif_module)
            .into_iter()
            .map(|(func_id, ctx)| {
                (
                    "the black box".to_string(),
                    Definition::Helper(func_id),
                    ctx,
                )
            }),
    );
    // Cold functions go last, so the rest of the code stays together.
    translated.extend(cold);

    // Functions compile independently; defining them in order keeps the
    // output deterministic.
    let isa = clif_module.isa();
    // Cranelift reports each function's minimum alignment, one byte on x64.
    // Placing functions at the ISA's preferred alignment, as Wasmtime does,
    // keeps a function's hot code from moving with every change elsewhere.
    let preferred_alignment = isa.function_alignment().preferred;
    // SP1 decodes every word of executable text as an instruction, but the
    // object writer and the linker pad alignment gaps with zeros, which do not
    // decode. A zkVM has no cache lines, and RV64IM's four-byte instructions at
    // the preferred four-byte alignment leave no gaps.
    let cache_line = (module.ctx.triple != TargetTriple::SP1).then_some(CACHE_LINE);
    let compiled = parallel::map_owned(
        &module.func_store,
        translated,
        |(name, definition, mut ctx)| {
            let compiled = ctx
                .compile(isa, &mut ControlPlane::default())
                .map(|_| ())
                .map_err(|error| error.inner.to_string());
            (name, definition, ctx, compiled)
        },
    );
    let mut definitions = Vec::with_capacity(compiled.len());
    for (name, definition, ctx, compiled) in compiled {
        if let Err(error) = compiled {
            eprintln!("[cranelift] CLIF IR (error):\n{}", ctx.func.display());
            return Err(format!("cranelift failed to compile {name}: {error}"));
        }
        definitions.push((name, definition, ctx));
    }

    // A private function with the machine code of an earlier one is that one:
    // it takes no symbol, and its callers and table entries take the earlier
    // one's. Cold functions come last, so a group's body is a hot one if any
    // is. An unoptimized build keeps every function, and so its name in
    // profiles and backtraces.
    let duplicates =
        if isa.flags().opt_level() == settings::OptLevel::None {
            HashMap::new()
        } else {
            fold::duplicates(definitions.iter().filter_map(
                |(_, definition, ctx)| match *definition {
                    Definition::Function(func_ref)
                        if module.ctx.func_linkage(func_ref).is_private() =>
                    {
                        Some((func_ref, ctx))
                    }
                    Definition::Function(_) | Definition::Helper(_) => None,
                },
            ))
        };
    let mut func_ids = HashMap::new();
    let mut synthesized_hooks = Vec::new();
    for &func_ref in &funcs {
        if duplicates.contains_key(&func_ref) {
            continue;
        }
        let name = module.ctx.func_sig(func_ref, |sig| sig.name().to_string());
        let hook = if module.ctx.func_linkage(func_ref).is_external() {
            NativeRuntimeHook::from_name(&name)
        } else {
            None
        };
        let (linkage, decl_name) = if let Some(hook) = hook {
            if !referenced_funcs.contains(&func_ref) {
                continue;
            }
            if module.ctx.triple == TargetTriple::SP1 {
                return Err(format!(
                    "native runtime hook {} is unavailable on SP1",
                    hook.symbol()
                ));
            }
            validate_native_hook_signature(module, func_ref, hook)?;
            synthesized_hooks.push((hook, func_ref));
            (Linkage::Local, name.clone())
        } else {
            let linkage = translate_linkage(module.ctx.func_linkage(func_ref));
            let decl_name = symbols.symbol(&name, linkage);
            (linkage, decl_name)
        };
        let func_id = clif_module
            .declare_function(&decl_name, linkage, &signatures[&func_ref])
            .map_err(|e| format!("failed to declare function {name}: {e}"))?;
        func_ids.insert(func_ref, func_id);
    }
    for (&duplicate, representative) in &duplicates {
        let func_id = func_ids[representative];
        func_ids.insert(duplicate, func_id);
    }
    define_function_tables(
        function_tables,
        &func_ids,
        clif_module.target_config().pointer_type(),
        clif_module,
    )?;

    let emit_symtab = synthesized_hooks.iter().any(|(hook, _)| hook.is_symtab());
    let mut symtab_functions = Vec::new();
    let mut defined_func_map = HashMap::new();
    for (name, definition, mut ctx) in definitions {
        let (func_id, sym_name) = match definition {
            Definition::Function(func_ref) => {
                let symbol = module.ctx.func_sig(func_ref, |sig| sig.name().to_string());
                // A tail-convention function has no platform ABI to call
                // its address with.
                if !tail_calls.uses_tail_convention(func_ref) {
                    defined_func_map.insert(symbol.clone(), func_ids[&func_ref]);
                }
                if duplicates.contains_key(&func_ref) {
                    continue;
                }
                (func_ids[&func_ref], Some(symbol))
            }
            Definition::Helper(func_id) => (func_id, None),
        };
        let callees: Vec<_> = ctx
            .func
            .params
            .user_named_funcs()
            .iter()
            .filter(|(_, name)| name.namespace == FUNC_NAMESPACE)
            .map(|(name_ref, name)| (name_ref, FuncRef::from_u32(name.index)))
            .collect();
        for (name_ref, callee) in callees {
            ctx.func.params.reset_user_func_name(
                name_ref,
                clif::UserExternalName::new(0, func_ids[&callee].as_u32()),
            );
        }
        let code = ctx
            .compiled_code()
            .ok_or_else(|| format!("cranelift compiled no code for {name}"))?;
        if emit_symtab && let Some(sym_name) = sym_name {
            symtab_functions.push((func_id, sym_name, code.code_buffer().len()));
        }
        let relocs: Vec<_> = code
            .buffer
            .relocs()
            .iter()
            .map(|reloc| ModuleReloc::from_mach_reloc(reloc, &ctx.func, func_id))
            .collect();
        clif_module
            .define_function_bytes(
                func_id,
                function_alignment(
                    code.code_buffer().len(),
                    code.buffer.alignment,
                    preferred_alignment,
                    cache_line,
                ),
                code.code_buffer(),
                &relocs,
            )
            .map_err(|error| format!("failed to define {name}: {error}"))?;
    }

    if !synthesized_hooks.is_empty() {
        define_native_runtime_hooks(
            &synthesized_hooks,
            &symtab_functions,
            &func_ids,
            &signatures,
            clif_module,
        )?;
    }

    Ok(defined_func_map)
}

/// What a compiled body defines: a function of the module, or a helper the
/// translation adds, which has its symbol already.
enum Definition {
    Function(FuncRef),
    Helper(FuncId),
}

/// The namespace of the names Cranelift functions call the module's
/// functions by, `FuncRef` indices, until folding (`fold`) gives the
/// functions their symbols. Cranelift's module names its functions in
/// namespace 0 and its data in namespace 1.
pub(super) const FUNC_NAMESPACE: u32 = 2;

/// Imports the module's function `callee` into `func`.
fn import_callee(
    module: &Module,
    callee: FuncRef,
    signature: &clif::Signature,
    func: &mut clif::Function,
) -> clif::FuncRef {
    let signature = func.import_signature(signature.clone());
    let name = func.declare_imported_user_function(callee_name(callee));
    func.import_function(clif::ExtFuncData {
        name: clif::ExternalName::user(name),
        signature,
        // A definition in the object is not preempted.
        colocated: translate_linkage(module.ctx.func_linkage(callee)).is_final(),
        patchable: false,
    })
}

/// The name Cranelift functions call the module's function `callee` by.
fn callee_name(callee: FuncRef) -> clif::UserExternalName {
    clif::UserExternalName::new(FUNC_NAMESPACE, callee.as_u32())
}

fn collect_referenced_funcs(module: &Module) -> HashSet<FuncRef> {
    let mut referenced = HashSet::new();
    let inst_set = native_inst_set();
    for func_ref in module.funcs() {
        if module.ctx.func_linkage(func_ref).is_external() {
            continue;
        }
        module.func_store.try_view(func_ref, |function| {
            if function.layout.entry_block().is_none() {
                return;
            }
            let mut cfg = ControlFlowGraph::default();
            cfg.compute(function);
            for block in cfg.post_order() {
                for inst in function.layout.iter_inst(block) {
                    if let NativeInstKind::Call(call) =
                        inst_set.resolve_inst(function.dfg.inst(inst))
                    {
                        referenced.insert(*call.callee());
                    }
                }
            }
        });
    }
    referenced
}

fn validate_native_hook_signature(
    module: &Module,
    func_ref: FuncRef,
    hook: NativeRuntimeHook,
) -> Result<(), String> {
    module.ctx.func_sig(func_ref, |sig| {
        if !sig.args().is_empty() || sig.is_variadic() {
            return Err(format!(
                "native runtime hook {} must take no arguments",
                hook.symbol()
            ));
        }
        let valid_ret = match hook {
            NativeRuntimeHook::FramePointer
            | NativeRuntimeHook::SymtabEntries
            | NativeRuntimeHook::SymtabNames => {
                matches!(
                    sig.ret_tys(),
                    [ty] if ty.is_pointer(&module.ctx) || *ty == module.ctx.type_layout.pointer_repl()
                )
            }
            NativeRuntimeHook::SymtabLen => matches!(sig.ret_tys(), [Type::I64]),
        };
        if !valid_ret {
            return Err(format!(
                "native runtime hook {} has invalid return type {:?}",
                hook.symbol(),
                sig.ret_tys()
            ));
        }
        Ok(())
    })
}

fn define_native_runtime_hooks(
    hooks: &[(NativeRuntimeHook, FuncRef)],
    symtab_functions: &[(FuncId, String, usize)],
    func_ids: &HashMap<FuncRef, FuncId>,
    signatures: &HashMap<FuncRef, clif::Signature>,
    clif_module: &mut impl ClifModule,
) -> Result<(), String> {
    const SYMTAB_ENTRY_SIZE: usize = 16;

    let pointer_type = clif_module.target_config().pointer_type();
    let emit_symtab = hooks.iter().any(|(hook, _)| hook.is_symtab());
    if emit_symtab && pointer_type != clif::types::I64 {
        return Err(format!(
            "native symtab requires 64-bit pointers, got {pointer_type}"
        ));
    }
    let (entries_data, names_data) = if emit_symtab {
        let mut names_blob = Vec::new();
        let mut entry_records = Vec::with_capacity(symtab_functions.len());
        for (func_id, name, code_len) in symtab_functions {
            let name_off = u32::try_from(names_blob.len())
                .map_err(|_| "native symtab names exceed 4 GiB".to_string())?;
            names_blob.extend_from_slice(name.as_bytes());
            names_blob.push(0);
            let size = u32::try_from(*code_len)
                .map_err(|_| format!("function {name} exceeds 4 GiB ({code_len} bytes)"))?;
            entry_records.push((*func_id, size, name_off));
        }
        if names_blob.is_empty() {
            names_blob.push(0);
        }

        let names_data = clif_module
            .declare_anonymous_data(false, false)
            .map_err(|error| format!("failed to declare native symtab names: {error}"))?;
        let mut names_desc = DataDescription::new();
        names_desc.define(names_blob.into_boxed_slice());
        names_desc.set_align(1);
        clif_module
            .define_data(names_data, &names_desc)
            .map_err(|error| format!("failed to define native symtab names: {error}"))?;

        let entries_data = clif_module
            .declare_anonymous_data(false, false)
            .map_err(|error| format!("failed to declare native symtab entries: {error}"))?;
        let mut entries_bytes = vec![0u8; entry_records.len() * SYMTAB_ENTRY_SIZE];
        for (index, &(_, size, name_off)) in entry_records.iter().enumerate() {
            let base = index * SYMTAB_ENTRY_SIZE;
            entries_bytes[base + 8..base + 12].copy_from_slice(&size.to_le_bytes());
            entries_bytes[base + 12..base + 16].copy_from_slice(&name_off.to_le_bytes());
        }
        let mut entries_desc = DataDescription::new();
        entries_desc.define(entries_bytes.into_boxed_slice());
        entries_desc.set_align(8);
        for (index, &(func_id, _, _)) in entry_records.iter().enumerate() {
            let func_in_data = clif_module.declare_func_in_data(func_id, &mut entries_desc);
            entries_desc.write_function_addr((index * SYMTAB_ENTRY_SIZE) as u32, func_in_data);
        }
        clif_module
            .define_data(entries_data, &entries_desc)
            .map_err(|error| format!("failed to define native symtab entries: {error}"))?;
        (Some(entries_data), Some(names_data))
    } else {
        (None, None)
    };

    for &(hook, func_ref) in hooks {
        let func_id = func_ids[&func_ref];
        let mut ctx = clif_module.make_context();
        ctx.func.signature = signatures[&func_ref].clone();
        ctx.func.name = clif::UserFuncName::user(0, func_id.as_u32());
        let mut builder_ctx = FunctionBuilderContext::new();
        let mut builder = FunctionBuilder::new(&mut ctx.func, &mut builder_ctx);
        let entry = builder.create_block();
        builder.switch_to_block(entry);
        builder.seal_block(entry);
        let value = match hook {
            NativeRuntimeHook::FramePointer => {
                let fp = builder.ins().get_frame_pointer(pointer_type);
                builder
                    .ins()
                    .load(pointer_type, MemFlagsData::trusted(), fp, 0)
            }
            NativeRuntimeHook::SymtabEntries => {
                let data = clif_module.declare_data_in_func(
                    entries_data.expect("symtab entries defined"),
                    builder.func,
                );
                builder.ins().symbol_value(pointer_type, data)
            }
            NativeRuntimeHook::SymtabNames => {
                let data = clif_module
                    .declare_data_in_func(names_data.expect("symtab names defined"), builder.func);
                builder.ins().symbol_value(pointer_type, data)
            }
            NativeRuntimeHook::SymtabLen => builder
                .ins()
                .iconst(clif::types::I64, symtab_functions.len() as i64),
        };
        builder.ins().return_(&[value]);
        builder.finalize(clif_module.target_config());
        clif_module
            .define_function(func_id, &mut ctx)
            .map_err(|error| {
                format!(
                    "failed to define native runtime hook {}: {error}",
                    hook.symbol()
                )
            })?;
    }

    Ok(())
}

/// The table of function addresses `entries`, defined once per module and
/// defined, by `define_function_tables`, once the functions have symbols.
fn function_table(
    entries: Vec<FuncRef>,
    function_tables: &mut HashMap<Vec<FuncRef>, DataId>,
    clif_module: &mut impl ClifModule,
) -> Result<DataId, String> {
    if let Some(&table) = function_tables.get(&entries) {
        return Ok(table);
    }
    let table = clif_module
        .declare_anonymous_data(false, false)
        .map_err(|error| format!("failed to declare a function table: {error}"))?;
    function_tables.insert(entries, table);
    Ok(table)
}

fn define_function_tables(
    function_tables: HashMap<Vec<FuncRef>, DataId>,
    func_ids: &HashMap<FuncRef, FuncId>,
    pointer_type: clif::Type,
    clif_module: &mut impl ClifModule,
) -> Result<(), String> {
    // In declaration order, which is deterministic.
    let mut function_tables: Vec<_> = function_tables.into_iter().collect();
    function_tables.sort_by_key(|&(_, table)| table);
    let entry_size = pointer_type.bytes() as usize;
    for (entries, table) in function_tables {
        let mut description = DataDescription::new();
        // Zero-initialized data goes to `.bss`, which keeps no relocations.
        description.define(vec![0; entries.len() * entry_size].into_boxed_slice());
        description.set_align(entry_size as u64);
        for (index, entry) in entries.iter().enumerate() {
            let entry = clif_module.declare_func_in_data(func_ids[entry], &mut description);
            description.write_function_addr((index * entry_size) as u32, entry);
        }
        clif_module
            .define_data(table, &description)
            .map_err(|error| format!("failed to define a function table: {error}"))?;
    }
    Ok(())
}

/// Whether a shift's count is always below its operand's width, which its
/// known bits show when every bit above the width's low bits is zero.
fn shift_count_in_range(
    function: &Function,
    count: ValueId,
    value: ValueId,
    known_bits: &mut Option<KnownBitsQuery>,
) -> bool {
    let log2_width = match function.dfg.value_ty(value) {
        Type::I8 => 3,
        Type::I16 => 4,
        Type::I32 => 5,
        Type::I64 => 6,
        Type::I128 => 7,
        _ => return false,
    };
    known_bits
        .get_or_insert_with(|| KnownBitsQuery::new(function))
        .fits_in_low_bits(function, count, log2_width)
}

/// The Cranelift value of `value`; an i128 whose high 64 bits are known to be
/// zero as the zero extension of its low limb, so that unsigned products
/// take it as one limb.
fn word_operand(
    function: &Function,
    value: ValueId,
    value_map: &ValueMap,
    known_bits: &mut Option<KnownBitsQuery>,
    builder: &mut FunctionBuilder,
) -> Result<clif::Value, String> {
    let resolved = resolve_value(function, value, value_map, builder)?;
    Ok(
        if function.dfg.value_ty(value) == Type::I128
            && known_bits
                .get_or_insert_with(|| KnownBitsQuery::new(function))
                .fits_in_low_bits(function, value, 64)
        {
            narrow_i128(resolved, builder)
        } else {
            resolved
        },
    )
}

fn emit_trap(builder: &mut FunctionBuilder, code: TrapCode) {
    builder.ins().trap(code);
}

fn translate_linkage(linkage: SonatinaLinkage) -> Linkage {
    match linkage {
        SonatinaLinkage::Public => Linkage::Export,
        SonatinaLinkage::Private => Linkage::Local,
        SonatinaLinkage::External => Linkage::Import,
    }
}

/// The module's facts about the calls of the function `func_ref`.
struct Calls<'a> {
    func_ref: FuncRef,
    tail_calls: &'a TailCalls,
    ownership: &'a Ownership,
    arg_writes: &'a ArgWrites,
}

impl CallFacts for Calls<'_> {
    fn is_tail_call(&self, call: InstId) -> bool {
        self.tail_calls.is_tail_call(self.func_ref, call)
    }
    fn owns(&self, callee: FuncRef, index: usize) -> bool {
        self.ownership.owns(callee, index)
    }
    fn owns_arg(&self, index: usize) -> bool {
        self.ownership.owns(self.func_ref, index)
    }
    fn may_write(&self, callee: FuncRef, index: usize) -> bool {
        self.arg_writes.may_write(callee, index)
    }
}

/// The Cranelift signature of `func_ref`, in the `tail` calling convention
/// when it takes part in a tail call.
fn clif_signature(
    module: &Module,
    func_ref: FuncRef,
    tail_calls: &TailCalls,
    clif_module: &impl ClifModule,
) -> Result<clif::Signature, String> {
    let mut sig = module.ctx.func_sig(func_ref, |sig| -> Result<_, String> {
        validate_cranelift_signature(&module.ctx, sig)?;
        Ok(sonatina_sig_to_clif(&module.ctx, sig, clif_module))
    })?;
    if tail_calls.uses_tail_convention(func_ref) {
        sig.call_conv = CallConv::Tail;
        // Cranelift's `tail` convention has no struct-return parameters on
        // aarch64. Only this module calls these functions, so the result
        // buffer is their first argument without the platform's purpose.
        for param in &mut sig.params {
            if param.purpose == ArgumentPurpose::StructReturn {
                param.purpose = ArgumentPurpose::Normal;
            }
        }
    }
    Ok(sig)
}

/// Whether `object` lies in a `noalias` `readonly` object argument, reached
/// from it by projections and indexes with constant operands: nothing writes
/// its memory while the function runs, and a load from it is in bounds
/// wherever it runs.
fn is_constant_object(function: &Function, readonly_args: &[usize], mut object: ValueId) -> bool {
    loop {
        match function.dfg.value(object) {
            Value::Arg { idx, .. } => {
                return function.is_noalias_arg(object) && readonly_args.contains(idx);
            }
            Value::Inst { inst, .. } => {
                let inst = *inst;
                if let Some(proj) = function.dfg.downcast::<&ObjProj>(inst)
                    && proj.values()[1..]
                        .iter()
                        .all(|&index| function.dfg.value_imm(index).is_some())
                {
                    object = proj.values()[0];
                } else if let Some(index) = function.dfg.downcast::<&ObjIndex>(inst)
                    && function.dfg.value_imm(*index.index()).is_some()
                {
                    object = *index.object();
                } else {
                    return false;
                }
            }
            _ => return false,
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn translate_function(
    module: &Module,
    function: &Function,
    func_ref: FuncRef,
    tail_calls: &TailCalls,
    ownership: &Ownership,
    arg_writes: &ArgWrites,
    function_tables: &mut HashMap<Vec<FuncRef>, DataId>,
    signatures: &HashMap<FuncRef, clif::Signature>,
    data_ids: &GlobalDataMap,
    divider: &mut Divider,
    black_box: &mut BlackBoxBarrier,
    clif_module: &mut impl ClifModule,
) -> Result<Context, String> {
    let target_config = clif_module.target_config();
    let pointer_type = target_config.pointer_type();
    let mut ctx = clif_module.make_context();
    ctx.func.signature = signatures[&func_ref].clone();
    let readonly_args: Vec<usize> = module
        .ctx
        .func_sig(func_ref, |sig| sig.readonly_args().collect());

    let mut builder_ctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut ctx.func, &mut builder_ctx);

    let mut cfg = ControlFlowGraph::default();
    cfg.compute(function);
    let mut block_order: Vec<_> = cfg.post_order().collect();
    block_order.reverse();

    let mut block_map: HashMap<BlockId, clif::Block> = HashMap::new();
    let mut value_map = ValueMap::default();
    let mut i256_storage = I256Storage::default();
    let prediction = BranchPrediction::new(function, &cfg);
    for &block in &block_order {
        let clif_block = builder.create_block();
        if prediction.is_cold(block) {
            builder.set_cold_block(clif_block);
        }
        block_map.insert(block, clif_block);
    }

    let has_sret = module
        .ctx
        .func_sig(func_ref, |sig| returns_indirect(&module.ctx, sig));

    let entry = function.layout.entry_block().ok_or("no entry block")?;
    // Cranelift forbids branches to its entry block, so a Sonatina entry block
    // that is also a loop header is entered through a separate prologue.
    let clif_entry = if cfg.preds_of(entry).any(|pred| block_map.contains_key(pred)) {
        builder.create_block()
    } else {
        block_map[&entry]
    };
    builder.append_block_params_for_function_params(clif_entry);
    builder.switch_to_block(clif_entry);

    let sret_ptr = if has_sret {
        Some(builder.block_params(clif_entry)[0])
    } else {
        None
    };

    let linkage = module.ctx.func_linkage(func_ref);
    // The loop below adds instructions, so it walks a copy of the parameters.
    let params: Vec<_> = builder.block_params(clif_entry)[usize::from(has_sret)..].to_vec();
    let mut params = params.into_iter();
    let mut next_param = || params.next().ok_or("too few Cranelift parameters");
    for &arg_value in &function.arg_values {
        let ty = function.dfg.value_ty(arg_value);
        if ty == Type::I256 {
            let limbs = i256_storage.incoming(arg_value, next_param()?, &mut builder);
            value_map.insert_limbs(arg_value, limbs);
        } else if let Some(parts) = register_parts(&module.ctx, ty) {
            // A private function takes the parts, others a reference.
            let values = if linkage.is_private() {
                parts
                    .iter()
                    .map(|part| Ok(normalize_scalar(next_param()?, part.ty, &mut builder)))
                    .collect::<Result<_, String>>()?
            } else {
                load_parts(
                    &module.ctx,
                    &parts,
                    next_param()?,
                    0,
                    LOAD_FLAGS,
                    &mut builder,
                )?
            };
            value_map.insert_parts(arg_value, values);
        } else {
            let param = normalize_scalar(next_param()?, ty, &mut builder);
            value_map.insert(arg_value, param);
        }
    }

    // Materialize global addresses in the entry block so they dominate all
    // uses, including phi edges. const.ref uses these same module definitions.
    for (value_id, value) in function.dfg.values_iter() {
        if let Value::Global { gv, .. } = value
            && function.dfg.users(value_id).next().is_some()
        {
            let address = global_address(*gv, data_ids, clif_module, &mut builder)?;
            value_map.insert(value_id, address);
        }
    }

    let calls = Calls {
        func_ref,
        tail_calls,
        ownership,
        arg_writes,
    };
    let hardware_sha = clif_module
        .isa()
        .isa_flags()
        .iter()
        .any(|flag| flag.name == "has_sha" && flag.as_bool() == Some(true));
    let mut sha256_words = Sha256Words::new(function, hardware_sha);
    let frame = FrameSlots::new(
        function,
        &cfg,
        &block_order,
        sret_ptr,
        &calls,
        &sha256_words,
        &mut builder,
    )?;
    // Objects this function builds in the storage of arguments it owns.
    let owned_objects: HashMap<ValueId, ValueId> = ownership
        .owned(func_ref)
        .iter()
        .map(|arg| (arg.object, function.arg_values[arg.index]))
        .collect();
    let owned_stores: HashSet<InstId> = ownership
        .owned(func_ref)
        .iter()
        .map(|arg| arg.store)
        .collect();
    let mut known_bits = None;
    let mut carry_chains = CarryChains::default();
    // A jump table's entries per key: at least 10% of a run's entries are
    // keys when optimizing for speed and 40% for size, as in LLVM.
    let (table_entries, per_keys) = match clif_module.isa().flags().opt_level() {
        settings::OptLevel::SpeedAndSize => (5, 2),
        settings::OptLevel::None | settings::OptLevel::Speed => (10, 1),
    };
    for &block in &block_order {
        let clif_block = block_map[&block];
        for inst_id in function.layout.iter_inst(block) {
            if !function.dfg.is_phi(inst_id) {
                break;
            }
            let result = function
                .dfg
                .inst_result(inst_id)
                .ok_or("phi has no result")?;
            let ty = function.dfg.value_ty(result);
            if ty == Type::I256 {
                let limbs = std::array::from_fn(|_| {
                    builder.append_block_param(clif_block, clif::types::I64)
                });
                value_map.insert_limbs(result, limbs);
            } else if let Some(parts) = register_parts(&module.ctx, ty) {
                let params = parts
                    .iter()
                    .map(|part| {
                        let clif_ty = sonatina_type_to_clif_or_err(part.ty, pointer_type)?;
                        Ok(builder.append_block_param(clif_block, clif_ty))
                    })
                    .collect::<Result<_, String>>()?;
                value_map.insert_parts(result, params);
            } else if !uses_indirect_value_representation(&module.ctx, ty) {
                let clif_ty = sonatina_type_to_clif_or_err(ty, pointer_type)?;
                let param = builder.append_block_param(clif_block, clif_ty);
                value_map.insert(result, param);
            }
        }
    }
    let edges = Edges {
        function,
        block_map: &block_map,
        frame: &frame,
        config: target_config,
    };

    if clif_entry != block_map[&entry] {
        builder.ins().jump(block_map[&entry], &[]);
    }

    for &block in &block_order {
        let clif_block = block_map[&block];
        if clif_block != clif_entry {
            builder.switch_to_block(clif_block);
        }
        // Incoming edges copy aggregate phi inputs into the phis' own slots,
        // never aliasing the reusable result slot of an input's producer.
        for inst_id in function.layout.iter_inst(block) {
            if !function.dfg.is_phi(inst_id) {
                break;
            }
            if let Some(result) = function.dfg.inst_result(inst_id)
                && uses_indirect_value_representation(&module.ctx, function.dfg.value_ty(result))
            {
                value_map.insert(result, frame.address(result, &mut builder)?);
            }
        }

        for inst_id in function.layout.iter_inst(block) {
            let inst_data = function.dfg.inst(inst_id);
            let i256_op = translate_i256_op(
                function,
                inst_id,
                &mut value_map,
                &mut builder,
                &mut known_bits,
            )?;

            match native_inst_set().resolve_inst(inst_data) {
                _ if i256_op => {}
                NativeInstKind::Fneg(op) => {
                    let value = resolve_value(function, *op.arg(), &value_map, &mut builder)?;
                    let result = builder.ins().fneg(value);
                    value_map.insert(function.dfg.inst_result(inst_id).unwrap(), result);
                }
                NativeInstKind::Fsqrt(op) => {
                    let value = resolve_value(function, *op.arg(), &value_map, &mut builder)?;
                    let result = builder.ins().sqrt(value);
                    value_map.insert(function.dfg.inst_result(inst_id).unwrap(), result);
                }
                NativeInstKind::Fadd(op) => translate_float_binary(
                    *op.lhs(),
                    *op.rhs(),
                    inst_id,
                    function,
                    &mut value_map,
                    &mut builder,
                    |b, l, r| b.ins().fadd(l, r),
                )?,
                NativeInstKind::Fsub(op) => translate_float_binary(
                    *op.lhs(),
                    *op.rhs(),
                    inst_id,
                    function,
                    &mut value_map,
                    &mut builder,
                    |b, l, r| b.ins().fsub(l, r),
                )?,
                NativeInstKind::Fmul(op) => translate_float_binary(
                    *op.lhs(),
                    *op.rhs(),
                    inst_id,
                    function,
                    &mut value_map,
                    &mut builder,
                    |b, l, r| b.ins().fmul(l, r),
                )?,
                NativeInstKind::Fdiv(op) => translate_float_binary(
                    *op.lhs(),
                    *op.rhs(),
                    inst_id,
                    function,
                    &mut value_map,
                    &mut builder,
                    |b, l, r| b.ins().fdiv(l, r),
                )?,
                NativeInstKind::Feq(op) => translate_float_binary(
                    *op.lhs(),
                    *op.rhs(),
                    inst_id,
                    function,
                    &mut value_map,
                    &mut builder,
                    |b, l, r| b.ins().fcmp(FloatCC::Equal, l, r),
                )?,
                NativeInstKind::Flt(op) => translate_float_binary(
                    *op.lhs(),
                    *op.rhs(),
                    inst_id,
                    function,
                    &mut value_map,
                    &mut builder,
                    |b, l, r| b.ins().fcmp(FloatCC::LessThan, l, r),
                )?,
                NativeInstKind::Fle(op) => translate_float_binary(
                    *op.lhs(),
                    *op.rhs(),
                    inst_id,
                    function,
                    &mut value_map,
                    &mut builder,
                    |b, l, r| b.ins().fcmp(FloatCC::LessThanOrEqual, l, r),
                )?,
                NativeInstKind::Add(_)
                    if let Some(limb) =
                        carry_chains.add_limb(function, inst_id, &mut known_bits) =>
                {
                    carry_chains.translate_add(
                        function,
                        inst_id,
                        limb,
                        &mut value_map,
                        &mut builder,
                    )?
                }
                NativeInstKind::Sub(_)
                    if let Some(limb) =
                        carry_chains.sub_limb(function, inst_id, &mut known_bits) =>
                {
                    carry_chains.translate_sub(
                        function,
                        inst_id,
                        limb,
                        &mut value_map,
                        &mut builder,
                    )?
                }
                NativeInstKind::Add(add) => {
                    let lhs = resolve_value(function, *add.lhs(), &value_map, &mut builder)?;
                    let rhs = resolve_value(function, *add.rhs(), &value_map, &mut builder)?;
                    let result_val = builder.ins().iadd(lhs, rhs);
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::Sub(sub) => {
                    let lhs = resolve_value(function, *sub.lhs(), &value_map, &mut builder)?;
                    let rhs = resolve_value(function, *sub.rhs(), &value_map, &mut builder)?;
                    let result_val = builder.ins().isub(lhs, rhs);
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::Mul(mul) => {
                    let lhs = resolve_value(function, *mul.lhs(), &value_map, &mut builder)?;
                    let rhs = resolve_value(function, *mul.rhs(), &value_map, &mut builder)?;
                    let result_val = builder.ins().imul(lhs, rhs);
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::Neg(neg) => {
                    let val = resolve_value(function, *neg.arg(), &value_map, &mut builder)?;
                    let result_val = builder.ins().ineg(val);
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::Udiv(div) => translate_div_rem(
                    DivRemKind::Udiv,
                    *div.lhs(),
                    *div.rhs(),
                    inst_id,
                    function,
                    &mut value_map,
                    divider,
                    clif_module,
                    &mut builder,
                )?,
                NativeInstKind::Sdiv(div) => translate_div_rem(
                    DivRemKind::Sdiv,
                    *div.lhs(),
                    *div.rhs(),
                    inst_id,
                    function,
                    &mut value_map,
                    divider,
                    clif_module,
                    &mut builder,
                )?,
                NativeInstKind::Umod(rem) => translate_div_rem(
                    DivRemKind::Umod,
                    *rem.lhs(),
                    *rem.rhs(),
                    inst_id,
                    function,
                    &mut value_map,
                    divider,
                    clif_module,
                    &mut builder,
                )?,
                NativeInstKind::Smod(rem) => translate_div_rem(
                    DivRemKind::Smod,
                    *rem.lhs(),
                    *rem.rhs(),
                    inst_id,
                    function,
                    &mut value_map,
                    divider,
                    clif_module,
                    &mut builder,
                )?,
                NativeInstKind::EvmAddMod(op) => translate_modular(
                    addmod,
                    Numerator::Sum,
                    [*op.lhs(), *op.rhs(), *op.modulus()],
                    inst_id,
                    function,
                    &mut value_map,
                    divider,
                    clif_module,
                    &mut builder,
                )?,
                NativeInstKind::EvmMulMod(op) => translate_modular(
                    mulmod,
                    Numerator::Double,
                    [*op.lhs(), *op.rhs(), *op.modulus()],
                    inst_id,
                    function,
                    &mut value_map,
                    divider,
                    clif_module,
                    &mut builder,
                )?,
                NativeInstKind::Shl(shl) => {
                    let val = resolve_value(function, *shl.value(), &value_map, &mut builder)?;
                    let bits = resolve_value(function, *shl.bits(), &value_map, &mut builder)?;
                    let result_val = emit_scalar_shift(
                        val,
                        bits,
                        function.dfg.value_imm(*shl.bits()),
                        function.dfg.value_ty(*shl.value()),
                        ShiftKind::Shl,
                        shift_count_in_range(function, *shl.bits(), *shl.value(), &mut known_bits),
                        &mut builder,
                    );
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::Shr(shr)
                    if let Some(flag) = carry_chains.shifted_flag(function, shr, &mut builder) =>
                {
                    let result = function
                        .dfg
                        .inst_result(inst_id)
                        .ok_or("shr has no result")?;
                    value_map.insert(result, flag);
                }
                NativeInstKind::Shr(shr) => {
                    let val = resolve_value(function, *shr.value(), &value_map, &mut builder)?;
                    let bits = resolve_value(function, *shr.bits(), &value_map, &mut builder)?;
                    let result_val = emit_scalar_shift(
                        val,
                        bits,
                        function.dfg.value_imm(*shr.bits()),
                        function.dfg.value_ty(*shr.value()),
                        ShiftKind::Shr,
                        shift_count_in_range(function, *shr.bits(), *shr.value(), &mut known_bits),
                        &mut builder,
                    );
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::Sar(sar) => {
                    let val = resolve_value(function, *sar.value(), &value_map, &mut builder)?;
                    let bits = resolve_value(function, *sar.bits(), &value_map, &mut builder)?;
                    let result_val = emit_scalar_shift(
                        val,
                        bits,
                        function.dfg.value_imm(*sar.bits()),
                        function.dfg.value_ty(*sar.value()),
                        ShiftKind::Sar,
                        shift_count_in_range(function, *sar.bits(), *sar.value(), &mut known_bits),
                        &mut builder,
                    );
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::And(and) => {
                    let lhs = resolve_value(function, *and.lhs(), &value_map, &mut builder)?;
                    let rhs = resolve_value(function, *and.rhs(), &value_map, &mut builder)?;
                    let result_val = builder.ins().band(lhs, rhs);
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::Or(or) => {
                    let lhs = resolve_value(function, *or.lhs(), &value_map, &mut builder)?;
                    let rhs = resolve_value(function, *or.rhs(), &value_map, &mut builder)?;
                    let result_val = builder.ins().bor(lhs, rhs);
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::Xor(xor) => {
                    let lhs = resolve_value(function, *xor.lhs(), &value_map, &mut builder)?;
                    let rhs = resolve_value(function, *xor.rhs(), &value_map, &mut builder)?;
                    let result_val = builder.ins().bxor(lhs, rhs);
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::Select(select) => {
                    let cond = resolve_value(function, *select.cond(), &value_map, &mut builder)?;
                    let then =
                        resolve_value(function, *select.then_value(), &value_map, &mut builder)?;
                    let otherwise =
                        resolve_value(function, *select.else_value(), &value_map, &mut builder)?;
                    let result_val = builder.ins().select(cond, then, otherwise);
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::Not(not) => {
                    let val = resolve_value(function, *not.arg(), &value_map, &mut builder)?;
                    let result_val = if function.dfg.value_ty(*not.arg()) == Type::I1 {
                        builder.ins().bxor_imm_s(val, 1)
                    } else {
                        builder.ins().bnot(val)
                    };
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::Sha256Compress(op) => sha256_words.compress(
                    function,
                    inst_id,
                    op,
                    &mut value_map,
                    &frame,
                    &mut builder,
                )?,
                NativeInstKind::BlackBox(op) => {
                    let arg = *op.arg();
                    let result = function
                        .dfg
                        .inst_result(inst_id)
                        .ok_or("black_box has no result")?;
                    if function.dfg.value_ty(arg) == Type::I256 {
                        let limbs = resolve_i256(function, arg, &value_map, &mut builder)?;
                        let limbs = black_box.hide(limbs, clif_module, &mut builder)?;
                        value_map.insert_limbs(result, limbs);
                    } else {
                        let value = resolve_value(function, arg, &value_map, &mut builder)?;
                        let [value] = black_box.hide([value], clif_module, &mut builder)?;
                        value_map.insert(result, value);
                    }
                }
                NativeInstKind::Bswap(bswap) => {
                    let arg = *bswap.arg();
                    let result_val = match function.dfg.value_ty(arg) {
                        // A single byte has no order to reverse.
                        Type::I8 => resolve_value(function, arg, &value_map, &mut builder)?,
                        _ => {
                            let val = resolve_value(function, arg, &value_map, &mut builder)?;
                            builder.ins().bswap(val)
                        }
                    };
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::Clz(op) => {
                    let val = resolve_value(function, *op.arg(), &value_map, &mut builder)?;
                    // A one-bit value has a leading zero only when it is zero.
                    let result_val = if function.dfg.value_ty(*op.arg()) == Type::I1 {
                        builder.ins().bxor_imm_s(val, 1)
                    } else {
                        builder.ins().clz(val)
                    };
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::Ctz(op) => {
                    let val = resolve_value(function, *op.arg(), &value_map, &mut builder)?;
                    // A one-bit value has a trailing zero only when it is zero.
                    let result_val = if function.dfg.value_ty(*op.arg()) == Type::I1 {
                        builder.ins().bxor_imm_s(val, 1)
                    } else {
                        builder.ins().ctz(val)
                    };
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::Lt(lt) => {
                    translate_icmp(
                        IntCC::UnsignedLessThan,
                        *lt.lhs(),
                        *lt.rhs(),
                        inst_id,
                        module,
                        function,
                        &mut value_map,
                        pointer_type,
                        &mut builder,
                    )?;
                }
                NativeInstKind::Gt(gt) => {
                    translate_icmp(
                        IntCC::UnsignedGreaterThan,
                        *gt.lhs(),
                        *gt.rhs(),
                        inst_id,
                        module,
                        function,
                        &mut value_map,
                        pointer_type,
                        &mut builder,
                    )?;
                }
                NativeInstKind::Le(le) => {
                    translate_icmp(
                        IntCC::UnsignedLessThanOrEqual,
                        *le.lhs(),
                        *le.rhs(),
                        inst_id,
                        module,
                        function,
                        &mut value_map,
                        pointer_type,
                        &mut builder,
                    )?;
                }
                NativeInstKind::Ge(ge) => {
                    translate_icmp(
                        IntCC::UnsignedGreaterThanOrEqual,
                        *ge.lhs(),
                        *ge.rhs(),
                        inst_id,
                        module,
                        function,
                        &mut value_map,
                        pointer_type,
                        &mut builder,
                    )?;
                }
                NativeInstKind::Slt(slt) => {
                    translate_icmp(
                        IntCC::SignedLessThan,
                        *slt.lhs(),
                        *slt.rhs(),
                        inst_id,
                        module,
                        function,
                        &mut value_map,
                        pointer_type,
                        &mut builder,
                    )?;
                }
                NativeInstKind::Sgt(sgt) => {
                    translate_icmp(
                        IntCC::SignedGreaterThan,
                        *sgt.lhs(),
                        *sgt.rhs(),
                        inst_id,
                        module,
                        function,
                        &mut value_map,
                        pointer_type,
                        &mut builder,
                    )?;
                }
                NativeInstKind::Eq(eq) => {
                    translate_icmp(
                        IntCC::Equal,
                        *eq.lhs(),
                        *eq.rhs(),
                        inst_id,
                        module,
                        function,
                        &mut value_map,
                        pointer_type,
                        &mut builder,
                    )?;
                }
                NativeInstKind::Ne(ne) => {
                    translate_icmp(
                        IntCC::NotEqual,
                        *ne.lhs(),
                        *ne.rhs(),
                        inst_id,
                        module,
                        function,
                        &mut value_map,
                        pointer_type,
                        &mut builder,
                    )?;
                }
                NativeInstKind::IsZero(is_zero) => {
                    let val_ty = function.dfg.value_ty(*is_zero.lhs());
                    let val = resolve_value(function, *is_zero.lhs(), &value_map, &mut builder)?;
                    let clif_ty = sonatina_type_to_clif(val_ty, pointer_type)
                        .ok_or_else(|| format!("unsupported is_zero operand type: {val_ty:?}"))?;
                    let zero = scalar_constant(clif_ty, 0, &mut builder);
                    let result_val = builder.ins().icmp(IntCC::Equal, val, zero);
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::Sle(sle) => {
                    translate_icmp(
                        IntCC::SignedLessThanOrEqual,
                        *sle.lhs(),
                        *sle.rhs(),
                        inst_id,
                        module,
                        function,
                        &mut value_map,
                        pointer_type,
                        &mut builder,
                    )?;
                }
                NativeInstKind::Sge(sge) => {
                    translate_icmp(
                        IntCC::SignedGreaterThanOrEqual,
                        *sge.lhs(),
                        *sge.rhs(),
                        inst_id,
                        module,
                        function,
                        &mut value_map,
                        pointer_type,
                        &mut builder,
                    )?;
                }
                NativeInstKind::Sext(sext) => translate_extend(
                    *sext.from(),
                    *sext.ty(),
                    true,
                    inst_id,
                    function,
                    &mut value_map,
                    pointer_type,
                    &mut builder,
                )?,
                NativeInstKind::Zext(zext) => translate_extend(
                    *zext.from(),
                    *zext.ty(),
                    false,
                    inst_id,
                    function,
                    &mut value_map,
                    pointer_type,
                    &mut builder,
                )?,
                NativeInstKind::Trunc(trunc) => {
                    let to_ty = sonatina_type_to_clif_or_err(*trunc.ty(), pointer_type)?;
                    let result_val = match function.dfg.value_ty(*trunc.from()) {
                        Type::I256 => {
                            let limbs =
                                resolve_i256(function, *trunc.from(), &value_map, &mut builder)?;
                            truncate_limbs(limbs, to_ty, &mut builder)
                        }
                        Type::I128 => {
                            let val =
                                resolve_value(function, *trunc.from(), &value_map, &mut builder)?;
                            truncate_i128(val, to_ty, &mut builder)
                        }
                        _ => {
                            let val =
                                resolve_value(function, *trunc.from(), &value_map, &mut builder)?;
                            resize_int_value(val, to_ty, false, &mut builder)
                        }
                    };
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::TruncNuw(trunc) => {
                    let to_ty = sonatina_type_to_clif_or_err(*trunc.ty(), pointer_type)?;
                    let result_val = match function.dfg.value_ty(*trunc.from()) {
                        Type::I256 => {
                            let limbs =
                                resolve_i256(function, *trunc.from(), &value_map, &mut builder)?;
                            truncate_limbs(limbs, to_ty, &mut builder)
                        }
                        Type::I128 => {
                            let val =
                                resolve_value(function, *trunc.from(), &value_map, &mut builder)?;
                            truncate_i128(val, to_ty, &mut builder)
                        }
                        _ => {
                            let val =
                                resolve_value(function, *trunc.from(), &value_map, &mut builder)?;
                            resize_int_value(val, to_ty, false, &mut builder)
                        }
                    };
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::Bitcast(bitcast)
                    if [function.dfg.value_ty(*bitcast.from()), *bitcast.ty()]
                        .into_iter()
                        .any(|ty| register_parts(&module.ctx, ty).is_some()) =>
                {
                    // A cast to or from an aggregate held in registers goes
                    // through storage.
                    let from_ty = function.dfg.value_ty(*bitcast.from());
                    let to_ty = *bitcast.ty();
                    if value_storage_size(from_ty, &module.ctx)?
                        != value_storage_size(to_ty, &module.ctx)?
                    {
                        return Err(format!(
                            "bitcast requires equal-sized types: {from_ty:?} to {to_ty:?}"
                        ));
                    }
                    let source = if uses_indirect_value_representation(&module.ctx, from_ty) {
                        resolve_operand(
                            function,
                            *bitcast.from(),
                            &value_map,
                            target_config,
                            &mut builder,
                        )?
                    } else {
                        let slot = create_stack_slot_for_type(from_ty, &module.ctx, &mut builder)?;
                        store_value(function, *bitcast.from(), slot, 0, &value_map, &mut builder)?;
                        slot
                    };
                    let result = function
                        .dfg
                        .inst_result(inst_id)
                        .ok_or("bitcast has no result")?;
                    if uses_indirect_value_representation(&module.ctx, to_ty) {
                        let dest = create_stack_slot_for_type(to_ty, &module.ctx, &mut builder)?;
                        copy_value(
                            from_ty,
                            source,
                            dest,
                            &module.ctx,
                            target_config,
                            &mut builder,
                        )?;
                        value_map.insert(result, dest);
                    } else {
                        load_value(
                            result,
                            to_ty,
                            source,
                            0,
                            LOAD_FLAGS,
                            &mut value_map,
                            &module.ctx,
                            &mut builder,
                        )?;
                    }
                }
                NativeInstKind::Bitcast(bitcast) => {
                    let from_ty = function.dfg.value_ty(*bitcast.from());
                    let to_ty = *bitcast.ty();
                    let result = function
                        .dfg
                        .inst_result(inst_id)
                        .ok_or("bitcast has no result")?;
                    if from_ty == Type::I256 && to_ty == Type::I256 {
                        let limbs =
                            resolve_i256(function, *bitcast.from(), &value_map, &mut builder)?;
                        value_map.insert_limbs(result, limbs);
                    } else if from_ty == Type::I256 {
                        // A cast creates a value in storage of its own.
                        if value_storage_size(to_ty, &module.ctx)? != 32 {
                            return Err(format!(
                                "bitcast requires equal-sized types: {from_ty:?} to {to_ty:?}"
                            ));
                        }
                        let limbs =
                            resolve_i256(function, *bitcast.from(), &value_map, &mut builder)?;
                        let dest = create_stack_slot_for_type(to_ty, &module.ctx, &mut builder)?;
                        store_limbs(limbs, dest, 0, MemFlagsData::trusted(), &mut builder);
                        value_map.insert(result, dest);
                    } else if to_ty == Type::I256 {
                        if value_storage_size(from_ty, &module.ctx)? != 32 {
                            return Err(format!(
                                "bitcast requires equal-sized types: {from_ty:?} to {to_ty:?}"
                            ));
                        }
                        let source = resolve_operand(
                            function,
                            *bitcast.from(),
                            &value_map,
                            target_config,
                            &mut builder,
                        )?;
                        let limbs = load_limbs(source, 0, LOAD_FLAGS, &mut builder);
                        value_map.insert_limbs(result, limbs);
                    } else {
                        let val = resolve_operand(
                            function,
                            *bitcast.from(),
                            &value_map,
                            target_config,
                            &mut builder,
                        )?;
                        let result_val = translate_bitcast(
                            val,
                            from_ty,
                            to_ty,
                            &module.ctx,
                            target_config,
                            &mut builder,
                        )?;
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::IntToPtr(cast) => {
                    let to_ty = sonatina_type_to_clif_or_err(*cast.ty(), pointer_type)?;
                    let val = if function.dfg.value_ty(*cast.from()) == Type::I256 {
                        resolve_i256(function, *cast.from(), &value_map, &mut builder)?[0]
                    } else {
                        resolve_value(function, *cast.from(), &value_map, &mut builder)?
                    };
                    let result_val = resize_int_value(val, to_ty, false, &mut builder);
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::PtrToInt(cast) => translate_extend(
                    *cast.from(),
                    *cast.ty(),
                    false,
                    inst_id,
                    function,
                    &mut value_map,
                    pointer_type,
                    &mut builder,
                )?,
                NativeInstKind::Jump(jump) => {
                    edges.jump(block, *jump.dest(), &value_map, &mut builder)?;
                }
                NativeInstKind::Br(br) => {
                    let cond = resolve_value(function, *br.cond(), &value_map, &mut builder)?;
                    let nz = edges.target(block, *br.nz_dest(), &value_map, &mut builder)?;
                    let z = edges.target(block, *br.z_dest(), &value_map, &mut builder)?;
                    // Cranelift's reverse postorder puts a branch's last
                    // target right after it.
                    if prediction.prefers_true(block, *br.nz_dest(), *br.z_dest()) {
                        let inverted = builder.ins().icmp_imm_u(IntCC::Equal, cond, 0);
                        builder
                            .ins()
                            .brif(inverted, z.block, &z.args, nz.block, &nz.args);
                    } else if let Some([first, second]) =
                        compare_disjunction(cond, &builder.func.dfg)
                    {
                        // A branch on each compare, which uses its flags,
                        // instead of both compares set to registers and
                        // combined.
                        let next = builder.create_block();
                        builder.ins().brif(first, nz.block, &nz.args, next, &[]);
                        builder.switch_to_block(next);
                        builder
                            .ins()
                            .brif(second, nz.block, &nz.args, z.block, &z.args);
                    } else {
                        builder
                            .ins()
                            .brif(cond, nz.block, &nz.args, z.block, &z.args);
                    }
                    edges.fill(nz, block, *br.nz_dest(), &value_map, &mut builder)?;
                    edges.fill(z, block, *br.z_dest(), &value_map, &mut builder)?;
                }
                NativeInstKind::BrTable(br_table) => {
                    if let Some(switch) = tail_calls.tail_switch(func_ref, inst_id) {
                        // Every destination tail-calls with the same
                        // arguments: index a table of the callees and
                        // tail-call the entry.
                        let mut entries = vec![switch.default; 1 << switch.bits];
                        for &(key, callee) in &switch.keys {
                            entries[key as usize] = callee;
                        }
                        let table = function_table(entries, function_tables, clif_module)?;
                        let table = clif_module.declare_data_in_func(table, builder.func);
                        let base = builder.ins().symbol_value(pointer_type, table);
                        let scrutinee = resolve_scalar_value(
                            module,
                            function,
                            *br_table.scrutinee(),
                            &value_map,
                            pointer_type,
                            &mut builder,
                        )?;
                        let index = if builder.func.dfg.value_type(scrutinee) == pointer_type {
                            scrutinee
                        } else {
                            builder.ins().uextend(pointer_type, scrutinee)
                        };
                        let offset = builder
                            .ins()
                            .ishl_imm_u(index, i64::from(pointer_type.bytes().ilog2()));
                        let entry = builder.ins().iadd(base, offset);
                        let callee = builder.ins().load(
                            pointer_type,
                            MemFlagsData::trusted().with_readonly(),
                            entry,
                            0,
                        );
                        let call = function
                            .dfg
                            .downcast::<&control_flow::Call>(switch.call)
                            .ok_or("a tail switch's call is not a call")?;
                        let mut call_args: Vec<_> = sret_ptr.into_iter().collect();
                        call_args.extend(tail_call_args(
                            function,
                            call,
                            &value_map,
                            target_config,
                            &mut builder,
                        )?);
                        let sig = clif_signature(module, switch.default, tail_calls, clif_module)?;
                        let sig = builder.import_signature(sig);
                        builder.ins().return_call_indirect(sig, callee, &call_args);
                        continue;
                    }
                    // A switch's branches pass no block arguments, so an edge
                    // with phi inputs runs them in a block of its own.
                    let mut edge_blocks = Vec::new();
                    let mut dest_blocks = HashMap::new();
                    let mut dest_block = |dest: BlockId, builder: &mut FunctionBuilder| {
                        *dest_blocks.entry(dest).or_insert_with(|| {
                            if edges.has_inputs(block, dest) {
                                let edge_block = builder.create_block();
                                edge_blocks.push((edge_block, dest));
                                edge_block
                            } else {
                                block_map[&dest]
                            }
                        })
                    };
                    let (otherwise, traps) = match *br_table.default() {
                        Some(default) => (dest_block(default, &mut builder), false),
                        None => (builder.create_block(), true),
                    };
                    // Each key as the unsigned bits of the scrutinee's type.
                    let keys = br_table
                        .table()
                        .iter()
                        .map(|&(key, dest)| {
                            let key = function
                                .dfg
                                .value_imm(key)
                                .ok_or("br_table key is not an immediate")?;
                            Ok((key.zext(Type::I256).as_i256().to_u256(), dest))
                        })
                        .collect::<Result<Vec<_>, String>>()?;
                    let scrutinee_id = *br_table.scrutinee();
                    let limbs = (function.dfg.value_ty(scrutinee_id) == Type::I256)
                        .then(|| resolve_i256(function, scrutinee_id, &value_map, &mut builder))
                        .transpose()?;
                    let scrutinee = match limbs {
                        Some(limbs) => limbs[0],
                        None => resolve_scalar_value(
                            module,
                            function,
                            scrutinee_id,
                            &value_map,
                            pointer_type,
                            &mut builder,
                        )?,
                    };
                    // Keys that share a destination and fit in a word are a bit
                    // test, as `c == ' ' || c == '\n' || c == '\t'` forms. A wider
                    // scrutinee has bits the mask would not see.
                    let bit_test = (builder.func.dfg.value_type(scrutinee).bits() <= 64
                        && limbs.is_none())
                    .then(|| bit_test(&keys))
                    .flatten();
                    if let Some(test) = bit_test {
                        let wide = if builder.func.dfg.value_type(scrutinee) == clif::types::I64 {
                            scrutinee
                        } else {
                            builder.ins().uextend(clif::types::I64, scrutinee)
                        };
                        let offset = builder
                            .ins()
                            .iadd_imm_s(wide, (test.first as i64).wrapping_neg());
                        let in_range =
                            builder
                                .ins()
                                .icmp_imm_u(IntCC::UnsignedLessThan, offset, 64);
                        let test_block = builder.create_block();
                        builder
                            .ins()
                            .brif(in_range, test_block, &[], otherwise, &[]);
                        builder.switch_to_block(test_block);
                        let mask = builder.ins().iconst(clif::types::I64, test.mask as i64);
                        let bit = builder.ins().ushr(mask, offset);
                        let hit = builder.ins().band_imm_u(bit, 1);
                        let dest = dest_block(test.dest, &mut builder);
                        builder.ins().brif(hit, dest, &[], otherwise, &[]);
                    // From four keys up, Cranelift's switch gives each run of
                    // consecutive keys a jump table and searches the runs; a
                    // run's holes take the default while it stays dense
                    // enough, so one table covers it, and a run that may
                    // start at zero does, saving its lower bound check.
                    // Fewer keys, or i256 keys beyond the low limb, are
                    // compared in turn.
                    } else if keys.len() >= 4
                        && limbs.is_none_or(|_| keys.iter().all(|(key, _)| key.0[1..] == [0; 3]))
                    {
                        if let Some(limbs) = limbs {
                            // The keys lie in the low limb, so a scrutinee
                            // with any upper bit set takes the default.
                            let upper = builder.ins().bor(limbs[1], limbs[2]);
                            let upper = builder.ins().bor(upper, limbs[3]);
                            let low = builder.create_block();
                            builder.ins().brif(upper, otherwise, &[], low, &[]);
                            builder.switch_to_block(low);
                        }
                        let mut switch = Switch::new();
                        for &(key, dest) in &keys {
                            switch.set_entry(key.low_u128(), dest_block(dest, &mut builder));
                        }
                        let mut sorted: Vec<_> =
                            keys.iter().map(|(key, _)| key.low_u128()).collect();
                        sorted.sort_unstable();
                        let dense = |first: u128, last: u128, count: u128| {
                            (last - first).saturating_add(1).saturating_mul(per_keys)
                                <= count * table_entries
                        };
                        let mut runs = Vec::new();
                        let mut run: Option<(u128, u128, u128)> = None;
                        for key in sorted {
                            run = match run {
                                Some((first, _, count)) if dense(first, key, count + 1) => {
                                    Some((first, key, count + 1))
                                }
                                _ => {
                                    runs.extend(run);
                                    Some((key, key, 1))
                                }
                            };
                        }
                        runs.extend(run);
                        if let Some((first, last, count)) = runs.first_mut()
                            && dense(0, *last, *count)
                        {
                            *first = 0;
                        }
                        for (first, last, _) in runs {
                            for hole in first..=last {
                                if !switch.entries().contains_key(&hole) {
                                    switch.set_entry(hole, otherwise);
                                }
                            }
                        }
                        switch.emit(&mut builder, scrutinee, otherwise);
                    } else {
                        let ty = builder.func.dfg.value_type(scrutinee);
                        for &(key, dest) in &keys {
                            let matches = match limbs {
                                Some(limbs) => {
                                    let key = constant_limbs(key, &mut builder);
                                    eq(limbs, key, &mut builder)
                                }
                                None => {
                                    let key =
                                        scalar_constant(ty, key.low_u128() as i128, &mut builder);
                                    builder.ins().icmp(IntCC::Equal, scrutinee, key)
                                }
                            };
                            let dest = dest_block(dest, &mut builder);
                            let next = builder.create_block();
                            builder.ins().brif(matches, dest, &[], next, &[]);
                            builder.switch_to_block(next);
                        }
                        builder.ins().jump(otherwise, &[]);
                    }
                    for (edge_block, dest) in edge_blocks {
                        builder.switch_to_block(edge_block);
                        edges.jump(block, dest, &value_map, &mut builder)?;
                    }
                    if traps {
                        builder.switch_to_block(otherwise);
                        emit_trap(&mut builder, TrapCode::user(3).unwrap());
                    }
                }
                NativeInstKind::Return(ret) => {
                    if let Some(sret) = sret_ptr {
                        let [val_id] = ret.args().as_slice() else {
                            return Err("indirect return requires exactly one value".to_string());
                        };
                        let val_ty = function.dfg.value_ty(*val_id);
                        if val_ty == Type::I256 || register_parts(&module.ctx, val_ty).is_some() {
                            store_value(function, *val_id, sret, 0, &value_map, &mut builder)?;
                        } else if !frame.in_return_buffer(*val_id) {
                            store_indirect(
                                function,
                                *val_id,
                                sret,
                                val_ty,
                                &value_map,
                                target_config,
                                &mut builder,
                            )?;
                        }
                        builder.ins().return_(&[]);
                    } else {
                        let mut args = Vec::new();
                        for &value in ret.args().as_slice() {
                            match passed_parts(&module.ctx, linkage, function.dfg.value_ty(value)) {
                                Some(parts) => args.extend(resolve_parts(
                                    function,
                                    value,
                                    &parts,
                                    &value_map,
                                    &mut builder,
                                )?),
                                None => args.push(resolve_value(
                                    function,
                                    value,
                                    &value_map,
                                    &mut builder,
                                )?),
                            }
                        }
                        builder.ins().return_(&args);
                    }
                }
                NativeInstKind::Call(call) => {
                    let callee = *call.callee();
                    let signature = signatures
                        .get(&callee)
                        .ok_or_else(|| format!("unknown callee {callee:?}"))?;
                    if tail_calls.is_tail_call(func_ref, inst_id) {
                        let clif_func_ref = import_callee(module, callee, signature, builder.func);
                        // An indirect result goes to the caller's own buffer.
                        let mut call_args: Vec<_> = sret_ptr.into_iter().collect();
                        call_args.extend(tail_call_args(
                            function,
                            call,
                            &value_map,
                            target_config,
                            &mut builder,
                        )?);
                        builder.ins().return_call(clif_func_ref, &call_args);
                        // The tail call replaces the block's `return`.
                        break;
                    }
                    let ir_results = function.dfg.inst_results(inst_id);
                    let callee_linkage = module.ctx.func_linkage(callee);
                    let indirect = matches!(ir_results, [result] if passes_by_reference(
                        &module.ctx,
                        callee_linkage,
                        function.dfg.value_ty(*result),
                    ));
                    let mut call_args = Vec::new();
                    let sret_slot = if indirect {
                        let result_ty = function.dfg.value_ty(ir_results[0]);
                        let addr = if result_ty == Type::I256 {
                            i256_storage.result(&mut builder)
                        } else if register_parts(&module.ctx, result_ty).is_some() {
                            create_stack_slot_for_type(result_ty, &module.ctx, &mut builder)?
                        } else if let Some(object) = frame.destination(inst_id) {
                            resolve_value(function, object, &value_map, &mut builder)?
                        } else {
                            frame.address(ir_results[0], &mut builder)?
                        };
                        call_args.push(addr);
                        Some(addr)
                    } else {
                        None
                    };

                    let mut i256_args = 0;
                    for (index, &arg) in call.args().iter().enumerate() {
                        let arg_ty = function.dfg.value_ty(arg);
                        let value = if arg_ty == Type::I256 {
                            i256_args += 1;
                            i256_storage.outgoing(
                                function,
                                arg,
                                i256_args - 1,
                                &value_map,
                                &mut builder,
                            )?
                        } else if let Some(parts) = register_parts(&module.ctx, arg_ty) {
                            // A private callee takes the parts, others a
                            // reference to a copy in storage.
                            let values =
                                resolve_parts(function, arg, &parts, &value_map, &mut builder)?;
                            if callee_linkage.is_private() {
                                call_args.extend(values);
                                continue;
                            }
                            materialize_parts(&module.ctx, arg_ty, &parts, &values, &mut builder)?
                        } else {
                            let value = resolve_operand(
                                function,
                                arg,
                                &value_map,
                                target_config,
                                &mut builder,
                            )?;
                            // The callee owns this argument; give it a copy.
                            match frame.temporary(inst_id, index, &mut builder) {
                                Some(temporary) => {
                                    copy_value(
                                        arg_ty,
                                        value,
                                        temporary,
                                        &module.ctx,
                                        target_config,
                                        &mut builder,
                                    )?;
                                    temporary
                                }
                                None => value,
                            }
                        };
                        call_args.push(value);
                    }

                    let clif_func_ref = match module
                        .ctx
                        .func_sig(callee, |sig| sig.is_variadic().then(|| sig.clone()))
                    {
                        Some(sig) => variadic_callee(
                            &module.ctx,
                            &sig,
                            callee_name(callee),
                            &mut call_args,
                            clif_module,
                            &mut builder,
                        ),
                        None => import_callee(module, callee, signature, builder.func),
                    };
                    let clif_call = builder.ins().call(clif_func_ref, &call_args);
                    if let Some(sret_addr) = sret_slot {
                        let result = ir_results[0];
                        let result_ty = function.dfg.value_ty(result);
                        if result_ty == Type::I256 {
                            let limbs =
                                load_limbs(sret_addr, 0, MemFlagsData::trusted(), &mut builder);
                            value_map.insert_limbs(result, limbs);
                        } else if register_parts(&module.ctx, result_ty).is_some() {
                            load_value(
                                result,
                                result_ty,
                                sret_addr,
                                0,
                                LOAD_FLAGS,
                                &mut value_map,
                                &module.ctx,
                                &mut builder,
                            )?;
                        } else {
                            value_map.insert(result, sret_addr);
                        }
                    } else {
                        let mut results = builder.inst_results(clif_call).to_vec().into_iter();
                        for &ir_result in ir_results {
                            let ty = function.dfg.value_ty(ir_result);
                            match passed_parts(&module.ctx, callee_linkage, ty) {
                                Some(parts) => {
                                    let values = results.by_ref().take(parts.len()).collect();
                                    value_map.insert_parts(ir_result, values);
                                }
                                None => {
                                    let result =
                                        results.next().ok_or("too few Cranelift call results")?;
                                    value_map.insert(ir_result, result);
                                }
                            }
                        }
                    }
                }
                NativeInstKind::Uaddo(uaddo) => {
                    let lhs = resolve_value(function, *uaddo.lhs(), &value_map, &mut builder)?;
                    let rhs = resolve_value(function, *uaddo.rhs(), &value_map, &mut builder)?;
                    let (result_val, overflow) = emit_scalar_overflow(
                        lhs,
                        rhs,
                        function.dfg.value_ty(*uaddo.lhs()),
                        ScalarArithmetic::Add,
                        false,
                        &mut builder,
                    );
                    insert_clif_results(function, inst_id, [result_val, overflow], &mut value_map);
                }
                NativeInstKind::Saddo(saddo) => {
                    let lhs = resolve_value(function, *saddo.lhs(), &value_map, &mut builder)?;
                    let rhs = resolve_value(function, *saddo.rhs(), &value_map, &mut builder)?;
                    let (result_val, overflow) = emit_scalar_overflow(
                        lhs,
                        rhs,
                        function.dfg.value_ty(*saddo.lhs()),
                        ScalarArithmetic::Add,
                        true,
                        &mut builder,
                    );
                    insert_clif_results(function, inst_id, [result_val, overflow], &mut value_map);
                }
                NativeInstKind::Usubo(usubo) => {
                    let lhs = resolve_value(function, *usubo.lhs(), &value_map, &mut builder)?;
                    let rhs = resolve_value(function, *usubo.rhs(), &value_map, &mut builder)?;
                    let (result_val, overflow) = emit_scalar_overflow(
                        lhs,
                        rhs,
                        function.dfg.value_ty(*usubo.lhs()),
                        ScalarArithmetic::Sub,
                        false,
                        &mut builder,
                    );
                    insert_clif_results(function, inst_id, [result_val, overflow], &mut value_map);
                }
                NativeInstKind::Ssubo(ssubo) => {
                    let lhs = resolve_value(function, *ssubo.lhs(), &value_map, &mut builder)?;
                    let rhs = resolve_value(function, *ssubo.rhs(), &value_map, &mut builder)?;
                    let (result_val, overflow) = emit_scalar_overflow(
                        lhs,
                        rhs,
                        function.dfg.value_ty(*ssubo.lhs()),
                        ScalarArithmetic::Sub,
                        true,
                        &mut builder,
                    );
                    insert_clif_results(function, inst_id, [result_val, overflow], &mut value_map);
                }
                NativeInstKind::Umulo(umulo) => {
                    let [lhs, rhs] = [*umulo.lhs(), *umulo.rhs()].map(|value| {
                        word_operand(function, value, &value_map, &mut known_bits, &mut builder)
                    });
                    let (lhs, rhs) = (lhs?, rhs?);
                    let (result_val, overflow) = emit_scalar_overflow(
                        lhs,
                        rhs,
                        function.dfg.value_ty(*umulo.lhs()),
                        ScalarArithmetic::Mul,
                        false,
                        &mut builder,
                    );
                    insert_clif_results(function, inst_id, [result_val, overflow], &mut value_map);
                }
                NativeInstKind::Smulo(smulo) => {
                    let lhs = resolve_value(function, *smulo.lhs(), &value_map, &mut builder)?;
                    let rhs = resolve_value(function, *smulo.rhs(), &value_map, &mut builder)?;
                    let (result_val, overflow) = emit_scalar_overflow(
                        lhs,
                        rhs,
                        function.dfg.value_ty(*smulo.lhs()),
                        ScalarArithmetic::Mul,
                        true,
                        &mut builder,
                    );
                    insert_clif_results(function, inst_id, [result_val, overflow], &mut value_map);
                }
                NativeInstKind::Snego(snego) => {
                    let val = resolve_value(function, *snego.arg(), &value_map, &mut builder)?;
                    let ty = builder.func.dfg.value_type(val);
                    let zero = scalar_constant(ty, 0, &mut builder);
                    let (result_val, overflow) = emit_scalar_overflow(
                        zero,
                        val,
                        function.dfg.value_ty(*snego.arg()),
                        ScalarArithmetic::Sub,
                        true,
                        &mut builder,
                    );
                    insert_clif_results(function, inst_id, [result_val, overflow], &mut value_map);
                }
                NativeInstKind::Uaddsat(uaddsat) => {
                    let lhs = resolve_value(function, *uaddsat.lhs(), &value_map, &mut builder)?;
                    let rhs = resolve_value(function, *uaddsat.rhs(), &value_map, &mut builder)?;
                    let (raw, overflow) = builder.ins().uadd_overflow(lhs, rhs);
                    let max = unsigned_max_value(builder.func.dfg.value_type(lhs), &mut builder);
                    let result_val = builder.ins().select(overflow, max, raw);
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::Saddsat(saddsat) => {
                    let lhs = resolve_value(function, *saddsat.lhs(), &value_map, &mut builder)?;
                    let rhs = resolve_value(function, *saddsat.rhs(), &value_map, &mut builder)?;
                    let (raw, overflow) = builder.ins().sadd_overflow(lhs, rhs);
                    let ty = builder.func.dfg.value_type(lhs);
                    let zero = scalar_constant(ty, 0, &mut builder);
                    let lhs_neg = builder.ins().icmp(IntCC::SignedLessThan, lhs, zero);
                    let min = signed_min_value(ty, &mut builder);
                    let max = signed_max_value(ty, &mut builder);
                    let sat = builder.ins().select(lhs_neg, min, max);
                    let result_val = builder.ins().select(overflow, sat, raw);
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::Usubsat(usubsat) => {
                    let lhs = resolve_value(function, *usubsat.lhs(), &value_map, &mut builder)?;
                    let rhs = resolve_value(function, *usubsat.rhs(), &value_map, &mut builder)?;
                    let (raw, overflow) = builder.ins().usub_overflow(lhs, rhs);
                    let ty = builder.func.dfg.value_type(lhs);
                    let zero = scalar_constant(ty, 0, &mut builder);
                    let result_val = builder.ins().select(overflow, zero, raw);
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::Ssubsat(ssubsat) => {
                    let lhs = resolve_value(function, *ssubsat.lhs(), &value_map, &mut builder)?;
                    let rhs = resolve_value(function, *ssubsat.rhs(), &value_map, &mut builder)?;
                    let (raw, overflow) = builder.ins().ssub_overflow(lhs, rhs);
                    let ty = builder.func.dfg.value_type(lhs);
                    let zero = scalar_constant(ty, 0, &mut builder);
                    let lhs_neg = builder.ins().icmp(IntCC::SignedLessThan, lhs, zero);
                    let min = signed_min_value(ty, &mut builder);
                    let max = signed_max_value(ty, &mut builder);
                    let sat = builder.ins().select(lhs_neg, min, max);
                    let result_val = builder.ins().select(overflow, sat, raw);
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::Umulsat(umulsat) => {
                    let [lhs, rhs] = [*umulsat.lhs(), *umulsat.rhs()].map(|value| {
                        word_operand(function, value, &value_map, &mut known_bits, &mut builder)
                    });
                    let (lhs, rhs) = (lhs?, rhs?);
                    let (raw, overflow) = emit_scalar_mul_overflow(lhs, rhs, false, &mut builder);
                    let max = unsigned_max_value(builder.func.dfg.value_type(lhs), &mut builder);
                    let result_val = builder.ins().select(overflow, max, raw);
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::Smulsat(smulsat) => {
                    let lhs = resolve_value(function, *smulsat.lhs(), &value_map, &mut builder)?;
                    let rhs = resolve_value(function, *smulsat.rhs(), &value_map, &mut builder)?;
                    let (raw, overflow) = emit_scalar_mul_overflow(lhs, rhs, true, &mut builder);
                    let ty = builder.func.dfg.value_type(lhs);
                    let zero = scalar_constant(ty, 0, &mut builder);
                    let lhs_neg = builder.ins().icmp(IntCC::SignedLessThan, lhs, zero);
                    let rhs_neg = builder.ins().icmp(IntCC::SignedLessThan, rhs, zero);
                    let same_sign = builder.ins().icmp(IntCC::Equal, lhs_neg, rhs_neg);
                    let min = signed_min_value(ty, &mut builder);
                    let max = signed_max_value(ty, &mut builder);
                    let sat = builder.ins().select(same_sign, max, min);
                    let result_val = builder.ins().select(overflow, sat, raw);
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, result_val);
                    }
                }
                NativeInstKind::ObjLoad(obj_load) => {
                    let addr =
                        resolve_value(function, *obj_load.object(), &value_map, &mut builder)?;
                    // Memory nothing changes while the function runs loads
                    // anywhere: Cranelift places the load at its first use.
                    let flags = if is_constant_object(function, &readonly_args, *obj_load.object())
                    {
                        LOAD_FLAGS.with_readonly().with_can_move()
                    } else {
                        LOAD_FLAGS
                    };
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let result_ty = function.dfg.value_ty(result);
                        if frame.forwards(result) {
                            value_map.insert(result, addr);
                        } else if uses_indirect_value_representation(&module.ctx, result_ty) {
                            let result_addr = frame.address(result, &mut builder)?;
                            copy_value(
                                result_ty,
                                addr,
                                result_addr,
                                &module.ctx,
                                target_config,
                                &mut builder,
                            )?;
                            value_map.insert(result, result_addr);
                        } else {
                            load_value(
                                result,
                                result_ty,
                                addr,
                                0,
                                flags,
                                &mut value_map,
                                &module.ctx,
                                &mut builder,
                            )?;
                        }
                    }
                }
                NativeInstKind::ExtractValue(extract) if sha256_words.holds(*extract.dest()) => {
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let word = sha256_words.extract(function, extract, &mut builder)?;
                        value_map.insert(result, word);
                    }
                }
                NativeInstKind::InsertValue(_)
                | NativeInstKind::AggMake(_)
                | NativeInstKind::ConstLoad(_)
                    if function
                        .dfg
                        .inst_result(inst_id)
                        .is_some_and(|result| sha256_words.holds(result)) =>
                {
                    sha256_words.build(function, inst_id, &value_map, &mut builder)?
                }
                NativeInstKind::ExtractValue(extract)
                    if let Some(parts) =
                        register_parts(&module.ctx, function.dfg.value_ty(*extract.dest())) =>
                {
                    let values =
                        resolve_parts(function, *extract.dest(), &parts, &value_map, &mut builder)?;
                    let idx = constant_value_index(function, *extract.idx(), "extract_value")?;
                    let dest_ty = function.dfg.value_ty(*extract.dest());
                    let (offset, elem_ty) = aggregate_elem_offset(&module.ctx, dest_ty, idx)?;
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let range = parts_within(
                            &parts,
                            offset as u32,
                            value_storage_size(elem_ty, &module.ctx)?,
                        );
                        insert_field_part_values(
                            &module.ctx,
                            result,
                            elem_ty,
                            &values[range],
                            &mut value_map,
                            &mut builder,
                        )?;
                    }
                }
                NativeInstKind::ExtractValue(extract) => {
                    let base = resolve_operand(
                        function,
                        *extract.dest(),
                        &value_map,
                        target_config,
                        &mut builder,
                    )?;
                    let idx = constant_value_index(function, *extract.idx(), "extract_value")?;
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let result_ty = function.dfg.value_ty(result);
                        let dest_ty = function.dfg.value_ty(*extract.dest());
                        let (offset, elem_ty) = aggregate_elem_offset(&module.ctx, dest_ty, idx)?;
                        if result_ty != elem_ty {
                            return Err(format!(
                                "extract_value element type mismatch: expected {elem_ty:?}, got {result_ty:?}"
                            ));
                        }
                        if uses_indirect_value_representation(&module.ctx, result_ty) {
                            let addr = builder.ins().iadd_imm_s(base, offset as i64);
                            value_map.insert(result, addr);
                        } else {
                            load_value(
                                result,
                                result_ty,
                                base,
                                offset,
                                LOAD_FLAGS,
                                &mut value_map,
                                &module.ctx,
                                &mut builder,
                            )?;
                        }
                    }
                }
                NativeInstKind::InsertValue(insert)
                    if let Some(parts) =
                        register_parts(&module.ctx, function.dfg.value_ty(*insert.dest())) =>
                {
                    let Some(result) = function.dfg.inst_result(inst_id) else {
                        continue;
                    };
                    let result_ty = function.dfg.value_ty(result);
                    let mut values =
                        resolve_parts(function, *insert.dest(), &parts, &value_map, &mut builder)?;
                    let idx = constant_value_index(function, *insert.idx(), "insert_value")?;
                    let (offset, elem_ty) = aggregate_elem_offset(&module.ctx, result_ty, idx)?;
                    let field =
                        field_part_values(function, *insert.value(), &value_map, &mut builder)?;
                    replace_parts(
                        &parts,
                        &mut values,
                        offset as u32,
                        value_storage_size(elem_ty, &module.ctx)?,
                        &field,
                    )?;
                    value_map.insert_parts(result, values);
                }
                NativeInstKind::InsertValue(insert) => {
                    // No insert into an `agg.make` is left
                    // (`check_fresh_aggregates_folded`);
                    // an insert into a `zero` copies it like any base.
                    let Some(result) = function.dfg.inst_result(inst_id) else {
                        continue;
                    };
                    let result_ty = function.dfg.value_ty(result);
                    let source_value = *insert.dest();
                    // An insert result owns its storage. Its sole consumer in
                    // the same block continues construction there without
                    // changing an observable SSA snapshot (see `FrameSlots`).
                    let result_addr = if frame.continues_source(inst_id, source_value) {
                        resolve_value(function, source_value, &value_map, &mut builder)?
                    } else {
                        let address =
                            storage_address(&frame, function, result, &value_map, &mut builder)?;
                        store_indirect(
                            function,
                            source_value,
                            address,
                            result_ty,
                            &value_map,
                            target_config,
                            &mut builder,
                        )?;
                        address
                    };

                    let idx = constant_value_index(function, *insert.idx(), "insert_value")?;
                    let (offset, elem_ty) = aggregate_elem_offset(&module.ctx, result_ty, idx)?;
                    let value_ty = function.dfg.value_ty(*insert.value());
                    if value_ty != elem_ty {
                        return Err(format!(
                            "insert_value element type mismatch: expected {elem_ty:?}, got {value_ty:?}"
                        ));
                    }

                    // Unless the value was built in this field.
                    if !frame.in_place(inst_id, idx) {
                        store_field(
                            function,
                            *insert.value(),
                            result_addr,
                            offset,
                            value_ty,
                            &value_map,
                            target_config,
                            &mut builder,
                        )?;
                    }
                    value_map.insert(result, result_addr);
                }
                NativeInstKind::Gep(gep) => {
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let addr = translate_gep(
                            &module.ctx,
                            function,
                            gep.values(),
                            &value_map,
                            &mut builder,
                        )?;
                        value_map.insert(result, addr);
                    }
                }
                NativeInstKind::Alloca(alloca) => {
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let slot = builder
                            .create_sized_stack_slot(stack_slot_data(*alloca.ty(), &module.ctx)?);
                        let addr = builder.ins().stack_addr(pointer_type, slot, 0);
                        value_map.insert(result, addr);
                    }
                }
                NativeInstKind::Mstore(mstore) => {
                    let addr = resolve_pointer_sized_value(
                        function,
                        *mstore.addr(),
                        &value_map,
                        pointer_type,
                        &mut builder,
                    )?;
                    let store_ty = *mstore.ty();
                    if frame.forwards(*mstore.value()) {
                        let src =
                            resolve_value(function, *mstore.value(), &value_map, &mut builder)?;
                        forward_value(
                            store_ty,
                            src,
                            addr,
                            &module.ctx,
                            target_config,
                            &mut builder,
                        )?;
                    } else if uses_indirect_value_representation(&module.ctx, store_ty) {
                        store_indirect(
                            function,
                            *mstore.value(),
                            addr,
                            store_ty,
                            &value_map,
                            target_config,
                            &mut builder,
                        )?;
                    } else {
                        let (base, offset) = split_displacement(addr, &builder.func.dfg);
                        store_value(
                            function,
                            *mstore.value(),
                            base,
                            offset,
                            &value_map,
                            &mut builder,
                        )?;
                    }
                }
                NativeInstKind::Memzero(memzero) => {
                    let dest = resolve_pointer_sized_value(
                        function,
                        *memzero.dest(),
                        &value_map,
                        pointer_type,
                        &mut builder,
                    )?;
                    let len = resolve_pointer_sized_value(
                        function,
                        *memzero.len(),
                        &value_map,
                        pointer_type,
                        &mut builder,
                    )?;
                    let zero = builder.ins().iconst(clif::types::I8, 0);
                    builder.call_memset(target_config, dest, zero, len);
                }
                NativeInstKind::Memcopy(copy) => {
                    let [dest, src] = [*copy.dest(), *copy.src()].map(|address| {
                        resolve_pointer_sized_value(
                            function,
                            address,
                            &value_map,
                            pointer_type,
                            &mut builder,
                        )
                    });
                    let (dest, src) = (dest?, src?);
                    // A short constant copy loads every byte before storing any,
                    // so its ranges may overlap, as `memmove`'s may.
                    match function
                        .dfg
                        .value_imm(*copy.len())
                        .and_then(Immediate::to_nonnegative_usize)
                        .and_then(|len| u32::try_from(len).ok())
                        .filter(|&len| len <= INLINE_MEMORY_BYTES)
                    {
                        Some(len) => move_bytes(src, dest, len, &mut builder),
                        None => {
                            let len = resolve_pointer_sized_value(
                                function,
                                *copy.len(),
                                &value_map,
                                pointer_type,
                                &mut builder,
                            )?;
                            builder.call_memmove(target_config, dest, src, len);
                        }
                    }
                }
                NativeInstKind::Mload(mload) => {
                    let addr = resolve_pointer_sized_value(
                        function,
                        *mload.addr(),
                        &value_map,
                        pointer_type,
                        &mut builder,
                    )?;
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let result_ty = function.dfg.value_ty(result);
                        if frame.forwards(result) {
                            value_map.insert(result, addr);
                        } else if uses_indirect_value_representation(&module.ctx, result_ty) {
                            let result_addr = frame.address(result, &mut builder)?;
                            copy_value(
                                result_ty,
                                addr,
                                result_addr,
                                &module.ctx,
                                target_config,
                                &mut builder,
                            )?;
                            value_map.insert(result, result_addr);
                        } else {
                            let (base, offset) = split_displacement(addr, &builder.func.dfg);
                            load_value(
                                result,
                                result_ty,
                                base,
                                offset,
                                LOAD_FLAGS,
                                &mut value_map,
                                &module.ctx,
                                &mut builder,
                            )?;
                        }
                    }
                }
                NativeInstKind::ObjStore(_)
                    if frame.stored_in_place(inst_id) || owned_stores.contains(&inst_id) => {}
                NativeInstKind::ObjStore(obj_store) => {
                    let dest =
                        resolve_value(function, *obj_store.object(), &value_map, &mut builder)?;
                    let val_ty = function.dfg.value_ty(*obj_store.value());
                    if frame.forwards(*obj_store.value()) {
                        let src =
                            resolve_value(function, *obj_store.value(), &value_map, &mut builder)?;
                        forward_value(val_ty, src, dest, &module.ctx, target_config, &mut builder)?;
                    } else if uses_indirect_value_representation(&module.ctx, val_ty) {
                        store_indirect(
                            function,
                            *obj_store.value(),
                            dest,
                            val_ty,
                            &value_map,
                            target_config,
                            &mut builder,
                        )?;
                    } else {
                        store_value(
                            function,
                            *obj_store.value(),
                            dest,
                            0,
                            &value_map,
                            &mut builder,
                        )?;
                    }
                }
                NativeInstKind::ObjAlloc(_)
                    if let Some(result) = function.dfg.inst_result(inst_id)
                        && let Some((arg, offset)) = owned_objects
                            .get(&result)
                            .map(|&arg| (arg, 0))
                            .or_else(|| frame.aliased(result)) =>
                {
                    let storage = resolve_value(function, arg, &value_map, &mut builder)?;
                    let storage = if offset == 0 {
                        storage
                    } else {
                        builder.ins().iadd_imm_u(storage, i64::from(offset))
                    };
                    value_map.insert(result, storage);
                }
                NativeInstKind::ObjAlloc(obj_alloc) => {
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let slot = builder.create_sized_stack_slot(stack_slot_data(
                            *obj_alloc.ty(),
                            &module.ctx,
                        )?);
                        value_map.insert(result, builder.ins().stack_addr(pointer_type, slot, 0));
                    }
                }
                NativeInstKind::ObjProj(obj_proj) => {
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let addr = translate_aggregate_projection(
                            &module.ctx,
                            function,
                            obj_proj.values(),
                            "obj.proj",
                            &value_map,
                            &mut builder,
                        )?;
                        value_map.insert(result, addr);
                    }
                }
                NativeInstKind::ObjIndex(obj_index) => {
                    let base =
                        resolve_value(function, *obj_index.object(), &value_map, &mut builder)?;
                    let index = resolve_index(
                        function,
                        *obj_index.index(),
                        false,
                        &value_map,
                        &mut builder,
                    )?;
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let obj_ty = function.dfg.value_ty(*obj_index.object());
                        let elem_size = compute_element_size(obj_ty, &module.ctx)?;
                        let elem_size = i64::try_from(elem_size)
                            .map_err(|_| "array element size overflows i64".to_string())?;
                        let stride = builder.ins().iconst(clif::types::I64, elem_size);
                        let offset = builder.ins().imul(index, stride);
                        let addr = builder.ins().iadd(base, offset);
                        value_map.insert(result, addr);
                    }
                }
                NativeInstKind::ConstRef(const_ref) => {
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let addr = global_address(
                            const_ref.global().gv(),
                            data_ids,
                            clif_module,
                            &mut builder,
                        )?;
                        value_map.insert(result, addr);
                    }
                }
                NativeInstKind::SymAddr(sym_addr)
                    if let SymbolRef::Global(gv) = sym_addr.sym()
                        && let Some(result) = function.dfg.inst_result(inst_id) =>
                {
                    let addr = global_address(*gv, data_ids, clif_module, &mut builder)?;
                    value_map.insert(result, addr);
                }
                NativeInstKind::ConstProj(const_proj) => {
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let addr = translate_aggregate_projection(
                            &module.ctx,
                            function,
                            const_proj.values(),
                            "const.proj",
                            &value_map,
                            &mut builder,
                        )?;
                        value_map.insert(result, addr);
                    }
                }
                NativeInstKind::ConstIndex(const_index) => {
                    let base =
                        resolve_value(function, *const_index.object(), &value_map, &mut builder)?;
                    let index = resolve_index(
                        function,
                        *const_index.index(),
                        false,
                        &value_map,
                        &mut builder,
                    )?;
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let obj_ty = function.dfg.value_ty(*const_index.object());
                        let elem_size = compute_element_size(obj_ty, &module.ctx)?;
                        let elem_size = i64::try_from(elem_size)
                            .map_err(|_| "array element size overflows i64".to_string())?;
                        let stride = builder.ins().iconst(clif::types::I64, elem_size);
                        let offset = builder.ins().imul(index, stride);
                        let ptr = builder.ins().iadd(base, offset);
                        value_map.insert(result, ptr);
                    }
                }
                NativeInstKind::ConstLoad(const_load) => {
                    let addr =
                        resolve_value(function, *const_load.object(), &value_map, &mut builder)?;
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let result_ty = function.dfg.value_ty(result);
                        if uses_indirect_value_representation(&module.ctx, result_ty) {
                            value_map.insert(result, addr);
                        } else {
                            load_value(
                                result,
                                result_ty,
                                addr,
                                0,
                                LOAD_FLAGS,
                                &mut value_map,
                                &module.ctx,
                                &mut builder,
                            )?;
                        }
                    }
                }
                NativeInstKind::Unreachable(_) => {
                    emit_trap(&mut builder, TrapCode::user(1).unwrap());
                }
                NativeInstKind::Phi(_) => continue,
                NativeInstKind::AggMake(make)
                    if let Some(result) = function.dfg.inst_result(inst_id)
                        && let Some(parts) =
                            register_parts(&module.ctx, function.dfg.value_ty(result)) =>
                {
                    let result_ty = function.dfg.value_ty(result);
                    let mut values = zero_parts(&module.ctx, &parts, &mut builder)?;
                    for (idx, &field) in make.values().iter().enumerate() {
                        let (offset, ty) = aggregate_elem_offset(&module.ctx, result_ty, idx)?;
                        let field_values =
                            field_part_values(function, field, &value_map, &mut builder)?;
                        replace_parts(
                            &parts,
                            &mut values,
                            offset as u32,
                            value_storage_size(ty, &module.ctx)?,
                            &field_values,
                        )?;
                    }
                    value_map.insert_parts(result, values);
                }
                NativeInstKind::AggMake(make) => {
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let result_ty = function.dfg.value_ty(result);
                        let addr =
                            storage_address(&frame, function, result, &value_map, &mut builder)?;
                        // `zero` fields are written first. Padding is
                        // not part of the value, so it keeps whatever it
                        // holds.
                        let mut written = Vec::new();
                        let mut stored = Vec::new();
                        for (idx, &field) in make.values().iter().enumerate() {
                            let (offset, ty) = aggregate_elem_offset(&module.ctx, result_ty, idx)?;
                            if is_zero_literal(function, field) {
                                continue;
                            }
                            written.push((offset as u32, value_storage_size(ty, &module.ctx)?));
                            if !frame.in_place(inst_id, idx) {
                                stored.push((field, offset, ty));
                            }
                        }
                        if written.len() < make.values().len() {
                            zero_unwritten_fields(
                                result_ty,
                                addr,
                                written,
                                &module.ctx,
                                target_config,
                                &mut builder,
                            )?;
                        }
                        for (field, offset, ty) in stored {
                            store_field(
                                function,
                                field,
                                addr,
                                offset,
                                ty,
                                &value_map,
                                target_config,
                                &mut builder,
                            )?;
                        }
                        value_map.insert(result, addr);
                    }
                }
                NativeInstKind::EnumMake(make)
                    if let Some(result) = function.dfg.inst_result(inst_id)
                        && let Some(parts) =
                            register_parts(&module.ctx, function.dfg.value_ty(result)) =>
                {
                    // The tag first; fields of other variants are zero.
                    let variant = *make.variant();
                    let mut values = zero_parts(&module.ctx, &parts, &mut builder)?;
                    values[0] = builder.ins().iconst(
                        tag_clif_type(&module.ctx, variant)?,
                        i64::from(variant.index()),
                    );
                    for (field, &value) in make.values().iter().enumerate() {
                        let (offset, ty) = variant_field_offset(&module.ctx, variant, field)?;
                        let field_values =
                            field_part_values(function, value, &value_map, &mut builder)?;
                        replace_parts(
                            &parts,
                            &mut values,
                            offset as u32,
                            value_storage_size(ty, &module.ctx)?,
                            &field_values,
                        )?;
                    }
                    value_map.insert_parts(result, values);
                }
                NativeInstKind::EnumMake(make) => {
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let addr =
                            storage_address(&frame, function, result, &value_map, &mut builder)?;
                        // Padding and other variants' payloads are not part
                        // of the value, so they keep whatever they hold.
                        store_variant(
                            function,
                            *make.variant(),
                            make.values(),
                            addr,
                            &value_map,
                            target_config,
                            &mut builder,
                        )?;
                        value_map.insert(result, addr);
                    }
                }
                NativeInstKind::EnumWriteVariant(write) => {
                    let addr = resolve_value(function, *write.object(), &value_map, &mut builder)?;
                    store_variant(
                        function,
                        *write.variant(),
                        write.values(),
                        addr,
                        &value_map,
                        target_config,
                        &mut builder,
                    )?;
                }
                NativeInstKind::EnumSetTag(set) => {
                    let addr = resolve_value(function, *set.object(), &value_map, &mut builder)?;
                    store_tag(&module.ctx, *set.variant(), addr, &mut builder)?;
                }
                NativeInstKind::EnumTag(tag)
                    if let Some(parts) =
                        register_parts(&module.ctx, function.dfg.value_ty(*tag.value())) =>
                {
                    let values =
                        resolve_parts(function, *tag.value(), &parts, &value_map, &mut builder)?;
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, values[0]);
                    }
                }
                NativeInstKind::EnumTag(tag) => {
                    let addr = resolve_operand(
                        function,
                        *tag.value(),
                        &value_map,
                        target_config,
                        &mut builder,
                    )?;
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let ty = function.dfg.value_ty(result);
                        load_value(
                            result,
                            ty,
                            addr,
                            0,
                            LOAD_FLAGS,
                            &mut value_map,
                            &module.ctx,
                            &mut builder,
                        )?;
                    }
                }
                NativeInstKind::EnumGetTag(tag) => {
                    let addr = resolve_value(function, *tag.object(), &value_map, &mut builder)?;
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let ty = function.dfg.value_ty(result);
                        load_value(
                            result,
                            ty,
                            addr,
                            0,
                            LOAD_FLAGS,
                            &mut value_map,
                            &module.ctx,
                            &mut builder,
                        )?;
                    }
                }
                NativeInstKind::EnumIsVariant(test)
                    if let Some(parts) =
                        register_parts(&module.ctx, function.dfg.value_ty(*test.value())) =>
                {
                    let values =
                        resolve_parts(function, *test.value(), &parts, &value_map, &mut builder)?;
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let is_variant = builder.ins().icmp_imm_u(
                            IntCC::Equal,
                            values[0],
                            i64::from(test.variant().index()),
                        );
                        value_map.insert(result, is_variant);
                    }
                }
                NativeInstKind::EnumIsVariant(test) => {
                    let addr = resolve_operand(
                        function,
                        *test.value(),
                        &value_map,
                        target_config,
                        &mut builder,
                    )?;
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let variant = *test.variant();
                        let tag_ty = tag_clif_type(&module.ctx, variant)?;
                        let tag = builder.ins().load(tag_ty, LOAD_FLAGS, addr, 0);
                        let is_variant =
                            builder
                                .ins()
                                .icmp_imm_u(IntCC::Equal, tag, i64::from(variant.index()));
                        value_map.insert(result, is_variant);
                    }
                }
                NativeInstKind::EnumAssertVariant(_) => {}
                NativeInstKind::EnumAssertVariantRef(assertion) => {
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let addr =
                            resolve_value(function, *assertion.object(), &value_map, &mut builder)?;
                        value_map.insert(result, addr);
                    }
                }
                NativeInstKind::EnumExtract(extract)
                    if let Some(parts) =
                        register_parts(&module.ctx, function.dfg.value_ty(*extract.value())) =>
                {
                    let values = resolve_parts(
                        function,
                        *extract.value(),
                        &parts,
                        &value_map,
                        &mut builder,
                    )?;
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let field =
                            constant_value_index(function, *extract.field(), "enum.extract")?;
                        let (offset, ty) =
                            variant_field_offset(&module.ctx, *extract.variant(), field)?;
                        let range = parts_within(
                            &parts,
                            offset as u32,
                            value_storage_size(ty, &module.ctx)?,
                        );
                        insert_field_part_values(
                            &module.ctx,
                            result,
                            ty,
                            &values[range],
                            &mut value_map,
                            &mut builder,
                        )?;
                    }
                }
                NativeInstKind::EnumExtract(extract) => {
                    let base = resolve_operand(
                        function,
                        *extract.value(),
                        &value_map,
                        target_config,
                        &mut builder,
                    )?;
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let field =
                            constant_value_index(function, *extract.field(), "enum.extract")?;
                        let (offset, ty) =
                            variant_field_offset(&module.ctx, *extract.variant(), field)?;
                        if uses_indirect_value_representation(&module.ctx, ty) {
                            let addr = builder.ins().iadd_imm_s(base, i64::from(offset));
                            value_map.insert(result, addr);
                        } else {
                            load_value(
                                result,
                                ty,
                                base,
                                offset,
                                LOAD_FLAGS,
                                &mut value_map,
                                &module.ctx,
                                &mut builder,
                            )?;
                        }
                    }
                }
                NativeInstKind::EnumProj(proj) => {
                    let base = resolve_value(function, *proj.object(), &value_map, &mut builder)?;
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        let field = constant_value_index(function, *proj.field(), "enum.proj")?;
                        let (offset, _) =
                            variant_field_offset(&module.ctx, *proj.variant(), field)?;
                        let addr = builder.ins().iadd_imm_s(base, i64::from(offset));
                        value_map.insert(result, addr);
                    }
                }
                NativeInstKind::GetFunctionPtr(_)
                | NativeInstKind::SymAddr(_)
                | NativeInstKind::SymSize(_) => {
                    return Err(format!(
                        "symbolic instruction {:?} is not supported by the host-native Cranelift backend",
                        inst_data.kind()
                    ));
                }
                NativeInstKind::ObjMaterializeStack(materialize) => {
                    let value =
                        resolve_value(function, *materialize.object(), &value_map, &mut builder)?;
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, value);
                    }
                }
                // An object reference is the address of its storage.
                NativeInstKind::ObjFromPtr(from_ptr) => {
                    let value = resolve_value(function, *from_ptr.ptr(), &value_map, &mut builder)?;
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, value);
                    }
                }
                NativeInstKind::MemAllocDynamic(allocate) => {
                    let size = if function.dfg.value_ty(*allocate.size()) == Type::I256 {
                        let [low, high, upper, top] =
                            resolve_i256(function, *allocate.size(), &value_map, &mut builder)?;
                        let high = builder.ins().bor(high, upper);
                        let high = builder.ins().bor(high, top);
                        builder.ins().trapnz(high, TrapCode::user(2).unwrap());
                        low
                    } else {
                        let size =
                            resolve_value(function, *allocate.size(), &value_map, &mut builder)?;
                        if builder.func.dfg.value_type(size).bits() > pointer_type.bits() {
                            let high = builder
                                .ins()
                                .ushr_imm_u(size, i64::from(pointer_type.bits()));
                            let overflow = builder.ins().icmp_imm_u(IntCC::NotEqual, high, 0);
                            builder.ins().trapnz(overflow, TrapCode::user(2).unwrap());
                        }
                        resize_int_value(size, pointer_type, false, &mut builder)
                    };
                    let address = heap_allocate(module, size, clif_module, &mut builder)?;
                    if let Some(result) = function.dfg.inst_result(inst_id) {
                        value_map.insert(result, address);
                    }
                }
            }
            // Canonicalize every producer, including loads, casts, and call
            // results. Phi inputs are already canonical on their incoming edges.
            for &result in function.dfg.inst_results(inst_id) {
                let ty = function.dfg.value_ty(result);
                if ty == Type::I1 {
                    let value = normalize_scalar(value_map[&result], ty, &mut builder);
                    value_map.insert(result, value);
                }
            }
        }
    }

    builder.seal_all_blocks();
    builder.finalize(clif_module.target_config());
    propagate_cold_blocks(&mut ctx.func);
    simplify_isplits(&mut ctx.func);

    if module.ctx.triple == TargetTriple::SP1 {
        // SP1 objects are statically linked within PC-relative relocation range.
        // Far RV64 references embed address literals in executable text, which
        // SP1 would decode as instructions. Include frontend-created libcalls
        // and imported globals, not just explicit Sonatina call instructions.
        for data in ctx.func.dfg.ext_funcs.values_mut() {
            data.colocated = true;
        }
        for data in ctx.func.global_values.values_mut() {
            if let clif::GlobalValueData::Symbol { colocated, .. } = data {
                *colocated = true;
            }
        }
    }

    if std::env::var("DUMP_CLIF").is_ok() {
        let name = module.ctx.func_sig(func_ref, |sig| sig.name().to_string());
        eprintln!("[cranelift] CLIF IR for {name}:\n{}", ctx.func.display());
    }

    Ok(ctx)
}

/// The address of the storage of the class root `value`: its frame slot, the
/// object its class is built at, or its place in the class it is embedded
/// in, which may itself be built at an object.
fn storage_address(
    frame: &FrameSlots,
    function: &Function,
    value: ValueId,
    value_map: &ValueMap,
    builder: &mut FunctionBuilder,
) -> Result<clif::Value, String> {
    if let Some((parent, offset)) = frame.embedded_in(value) {
        let parent = storage_address(frame, function, parent, value_map, builder)?;
        return Ok(builder.ins().iadd_imm_s(parent, i64::from(offset)));
    }
    match frame.stored_at(value) {
        Some(object) => resolve_value(function, object, value_map, builder),
        None => frame.address(value, builder),
    }
}

/// The bytes of a cache line on the native hosts' cores.
const CACHE_LINE: usize = 64;

/// The alignment of a function of `size` bytes: at least `minimum` and the
/// ISA's `preferred` one. On a target with a `cache_line`, a function no
/// longer than a line is aligned to the power of two at or above its size, so
/// that it never straddles two lines; a longer one starts a line. The op cache
/// holds a line's ops together, so a function starting mid-line takes a line
/// more, and a hot threaded handler at a 32-byte offset missed it six times as
/// often.
fn function_alignment(size: usize, minimum: u32, preferred: u32, cache_line: Option<usize>) -> u64 {
    let line = cache_line.map_or(1, |line| size.next_power_of_two().min(line));
    u64::from(minimum.max(preferred)).max(line as u64)
}

/// A switch with one destination, as a mask of its keys from `first` on.
struct BitTest {
    first: u64,
    mask: u64,
    dest: BlockId,
}

/// The bit test for `keys`, if they are at least three, share a destination and
/// span no more than a word. Fewer are as cheap to compare in turn.
fn bit_test(keys: &[(U256, BlockId)]) -> Option<BitTest> {
    let &(_, dest) = keys.first()?;
    let low = |key: &U256| (key.0[1..] == [0; 3]).then(|| key.low_u64());
    let mut low_keys = Vec::with_capacity(keys.len());
    for (key, key_dest) in keys {
        if *key_dest != dest {
            return None;
        }
        low_keys.push(low(key)?);
    }
    let first = *low_keys.iter().min()?;
    let last = *low_keys.iter().max()?;
    if keys.len() < 3 || last - first >= 64 {
        return None;
    }
    let mask = low_keys
        .iter()
        .fold(0, |mask, key| mask | 1 << (key - first));
    Some(BitTest { first, mask, dest })
}

fn heap_allocate(
    module: &Module,
    size: clif::Value,
    clif_module: &mut impl ClifModule,
    builder: &mut FunctionBuilder,
) -> Result<clif::Value, String> {
    if module.ctx.triple == TargetTriple::SP1 {
        return Err("host heap allocation is unavailable on SP1".into());
    }
    // A private `malloc` takes another symbol, but an exported one would
    // receive the allocations.
    if module.funcs().iter().any(|&func| {
        module.ctx.func_sig(func, |sig| {
            sig.name() == HOST_ALLOCATOR && matches!(sig.linkage(), SonatinaLinkage::Public)
        })
    }) {
        return Err("native heap allocation requires the host malloc symbol".into());
    }
    let pointer_type = clif_module.target_config().pointer_type();
    let mut signature = clif_module.make_signature();
    signature.params.push(clif::AbiParam::new(pointer_type));
    signature.returns.push(clif::AbiParam::new(pointer_type));
    let allocator = clif_module
        .declare_function(HOST_ALLOCATOR, Linkage::Import, &signature)
        .map_err(|error| format!("failed to declare native allocator: {error}"))?;
    let allocator = clif_module.declare_func_in_func(allocator, builder.func);
    // Give even zero-sized allocations an address and trap on allocation failure.
    let empty = builder.ins().icmp_imm_u(IntCC::Equal, size, 0);
    let one = builder.ins().iconst(pointer_type, 1);
    let size = builder.ins().select(empty, one, size);
    let call = builder.ins().call(allocator, &[size]);
    let address = builder.inst_results(call)[0];
    builder.ins().trapz(address, TrapCode::user(2).unwrap());
    Ok(address)
}

/// Translates a division or remainder. Cranelift divides only up to 64
/// bits; wider operands use the module's divider.
#[allow(clippy::too_many_arguments)]
fn translate_div_rem(
    kind: DivRemKind,
    lhs: ValueId,
    rhs: ValueId,
    inst_id: InstId,
    function: &Function,
    value_map: &mut ValueMap,
    divider: &mut Divider,
    clif_module: &mut impl ClifModule,
    builder: &mut FunctionBuilder,
) -> Result<(), String> {
    let result = function
        .dfg
        .inst_result(inst_id)
        .ok_or("division has no result")?;
    match function.dfg.value_ty(lhs) {
        Type::I256 => {
            let lhs = resolve_i256(function, lhs, value_map, builder)?;
            let rhs = resolve_i256(function, rhs, value_map, builder)?;
            let call = divider.call(clif_module, builder, Numerator::Word)?;
            value_map.insert_limbs(result, div_rem(kind, lhs, rhs, call, builder));
        }
        Type::I128 => {
            let lhs = resolve_value(function, lhs, value_map, builder)?;
            let rhs = resolve_value(function, rhs, value_map, builder)?;
            let call = divider.call(clif_module, builder, Numerator::Word)?;
            value_map.insert(result, div_rem_i128(kind, lhs, rhs, call, builder));
        }
        ty => {
            let lhs = resolve_value(function, lhs, value_map, builder)?;
            let rhs = resolve_value(function, rhs, value_map, builder)?;
            value_map.insert(result, emit_scalar_div_rem(lhs, rhs, ty, kind, builder));
        }
    }
    Ok(())
}

type ModularOp = fn(Limbs, Limbs, Limbs, DividerCall, &mut FunctionBuilder) -> Limbs;

/// Translates `evm_add_mod` or `evm_mul_mod`. Narrower operands are
/// zero-extended to i256, and the result, below the modulus, truncated.
#[allow(clippy::too_many_arguments)]
fn translate_modular(
    op: ModularOp,
    numerator: Numerator,
    operands: [ValueId; 3],
    inst_id: InstId,
    function: &Function,
    value_map: &mut ValueMap,
    divider: &mut Divider,
    clif_module: &mut impl ClifModule,
    builder: &mut FunctionBuilder,
) -> Result<(), String> {
    let result = function
        .dfg
        .inst_result(inst_id)
        .ok_or("modular arithmetic has no result")?;
    let ty = function.dfg.value_ty(operands[0]);
    let operand = |value, builder: &mut FunctionBuilder| {
        if ty == Type::I256 {
            resolve_i256(function, value, value_map, builder)
        } else {
            resolve_value(function, value, value_map, builder)
                .map(|value| extend_to_limbs(value, ty, false, builder))
        }
    };
    let [lhs, rhs, modulus] = operands;
    let lhs = operand(lhs, builder)?;
    let rhs = operand(rhs, builder)?;
    let modulus = operand(modulus, builder)?;
    let call = divider.call(clif_module, builder, numerator)?;
    let limbs = op(lhs, rhs, modulus, call, builder);
    if ty == Type::I256 {
        value_map.insert_limbs(result, limbs);
    } else {
        let clif_ty = sonatina_scalar_type_to_clif_or_err(ty)?;
        value_map.insert(result, truncate_limbs(limbs, clif_ty, builder));
    }
    Ok(())
}

/// Extends `from` to `to`, which may be i256.
#[allow(clippy::too_many_arguments)]
fn translate_extend(
    from: ValueId,
    to: Type,
    signed: bool,
    inst_id: InstId,
    function: &Function,
    value_map: &mut ValueMap,
    pointer_type: clif::Type,
    builder: &mut FunctionBuilder,
) -> Result<(), String> {
    let result = function
        .dfg
        .inst_result(inst_id)
        .ok_or("extension has no result")?;
    let from_ty = function.dfg.value_ty(from);
    let value = resolve_value(function, from, value_map, builder)?;
    if to == Type::I256 {
        value_map.insert_limbs(result, extend_to_limbs(value, from_ty, signed, builder));
    } else {
        let to_ty = sonatina_type_to_clif_or_err(to, pointer_type)?;
        let extended = if from_ty == Type::I1 {
            bool_to_int_value(value, to_ty, signed, builder)
        } else {
            resize_int_value(value, to_ty, signed, builder)
        };
        value_map.insert(result, extended);
    }
    Ok(())
}

fn resolve_scalar_value(
    module: &Module,
    function: &Function,
    value_id: ValueId,
    value_map: &ValueMap,
    pointer_type: clif::Type,
    builder: &mut FunctionBuilder,
) -> Result<clif::Value, String> {
    let ty = function.dfg.value_ty(value_id);
    let val = resolve_value(function, value_id, value_map, builder)?;
    if ty.is_obj_ref(&module.ctx)
        && let Some(sonatina_ir::types::CompoundType::ObjRef(elem)) =
            ty.resolve_compound(&module.ctx)
        && let Some(clif_ty) = sonatina_type_to_clif(elem, pointer_type)
    {
        return Ok(builder.ins().load(clif_ty, LOAD_FLAGS, val, 0));
    }
    Ok(val)
}

fn resolve_pointer_sized_value(
    function: &Function,
    value_id: ValueId,
    value_map: &ValueMap,
    pointer_type: clif::Type,
    builder: &mut FunctionBuilder,
) -> Result<clif::Value, String> {
    let val = if function.dfg.value_ty(value_id) == Type::I256 {
        resolve_i256(function, value_id, value_map, builder)?[0]
    } else {
        resolve_value(function, value_id, value_map, builder)?
    };
    Ok(resize_int_value(val, pointer_type, false, builder))
}

fn translate_float_binary(
    lhs: ValueId,
    rhs: ValueId,
    inst_id: InstId,
    function: &Function,
    value_map: &mut ValueMap,
    builder: &mut FunctionBuilder,
    op: impl FnOnce(&mut FunctionBuilder, clif::Value, clif::Value) -> clif::Value,
) -> Result<(), String> {
    let lhs = resolve_value(function, lhs, value_map, builder)?;
    let rhs = resolve_value(function, rhs, value_map, builder)?;
    let result = op(builder, lhs, rhs);
    value_map.insert(function.dfg.inst_result(inst_id).unwrap(), result);
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn translate_icmp(
    cc: IntCC,
    lhs: ValueId,
    rhs: ValueId,
    inst_id: InstId,
    module: &Module,
    function: &Function,
    value_map: &mut ValueMap,
    pointer_type: clif::Type,
    builder: &mut FunctionBuilder,
) -> Result<(), String> {
    let mut lhs_val =
        resolve_scalar_value(module, function, lhs, value_map, pointer_type, builder)?;
    let mut rhs_val =
        resolve_scalar_value(module, function, rhs, value_map, pointer_type, builder)?;
    if matches!(
        cc,
        IntCC::SignedLessThan
            | IntCC::SignedGreaterThan
            | IntCC::SignedLessThanOrEqual
            | IntCC::SignedGreaterThanOrEqual
    ) {
        lhs_val = signed_scalar(lhs_val, function.dfg.value_ty(lhs), builder);
        rhs_val = signed_scalar(rhs_val, function.dfg.value_ty(rhs), builder);
    }
    let result_val = builder.ins().icmp(cc, lhs_val, rhs_val);
    if let Some(result) = function.dfg.inst_result(inst_id) {
        value_map.insert(result, result_val);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use sonatina_ir::inst::{arith::Shl, downcast};

    use super::{CACHE_LINE, function_alignment, shift_count_in_range};

    #[test]
    fn functions_never_straddle_more_lines_than_they_need() {
        for size in 1..=64 {
            let alignment = function_alignment(size, 1, 32, Some(CACHE_LINE));
            assert!(alignment >= 32 && alignment.is_power_of_two(), "{size}");
            // Any start at a multiple of the alignment keeps the function in
            // one 64-byte line.
            for start in (0..256).step_by(alignment as usize) {
                assert_eq!(
                    start / 64,
                    (start + size as u64 - 1) / 64,
                    "{size} at {start}"
                );
            }
        }
        assert_eq!(function_alignment(65, 1, 32, Some(CACHE_LINE)), 64);
        assert_eq!(function_alignment(300, 16, 32, Some(CACHE_LINE)), 64);
        // Without cache lines, the ISA's alignment alone.
        assert_eq!(function_alignment(12, 2, 4, None), 4);
        assert_eq!(function_alignment(300, 2, 4, None), 4);
    }

    #[test]
    fn masked_and_scaled_counts_stay_below_the_width() {
        let source = r#"target = "x86_64-unknown-native"
func public %f(v0.i64, v1.i64, v2.i32) -> i64 {
block0:
    v3.i64 = and v1 63.i64;
    v4.i64 = shl v3 v0;
    v5.i64 = and v1 7.i64;
    v6.i64 = shl 3.i64 v5;
    v7.i64 = shl v6 v4;
    v8.i64 = shl v1 v7;
    v9.i64 = and v1 64.i64;
    v10.i64 = shl v9 v8;
    v11.i32 = and v2 31.i32;
    v12.i32 = shl v11 v2;
    v13.i64 = zext v12 i64;
    v14.i64 = add v10 v13;
    return v14;
}
"#;
        let module = sonatina_parser::parse_module(source).unwrap().module;
        let func = module.funcs()[0];
        module.func_store.view(func, |function| {
            let mut known_bits = None;
            let in_range: Vec<_> = function
                .layout
                .iter_block()
                .flat_map(|block| function.layout.iter_inst(block))
                .filter_map(|inst| {
                    downcast::<&Shl>(function.inst_set(), function.dfg.inst(inst))
                        .filter(|shl| function.dfg.value_imm(*shl.bits()).is_none())
                        .map(|shl| {
                            shift_count_in_range(
                                function,
                                *shl.bits(),
                                *shl.value(),
                                &mut known_bits,
                            )
                        })
                })
                .collect();
            // `& 63`, `(& 7) << 3` and `& 31` fit; an unmasked count and
            // `& 64`, which may equal the width, do not.
            assert_eq!(in_range, [true, true, false, false, true]);
        });
    }
}
