use indexmap::IndexMap;
use rustc_hash::{FxHashMap, FxHashSet};
use sonatina_ir::{
    GlobalVariableRef, Module,
    inst::equiv::{BinaryInstKind, InstClassKind, UnaryInstKind},
    module::FuncRef,
    object::EmbedSymbol,
};
use sonatina_triple::Architecture;
use sonatina_verifier::{
    DiagnosticCode, Location, VerificationLevel, VerifierConfig, verify_module,
    verify_module_invariants,
};
use tracing::{debug_span, info_span, trace_span};

use super::{
    CompileOptions,
    artifact::ObjectArtifact,
    error::ObjectCompileError,
    link::{LinkSectionError, SectionEmbed, link_section},
    resolve::{ObjectId, ResolvedProgram, SectionId},
};
use crate::{
    isa::evm::{EvmBackend, collect_unsupported_evm_calls, is_runtime_section_name},
    machinst::{
        assemble::CodeUnitOwner,
        lower::{
            SectionWorkModule, build_section_membership, compute_section_function_emission_order,
        },
    },
};

fn compile_required_sections_into_cache(
    program: &ResolvedProgram<'_>,
    backend: &EvmBackend,
    required: Option<&FxHashSet<SectionId>>,
    opts: &CompileOptions,
) -> Result<FxHashMap<SectionId, super::artifact::SectionArtifact>, Vec<ObjectCompileError>> {
    let _span = debug_span!(
        "sonatina.codegen.object.compile_required_sections_into_cache",
        required_len = ?required.map(|required| required.len())
    )
    .entered();
    let order = {
        let _span = trace_span!("sonatina.codegen.object.topo_sort_sections").entered();
        topo_sort_sections(program)
    };

    let mut cache: FxHashMap<SectionId, super::artifact::SectionArtifact> = FxHashMap::default();
    for &section_id in &order {
        if required.is_none_or(|required| required.contains(&section_id)) {
            let _span = trace_span!(
                "sonatina.codegen.object.compile_section_if_required",
                section_object = section_id.object.0,
                section = section_id.section
            )
            .entered();
            compile_section(program, backend, section_id, &mut cache, opts)?;
        }
    }

    if let Some(limit) = backend.max_runtime_bytes()
        && !backend.is_size_recovery()
    {
        recover_overflowing_embedded_dependencies(
            program, backend, &order, required, limit, &mut cache, opts,
        );
    }

    Ok(cache)
}

/// If a runtime section that embeds other sections still exceeds `limit` after
/// its own backend recovery, retry minimum-size lowering across its transitive
/// embed dependency closure (and re-link any other dependents of changed
/// children) using the same optimized IR.
///
/// Each overflowing parent is evaluated independently and committed only when
/// it actually brings that parent within `limit` (without pushing any other
/// runtime section over `limit`), so hopeless parents never downgrade their
/// separately deployable children.
fn recover_overflowing_embedded_dependencies(
    program: &ResolvedProgram<'_>,
    backend: &EvmBackend,
    order: &[SectionId],
    required: Option<&FxHashSet<SectionId>>,
    limit: usize,
    cache: &mut FxHashMap<SectionId, super::artifact::SectionArtifact>,
    opts: &CompileOptions,
) {
    let required_order: Vec<SectionId> = order
        .iter()
        .copied()
        .filter(|id| required.is_none_or(|req| req.contains(id)))
        .collect();
    let overflowing: Vec<SectionId> = required_order
        .iter()
        .copied()
        .filter(|&id| {
            is_resolved_runtime_section(program, id)
                && !program.section(id).embeds.is_empty()
                && cache.get(&id).is_some_and(|art| art.bytes.len() > limit)
        })
        .collect();
    if overflowing.is_empty() {
        return;
    }

    let size_backend = backend.for_size_recovery();

    for parent_id in overflowing {
        if cache[&parent_id].bytes.len() <= limit {
            continue;
        }

        let mut shrink_set: FxHashSet<SectionId> = FxHashSet::default();
        collect_embed_deps(program, parent_id, &mut shrink_set);

        let mut rebuild_set: FxHashSet<SectionId> = FxHashSet::default();
        for &id in &required_order {
            if shrink_set.contains(&id)
                || program
                    .section(id)
                    .embeds
                    .iter()
                    .any(|embed| rebuild_set.contains(&embed.source))
            {
                rebuild_set.insert(id);
            }
        }

        let mut trial_cache = cache.clone();
        for id in &rebuild_set {
            trial_cache.remove(id);
        }

        let mut changed_embeds: FxHashSet<SectionId> = FxHashSet::default();
        let mut trial_failed = false;

        for &id in &required_order {
            if !rebuild_set.contains(&id) {
                continue;
            }
            let embeds_changed = program
                .section(id)
                .embeds
                .iter()
                .any(|embed| changed_embeds.contains(&embed.source));

            if id == parent_id {
                if !embeds_changed {
                    trial_cache.insert(id, cache[&id].clone());
                } else {
                    // Re-link the parent against the shrunk children using the
                    // full backend (normal -> speed recovery -> size recovery)
                    // so we compare all candidates rather than forcing size mode
                    // when a smaller or fitting non-size build exists.
                    if let Err(errors) =
                        compile_section(program, backend, id, &mut trial_cache, opts)
                    {
                        tracing::warn!(
                            target: "sonatina.optim.cost_policy",
                            section_object = id.object.0,
                            section = id.section,
                            error_count = errors.len(),
                            "Parent re-link after dependency-closure size recovery failed; keeping initial section cache"
                        );
                        trial_failed = true;
                        break;
                    }
                }
            } else if shrink_set.contains(&id) {
                if let Err(errors) =
                    compile_section(program, &size_backend, id, &mut trial_cache, opts)
                {
                    tracing::warn!(
                        target: "sonatina.optim.cost_policy",
                        section_object = id.object.0,
                        section = id.section,
                        error_count = errors.len(),
                        "Dependency-closure size recovery failed; keeping initial section cache"
                    );
                    trial_failed = true;
                    break;
                }
                if embeds_changed {
                    // Compare against normal/speed-recovered relink on the new
                    // children in case size recovery is larger.
                    let mut alt_cache = trial_cache.clone();
                    alt_cache.remove(&id);
                    if compile_section(program, backend, id, &mut alt_cache, opts).is_ok()
                        && alt_cache[&id].bytes.len() < trial_cache[&id].bytes.len()
                    {
                        trial_cache.insert(id, alt_cache.remove(&id).expect("alt artifact"));
                    }
                } else if trial_cache[&id].bytes.len() >= cache[&id].bytes.len() {
                    trial_cache.insert(id, cache[&id].clone());
                }
            } else if !embeds_changed {
                trial_cache.insert(id, cache[&id].clone());
            } else if let Err(errors) =
                compile_section(program, backend, id, &mut trial_cache, opts)
            {
                tracing::warn!(
                    target: "sonatina.optim.cost_policy",
                    section_object = id.object.0,
                    section = id.section,
                    error_count = errors.len(),
                    "Dependent re-link after dependency-closure size recovery failed; keeping initial section cache"
                );
                trial_failed = true;
                break;
            }

            if trial_cache[&id].bytes != cache[&id].bytes {
                changed_embeds.insert(id);
            }
        }

        if trial_failed || trial_cache[&parent_id].bytes.len() > limit {
            continue;
        }

        let introduced_overflow = required_order.iter().any(|&id| {
            is_resolved_runtime_section(program, id)
                && cache[&id].bytes.len() <= limit
                && trial_cache[&id].bytes.len() > limit
        });
        if introduced_overflow {
            continue;
        }

        tracing::debug!(
            target: "sonatina.optim.cost_policy",
            parent_object = parent_id.object.0,
            parent_section = parent_id.section,
            orig_bytes = cache[&parent_id].bytes.len(),
            recovered_bytes = trial_cache[&parent_id].bytes.len(),
            limit,
            "Dependency-closure size recovery brought overflowing parent within runtime limit"
        );
        *cache = trial_cache;
    }
}

fn verify_module_for_codegen(
    module: &Module,
    cfg: &VerifierConfig,
) -> Result<(), Vec<ObjectCompileError>> {
    let _span = debug_span!(
        "sonatina.codegen.object.verify_module_for_codegen",
        verification_level = ?cfg.level
    )
    .entered();
    let fast_invariants_only = matches!(cfg.level, VerificationLevel::Fast)
        && !cfg.should_check_dominance()
        && !cfg.should_check_users()
        && !cfg.should_check_value_caches();
    let report = if fast_invariants_only {
        verify_module_invariants(module, cfg)
    } else {
        verify_module(module, cfg)
    };
    if report.has_errors() {
        return Err(vec![ObjectCompileError::VerifierFailed { report }]);
    }

    // A level that skips type rules still gets the ones codegen relies on:
    // multi-result shapes, the fixed memory region a module declares, which
    // the arena is placed above, and enum tags, which lowering truncates.
    if !cfg.should_check_types() {
        let mut type_cfg = cfg.clone();
        type_cfg.level = VerificationLevel::Standard;
        let mut report = verify_module(module, &type_cfg);
        report.diagnostics.retain(|diagnostic| {
            matches!(
                diagnostic.code,
                DiagnosticCode::EvmFixedMemoryOutOfBounds | DiagnosticCode::EnumTagOutOfRange
            ) || diagnostic_targets_multi_result_inst(module, &diagnostic.primary)
        });
        if report.has_errors() {
            return Err(vec![ObjectCompileError::VerifierFailed { report }]);
        }
    }

    Ok(())
}

fn diagnostic_targets_multi_result_inst(module: &Module, location: &Location) -> bool {
    let Location::Inst { func, inst, .. } = *location else {
        return false;
    };

    module.func_store.view(func, |function| {
        let inst_data = function.dfg.inst(inst);
        function.dfg.inst_results(inst).len() != 1 || is_checked_multi_result_inst(inst_data.kind())
    })
}

fn is_checked_multi_result_inst(kind: InstClassKind) -> bool {
    matches!(
        kind,
        InstClassKind::Unary(UnaryInstKind::Snego)
            | InstClassKind::Binary(
                BinaryInstKind::Uaddo
                    | BinaryInstKind::Saddo
                    | BinaryInstKind::Usubo
                    | BinaryInstKind::Ssubo
                    | BinaryInstKind::Umulo
                    | BinaryInstKind::Smulo
                    | BinaryInstKind::EvmUdivo
                    | BinaryInstKind::EvmSdivo
                    | BinaryInstKind::EvmUmodo
                    | BinaryInstKind::EvmSmodo
            )
    )
}

fn reject_unsupported_evm_calls(
    module: &Module,
    funcs: &[FuncRef],
    entry: FuncRef,
    object: &sonatina_ir::object::ObjectName,
    section: &sonatina_ir::object::SectionName,
) -> Vec<ObjectCompileError> {
    if !matches!(module.ctx.triple.architecture, Architecture::Evm) {
        return vec![];
    }

    collect_unsupported_evm_calls(module, funcs, Some(entry))
        .into_iter()
        .map(|(func, message)| ObjectCompileError::BackendError {
            object: object.clone(),
            section: section.clone(),
            func,
            message,
        })
        .collect()
}

pub fn compile_all_objects(
    module: &Module,
    backend: &EvmBackend,
    opts: &CompileOptions,
) -> Result<Vec<ObjectArtifact>, Vec<ObjectCompileError>> {
    let _span = info_span!("sonatina.codegen.object.compile_all_objects").entered();
    {
        let _span = debug_span!("sonatina.codegen.object.verify").entered();
        verify_module_for_codegen(module, &opts.verifier_cfg)?;
    }
    let program = {
        let _span = debug_span!("sonatina.codegen.object.resolve_program").entered();
        ResolvedProgram::resolve(module)?
    };
    let mut cache = {
        let _span = debug_span!(
            "sonatina.codegen.object.compile_required_sections",
            object_count = program.objects.len()
        )
        .entered();
        compile_required_sections_into_cache(&program, backend, None, opts)?
    };

    let _span = debug_span!(
        "sonatina.codegen.object.materialize_object_artifacts",
        object_count = program.objects.len()
    )
    .entered();
    let mut artifacts = Vec::new();
    for (idx, obj) in program.objects.iter().enumerate() {
        let object_id = ObjectId(idx as u32);
        let mut sections = IndexMap::new();
        for (section_idx, section) in obj.sections.iter().enumerate() {
            let id = SectionId {
                object: object_id,
                section: section_idx as u32,
            };
            let artifact = cache.remove(&id).ok_or_else(|| {
                vec![ObjectCompileError::LinkError {
                    object: obj.name.clone(),
                    section: section.name.clone(),
                    message: "missing compiled section".to_string(),
                }]
            })?;
            sections.insert(section.name.clone(), artifact);
        }
        artifacts.push(ObjectArtifact {
            object: obj.name.clone(),
            sections,
        });
    }

    Ok(artifacts)
}

pub fn compile_object(
    module: &Module,
    backend: &EvmBackend,
    object: &str,
    opts: &CompileOptions,
) -> Result<ObjectArtifact, Vec<ObjectCompileError>> {
    let _span = info_span!("sonatina.codegen.object.compile_object", object).entered();
    {
        let _span = debug_span!("sonatina.codegen.object.verify").entered();
        verify_module_for_codegen(module, &opts.verifier_cfg)?;
    }
    let program = {
        let _span = debug_span!("sonatina.codegen.object.resolve_program").entered();
        ResolvedProgram::resolve(module)?
    };

    let Some((object_idx, obj)) = program
        .objects
        .iter()
        .enumerate()
        .find(|(_, obj)| obj.name.0.as_str() == object)
    else {
        return Err(vec![ObjectCompileError::ObjectNotFound {
            object: object.to_string(),
        }]);
    };

    let object_id = ObjectId(object_idx as u32);
    let mut required: FxHashSet<SectionId> = FxHashSet::default();
    {
        let _span = debug_span!("sonatina.codegen.object.collect_embed_deps").entered();
        for (section_idx, _) in obj.sections.iter().enumerate() {
            let id = SectionId {
                object: object_id,
                section: section_idx as u32,
            };
            collect_embed_deps(&program, id, &mut required);
        }
    }

    let mut cache = {
        let _span = debug_span!(
            "sonatina.codegen.object.compile_required_sections",
            required_len = required.len()
        )
        .entered();
        compile_required_sections_into_cache(&program, backend, Some(&required), opts)?
    };

    let _span = debug_span!("sonatina.codegen.object.materialize_object").entered();
    let mut sections = IndexMap::new();
    for (section_idx, section) in obj.sections.iter().enumerate() {
        let id = SectionId {
            object: object_id,
            section: section_idx as u32,
        };
        let artifact = cache.remove(&id).ok_or_else(|| {
            vec![ObjectCompileError::LinkError {
                object: obj.name.clone(),
                section: section.name.clone(),
                message: "missing compiled section".to_string(),
            }]
        })?;
        sections.insert(section.name.clone(), artifact);
    }

    Ok(ObjectArtifact {
        object: obj.name.clone(),
        sections,
    })
}

fn compile_section(
    program: &ResolvedProgram<'_>,
    backend: &EvmBackend,
    section_id: SectionId,
    cache: &mut FxHashMap<SectionId, super::artifact::SectionArtifact>,
    opts: &CompileOptions,
) -> Result<(), Vec<ObjectCompileError>> {
    let _span = trace_span!(
        "sonatina.codegen.object.compile_section",
        section_object = section_id.object.0,
        section = section_id.section
    )
    .entered();
    if cache.contains_key(&section_id) {
        return Ok(());
    }

    let section = program.section(section_id);
    let (object_name, section_name) = program.section_name(section_id);

    let defined_embed_symbols: Vec<EmbedSymbol> =
        section.embeds.iter().map(|e| e.as_symbol.clone()).collect();
    let defined_embed_symbol_set: FxHashSet<EmbedSymbol> =
        defined_embed_symbols.iter().cloned().collect();
    let mut section_data: Vec<GlobalVariableRef> = section.data.iter().copied().collect();
    section_data.sort_unstable();

    let membership = {
        let _span = trace_span!("sonatina.codegen.object.build_membership").entered();
        build_section_membership(
            program.module,
            section.entry,
            &section.includes,
            &section_data,
        )
    };

    let funcs = {
        let _span =
            trace_span!("sonatina.codegen.object.compute_function_emission_order").entered();
        compute_section_function_emission_order(
            program.module,
            section.entry,
            &section.includes,
            &membership,
        )
    };
    let backend_errors = reject_unsupported_evm_calls(
        program.module,
        &funcs,
        section.entry,
        object_name,
        section_name,
    );
    if !backend_errors.is_empty() {
        return Err(backend_errors);
    }

    let prepare_error = |message: String, func: FuncRef| {
        vec![ObjectCompileError::BackendError {
            object: object_name.clone(),
            section: section_name.clone(),
            func,
            message,
        }]
    };

    // The trailer isn't referenced by code, so it isn't in the work module.
    let trailer = match section.trailer {
        Some(gv) => {
            super::data::encode_gv_initializer_to_bytes(&program.module.ctx, gv).map_err(|e| {
                vec![ObjectCompileError::InvalidGlobalForData {
                    object: object_name.clone(),
                    section: section_name.clone(),
                    gv,
                    reason: format!("{e:?}"),
                }]
            })?
        }
        None => Vec::new(),
    };

    let compile_once = |active_backend: &EvmBackend| -> Result<
        super::artifact::SectionArtifact,
        SectionAttemptError,
    > {
        let prepared = {
            let _span =
                trace_span!("sonatina.codegen.object.prepare_section_work_module").entered();
            let fallback_func = funcs.first().copied().unwrap_or(section.entry);
            let work = SectionWorkModule::from_module_subset(
                program.module,
                &funcs,
                section.entry,
                &section.includes,
                &section_data,
            );
            active_backend
                .prepare_section(work)
                .map_err(|message| SectionAttemptError::Fatal(prepare_error(message, fallback_func)))?
        };

        for used in prepared.used_embed_symbols() {
            if !defined_embed_symbol_set.contains(used) {
                return Err(SectionAttemptError::Fatal(vec![
                    ObjectCompileError::UndefinedEmbedSymbol {
                        object: object_name.clone(),
                        section: section_name.clone(),
                        symbol: used.clone(),
                    },
                ]));
            }
        }
        let mut data: Vec<(GlobalVariableRef, Vec<u8>)> = Vec::new();
        {
            let _span = trace_span!(
                "sonatina.codegen.object.encode_global_initializers",
                global_count = prepared.globals().len()
            )
            .entered();
            for &gv in prepared.globals() {
                let bytes = super::data::encode_gv_initializer_to_bytes(&prepared.module().ctx, gv)
                    .map_err(|e| {
                        SectionAttemptError::Fatal(vec![ObjectCompileError::InvalidGlobalForData {
                            object: object_name.clone(),
                            section: section_name.clone(),
                            gv,
                            reason: format!("{e:?}"),
                        }])
                    })?;
                data.push((gv, bytes));
            }
        }

        let mut embeds = Vec::new();
        {
            let _span = trace_span!(
                "sonatina.codegen.object.collect_embeds",
                embed_count = section.embeds.len()
            )
            .entered();
            for embed in &section.embeds {
                let source = cache.get(&embed.source).ok_or_else(|| {
                    SectionAttemptError::Fatal(vec![ObjectCompileError::LinkError {
                        object: object_name.clone(),
                        section: section_name.clone(),
                        message: "missing embedded section artifact".to_string(),
                    }])
                })?;
                embeds.push(SectionEmbed {
                    id: embed.source,
                    symbol: &embed.as_symbol,
                    artifact: source,
                });
            }
        }

        let _span = trace_span!(
            "sonatina.codegen.object.link_section",
            object = %object_name.0,
            section = %section_name.0
        )
        .entered();
        link_section(
            active_backend,
            &prepared,
            object_name,
            &data,
            &embeds,
            &trailer,
            (section_name, section_id),
            opts,
        )
        .map_err(|e| match e {
            LinkSectionError::Backend { func, error } => {
                SectionAttemptError::Fatal(vec![ObjectCompileError::BackendError {
                    object: object_name.clone(),
                    section: section_name.clone(),
                    func,
                    message: error,
                }])
            }
            LinkSectionError::BackendFixup { owner, error } => {
                SectionAttemptError::Fatal(match owner {
                    CodeUnitOwner::Function(func) => vec![ObjectCompileError::BackendError {
                        object: object_name.clone(),
                        section: section_name.clone(),
                        func,
                        message: error,
                    }],
                    CodeUnitOwner::SectionUnit(_) => vec![ObjectCompileError::LinkError {
                        object: object_name.clone(),
                        section: section_name.clone(),
                        message: format!("{owner}: {error}"),
                    }],
                })
            }
            LinkSectionError::JumpTableOverflow { offset, message } => {
                SectionAttemptError::JumpTableOverflow {
                    offset,
                    error: ObjectCompileError::LinkError {
                        object: object_name.clone(),
                        section: section_name.clone(),
                        message,
                    },
                }
            }
            LinkSectionError::Link(message) => {
                SectionAttemptError::Fatal(vec![ObjectCompileError::LinkError {
                    object: object_name.clone(),
                    section: section_name.clone(),
                    message,
                }])
            }
        })
    };

    let compile_with_backend = |active_backend: &EvmBackend| {
        compile_with_jump_table_fallback(active_backend, object_name, section_name, compile_once)
    };

    let mut artifact = compile_with_backend(backend)?;
    if let Some(limit) = backend.max_runtime_bytes()
        && !backend.is_size_recovery()
        && artifact.bytes.len() > limit
        && is_resolved_runtime_section(program, section_id)
    {
        artifact = recover_oversized_runtime_section(
            artifact,
            backend,
            limit,
            object_name,
            section_name,
            compile_with_backend,
        );
    }

    cache.insert(section_id, artifact);
    Ok(())
}

fn recover_oversized_runtime_section<F>(
    mut best: super::artifact::SectionArtifact,
    backend: &EvmBackend,
    limit: usize,
    object_name: &sonatina_ir::object::ObjectName,
    section_name: &sonatina_ir::object::SectionName,
    mut compile_with_backend: F,
) -> super::artifact::SectionArtifact
where
    F: FnMut(&EvmBackend) -> Result<super::artifact::SectionArtifact, Vec<ObjectCompileError>>,
{
    if backend.can_try_speed_recovery() {
        let speed_recovery_backend = backend.for_speed_recovery();
        match compile_with_backend(&speed_recovery_backend) {
            Ok(recovered) => {
                tracing::debug!(
                    target: "sonatina.optim.cost_policy",
                    object = %object_name.0,
                    section = %section_name.0,
                    initial_bytes = best.bytes.len(),
                    recovered_bytes = recovered.bytes.len(),
                    limit,
                    "Tier 1 backend speed recovery ran for overflowing runtime section"
                );
                if recovered.bytes.len() <= limit {
                    return recovered;
                }
                if recovered.bytes.len() < best.bytes.len() {
                    best = recovered;
                }
            }
            Err(errors) => {
                tracing::warn!(
                    target: "sonatina.optim.cost_policy",
                    object = %object_name.0,
                    section = %section_name.0,
                    initial_bytes = best.bytes.len(),
                    limit,
                    error_count = errors.len(),
                    "Tier 1 backend speed recovery failed; falling back to backend size recovery"
                );
            }
        }
    }

    let size_recovery_backend = backend.for_size_recovery();
    match compile_with_backend(&size_recovery_backend) {
        Ok(recovered) => {
            tracing::debug!(
                target: "sonatina.optim.cost_policy",
                object = %object_name.0,
                section = %section_name.0,
                best_bytes = best.bytes.len(),
                recovered_bytes = recovered.bytes.len(),
                limit,
                "Tier 1 backend size recovery ran for overflowing runtime section"
            );
            if recovered.bytes.len() < best.bytes.len() {
                best = recovered;
            }
        }
        Err(errors) => {
            tracing::warn!(
                target: "sonatina.optim.cost_policy",
                object = %object_name.0,
                section = %section_name.0,
                best_bytes = best.bytes.len(),
                limit,
                error_count = errors.len(),
                "Tier 1 backend size recovery failed; keeping best oversized artifact"
            );
        }
    }

    best
}

enum SectionAttemptError {
    JumpTableOverflow {
        offset: u32,
        error: ObjectCompileError,
    },
    Fatal(Vec<ObjectCompileError>),
}

/// Retries a section at most once with dense jump tables disabled when layout
/// validation hits a 16-bit jump-table PC overflow.
fn compile_with_jump_table_fallback<T>(
    backend: &EvmBackend,
    object_name: &sonatina_ir::object::ObjectName,
    section_name: &sonatina_ir::object::SectionName,
    mut attempt: impl FnMut(&EvmBackend) -> Result<T, SectionAttemptError>,
) -> Result<T, Vec<ObjectCompileError>> {
    match attempt(backend) {
        Ok(artifact) => Ok(artifact),
        Err(SectionAttemptError::Fatal(errors)) => Err(errors),
        Err(SectionAttemptError::JumpTableOverflow { offset, error }) => {
            if !backend.allows_dense_jump_tables() {
                return Err(vec![error]);
            }
            let fallback = backend.without_dense_jump_tables();
            tracing::debug!(
                target: "sonatina.codegen.object",
                object = %object_name.0,
                section = %section_name.0,
                offset,
                "dense jump table target exceeded 16-bit PC range; retrying section without dense jump tables"
            );
            attempt(&fallback).map_err(|err| match err {
                SectionAttemptError::JumpTableOverflow { error, .. } => vec![error],
                SectionAttemptError::Fatal(errors) => errors,
            })
        }
    }
}

fn is_resolved_runtime_section(program: &ResolvedProgram<'_>, section_id: SectionId) -> bool {
    let (_, section_name) = program.section_name(section_id);
    let has_init = program.objects[section_id.object.0 as usize]
        .sections
        .iter()
        .any(|s| s.name.0.as_str() == "init");
    let is_embedded = program.objects.iter().any(|obj| {
        obj.sections
            .iter()
            .any(|sec| sec.embeds.iter().any(|e| e.source == section_id))
    });
    is_runtime_section_name(section_name.0.as_str(), has_init, is_embedded)
}

fn collect_embed_deps(
    program: &ResolvedProgram<'_>,
    id: SectionId,
    out: &mut FxHashSet<SectionId>,
) {
    if !out.insert(id) {
        return;
    }
    for embed in &program.section(id).embeds {
        collect_embed_deps(program, embed.source, out);
    }
}

fn topo_sort_sections(program: &ResolvedProgram<'_>) -> Vec<SectionId> {
    let roots = program.all_sections();

    let mut visited: FxHashSet<SectionId> = FxHashSet::default();
    let mut order = Vec::new();

    fn dfs(
        program: &ResolvedProgram<'_>,
        node: SectionId,
        visited: &mut FxHashSet<SectionId>,
        order: &mut Vec<SectionId>,
    ) {
        if !visited.insert(node) {
            return;
        }

        for embed in &program.section(node).embeds {
            dfs(program, embed.source, visited, order);
        }
        order.push(node);
    }

    for root in roots {
        dfs(program, root, &mut visited, &mut order);
    }

    order
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        isa::evm::{PushWidthPolicy, test_util::osaka_backend},
        object::{CompileOptions, OBSERVABILITY_SCHEMA_VERSION, PcAttribution, artifact::SymbolId},
    };
    use sonatina_ir::{InstDowncastMut, Type, inst::arith::Add, ir_writer::ModuleWriter};
    use sonatina_parser::parse_module;

    use sonatina_verifier::{VerificationLevel, VerifierConfig};

    fn compile_opts(
        fixup_policy: PushWidthPolicy,
        emit_symtab: bool,
        emit_observability: bool,
        verifier_cfg: VerifierConfig,
    ) -> CompileOptions {
        CompileOptions {
            fixup_policy,
            emit_symtab,
            emit_observability,
            emit_lowering: false,
            emit_geas: false,
            verifier_cfg,
        }
    }

    /// Compiles object `@O` from `source` at `level`, leaving the outcome for
    /// the caller to assert on.
    fn try_compile_o(
        source: &str,
        level: VerificationLevel,
    ) -> Result<crate::object::artifact::ObjectArtifact, Vec<ObjectCompileError>> {
        let parsed = parse_module(source).unwrap();
        compile_object(
            &parsed.module,
            &osaka_backend(),
            "O",
            &compile_opts(
                PushWidthPolicy::Push4,
                false,
                false,
                VerifierConfig::for_level(level),
            ),
        )
    }

    fn compile_fixture(
        source: &str,
        object: &str,
        opts: &CompileOptions,
    ) -> crate::object::artifact::ObjectArtifact {
        let parsed = parse_module(source).unwrap();
        compile_object(&parsed.module, &osaka_backend(), object, opts).unwrap()
    }

    fn section<'a>(
        artifact: &'a crate::object::artifact::ObjectArtifact,
        name: &str,
    ) -> &'a crate::object::artifact::SectionArtifact {
        artifact
            .sections
            .iter()
            .find(|(section_name, _)| section_name.0.as_str() == name)
            .expect("section missing")
            .1
    }

    fn expect_contains_u32(bytes: &[u8], value: u32) {
        let needle = value.to_be_bytes();
        assert!(
            bytes.windows(needle.len()).any(|window| window == needle),
            "expected {value} in {bytes:?}"
        );
    }

    #[test]
    fn compile_object_embeds_sections_and_patches_fixups() {
        let artifact = compile_fixture(
            r#"
target = "evm-ethereum-osaka"

global public const [i8; 3] $blob = [1, 2, 3];

func public %runtime() {
    block0:
        v0.i256 = sym_addr $blob;
        v1.i256 = sym_size $blob;
        mstore 0.i256 v0 i256;
        mstore 32.i256 v1 i256;
        evm_return 0.i256 64.i256;
}

func public %init() {
    block0:
        v0.i256 = sym_addr &runtime;
        v1.i256 = sym_size &runtime;
        mstore 0.i256 v0 i256;
        mstore 32.i256 v1 i256;
        evm_return 0.i256 64.i256;
}

object @Contract {
  section init {
    entry %init;
    embed .runtime as &runtime;
  }
  section runtime {
    entry %runtime;
    data $blob;
  }
}
"#,
            "Contract",
            &compile_opts(
                PushWidthPolicy::Push4,
                true,
                false,
                VerifierConfig::for_level(VerificationLevel::Standard),
            ),
        );

        let init = section(&artifact, "init");
        let runtime = section(&artifact, "runtime");
        let blob = runtime
            .symtab
            .iter()
            .find_map(|(sym, def)| matches!(sym, SymbolId::Global(_)).then_some(def))
            .expect("blob symbol missing");
        let embed = init
            .symtab
            .iter()
            .find_map(|(sym, def)| matches!(sym, SymbolId::Embed(_)).then_some(def))
            .expect("embed symbol missing");

        assert!(init.bytes.ends_with(runtime.bytes.as_slice()));
        expect_contains_u32(&runtime.bytes, blob.offset);
        expect_contains_u32(&runtime.bytes, blob.size);
        expect_contains_u32(&init.bytes, embed.offset);
        expect_contains_u32(&init.bytes, embed.size);
    }

    #[test]
    fn compile_object_places_the_trailer_after_data_and_embeds() {
        // Long enough that the section's size, which its code pushes, takes
        // a wider push than the code without it.
        let trailer: Vec<u8> = (0..300u32).map(|i| (i % 251) as u8).collect();
        let trailer_init = trailer
            .iter()
            .map(|&byte| (byte as i8).to_string())
            .collect::<Vec<_>>()
            .join(", ");
        let source = format!(
            r#"
target = "evm-ethereum-osaka"

global public const [i8; 3] $blob = [1, 2, 3];
global public const [i8; {len}] $meta = [{trailer_init}];

func public %child() {{
    block0:
        evm_return 0.i256 0.i256;
}}

func public %runtime() {{
    block0:
        v0.i256 = sym_addr $blob;
        v1.i256 = sym_addr &child;
        v2.i256 = sym_size .;
        mstore 0.i256 v0 i256;
        mstore 32.i256 v1 i256;
        mstore 64.i256 v2 i256;
        evm_return 0.i256 96.i256;
}}

func public %init() {{
    block0:
        v0.i256 = sym_addr &runtime;
        v1.i256 = sym_size &runtime;
        mstore 0.i256 v0 i256;
        mstore 32.i256 v1 i256;
        evm_return 0.i256 64.i256;
}}

object @Contract {{
  section init {{
    entry %init;
    embed .runtime as &runtime;
  }}
  section runtime {{
    entry %runtime;
    trailer $meta;
    data $blob;
    embed .child as &child;
  }}
  section child {{
    entry %child;
  }}
}}
"#,
            len = trailer.len()
        );
        let parsed = parse_module(&source).unwrap();
        assert!(
            ModuleWriter::new(&parsed.module)
                .dump_string()
                .contains("trailer $meta;")
        );
        for policy in [PushWidthPolicy::Push4, PushWidthPolicy::MinimalRelax] {
            let artifact = compile_fixture(
                &source,
                "Contract",
                &compile_opts(
                    policy,
                    true,
                    true,
                    VerifierConfig::for_level(VerificationLevel::Standard),
                ),
            );

            let init = section(&artifact, "init");
            let runtime = section(&artifact, "runtime");
            let child = section(&artifact, "child");
            let len = runtime.bytes.len() as u32;

            // The trailer comes last, after the embedded child section.
            assert!(runtime.bytes.ends_with(&trailer), "{policy:?}");
            let child_embed = runtime
                .symtab
                .iter()
                .find_map(|(sym, def)| matches!(sym, SymbolId::Embed(_)).then_some(def))
                .expect("child embed symbol missing");
            assert_eq!(child_embed.size as usize, child.bytes.len());
            assert_eq!(
                child_embed.offset + child_embed.size,
                len - trailer.len() as u32,
                "{policy:?}"
            );

            // The section's size, which its code pushes, includes the trailer.
            let current = runtime
                .symtab
                .get(&SymbolId::CurrentSection)
                .expect("current-section symbol missing");
            assert_eq!(current.size, len, "{policy:?}");
            assert!(len > 0xff);
            let pushed = match policy {
                PushWidthPolicy::Push4 => [&[0x63][..], &len.to_be_bytes()].concat(),
                _ => [&[0x61][..], &(len as u16).to_be_bytes()].concat(),
            };
            assert!(
                runtime.bytes[..child_embed.offset as usize]
                    .windows(pushed.len())
                    .any(|window| window == pushed),
                "{policy:?}: expected a push of {len}"
            );

            // Embedding the section embeds its trailer.
            assert!(init.bytes.ends_with(runtime.bytes.as_slice()), "{policy:?}");
            let observability = runtime.observability.as_ref().expect("observability");
            assert_eq!(observability.trailer_bytes, trailer.len() as u32);
            assert_eq!(observability.section_bytes, len);
        }
    }

    #[test]
    fn compile_object_resolves_current_section_symbols() {
        let artifact = compile_fixture(
            r#"
target = "evm-ethereum-osaka"

global public const [i8; 3] $blob = [1, 2, 3];

func public %runtime() {
    block0:
        v0.i256 = sym_addr $blob;
        v1.i256 = sym_size $blob;
        mstore 0.i256 v0 i256;
        mstore 32.i256 v1 i256;
        evm_return 0.i256 64.i256;
}

func public %init() {
    block0:
        v0.i256 = sym_addr .;
        v1.i256 = sym_size .;
        v2.i256 = sym_addr &runtime;
        v3.i256 = sym_size &runtime;
        mstore 0.i256 v0 i256;
        mstore 32.i256 v1 i256;
        mstore 64.i256 v2 i256;
        mstore 96.i256 v3 i256;
        evm_return 0.i256 128.i256;
}

object @Contract {
  section init {
    entry %init;
    embed .runtime as &runtime;
  }
  section runtime {
    entry %runtime;
    data $blob;
  }
}
"#,
            "Contract",
            &compile_opts(
                PushWidthPolicy::Push4,
                true,
                false,
                VerifierConfig::for_level(VerificationLevel::Standard),
            ),
        );

        let init = section(&artifact, "init");
        let init_current = init
            .symtab
            .get(&SymbolId::CurrentSection)
            .expect("current-section symbol missing");
        let runtime_embed = init
            .symtab
            .iter()
            .find_map(|(sym, def)| matches!(sym, SymbolId::Embed(_)).then_some(def))
            .expect("runtime embed symbol missing");

        expect_contains_u32(&init.bytes, init_current.offset);
        expect_contains_u32(&init.bytes, init_current.size);
        expect_contains_u32(&init.bytes, runtime_embed.offset);
        expect_contains_u32(&init.bytes, runtime_embed.size);
    }

    #[test]
    fn compile_object_keeps_explicit_equal_data_symbols_unique() {
        let parsed = parse_module(
            r#"
target = "evm-ethereum-osaka"

global public const [i8; 3] $a = [1, 2, 3];
global public const [i8; 3] $b = [1, 2, 3];

func public %runtime() {
    block0:
        evm_return 0.i256 0.i256;
}

object @Contract {
  section runtime {
    entry %runtime;
    data $a;
    data $b;
  }
}
"#,
        )
        .unwrap();
        let (a, b) = parsed.module.ctx.with_gv_store(|store| {
            (
                store.lookup_gv("a").expect("a global should exist"),
                store.lookup_gv("b").expect("b global should exist"),
            )
        });
        let artifact = compile_object(
            &parsed.module,
            &osaka_backend(),
            "Contract",
            &compile_opts(
                PushWidthPolicy::Push4,
                true,
                true,
                VerifierConfig::for_level(VerificationLevel::Standard),
            ),
        )
        .unwrap();
        let runtime = section(&artifact, "runtime");
        let a_def = runtime
            .symtab
            .get(&SymbolId::Global(a))
            .expect("a symbol should exist");
        let b_def = runtime
            .symtab
            .get(&SymbolId::Global(b))
            .expect("b symbol should exist");

        assert_eq!(a_def.size, 3);
        assert_eq!(b_def.size, 3);
        assert_ne!(a_def.offset, b_def.offset);
        assert!(runtime.bytes.ends_with(&[1, 2, 3, 1, 2, 3]));
        assert_eq!(
            runtime
                .observability
                .as_ref()
                .expect("runtime observability")
                .data_bytes,
            6
        );
    }

    #[test]
    fn compile_object_dedups_synthesized_const_word_subranges_and_overlaps() {
        let artifact = compile_fixture(
            r#"
target = "evm-ethereum-osaka"

global private const [i64; 5] $a = [1, 3, 7, 15, 31];
global private const [i64; 6] $b = [1, 3, 7, 15, 31, 63];
global private const [i64; 5] $c = [3, 7, 15, 31, 63];
global private const [i64; 5] $d = [31, 63, 127, 255, 511];

func private %runtime(v0.i256) -> i64 {
    block0:
        v1.constref<[i64; 5]> = const.ref $a;
        v2.constref<i64> = const.index v1 v0;
        v3.i64 = const.load v2;
        v4.constref<[i64; 6]> = const.ref $b;
        v5.constref<i64> = const.index v4 v0;
        v6.i64 = const.load v5;
        v7.constref<[i64; 5]> = const.ref $c;
        v8.constref<i64> = const.index v7 v0;
        v9.i64 = const.load v8;
        v10.i64 = add v3 v6;
        v11.i64 = add v10 v9;
        v12.constref<[i64; 5]> = const.ref $d;
        v13.constref<i64> = const.index v12 v0;
        v14.i64 = const.load v13;
        v15.i64 = add v11 v14;
        return v15;
}

object @Contract {
  section runtime {
    entry %runtime;
  }
}
"#,
            "Contract",
            &compile_opts(
                PushWidthPolicy::Push4,
                false,
                true,
                VerifierConfig::for_level(VerificationLevel::Standard),
            ),
        );
        let runtime = section(&artifact, "runtime");

        assert_eq!(
            runtime
                .observability
                .as_ref()
                .expect("runtime observability")
                .data_bytes,
            288
        );
    }

    #[test]
    fn compile_object_emits_observability_when_enabled() {
        let artifact = compile_fixture(
            r#"
target = "evm-ethereum-osaka"

func public %runtime() {
    block0:
        v0.i256 = add 1.i256 2.i256;
        mstore 0.i256 v0 i256;
        evm_return 0.i256 32.i256;
}

func public %init() {
    block0:
        call %runtime;
        evm_return 0.i256 0.i256;
}

object @Contract {
  section init {
    entry %init;
  }
  section runtime {
    entry %runtime;
  }
}
"#,
            "Contract",
            &compile_opts(
                PushWidthPolicy::Push4,
                false,
                true,
                VerifierConfig::for_level(VerificationLevel::Standard),
            ),
        );

        let init = section(&artifact, "init");
        let runtime = section(&artifact, "runtime");
        let init_obs = init.observability.as_ref().expect("init observability");
        let runtime_obs = runtime
            .observability
            .as_ref()
            .expect("runtime observability");

        assert_eq!(init_obs.schema_version, OBSERVABILITY_SCHEMA_VERSION);
        assert_eq!(runtime_obs.schema_version, OBSERVABILITY_SCHEMA_VERSION);
        assert_eq!(init_obs.section_bytes, init.bytes.len() as u32);
        assert_eq!(runtime_obs.section_bytes, runtime.bytes.len() as u32);
        assert_eq!(
            init_obs.mapped_code_bytes + init_obs.unmapped_code_bytes,
            init_obs.code_bytes
        );
        assert_eq!(
            runtime_obs.mapped_code_bytes + runtime_obs.unmapped_code_bytes,
            runtime_obs.code_bytes
        );
    }

    #[test]
    fn mandatory_evm_preparation_preserves_stamped_provenance() {
        let parsed = parse_module(
            r#"
target = "evm-ethereum-osaka"

global private const [i256; 2] $values = [11, 22];

func public %runtime(v0.i256) -> i256 {
    block0:
        v1.constref<[i256; 2]> = const.ref $values;
        v2.constref<i256> = const.index v1 v0;
        v3.i256 = const.load v2;
        return v3;
}

object @Contract {
  section runtime {
    entry %runtime;
  }
}
"#,
        )
        .unwrap();
        let func = parsed.module.funcs()[0];
        parsed.module.func_store.modify(func, |function| {
            let const_load = function
                .layout
                .iter_all_insts()
                .find(|&inst| function.dfg.inst(inst).as_text() == "const.load")
                .expect("fixture should contain const.load");
            function.set_inst_provenance(const_load, "post-opt:const-load".to_string());
        });

        let artifact = compile_object(
            &parsed.module,
            &osaka_backend(),
            "Contract",
            &compile_opts(
                PushWidthPolicy::Push4,
                false,
                true,
                VerifierConfig::for_level(VerificationLevel::Standard),
            ),
        )
        .unwrap();
        let runtime = section(&artifact, "runtime");
        let observability = runtime
            .observability
            .as_ref()
            .expect("runtime observability");

        assert!(observability.pc_map.iter().any(|entry| {
            matches!(
                &entry.attribution,
                PcAttribution::Mapped { post_opt_provenance, .. }
                    if post_opt_provenance == "post-opt:const-load"
            )
        }));
    }

    #[test]
    fn observability_json_uses_machine_inst_key() {
        // Wire-shape guard: the attribution id serializes under "machine_inst",
        // never the old "ir_inst" name, for both mapped and unmapped entries.
        // This is the only test that fails if a writer silently renames the field.
        let parsed = parse_module(
            r#"
target = "evm-ethereum-osaka"

global private const [i256; 2] $values = [11, 22];

func public %runtime(v0.i256) -> i256 {
    block0:
        v1.constref<[i256; 2]> = const.ref $values;
        v2.constref<i256> = const.index v1 v0;
        v3.i256 = const.load v2;
        return v3;
}

object @Contract {
  section runtime {
    entry %runtime;
  }
}
"#,
        )
        .unwrap();
        let func = parsed.module.funcs()[0];
        parsed.module.func_store.modify(func, |function| {
            let const_load = function
                .layout
                .iter_all_insts()
                .find(|&inst| function.dfg.inst(inst).as_text() == "const.load")
                .expect("fixture should contain const.load");
            function.set_inst_provenance(const_load, "post-opt:const-load".to_string());
        });

        let artifact = compile_object(
            &parsed.module,
            &osaka_backend(),
            "Contract",
            &compile_opts(
                PushWidthPolicy::Push4,
                false,
                true,
                VerifierConfig::for_level(VerificationLevel::Standard),
            ),
        )
        .unwrap();
        let json = section(&artifact, "runtime")
            .observability
            .as_ref()
            .expect("runtime observability")
            .to_json();

        assert!(
            !json.contains("\"ir_inst\""),
            "attribution must not serialize the renamed ir_inst key: {json}"
        );
        assert!(
            json.contains("\"status\":\"mapped\",\"machine_inst\":"),
            "mapped entry must serialize machine_inst: {json}"
        );
        assert!(
            json.contains("\"status\":\"unmapped\",\"machine_inst\":"),
            "unmapped entry must serialize machine_inst: {json}"
        );
    }

    #[test]
    fn compile_object_omits_observability_when_disabled() {
        let artifact = compile_fixture(
            r#"
target = "evm-ethereum-osaka"

func public %runtime() {
    block0:
        evm_return 0.i256 0.i256;
}

object @Contract {
  section runtime {
    entry %runtime;
  }
}
"#,
            "Contract",
            &compile_opts(
                PushWidthPolicy::Push4,
                false,
                false,
                VerifierConfig::for_level(VerificationLevel::Standard),
            ),
        );

        assert!(artifact.observability().is_none());
        assert!(
            artifact
                .sections
                .values()
                .all(|section| section.observability.is_none())
        );
    }

    #[test]
    fn observability_serialization_is_deterministic_across_repeated_builds() {
        let source = r#"
target = "evm-ethereum-osaka"

func public %runtime() {
    block0:
        v0.i256 = add 1.i256 2.i256;
        mstore 0.i256 v0 i256;
        evm_return 0.i256 32.i256;
}

object @Contract {
  section runtime {
    entry %runtime;
  }
}
"#;
        let opts = compile_opts(
            PushWidthPolicy::Push4,
            false,
            true,
            VerifierConfig::for_level(VerificationLevel::Standard),
        );

        let a = compile_fixture(source, "Contract", &opts);
        let b = compile_fixture(source, "Contract", &opts);

        let a_obs = a.observability().expect("observability expected");
        let b_obs = b.observability().expect("observability expected");
        assert_eq!(a_obs.to_text(), b_obs.to_text());
        assert_eq!(a_obs.to_json(), b_obs.to_json());
    }

    #[test]
    fn compile_object_reports_verifier_failures_before_codegen() {
        let errs = try_compile_o(
            r#"
target = "evm-ethereum-osaka"

func public %main() {
    block0:
        v0.i32 = add 1.i32 2.i32;
}

object @O {
  section runtime {
    entry %main;
  }
}
"#,
            VerificationLevel::Standard,
        )
        .expect_err("invalid IR should fail verifier preflight");
        assert!(matches!(
            errs.as_slice(),
            [ObjectCompileError::VerifierFailed { .. }]
        ));
    }

    #[test]
    fn compile_object_fast_respects_custom_users_check() {
        let parsed = parse_module(
            r#"
target = "evm-ethereum-osaka"

func public %main() {
    block0:
        v0.i32 = add 1.i32 2.i32;
        return;
}

object @O {
  section runtime {
    entry %main;
  }
}
"#,
        )
        .unwrap();
        let module = parsed.module;
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let block = func.layout.entry_block().expect("entry block must exist");
            let inst = func
                .layout
                .first_inst_of(block)
                .expect("first instruction must exist");
            let replacement = func.dfg.make_imm_value(99i32);
            let inst_set = func.inst_set();
            let inst_data = func.dfg.inst_mut(inst);
            let add =
                <&mut Add as InstDowncastMut>::downcast_mut(inst_set, inst_data).expect("add");
            *add.lhs_mut() = replacement;
        });

        let mut verifier_cfg = VerifierConfig::for_level(VerificationLevel::Fast);
        verifier_cfg.check_users = true;
        let errs = compile_object(
            &module,
            &osaka_backend(),
            "O",
            &compile_opts(PushWidthPolicy::Push4, false, false, verifier_cfg),
        )
        .expect_err("fast preflight should run requested users check");
        let [ObjectCompileError::VerifierFailed { report }] = errs.as_slice() else {
            panic!("expected verifier failure, got {errs:?}");
        };
        assert!(
            report
                .diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code.as_str() == "IR0700")
        );
    }

    /// Compiles object `@O` from `source` with the default options, whose
    /// verifier level is `Fast`.
    fn try_compile_o_default(
        source: &str,
    ) -> Result<crate::object::artifact::ObjectArtifact, Vec<ObjectCompileError>> {
        let parsed = parse_module(source).unwrap();
        compile_object(
            &parsed.module,
            &osaka_backend(),
            "O",
            &CompileOptions::default(),
        )
    }

    /// A module with `access` in its entry, declaring `limit` as its fixed
    /// memory region when given.
    fn fixed_memory_module(limit: Option<u32>, access: &str) -> String {
        let header = limit.map_or(String::new(), |limit| {
            format!("evm_fixed_memory_limit = {limit}\n")
        });
        format!(
            r#"
target = "evm-ethereum-osaka"
{header}
func public %main() {{
    block0:
        {access}
        evm_return 0.i256 0.i256;
}}

object @O {{
  section runtime {{
    entry %main;
  }}
}}
"#
        )
    }

    #[test]
    fn compile_object_default_rejects_fixed_memory_access_beyond_limit() {
        for access in [
            "v0.i256 = mload 256.i256 i256;",
            "mstore 256.i256 7.i256 i256;",
            "v0.i256 = evm_mload 256.i256;",
            "evm_mstore 256.i256 7.i256;",
        ] {
            // A declared limit of zero, and the `[0, 0xa0)` of a module that
            // declares none, both leave out `0x100`.
            for limit in [Some(0), None] {
                let errs =
                    try_compile_o_default(&fixed_memory_module(limit, access)).expect_err(access);
                let [ObjectCompileError::VerifierFailed { report }] = errs.as_slice() else {
                    panic!("expected verifier failure for `{access}`, got {errs:?}");
                };
                assert!(
                    report.diagnostics.iter().any(|diagnostic| {
                        diagnostic.code == DiagnosticCode::EvmFixedMemoryOutOfBounds
                    }),
                    "expected a fixed memory error for `{access}` with {limit:?}, got {report}"
                );
            }
            let inside = access.replace("256.i256", "96.i256");
            try_compile_o_default(&fixed_memory_module(None, &inside))
                .unwrap_or_else(|errs| panic!("`{inside}` with no declared limit: {errs:?}"));
        }
    }

    /// Enum lowering would truncate `2.enumtag(@E)` to a second `0.i1` key.
    #[test]
    fn compile_object_default_rejects_out_of_range_enum_tag() {
        let errs = try_compile_o_default(
            r#"
target = "evm-ethereum-osaka"

type @E = enum { #A, #B };

func public %main() {
    block0:
        v0.i256 = evm_calldata_load 0.i256;
        v1.i1 = lt v0 1.i256;
        br v1 block1 block2;
    block1:
        v2.@E = enum.make @E #A;
        jump block3;
    block2:
        v3.@E = enum.make @E #B;
        jump block3;
    block3:
        v4.@E = phi (v2 block1) (v3 block2);
        v5.enumtag(@E) = enum.tag v4;
        br_table v5 block5 (0.enumtag(@E) block4) (2.enumtag(@E) block4);
    block4:
        evm_return 0.i256 1.i256;
    block5:
        evm_return 0.i256 2.i256;
}

object @O {
  section runtime {
    entry %main;
  }
}
"#,
        )
        .expect_err("an out-of-range enum tag should fail verifier preflight");
        let [ObjectCompileError::VerifierFailed { report }] = errs.as_slice() else {
            panic!("expected verifier failure, got {errs:?}");
        };
        assert!(
            report
                .diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == DiagnosticCode::EnumTagOutOfRange),
            "{report}"
        );
    }

    /// The default level leaves the `add`'s result type to the producer, but
    /// still checks the store beside it against the declared region.
    #[test]
    fn compile_object_default_rejects_fixed_memory_access_beside_a_type_error() {
        let source = fixed_memory_module(
            Some(0x40),
            "v0.i32 = add 1.i256 1.i256;\n        mstore 256.i256 7.i256 i256;",
        );
        let errs = try_compile_o_default(&source).expect_err("the store leaves the region");
        let [ObjectCompileError::VerifierFailed { report }] = errs.as_slice() else {
            panic!("expected a verifier failure, got {errs:?}");
        };
        assert!(
            report
                .diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == DiagnosticCode::EvmFixedMemoryOutOfBounds),
            "expected a fixed memory error, got {report}"
        );
    }

    #[test]
    fn compile_object_fast_rejects_bad_uaddo_result_shape() {
        let errs = try_compile_o(
            r#"
target = "evm-ethereum-osaka"

func public %main(v0.i32, v1.i32) -> i32 {
    block0:
        v2.i32 = uaddo v0 v1;
        return v2;
}

object @O {
  section runtime {
    entry %main;
  }
}
"#,
            VerificationLevel::Fast,
        )
        .expect_err("bad multi-result IR should fail verifier preflight");
        let [ObjectCompileError::VerifierFailed { report }] = errs.as_slice() else {
            panic!("expected verifier failure, got {errs:?}");
        };
        assert!(
            report
                .diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code.as_str() == "IR0601")
        );
    }

    #[test]
    fn compile_object_fast_rejects_bad_snego_result_shape() {
        let errs = try_compile_o(
            r#"
target = "evm-ethereum-osaka"

func public %main(v0.i32) -> i32 {
    block0:
        v1.i32 = snego v0;
        return v1;
}

object @O {
  section runtime {
    entry %main;
  }
}
"#,
            VerificationLevel::Fast,
        )
        .expect_err("bad checked-overflow IR should fail verifier preflight");
        let [ObjectCompileError::VerifierFailed { report }] = errs.as_slice() else {
            panic!("expected verifier failure, got {errs:?}");
        };
        assert!(
            report
                .diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code.as_str() == "IR0601")
        );
    }

    #[test]
    fn compile_object_rejects_multi_return_section_entry_for_evm() {
        let errs = try_compile_o(
            r#"
target = "evm-ethereum-osaka"

func public %main(v0.i32, v1.i32) -> (i32, i1) {
    block0:
        (v2.i32, v3.i1) = uaddo v0 v1;
        return (v2, v3);
}

object @O {
  section runtime {
    entry %main;
  }
}
"#,
            VerificationLevel::Standard,
        )
        .expect_err("must reject multi-return");
        assert!(errs.iter().any(|err| matches!(
            err,
            ObjectCompileError::BackendError { message, .. }
                if message.contains("does not support section entry %main with 2 return values")
        )));
    }

    #[test]
    fn compile_object_rejects_declaration_only_section_entry() {
        let errs = try_compile_o(
            r#"
target = "evm-ethereum-osaka"

declare external %main();

object @O {
  section runtime {
    entry %main;
  }
}
"#,
            VerificationLevel::Fast,
        )
        .expect_err("declaration-only section entry must fail verifier preflight");
        let [ObjectCompileError::VerifierFailed { report }] = errs.as_slice() else {
            panic!("expected verifier failure, got {errs:?}");
        };
        assert!(report.diagnostics.iter().any(|diagnostic| {
            diagnostic
                .message
                .contains("section entry must reference a defined function body")
        }));
    }

    #[test]
    fn compile_object_allows_internal_multi_return_helpers_for_evm() {
        let parsed = parse_module(
            r#"
target = "evm-ethereum-osaka"

func public %pair_add(v0.i32, v1.i32) -> (i32, i1) {
    block0:
        v2.i32 = add v0 v1;
        v3.i1 = lt v2 v0;
        return (v2, v3);
}

func public %main() -> i32 {
    block0:
        (v0.i32, v1.i1) = call %pair_add 1.i32 2.i32;
        br v1 block1 block2;

    block1:
        return 0.i32;

    block2:
        return v0;
}

object @O {
  section runtime {
    entry %main;
  }
}
"#,
        )
        .unwrap();
        compile_object(
            &parsed.module,
            &osaka_backend(),
            "O",
            &compile_opts(
                PushWidthPolicy::Push4,
                false,
                false,
                VerifierConfig::for_level(VerificationLevel::Standard),
            ),
        )
        .expect("internal multi-return helper should be allowed");
    }

    #[test]
    fn compile_object_rejects_external_calls_for_evm() {
        let errs = try_compile_o(
            r#"
target = "evm-ethereum-osaka"

declare external %pair_add(i32, i32) -> i32;

func public %main() -> i32 {
    block0:
        v0.i32 = call %pair_add 1.i32 2.i32;
        return v0;
}

object @O {
  section runtime {
    entry %main;
  }
}
"#,
            VerificationLevel::Standard,
        )
        .expect_err("must reject external call");
        assert!(errs.iter().any(|err| matches!(
            err,
            ObjectCompileError::BackendError { message, .. }
                if message.contains("calls to external or declaration-only function %pair_add")
        )));
    }

    #[test]
    fn compile_object_keeps_input_module_immutable() {
        let parsed = parse_module(
            r#"
target = "evm-ethereum-osaka"

type @pair = { i256, i256 };

func private %swap(v0.@pair) -> @pair {
    block0:
        v1.i256 = extract_value v0 0.i8;
        v2.i256 = extract_value v0 1.i8;
        v4.@pair = agg.make @pair v2 v1;
        return v4;
}

func public %main(v0.i256, v1.i256) -> i256 {
    block0:
        v3.@pair = agg.make @pair v0 v1;
        v4.@pair = call %swap v3;
        v5.i256 = extract_value v4 0.i8;
        return v5;
}

object @O {
  section runtime {
    entry %main;
  }
}
"#,
        )
        .unwrap();
        let original = ModuleWriter::new(&parsed.module).dump_string();
        compile_object(
            &parsed.module,
            &osaka_backend(),
            "O",
            &compile_opts(
                PushWidthPolicy::Push4,
                false,
                false,
                VerifierConfig::for_level(VerificationLevel::Standard),
            ),
        )
        .expect("compile should succeed");

        let swap = parsed
            .module
            .ctx
            .declared_funcs
            .iter()
            .find_map(|entry| (entry.value().name() == "swap").then_some(*entry.key()))
            .expect("swap should exist");
        let sig = parsed
            .module
            .ctx
            .get_sig(swap)
            .expect("signature should exist");
        assert!(matches!(sig.args(), [Type::Compound(_)]));
        assert!(matches!(sig.ret_tys(), [Type::Compound(_)]));
        assert_eq!(ModuleWriter::new(&parsed.module).dump_string(), original);
    }

    #[test]
    fn compile_object_rejects_internal_multi_return_arity_above_16_for_evm() {
        let ret_tys = std::iter::repeat_n("i32", 17)
            .collect::<Vec<_>>()
            .join(", ");
        let ret_values = (0..17)
            .map(|idx| format!("{idx}.i32"))
            .collect::<Vec<_>>()
            .join(", ");
        let call_results = (0..17)
            .map(|idx| format!("v{idx}.i32"))
            .collect::<Vec<_>>()
            .join(", ");
        let source = format!(
            r#"
target = "evm-ethereum-osaka"

func public %pair_many() -> ({ret_tys}) {{
    block0:
        return ({ret_values});
}}

func public %main() -> i32 {{
    block0:
        ({call_results}) = call %pair_many;
        return v0;
}}

object @O {{
  section runtime {{
    entry %main;
  }}
}}
"#
        );
        let parsed = parse_module(&source).unwrap();
        let errs = compile_object(
            &parsed.module,
            &osaka_backend(),
            "O",
            &compile_opts(
                PushWidthPolicy::Push4,
                false,
                false,
                VerifierConfig::for_level(VerificationLevel::Standard),
            ),
        )
        .expect_err("must reject >16 internal multi-return arity");
        assert!(errs.iter().any(|err| matches!(
            err,
            ObjectCompileError::BackendError { message, .. }
                if message.contains("supports at most 16 internal return values")
        )));
    }

    fn emission_order_names(src: &str) -> Vec<String> {
        let parsed = parse_module(src).unwrap();
        let program = ResolvedProgram::resolve(&parsed.module).unwrap();
        let section_id = SectionId {
            object: ObjectId(0),
            section: 0,
        };
        let section = program.section(section_id);
        let mut section_data: Vec<GlobalVariableRef> = section.data.iter().copied().collect();
        section_data.sort_unstable();
        let membership = build_section_membership(
            &parsed.module,
            section.entry,
            &section.includes,
            &section_data,
        );
        let order = compute_section_function_emission_order(
            &parsed.module,
            section.entry,
            &section.includes,
            &membership,
        );
        order
            .into_iter()
            .map(|func| {
                parsed
                    .module
                    .ctx
                    .func_sig(func, |sig| sig.name().to_string())
            })
            .collect()
    }

    #[test]
    fn emits_functions_in_call_graph_dfs_order() {
        let names = emission_order_names(
            r#"
target = "evm-ethereum-osaka"

func public %main() {
    block0:
        call %b;
        call %c;
        return;
}

func public %b() {
    block0:
        return;
}

func public %c() {
    block0:
        return;
}

func public %d() {
    block0:
        call %e;
        return;
}

func public %e() {
    block0:
        return;
}

object @O {
  section runtime {
    entry %main;
    include %c;
    include %d;
  }
}
"#,
        );
        assert_eq!(names, vec!["main", "c", "b", "d", "e"]);
    }

    // Callees follow the call order, not their names, so renaming a function
    // does not move code around.
    #[test]
    fn callee_order_does_not_depend_on_symbol_names() {
        let module = |first: &str, second: &str| {
            format!(
                r#"
target = "evm-ethereum-osaka"

func public %main() {{
    block0:
        call %{first};
        call %{second};
        return;
}}

func private %{first}() {{
    block0:
        return;
}}

func private %{second}() {{
    block0:
        return;
}}

object @O {{
  section runtime {{
    entry %main;
  }}
}}
"#
            )
        };
        assert_eq!(
            emission_order_names(&module("zz_helper", "aa_helper")),
            vec!["main", "zz_helper", "aa_helper"]
        );
        assert_eq!(
            emission_order_names(&module("aa_helper", "zz_helper")),
            vec!["main", "aa_helper", "zz_helper"]
        );
    }

    fn tagged_section_artifact(tag: u8, len: usize) -> super::super::artifact::SectionArtifact {
        let mut symtab = FxHashMap::default();
        symtab.insert(
            SymbolId::CurrentSection,
            super::super::artifact::SymbolDef {
                offset: u32::from(tag),
                size: len as u32,
            },
        );
        super::super::artifact::SectionArtifact {
            bytes: vec![tag; len],
            symtab,
            observability: None,
            lowering: None,
            geas: None,
        }
    }

    fn artifact_tag(artifact: &super::super::artifact::SectionArtifact) -> u8 {
        let sym = artifact
            .symtab
            .get(&SymbolId::CurrentSection)
            .expect("tagged symtab entry present");
        assert_eq!(sym.size as usize, artifact.bytes.len());
        assert_eq!(artifact.bytes[0] as u32, sym.offset);
        artifact.bytes[0]
    }

    fn high_runs_speed_backend(limit: usize) -> EvmBackend {
        use crate::isa::evm::{
            EvmCostPolicy, ImmediateMaterializationMode, LateCleanupProfile, RunsTarget,
        };
        osaka_backend()
            .with_late_cleanup_profile(LateCleanupProfile::Speed)
            .with_immediate_materialization_mode(ImmediateMaterializationMode::Gas)
            .with_cost_policy(
                EvmCostPolicy::for_target(RunsTarget::Finite(1_000_000))
                    .with_max_runtime_bytes(Some(limit)),
            )
    }

    #[test]
    fn speed_recovery_stops_on_first_fitting_candidate() {
        use crate::isa::evm::{ImmediateMaterializationMode, LateCleanupProfile};
        use sonatina_ir::object::{ObjectName, SectionName};

        let backend = high_runs_speed_backend(100);
        let obj = ObjectName::from("Contract");
        let sec = SectionName::from("runtime");
        let mut calls = 0usize;

        let winner = recover_oversized_runtime_section(
            tagged_section_artifact(1, 120),
            &backend,
            100,
            &obj,
            &sec,
            |trial| {
                calls += 1;
                assert_eq!(trial.late_cleanup_profile, LateCleanupProfile::Speed);
                assert_eq!(
                    trial.immediate_materialization_mode,
                    ImmediateMaterializationMode::Balanced
                );
                assert_eq!(trial.cost_policy(), None);
                assert_eq!(trial.max_runtime_bytes(), None);
                Ok(tagged_section_artifact(2, 100))
            },
        );

        assert_eq!(calls, 1, "fitting speed recovery must skip size recovery");
        assert_eq!(artifact_tag(&winner), 2);
        assert_eq!(winner.bytes.len(), 100);
    }

    #[test]
    fn speed_recovery_falls_back_to_size_and_picks_smallest_valid_or_original_on_tie() {
        use sonatina_ir::object::{ObjectName, SectionName};

        let backend = high_runs_speed_backend(100);
        let obj = ObjectName::from("Contract");
        let sec = SectionName::from("runtime");

        // 1. Speed shrinks but still overflows; size fits -> choose size.
        let mut calls = 0usize;
        let winner = recover_oversized_runtime_section(
            tagged_section_artifact(1, 140),
            &backend,
            100,
            &obj,
            &sec,
            |trial| {
                calls += 1;
                if calls == 1 {
                    assert!(!trial.is_size_recovery());
                    Ok(tagged_section_artifact(2, 110))
                } else {
                    assert!(trial.is_size_recovery());
                    Ok(tagged_section_artifact(3, 95))
                }
            },
        );
        assert_eq!(calls, 2);
        assert_eq!(artifact_tag(&winner), 3);

        // 2. Both overflow, speed is smallest -> retain speed.
        let mut calls = 0usize;
        let winner = recover_oversized_runtime_section(
            tagged_section_artifact(1, 140),
            &backend,
            100,
            &obj,
            &sec,
            |_trial| {
                calls += 1;
                if calls == 1 {
                    Ok(tagged_section_artifact(2, 110))
                } else {
                    Ok(tagged_section_artifact(3, 125))
                }
            },
        );
        assert_eq!(calls, 2);
        assert_eq!(artifact_tag(&winner), 2);

        // 3. All tie with original -> keep original.
        let mut calls = 0usize;
        let winner = recover_oversized_runtime_section(
            tagged_section_artifact(1, 140),
            &backend,
            100,
            &obj,
            &sec,
            |_trial| {
                calls += 1;
                Ok(tagged_section_artifact((calls + 1) as u8, 140))
            },
        );
        assert_eq!(calls, 2);
        assert_eq!(artifact_tag(&winner), 1);

        // 4. Speed trial errors -> continue to size recovery.
        let mut calls = 0usize;
        let winner = recover_oversized_runtime_section(
            tagged_section_artifact(1, 140),
            &backend,
            100,
            &obj,
            &sec,
            |trial| {
                calls += 1;
                if calls == 1 {
                    assert!(!trial.is_size_recovery());
                    Err(vec![ObjectCompileError::LinkError {
                        object: obj.clone(),
                        section: sec.clone(),
                        message: "speed trial error".to_string(),
                    }])
                } else {
                    assert!(trial.is_size_recovery());
                    Ok(tagged_section_artifact(3, 90))
                }
            },
        );
        assert_eq!(calls, 2);
        assert_eq!(artifact_tag(&winner), 3);

        // 5. Speed shrinks (still oversized) and size trial errors -> retain speed.
        let mut calls = 0usize;
        let winner = recover_oversized_runtime_section(
            tagged_section_artifact(1, 140),
            &backend,
            100,
            &obj,
            &sec,
            |_trial| {
                calls += 1;
                if calls == 1 {
                    Ok(tagged_section_artifact(2, 115))
                } else {
                    Err(vec![ObjectCompileError::LinkError {
                        object: obj.clone(),
                        section: sec.clone(),
                        message: "size trial error".to_string(),
                    }])
                }
            },
        );
        assert_eq!(calls, 2);
        assert_eq!(artifact_tag(&winner), 2);

        // 6. Non-high-runs backend skips speed trial and invokes size recovery once.
        let non_high_runs = osaka_backend()
            .with_late_cleanup_profile(crate::isa::evm::LateCleanupProfile::Speed)
            .with_max_runtime_bytes(Some(100));
        let mut calls = 0usize;
        let winner = recover_oversized_runtime_section(
            tagged_section_artifact(1, 140),
            &non_high_runs,
            100,
            &obj,
            &sec,
            |trial| {
                calls += 1;
                assert!(trial.is_size_recovery());
                Ok(tagged_section_artifact(3, 90))
            },
        );
        assert_eq!(calls, 1);
        assert_eq!(artifact_tag(&winner), 3);
    }

    #[test]
    fn overflowing_parent_retries_size_recovery_on_embedded_dependency_closure() {
        use sonatina_ir::object::SectionName;

        let src = r#"
target = "evm-ethereum-osaka"

func public %runtime() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    jump block1;
block1:
    v100.i256 = evm_calldata_load 64.i256;
    v101.i1 = is_zero v100;
    br v101 block2 block3;
block2:
    v102.i256 = xor v0 0x4101000000000000000000000000000000000000000000000000000000000000.i256;
    v103.i256 = add v102 0x4102000000000000000000000000000000000000000000000000000000000000.i256;
    mstore 0.i256 v103 i256;
    mstore 32.i256 v1 i256;
    v104.i256 = evm_keccak256 0.i256 64.i256;
    mstore 0.i256 v104 i256;
    v105.i256 = evm_keccak256 0.i256 64.i256;
    jump block99;
block3:
    v110.i256 = evm_calldata_load 96.i256;
    v111.i1 = is_zero v110;
    br v111 block4 block5;
block4:
    v112.i256 = xor v0 0x4103000000000000000000000000000000000000000000000000000000000000.i256;
    v113.i256 = add v112 0x4104000000000000000000000000000000000000000000000000000000000000.i256;
    mstore 0.i256 v113 i256;
    mstore 32.i256 v1 i256;
    v114.i256 = evm_keccak256 0.i256 64.i256;
    mstore 0.i256 v114 i256;
    v115.i256 = evm_keccak256 0.i256 64.i256;
    jump block99;
block5:
    v120.i256 = evm_calldata_load 128.i256;
    v121.i1 = is_zero v120;
    br v121 block6 block7;
block6:
    v122.i256 = xor v0 0x4105000000000000000000000000000000000000000000000000000000000000.i256;
    v123.i256 = add v122 0x4106000000000000000000000000000000000000000000000000000000000000.i256;
    mstore 0.i256 v123 i256;
    mstore 32.i256 v1 i256;
    v124.i256 = evm_keccak256 0.i256 64.i256;
    mstore 0.i256 v124 i256;
    v125.i256 = evm_keccak256 0.i256 64.i256;
    jump block99;
block7:
    v130.i256 = evm_calldata_load 160.i256;
    v131.i1 = is_zero v130;
    br v131 block8 block9;
block8:
    v132.i256 = xor v0 0x4107000000000000000000000000000000000000000000000000000000000000.i256;
    v133.i256 = add v132 0x4108000000000000000000000000000000000000000000000000000000000000.i256;
    mstore 0.i256 v133 i256;
    mstore 32.i256 v1 i256;
    v134.i256 = evm_keccak256 0.i256 64.i256;
    mstore 0.i256 v134 i256;
    v135.i256 = evm_keccak256 0.i256 64.i256;
    jump block99;
block9:
    v140.i256 = evm_calldata_load 192.i256;
    v141.i1 = is_zero v140;
    br v141 block10 block11;
block10:
    v142.i256 = xor v0 0x4109000000000000000000000000000000000000000000000000000000000000.i256;
    v143.i256 = add v142 0x410a000000000000000000000000000000000000000000000000000000000000.i256;
    mstore 0.i256 v143 i256;
    mstore 32.i256 v1 i256;
    v144.i256 = evm_keccak256 0.i256 64.i256;
    mstore 0.i256 v144 i256;
    v145.i256 = evm_keccak256 0.i256 64.i256;
    jump block99;
block11:
    v150.i256 = evm_calldata_load 224.i256;
    v151.i1 = is_zero v150;
    br v151 block12 block14;
block12:
    v152.i256 = xor v0 0x410b000000000000000000000000000000000000000000000000000000000000.i256;
    v153.i256 = add v152 0x410c000000000000000000000000000000000000000000000000000000000000.i256;
    mstore 0.i256 v153 i256;
    mstore 32.i256 v1 i256;
    v154.i256 = evm_keccak256 0.i256 64.i256;
    mstore 0.i256 v154 i256;
    v155.i256 = evm_keccak256 0.i256 64.i256;
    jump block99;
block14:
    v290.i256 = xor v0 0x4132000000000000000000000000000000000000000000000000000000000000.i256;
    mstore 0.i256 v290 i256;
    mstore 32.i256 v1 i256;
    v291.i256 = evm_keccak256 0.i256 64.i256;
    mstore 0.i256 v291 i256;
    v292.i256 = evm_keccak256 0.i256 64.i256;
    jump block99;
block99:
    v300.i256 = phi (v105 block2) (v115 block4) (v125 block6) (v135 block8) (v145 block10) (v155 block12) (v292 block14);
    v310.i256 = xor v300 0x413c000000000000000000000000000000000000000000000000000000000000.i256;
    v311.i256 = add v310 0x413d000000000000000000000000000000000000000000000000000000000000.i256;
    v312.i256 = xor v311 0x413e000000000000000000000000000000000000000000000000000000000000.i256;
    v313.i256 = add v312 0x413f000000000000000000000000000000000000000000000000000000000000.i256;
    v314.i256 = xor v313 0x4140000000000000000000000000000000000000000000000000000000000000.i256;
    v315.i256 = add v314 0x4141000000000000000000000000000000000000000000000000000000000000.i256;
    v316.i256 = xor v315 0x4142000000000000000000000000000000000000000000000000000000000000.i256;
    v317.i256 = add v316 0x4143000000000000000000000000000000000000000000000000000000000000.i256;
    v318.i256 = xor v317 0x4144000000000000000000000000000000000000000000000000000000000000.i256;
    v319.i256 = add v318 0x4145000000000000000000000000000000000000000000000000000000000000.i256;
    mstore 0.i256 v319 i256;
    evm_return 0.i256 32.i256;
}

func public %parent() {
block0:
    v0.i256 = sym_addr &payload;
    v1.i256 = sym_size &payload;
    evm_code_copy 0.i256 v0 v1;
    evm_return 0.i256 v1;
}

func public %sibling_init() {
block0:
    v0.i256 = sym_addr &payload;
    v1.i256 = sym_size &payload;
    evm_code_copy 0.i256 v0 v1;
    evm_return 0.i256 v1;
}

object @Child {
    section runtime {
        entry %runtime;
    }
}

object @Parent {
    section runtime {
        entry %parent;
        embed @Child.runtime as &payload;
    }
}

object @SiblingDeployer {
    section init {
        entry %sibling_init;
        embed @Child.runtime as &payload;
    }
}
"#;
        let parsed = parse_module(src).expect("parse module");
        let opts = CompileOptions::default();

        // Measure child size under speed recovery vs size recovery so the cap
        // sits strictly between speed-recovered parent and size-recovered parent.
        let probe_backend = high_runs_speed_backend(usize::MAX);
        let speed_child = compile_object(
            &parsed.module,
            &probe_backend.for_speed_recovery(),
            "Child",
            &opts,
        )
        .expect("speed child");
        let size_child = compile_object(
            &parsed.module,
            &probe_backend.for_size_recovery(),
            "Child",
            &opts,
        )
        .expect("size child");
        let size_parent = compile_object(
            &parsed.module,
            &probe_backend.for_size_recovery(),
            "Parent",
            &opts,
        )
        .expect("size parent");
        let speed_len = speed_child.sections[&SectionName::from("runtime")]
            .bytes
            .len();
        let size_child_len = size_child.sections[&SectionName::from("runtime")]
            .bytes
            .len();
        let size_parent_len = size_parent.sections[&SectionName::from("runtime")]
            .bytes
            .len();
        assert!(
            size_child_len < speed_len && size_parent_len < speed_len,
            "expected size_child ({size_child_len}) and size_parent ({size_parent_len}) < speed_child ({speed_len})"
        );

        // Cap fits speed-recovered child, but parent embedding speed-recovered child overflows.
        let cap = speed_len + 2;
        let backend = high_runs_speed_backend(cap);
        let artifacts = compile_all_objects(&parsed.module, &backend, &opts)
            .expect("compile_all_objects succeeds");

        let child = artifacts
            .iter()
            .find(|a| a.object.0 == "Child")
            .expect("Child");
        let parent = artifacts
            .iter()
            .find(|a| a.object.0 == "Parent")
            .expect("Parent");
        let sibling = artifacts
            .iter()
            .find(|a| a.object.0 == "SiblingDeployer")
            .expect("SiblingDeployer");

        let child_bytes = &child.sections[&SectionName::from("runtime")].bytes;
        let parent_bytes = &parent.sections[&SectionName::from("runtime")].bytes;
        let sibling_bytes = &sibling.sections[&SectionName::from("init")].bytes;

        assert!(
            parent_bytes.len() <= cap,
            "Parent ({}) must fit within cap ({cap}) after dependency-closure size recovery",
            parent_bytes.len()
        );
        assert_eq!(child_bytes.len(), size_child_len);
        assert!(
            parent_bytes.ends_with(child_bytes),
            "Parent must embed the final Child runtime bytes"
        );
        assert!(
            sibling_bytes.ends_with(child_bytes),
            "Shared-child consumer must be re-linked with the final Child runtime bytes"
        );

        // Hopeless parent: when even the size-recovered parent exceeds the cap,
        // do not downgrade Child from speed recovery.
        let impossible_cap = size_parent_len - 1;
        let hopeless_backend = high_runs_speed_backend(impossible_cap);
        let hopeless_artifacts = compile_all_objects(&parsed.module, &hopeless_backend, &opts)
            .expect("compile_all_objects succeeds");
        let hopeless_child = hopeless_artifacts
            .iter()
            .find(|a| a.object.0 == "Child")
            .expect("Child");
        let hopeless_child_bytes = &hopeless_child.sections[&SectionName::from("runtime")].bytes;
        if size_child_len <= impossible_cap && speed_len <= impossible_cap {
            assert_eq!(
                hopeless_child_bytes.len(),
                speed_len,
                "hopeless parent must not downgrade fitting speed-recovered child"
            );
        }
    }

    #[test]
    fn jump_table_overflow_retries_at_most_once_without_dense_tables() {
        use crate::object::SectionArtifact;
        use sonatina_ir::object::{ObjectName, SectionName};

        let obj = ObjectName("Test".into());
        let sec = SectionName("runtime".into());
        let backend = high_runs_speed_backend(usize::MAX);
        assert!(backend.allows_dense_jump_tables());

        // 1. Overflow on first attempt triggers exactly one retry with dense jump tables off.
        let mut attempts = 0usize;
        let recovered = compile_with_jump_table_fallback(&backend, &obj, &sec, |trial| {
            attempts += 1;
            if attempts == 1 {
                assert!(trial.allows_dense_jump_tables());
                Err(SectionAttemptError::JumpTableOverflow {
                    offset: 0x1_7fa7,
                    error: ObjectCompileError::LinkError {
                        object: obj.clone(),
                        section: sec.clone(),
                        message: "jump table target offset 0x17fa7 exceeds 16-bit PC range".into(),
                    },
                })
            } else {
                assert!(!trial.allows_dense_jump_tables());
                assert_eq!(trial.cost_policy(), backend.cost_policy());
                assert_eq!(
                    trial.switch_lowering_strategy,
                    backend.switch_lowering_strategy
                );
                Ok(tagged_section_artifact(7, 70_000))
            }
        })
        .expect("fallback retry should succeed");
        assert_eq!(attempts, 2);
        assert_eq!(artifact_tag(&recovered), 7);

        // 2. When dense jump tables are already disabled, return the error without retrying.
        let disabled = backend.without_dense_jump_tables();
        let mut disabled_attempts = 0usize;
        let err = compile_with_jump_table_fallback(&disabled, &obj, &sec, |trial| {
            disabled_attempts += 1;
            assert!(!trial.allows_dense_jump_tables());
            Err::<SectionArtifact, _>(SectionAttemptError::JumpTableOverflow {
                offset: 0x1_0000,
                error: ObjectCompileError::LinkError {
                    object: obj.clone(),
                    section: sec.clone(),
                    message: "jump table target offset 0x10000 exceeds 16-bit PC range".into(),
                },
            })
        })
        .expect_err("already-disabled backend must not retry");
        assert_eq!(disabled_attempts, 1);
        assert_eq!(err.len(), 1);

        // 3. Persistent overflow on retry must stop cleanly after two attempts without looping.
        let mut persistent_attempts = 0usize;
        let err2 = compile_with_jump_table_fallback(&backend, &obj, &sec, |_trial| {
            persistent_attempts += 1;
            Err::<SectionArtifact, _>(SectionAttemptError::JumpTableOverflow {
                offset: 0x1_0000,
                error: ObjectCompileError::LinkError {
                    object: obj.clone(),
                    section: sec.clone(),
                    message: "persistent overflow".into(),
                },
            })
        })
        .expect_err("persistent overflow must fail cleanly after one retry");
        assert_eq!(persistent_attempts, 2);
        assert_eq!(err2.len(), 1);
    }
}
