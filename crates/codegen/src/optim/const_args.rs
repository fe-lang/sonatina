//! Specializes private functions on constant arguments: when every call in a
//! closed section passes the same immediate for a parameter, the parameter
//! becomes that immediate and leaves the signature and every call.

use std::collections::VecDeque;

use rustc_hash::{FxHashMap, FxHashSet};
use sonatina_ir::{Immediate, InstId, Module, module::FuncRef};

use crate::object::lowering::{MachinePassKind, StepFacts, StepKind};

use super::{
    signature_rewrite::{
        ArgRemovalPlan, func_address_taken, rewrite_call_args, rewrite_declared_signatures,
        rewrite_formals,
    },
    steps::{StepLog, StepRecorder},
};

/// What the calls considered so far pass for one parameter.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Actual {
    Unseen,
    Const(Immediate),
    Varying,
}

/// Specializes each eligible callee of the section `funcs` of `module` on the
/// parameters every call passes the same immediate for, recorded, if
/// `recorder` records, as the pass `MachinePassKind::ConstCallArgs`.
///
/// `funcs` is every function defined in `module`, in section order, and
/// `roots` the section's entry and includes. A callee is eligible if it is
/// private, not a root, and no instruction of the section takes its address,
/// so its declaration, its formals and the direct calls in `funcs` are all
/// that depend on its signature. A parameter binds to an immediate of its type
/// when every call passes that immediate, except a call inside the callee that
/// passes the parameter itself at its own position, and at least one call
/// passes it. Entering the callee from outside the section is impossible, so
/// by induction on calls the parameter always holds the immediate. A call of
/// the wrong arity keeps the callee as it is.
pub(crate) fn specialize_const_args(
    module: &Module,
    funcs: &[FuncRef],
    roots: &[FuncRef],
    mut recorder: Option<&mut StepRecorder>,
) {
    debug_assert_eq!(
        funcs.iter().copied().collect::<FxHashSet<_>>(),
        module.funcs().into_iter().collect::<FxHashSet<_>>(),
        "the section is every function of the module"
    );
    let mut logs = recorder
        .as_deref_mut()
        .map(|recorder| recorder.begin_pass(module, MachinePassKind::ConstCallArgs));
    let log_of: FxHashMap<FuncRef, usize> = logs
        .iter()
        .flatten()
        .enumerate()
        .map(|(idx, log)| (log.snap.func_ref, idx))
        .collect();

    let index: FxHashMap<FuncRef, usize> = funcs
        .iter()
        .enumerate()
        .map(|(idx, &func)| (func, idx))
        .collect();
    // The calls to each function, by caller in section order and then in
    // layout order, and the distinct direct callees of each function.
    let mut sites: Vec<Vec<(FuncRef, Vec<InstId>)>> = vec![Vec::new(); funcs.len()];
    let mut callees: Vec<Vec<usize>> = vec![Vec::new(); funcs.len()];
    let mut address_taken = vec![false; funcs.len()];
    for (caller_idx, &caller) in funcs.iter().enumerate() {
        module.func_store.view(caller, |function| {
            for block in function.layout.iter_block() {
                for inst in function.layout.iter_inst(block) {
                    if let Some(func) = func_address_taken(function, inst)
                        && let Some(&idx) = index.get(&func)
                    {
                        address_taken[idx] = true;
                    }
                    let Some(&idx) = function
                        .dfg
                        .cast_call(inst)
                        .and_then(|call| index.get(call.callee()))
                    else {
                        continue;
                    };
                    match sites[idx].last_mut() {
                        Some((last, insts)) if *last == caller => insts.push(inst),
                        _ => {
                            sites[idx].push((caller, vec![inst]));
                            callees[caller_idx].push(idx);
                        }
                    }
                }
            }
        });
    }
    let eligible: Vec<bool> = funcs
        .iter()
        .zip(&address_taken)
        .map(|(&func, &taken)| {
            !taken
                && !roots.contains(&func)
                && module.ctx.func_sig(func, |sig| {
                    sig.linkage().is_private() && !sig.args().is_empty()
                })
        })
        .collect();

    let mut queued: Vec<bool> = eligible
        .iter()
        .zip(&sites)
        .map(|(&eligible, sites)| eligible && !sites.is_empty())
        .collect();
    let mut queue: VecDeque<usize> = queued
        .iter()
        .enumerate()
        .filter_map(|(idx, &queued)| queued.then_some(idx))
        .collect();
    let mut phase = 0;
    while let Some(idx) = queue.pop_front() {
        queued[idx] = false;
        let callee = funcs[idx];
        let sig = module.ctx.func_sig(callee, Clone::clone);
        let formals = module
            .func_store
            .view(callee, |function| function.arg_values.clone());
        let mut actuals = vec![Actual::Unseen; formals.len()];
        let mut wrong_arity = false;
        for (caller, insts) in &sites[idx] {
            module.func_store.view(*caller, |function| {
                for &inst in insts {
                    let call = function.dfg.cast_call(inst).expect("an indexed call");
                    if call.args().len() != formals.len() {
                        wrong_arity = true;
                        return;
                    }
                    for (pos, (&arg, actual)) in call.args().iter().zip(&mut actuals).enumerate() {
                        if *caller == callee && arg == formals[pos] {
                            continue;
                        }
                        *actual = match (*actual, function.dfg.value_imm(arg)) {
                            (Actual::Unseen, Some(imm)) if imm.ty() == sig.args()[pos] => {
                                Actual::Const(imm)
                            }
                            (Actual::Const(prev), Some(imm)) if prev == imm => Actual::Const(prev),
                            _ => Actual::Varying,
                        };
                    }
                }
            });
        }
        let bound: Vec<(u32, Immediate)> = actuals
            .iter()
            .enumerate()
            .filter_map(|(pos, actual)| match actual {
                Actual::Const(imm) => Some((pos as u32, *imm)),
                _ => None,
            })
            .collect();
        if wrong_arity || bound.is_empty() {
            continue;
        }

        let keep_args = actuals
            .iter()
            .map(|actual| !matches!(actual, Actual::Const(_)))
            .collect();
        let plans = FxHashMap::from_iter([(callee, ArgRemovalPlan::from_sig(&sig, keep_args))]);
        rewrite_declared_signatures(module, &plans);
        let plan = &plans[&callee];
        let self_calls = sites[idx]
            .iter()
            .find(|(caller, _)| *caller == callee)
            .map_or(&[][..], |(_, insts)| insts);
        module.func_store.modify(callee, |function| {
            for &(pos, imm) in &bound {
                let imm = function.dfg.make_imm_value(imm);
                function.dfg.change_to_alias(formals[pos as usize], imm);
            }
            for formal in rewrite_formals(function, plan) {
                function.dfg.delete_value(formal);
            }
            for &inst in self_calls {
                rewrite_call_args(function, inst, plan);
            }
            let facts = StepFacts {
                const_args: bound,
                ..Default::default()
            };
            let mut log = logs.as_mut().map(|logs| &mut logs[log_of[&callee]]);
            StepLog::step(
                &mut log,
                phase,
                StepKind::ConstCallArgs,
                function,
                Some(facts),
            );
        });
        for (caller, insts) in sites[idx].iter().filter(|(caller, _)| *caller != callee) {
            module.func_store.modify(*caller, |function| {
                for &inst in insts {
                    rewrite_call_args(function, inst, plan);
                }
                let mut log = logs.as_mut().map(|logs| &mut logs[log_of[caller]]);
                StepLog::step(&mut log, phase, StepKind::ConstCallArgs, function, None);
            });
        }
        phase += 1;
        for &next in callees[idx].iter().chain([&idx]) {
            if eligible[next] && !queued[next] {
                queued[next] = true;
                queue.push_back(next);
            }
        }
    }

    if let (Some(recorder), Some(logs)) = (recorder, logs) {
        recorder.end_pass(logs);
    }
}

#[cfg(test)]
mod tests {
    use sonatina_ir::{Module, ir_writer::FuncWriter, module::FuncRef};
    use sonatina_parser::parse_module;
    use sonatina_verifier::{VerificationLevel, VerifierConfig, verify_module};

    use super::specialize_const_args;

    fn find_func(module: &Module, name: &str) -> FuncRef {
        module
            .funcs()
            .into_iter()
            .find(|&func| module.ctx.func_sig(func, |sig| sig.name() == name))
            .unwrap_or_else(|| panic!("missing function {name}"))
    }

    fn dump_func(module: &Module, name: &str) -> String {
        let func = find_func(module, name);
        module.func_store.view(func, |function| {
            FuncWriter::new(func, function).dump_string()
        })
    }

    /// Parses `source`, specializes it with the functions `roots` as the
    /// section's roots, and returns the module.
    fn specialize(source: &str, roots: &[&str]) -> Module {
        let module = parse_module(source).expect("module parses").module;
        let roots: Vec<_> = roots.iter().map(|name| find_func(&module, name)).collect();
        specialize_const_args(&module, &module.funcs(), &roots, None);
        module
    }

    /// Like [`specialize`], checking the module before and after with the
    /// verifier.
    fn specialize_verified(source: &str, roots: &[&str]) -> Module {
        let verify = |module: &Module| {
            let report = verify_module(module, &VerifierConfig::for_level(VerificationLevel::Full));
            assert!(!report.has_errors(), "verification failed: {report:?}");
        };
        verify(&parse_module(source).expect("module parses").module);
        let module = specialize(source, roots);
        verify(&module);
        module
    }

    fn header(module: &Module, name: &str) -> String {
        dump_func(module, name).lines().next().unwrap().to_string()
    }

    #[test]
    fn specializes_one_call_site() {
        let module = specialize_verified(
            r#"
target = "evm-ethereum-osaka"

func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = add v0 v1;
        return v2;
}

func public %entry(v0.i256) -> i256 {
    block0:
        v1.i256 = call %f 3.i256 v0;
        return v1;
}
"#,
            &["entry"],
        );
        assert_eq!(header(&module, "f"), "func private %f(v1.i256) -> i256 {");
        assert!(dump_func(&module, "f").contains("add 3.i256 v1;"));
        assert!(dump_func(&module, "entry").contains("call %f v0;"));
    }

    #[test]
    fn specializes_two_agreeing_call_sites() {
        let module = specialize_verified(
            r#"
target = "evm-ethereum-osaka"

func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = add v0 v1;
        return v2;
}

func public %entry(v0.i256) -> i256 {
    block0:
        v1.i256 = call %f 3.i256 v0;
        v2.i256 = call %f 3.i256 v1;
        return v2;
}
"#,
            &["entry"],
        );
        assert_eq!(header(&module, "f"), "func private %f(v1.i256) -> i256 {");
        let entry = dump_func(&module, "entry");
        assert!(
            entry.contains("call %f v0;") && entry.contains("call %f v1;"),
            "{entry}"
        );
    }

    #[test]
    fn keeps_disagreeing_immediates() {
        let module = specialize_verified(
            r#"
target = "evm-ethereum-osaka"

func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        return v1;
}

func public %entry() -> i256 {
    block0:
        v0.i256 = call %f 3.i256;
        v1.i256 = call %f 4.i256;
        v2.i256 = add v0 v1;
        return v2;
}
"#,
            &["entry"],
        );
        assert_eq!(header(&module, "f"), "func private %f(v0.i256) -> i256 {");
    }

    /// A parameter only the callee passes on to itself has no immediate to
    /// bind.
    #[test]
    fn keeps_parameter_without_an_immediate() {
        let module = specialize_verified(
            r#"
target = "evm-ethereum-osaka"

func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = call %f v0;
        return v1;
}

func public %entry() -> i256 {
    block0:
        return 0.i256;
}
"#,
            &["entry"],
        );
        assert_eq!(header(&module, "f"), "func private %f(v0.i256) -> i256 {");
    }

    #[test]
    fn specializes_mixed_and_repeated_operands() {
        let module = specialize_verified(
            r#"
target = "evm-ethereum-osaka"

func private %f(v0.i256, v1.i256, v2.i256, v3.i256) -> i256 {
    block0:
        v4.i256 = add v0 v1;
        v5.i256 = add v2 v3;
        v6.i256 = add v4 v5;
        return v6;
}

func public %entry(v0.i256) -> i256 {
    block0:
        v1.i256 = call %f v0 5.i256 5.i256 v0;
        v2.i256 = call %f v1 5.i256 5.i256 v0;
        return v2;
}
"#,
            &["entry"],
        );
        assert_eq!(
            header(&module, "f"),
            "func private %f(v0.i256, v3.i256) -> i256 {"
        );
        let f = dump_func(&module, "f");
        assert!(
            f.contains("add v0 5.i256;") && f.contains("add 5.i256 v3;"),
            "{f}"
        );
        let entry = dump_func(&module, "entry");
        assert!(
            entry.contains("call %f v0 v0;") && entry.contains("call %f v1 v0;"),
            "{entry}"
        );
    }

    #[test]
    fn removes_every_parameter() {
        let module = specialize_verified(
            r#"
target = "evm-ethereum-osaka"

func private %f(v0.i256, v1.i8) -> i256 {
    block0:
        v2.i256 = zext v1 i256;
        v3.i256 = add v0 v2;
        return v3;
}

func public %entry() -> i256 {
    block0:
        v0.i256 = call %f 1.i256 2.i8;
        return v0;
}
"#,
            &["entry"],
        );
        assert_eq!(header(&module, "f"), "func private %f() -> i256 {");
        assert!(dump_func(&module, "f").contains("zext 2.i8 i256;"));
        assert!(dump_func(&module, "entry").contains("call %f;"));
    }

    #[test]
    fn keeps_marks_of_the_remaining_parameters() {
        let module = specialize_verified(
            r#"
target = "evm-ethereum-osaka"

func private %read(v0.i256, nocapture readonly v1.objref<i256>, v2.i256, nocapture v3.objref<i256>) -> i256 {
    block0:
        v4.i256 = obj.load v1;
        v5.i256 = add v4 v0;
        v6.i256 = obj.load v3;
        v7.i256 = add v5 v6;
        v8.i256 = add v7 v2;
        return v8;
}

func public %entry() -> i256 {
    block0:
        v0.objref<i256> = obj.alloc i256;
        obj.store v0 1.i256;
        v1.i256 = call %read 7.i256 v0 8.i256 v0;
        return v1;
}
"#,
            &["entry"],
        );
        assert_eq!(
            header(&module, "read"),
            "func private %read(nocapture readonly v1.objref<i256>, nocapture v3.objref<i256>) -> i256 {"
        );
    }

    #[test]
    fn keeps_every_result() {
        let module = specialize_verified(
            r#"
target = "evm-ethereum-osaka"

func private %pair(v0.i256, v1.i256) -> (i256, i256) {
    block0:
        v2.i256 = add v0 v1;
        return (v0, v2);
}

func public %entry(v0.i256) -> i256 {
    block0:
        (v1.i256, v2.i256) = call %pair 4.i256 v0;
        v3.i256 = add v1 v2;
        return v3;
}
"#,
            &["entry"],
        );
        let pair = dump_func(&module, "pair");
        assert!(
            pair.starts_with("func private %pair(v1.i256) -> (i256, i256) {")
                && pair.contains("return (4.i256, v2);"),
            "{pair}"
        );
        assert!(dump_func(&module, "entry").contains("(v1.i256, v2.i256) = call %pair v0;"));
    }

    /// Code outside the section may call a root, whatever its calls inside
    /// pass.
    #[test]
    fn keeps_a_root() {
        let module = specialize_verified(
            r#"
target = "evm-ethereum-osaka"

func private %included(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        return v1;
}

func public %entry() -> i256 {
    block0:
        v0.i256 = call %included 3.i256;
        v1.i256 = call %included 3.i256;
        v2.i256 = add v0 v1;
        return v2;
}
"#,
            &["entry", "included"],
        );
        assert_eq!(
            header(&module, "included"),
            "func private %included(v0.i256) -> i256 {"
        );
    }

    /// A function whose address is taken may be called through it, even if
    /// nothing uses the address yet.
    #[test]
    fn keeps_a_function_whose_address_is_taken() {
        let module = specialize_verified(
            r#"
target = "evm-ethereum-osaka"

func private %by_ptr(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        return v1;
}

func private %by_sym(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 2.i256;
        return v1;
}

func public %entry() -> i256 {
    block0:
        v0.*(i256) -> i256 = get_function_ptr %by_ptr;
        v1.i256 = sym_addr %by_sym;
        v2.i256 = call %by_ptr 3.i256;
        v3.i256 = call %by_ptr 3.i256;
        v4.i256 = call %by_sym 3.i256;
        v5.i256 = call %by_sym 3.i256;
        v6.i256 = add v2 v3;
        v7.i256 = add v4 v5;
        v8.i256 = add v6 v7;
        return v8;
}
"#,
            &["entry"],
        );
        for name in ["by_ptr", "by_sym"] {
            assert_eq!(
                header(&module, name),
                format!("func private %{name}(v0.i256) -> i256 {{")
            );
        }
    }

    /// Only the declaration, the formals and the direct calls of an
    /// unaddressed callee depend on its signature, so another function of its
    /// type keeps that type when its address is taken.
    #[test]
    fn specializes_beside_an_addressed_function_of_the_same_type() {
        let module = specialize_verified(
            r#"
target = "evm-ethereum-osaka"

func private %direct(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        return v1;
}

func private %callback(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 2.i256;
        return v1;
}

func public %entry() -> i256 {
    block0:
        v0.*(i256) -> i256 = get_function_ptr %callback;
        v1.i256 = ptr_to_int v0 i256;
        v2.i256 = call %direct 3.i256;
        v3.i256 = add v1 v2;
        return v3;
}
"#,
            &["entry"],
        );
        assert_eq!(
            header(&module, "direct"),
            "func private %direct() -> i256 {"
        );
        assert_eq!(
            header(&module, "callback"),
            "func private %callback(v0.i256) -> i256 {"
        );
        assert!(dump_func(&module, "entry").contains("get_function_ptr %callback;"));
    }

    /// Specializing a function exposes the immediate it forwards to the
    /// next, which comes earlier in section order.
    #[test]
    fn specializes_a_forwarding_chain() {
        let module = specialize_verified(
            r#"
target = "evm-ethereum-osaka"

func private %c(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        return v1;
}

func private %b(v0.i256) -> i256 {
    block0:
        v1.i256 = call %c v0;
        return v1;
}

func private %a(v0.i256) -> i256 {
    block0:
        v1.i256 = call %b v0;
        return v1;
}

func public %entry() -> i256 {
    block0:
        v0.i256 = call %a 7.i256;
        return v0;
}
"#,
            &["entry"],
        );
        for name in ["a", "b", "c"] {
            assert_eq!(
                header(&module, name),
                format!("func private %{name}() -> i256 {{")
            );
        }
        assert!(dump_func(&module, "c").contains("add 7.i256 1.i256;"));
    }

    /// `f(a, b)` calls `f(a, a)`: binding `a` makes the self call pass the
    /// immediate for `b`, which a second visit binds.
    #[test]
    fn revisits_a_self_forwarding_function() {
        let module = specialize_verified(
            r#"
target = "evm-ethereum-osaka"

func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i1 = is_zero v1;
        br v2 block1 block2;

    block1:
        return v0;

    block2:
        v3.i256 = call %f v0 v0;
        return v3;
}

func public %entry() -> i256 {
    block0:
        v0.i256 = call %f 3.i256 3.i256;
        return v0;
}
"#,
            &["entry"],
        );
        let f = dump_func(&module, "f");
        assert!(
            f.starts_with("func private %f() -> i256 {")
                && f.contains("is_zero 3.i256;")
                && f.contains("call %f;"),
            "{f}"
        );
    }

    /// Each function of a cycle passes on its parameter to the other, so
    /// neither has every call pass the immediate.
    #[test]
    fn keeps_a_mutual_cycle() {
        let module = specialize_verified(
            r#"
target = "evm-ethereum-osaka"

func private %a(v0.i256) -> i256 {
    block0:
        v1.i256 = call %b v0;
        return v1;
}

func private %b(v0.i256) -> i256 {
    block0:
        v1.i1 = is_zero v0;
        br v1 block1 block2;

    block1:
        return v0;

    block2:
        v2.i256 = call %a v0;
        return v2;
}

func public %entry() -> i256 {
    block0:
        v0.i256 = call %a 7.i256;
        return v0;
}
"#,
            &["entry"],
        );
        for name in ["a", "b"] {
            assert_eq!(
                header(&module, name),
                format!("func private %{name}(v0.i256) -> i256 {{")
            );
        }
    }

    /// An immediate of another type than the parameter's, or a call of the
    /// wrong arity, keeps the callee. Neither module verifies.
    #[test]
    fn keeps_mismatched_calls() {
        let module = specialize(
            r#"
target = "evm-ethereum-osaka"

func private %mismatch(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        return v1;
}

func private %arity(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = add v0 v1;
        return v2;
}

func public %entry() -> i256 {
    block0:
        v0.i256 = call %mismatch 1.i1;
        v1.i256 = call %arity 1.i256 2.i256;
        v2.i256 = call %arity 1.i256;
        v3.i256 = add v0 v1;
        v4.i256 = add v3 v2;
        return v4;
}
"#,
            &["entry"],
        );
        assert_eq!(
            header(&module, "mismatch"),
            "func private %mismatch(v0.i256) -> i256 {"
        );
        assert_eq!(
            header(&module, "arity"),
            "func private %arity(v0.i256, v1.i256) -> i256 {"
        );
    }
}
