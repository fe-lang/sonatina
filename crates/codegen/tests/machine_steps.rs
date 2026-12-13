//! The record of the machine stage (`SectionLowering::machine_steps`): the
//! steps compose to the machine IR the code is emitted from, every snapshot
//! names each instruction once and keeps the instruction of each value, the
//! facts of a step name values of its input and hold of it, the record is the
//! same in every compilation, and recording it changes no byte.

use std::collections::{BTreeMap, BTreeSet};

use dir_test::{Fixture, dir_test};
use rayon::ThreadPoolBuilder;
use sonatina_codegen::{
    EvmCompile, OptLevel,
    analysis::known_bits::KnownBitsQuery,
    isa::evm::{EvmCostPolicy, LateCleanupProfile},
    object::{
        ObjectArtifact,
        lowering::{
            FuncSnap, FuncStep, GvnOperand, GvnTerm, MachinePassKind, MachineStep, MachineSteps,
            SectionLowering, StepFacts, StepKind,
        },
    },
};
use sonatina_ir::{
    Function, Immediate, InstId, Type, U256, ValueId,
    inst::{BinaryInstKind, InstClassKind, UnaryInstKind, evm::EvmMstore8},
    object::Directive,
};
use sonatina_parser::parse_module;

fn compile(source: &str, opt: OptLevel, record: bool) -> Option<Vec<ObjectArtifact>> {
    EvmCompile::new(parse_module(source).expect("fixture parses").module)
        .with_opt_level(opt)
        .with_lowering_record(record)
        .compile()
        .ok()
}

/// The text of each function of a module's text, by name.
fn func_texts(module: &str) -> BTreeMap<&str, String> {
    let mut funcs = BTreeMap::new();
    let mut current: Option<(&str, String)> = None;
    for line in module.split_inclusive('\n') {
        if line.starts_with("func ") {
            let name = line.split_once('%').unwrap().1.split('(').next().unwrap();
            current = Some((name, String::new()));
        }
        if let Some((name, text)) = &mut current {
            text.push_str(line);
            if line == "}\n" {
                funcs.insert(*name, std::mem::take(text));
                current = None;
            }
        }
    }
    funcs
}

/// The instruction lines of each block of a function's text, with the block.
fn block_lines(text: &str) -> Vec<(u32, Vec<&str>)> {
    let mut blocks: Vec<(u32, Vec<&str>)> = Vec::new();
    for line in text.lines() {
        if let Some(block) = line
            .strip_prefix("    block")
            .and_then(|rest| rest.strip_suffix(':'))
        {
            blocks.push((block.parse().unwrap(), Vec::new()));
        } else if let Some(inst) = line.strip_prefix("        ") {
            blocks.last_mut().unwrap().1.push(inst);
        }
    }
    blocks
}

/// The values an instruction line defines.
fn defined_values(line: &str) -> Vec<u32> {
    let defs = match line.split_once(" = ") {
        Some((defs, _)) if defs.starts_with('v') || defs.starts_with("(v") => defs,
        _ => return Vec::new(),
    };
    defs.trim_matches(|c| c == '(' || c == ')')
        .split(", ")
        .map(|def| def[1..].split('.').next().unwrap().parse().unwrap())
        .collect()
}

/// Each snapshot has one instruction id per instruction line and names no
/// instruction twice, and every value of the function is defined by one
/// instruction in all of them (`defs`).
fn check_snap(snap: &FuncSnap, defs: &mut BTreeMap<u32, u32>) {
    let blocks = block_lines(&snap.text);
    assert_eq!(blocks.len(), snap.insts.len(), "{}: blocks", snap.func);
    let mut seen = BTreeMap::new();
    for ((block, lines), insts) in blocks.iter().zip(&snap.insts) {
        assert_eq!(
            lines.len(),
            insts.len(),
            "{}: block{block} has {} lines and {} instructions",
            snap.func,
            lines.len(),
            insts.len()
        );
        for (line, inst) in lines.iter().zip(insts) {
            let inst = inst.as_u32();
            assert!(
                seen.insert(inst, *line).is_none(),
                "{}: inst {inst} is printed twice",
                snap.func
            );
            for value in defined_values(line) {
                let def = *defs.entry(value).or_insert(inst);
                assert_eq!(
                    def, inst,
                    "{}: v{value} is defined by inst {def} and by inst {inst}",
                    snap.func
                );
            }
        }
    }
}

/// The arguments of a function's text and the values its instruction lines
/// define.
fn func_values(text: &str) -> BTreeSet<u32> {
    let args = func_params(text).into_iter().filter_map(|arg| {
        let arg = arg.rsplit(' ').next()?.strip_prefix('v')?;
        arg.split('.').next()?.parse().ok()
    });
    block_lines(text)
        .iter()
        .flat_map(|(_, lines)| lines.iter().flat_map(|line| defined_values(line)))
        .chain(args)
        .collect()
}

/// The number of destinations of each block's terminator in a function's
/// text.
fn block_dests(text: &str) -> BTreeMap<u32, u32> {
    block_lines(text)
        .iter()
        .map(|(block, lines)| {
            let term = lines.last().unwrap();
            let dests = term
                .split([' ', ';', ')'])
                .filter(|word| word.starts_with("block"));
            (*block, dests.count() as u32)
        })
        .collect()
}

/// The facts of a step name values, edges and instructions of its input,
/// or for value phis of its output, and its known bits are no more than the
/// analysis finds of the input, parsed in the section's machine IR
/// (`machine`) in place of the function's final text (`last`).
fn check_facts(input: &FuncSnap, output: &FuncSnap, facts: &StepFacts, machine: &str, last: &str) {
    let name = input.func.as_str();
    let values = func_values(&input.text);
    let gvn = facts.gvn.iter();
    let operands = gvn
        .clone()
        .flat_map(|gvn| {
            let preds = gvn.preds.iter().flat_map(|(_, _, lhs, rhs)| [lhs, rhs]);
            gvn.class.iter().map(|(_, rep)| rep).chain(preds)
        })
        .filter_map(|operand| match operand {
            GvnOperand::Value(value) => Some(value),
            GvnOperand::Imm(_) => None,
        });
    let classes = gvn
        .clone()
        .flat_map(|gvn| gvn.class.iter().map(|(value, _)| value));
    for value in operands.chain(classes) {
        assert!(
            values.contains(&value.as_u32()),
            "{name}: a GVN fact of v{} not in the step input",
            value.as_u32()
        );
    }
    let output_blocks = block_lines(&output.text);
    let insts: BTreeSet<_> = input.insts.iter().flatten().collect();
    for inserted in gvn.clone().flat_map(|gvn| &gvn.phis) {
        let phi = format!("v{}.", inserted.phi.as_u32());
        assert!(
            output_blocks
                .iter()
                .any(|(id, lines)| *id == inserted.block.0
                    && lines
                        .iter()
                        .any(|line| line.starts_with(&phi) && line.contains(" = phi "))),
            "{name}: no inserted phi {phi} in block{}",
            inserted.block.0
        );
        let mut terms: Vec<_> = inserted.term.iter().collect();
        while let Some(term) = terms.pop() {
            match term {
                GvnTerm::Value(value) => assert!(values.contains(&value.as_u32())),
                GvnTerm::Imm(_) => {}
                GvnTerm::Inst { inst, args } => {
                    assert!(insts.contains(inst));
                    terms.extend(args);
                }
            }
        }
    }
    for &(value, phi) in gvn.clone().flat_map(|gvn| &gvn.value_phis) {
        assert!(values.contains(&value.as_u32()));
        assert!(
            gvn.clone()
                .any(|gvn| gvn.phis.iter().any(|inserted| inserted.phi == phi))
        );
    }
    let demanded = facts.demanded_bits.iter().flatten();
    let consts = facts.sccp.iter().flat_map(|sccp| &sccp.consts);
    for value in facts
        .known_bits
        .iter()
        .map(|(value, ..)| value)
        .chain(demanded.map(|(value, _)| value))
        .chain(consts.map(|(value, _)| value))
    {
        assert!(
            values.contains(&value.as_u32()),
            "{name}: a fact of v{} not defined in the step input",
            value.as_u32()
        );
    }
    let dests = block_dests(&input.text);
    if let Some(ranges) = &facts.ranges {
        let mut entry_values = ranges
            .entry
            .iter()
            .flat_map(|(_, env)| env.iter().map(|range| range.value));
        assert!(
            entry_values.all(|value| values.contains(&value.as_u32())),
            "{name}: a range fact of a value not in the step input"
        );
        let blocks: BTreeSet<_> = ranges
            .unreachable
            .iter()
            .chain(ranges.entry.iter().map(|(block, _)| block))
            .map(|block| block.0)
            .collect();
        assert!(
            blocks.iter().eq(dests.keys()),
            "{name}: range facts are not of the blocks of the step input"
        );
        let insts: BTreeSet<_> = input.insts.iter().flatten().collect();
        assert!(ranges.guarded_subs.iter().all(|inst| insts.contains(inst)));
        assert!(
            ranges.induction_starts.iter().all(
                |(iv, start)| values.contains(&iv.as_u32()) && values.contains(&start.as_u32())
            ),
            "{name}: an induction start of a value not in the step input"
        );
    }
    let gvn_edges = gvn.flat_map(|gvn| {
        let preds = gvn.preds.iter().map(|&(block, slot, ..)| (block, slot));
        gvn.dead_edges.iter().copied().chain(preds)
    });
    let sccp_edges = facts
        .sccp
        .iter()
        .flat_map(|sccp| sccp.dead_edges.iter().copied());
    for (block, slot) in sccp_edges.chain(gvn_edges) {
        assert!(
            dests.get(&block.0).is_some_and(|&dests| slot < dests),
            "{name}: an edge from slot {slot} of block{}, which the step input lacks",
            block.0
        );
    }
    for finite in &facts.finite_loops {
        let blocks = block_lines(&input.text);
        let header = blocks.iter().find(|(block, _)| *block == finite.header.0);
        let iv = format!("v{}.", finite.iv.as_u32());
        assert!(
            header.is_some_and(|(_, lines)| lines
                .iter()
                .any(|line| line.starts_with(&iv) && line.contains(" = phi "))),
            "{name}: v{} is not a phi of block{}",
            finite.iv.as_u32(),
            finite.header.0
        );
        assert!(values.contains(&finite.step.as_u32()));
        for block in [finite.latch, finite.exit] {
            assert!(dests.contains_key(&block.0), "{name}: no block{}", block.0);
        }
    }
    if facts.known_bits.is_empty() && facts.demanded_bits.is_none() {
        return;
    }
    let parsed = parse_module(&machine.replace(last, &input.text)).expect("a step input parses");
    let func = parsed
        .module
        .funcs()
        .into_iter()
        .find(|&func| parsed.module.ctx.func_sig(func, |sig| sig.name() == name))
        .unwrap();
    let parsed_value = |value: ValueId| {
        parsed
            .debug
            .value(func, &format!("v{}", value.as_u32()))
            .unwrap()
    };
    parsed.module.func_store.view(func, |function| {
        if let Some(demanded) = &facts.demanded_bits {
            let demanded = demanded
                .iter()
                .map(|&(value, bits)| (parsed_value(value), bits))
                .collect();
            check_demanded(name, function, &demanded);
        }
        let known = KnownBitsQuery::new(function);
        for &(value, known_zero, known_one) in &facts.known_bits {
            let bits = known.for_value(function, parsed_value(value));
            assert!(
                bits.known_zero & known_zero == known_zero
                    && bits.known_one & known_one == known_one,
                "{name}: v{} is claimed {known_zero:#x}/{known_one:#x}, analysis finds {:#x}/{:#x}",
                value.as_u32(),
                bits.known_zero,
                bits.known_one
            );
        }
    });
}

/// The bits of operand `index` of `inst` its result needs when uses read
/// `demand` of the result, on `i256`.
fn operand_demand(function: &Function, inst: InstId, index: usize, demand: U256) -> U256 {
    let args = function.dfg.inst(inst).collect_values();
    let count = function.dfg.value_imm(args[0]);
    let count = count
        .map(|count| count.as_i256().to_u256())
        .filter(|_| index == 1);
    match (function.dfg.inst(inst).kind(), count) {
        (InstClassKind::Unary(UnaryInstKind::Not), _)
        | (
            InstClassKind::Binary(BinaryInstKind::And | BinaryInstKind::Or | BinaryInstKind::Xor),
            _,
        ) => demand,
        (InstClassKind::Binary(BinaryInstKind::Shl), Some(count)) if count < U256::from(256) => {
            demand >> count.as_usize()
        }
        (InstClassKind::Binary(BinaryInstKind::Shr), Some(count)) if count < U256::from(256) => {
            demand << count.as_usize()
        }
        (InstClassKind::Binary(BinaryInstKind::Shl | BinaryInstKind::Shr), Some(_)) => U256::zero(),
        (InstClassKind::Binary(BinaryInstKind::Sar), Some(count)) => {
            // The top `count` bits of the result copy the sign bit.
            let (shifted, fill) = match count.min(U256::from(256)).as_usize() {
                256 => (U256::zero(), U256::MAX),
                count => (demand << count, !(U256::MAX >> count)),
            };
            let sign = if demand & fill == U256::zero() {
                U256::zero()
            } else {
                U256::one() << 255
            };
            shifted | sign
        }
        (InstClassKind::Binary(BinaryInstKind::EvmSignExtend), Some(byte))
            if byte < U256::from(31) =>
        {
            let width = (byte.as_usize() + 1) * 8;
            let low = (U256::one() << width) - 1;
            let sign = if demand & !low == U256::zero() {
                U256::zero()
            } else {
                U256::one() << (width - 1)
            };
            (demand & low) | sign
        }
        (InstClassKind::Binary(BinaryInstKind::EvmSignExtend), Some(_)) => demand,
        _ => U256::MAX,
    }
}

/// The demanded bits of a step, missing ones none, are a post-fixpoint of
/// the backward demanded-bits condition on its input `function`: an
/// instruction used outside values demands all of its operands (`mstore8`
/// only the low byte of its value), a pure one what its result needs of
/// each operand, and a phi its result's demand of each incoming value.
fn check_demanded(name: &str, function: &Function, demanded: &BTreeMap<ValueId, U256>) {
    let of = |value| demanded.get(&value).copied().unwrap_or_default();
    let needs = |inst: InstId, value: ValueId, need: U256| {
        assert!(
            function.dfg.value_is_imm(value) || of(value) & need == need,
            "{name}: inst {} needs {need:#x} of v{}, claimed {:#x}",
            inst.as_u32(),
            value.as_u32(),
            of(value)
        );
    };
    for block in function.layout.iter_block() {
        for inst in function.layout.iter_inst(block) {
            let args = function.dfg.inst(inst).collect_values();
            let results = function.dfg.inst_results(inst);
            if let Some(phi) = function.dfg.cast_phi(inst) {
                for &(incoming, _) in phi.args() {
                    needs(inst, incoming, of(results[0]));
                }
            } else if function.dfg.branch_info(inst).is_some()
                || function.dfg.inst(inst).kind() == InstClassKind::Opaque
                || !function.dfg.can_drop_if_unused(inst)
            {
                let mstore8 = function.dfg.downcast::<&EvmMstore8>(inst).is_some();
                for (index, &arg) in args.iter().enumerate() {
                    // Operand 1 of `mstore8` is the value.
                    let byte = mstore8 && index == 1;
                    needs(inst, arg, if byte { U256::from(255) } else { U256::MAX });
                }
            } else {
                for (result_index, &result) in results.iter().enumerate() {
                    let demand = of(result);
                    if demand.is_zero() {
                        continue;
                    }
                    for (index, &arg) in args.iter().enumerate() {
                        let need = if result_index == 0 {
                            operand_demand(function, inst, index, demand)
                        } else {
                            U256::MAX
                        };
                        needs(inst, arg, need);
                    }
                }
            }
        }
    }
}

/// The parameters of a function's text, as its header writes them.
fn func_params(text: &str) -> Vec<&str> {
    let header = text.lines().next().unwrap();
    let args = header.split_once('%').unwrap().1.split_once('(').unwrap().1;
    let args = args.split(')').next().unwrap();
    if args.is_empty() {
        Vec::new()
    } else {
        args.split(", ").collect()
    }
}

/// The arguments of the instruction line `line` if it calls `callee`.
fn call_args<'a>(line: &'a str, callee: &str) -> Option<Vec<&'a str>> {
    let rhs = line.split_once(" = ").map_or(line, |(_, rhs)| rhs);
    let mut parts = rhs.strip_suffix(';')?.strip_prefix("call %")?.split(' ');
    (parts.next()? == callee).then(|| parts.collect())
}

/// Checks the `StepKind::ConstCallArgs` contract (`StepFacts::const_args`)
/// of `step` against its input, `current`, the section's functions by name,
/// and the section's `roots`: one private, unaddressed callee that is not a
/// root has facts; every call to it in the input passes each listed
/// immediate, or in the callee the parameter itself, with at least one
/// immediate per index; and the output is exactly the input with those
/// parameters substituted and removed and those arguments removed, listing
/// the callee and every caller and nothing else.
fn check_const_call_args_step(
    current: &BTreeMap<&str, &FuncSnap>,
    step: &MachineStep,
    roots: &[String],
) {
    let names: Vec<_> = step
        .funcs
        .iter()
        .map(|func| func.out.func.as_str())
        .collect();
    assert!(
        names.iter().collect::<BTreeSet<_>>().len() == names.len(),
        "a ConstCallArgs step lists a function twice"
    );
    let mut specialized = step
        .funcs
        .iter()
        .filter(|func| !func.facts.const_args.is_empty());
    let callee_step = specialized
        .next()
        .expect("a ConstCallArgs step has a callee with const_args");
    assert!(
        specialized.next().is_none(),
        "a ConstCallArgs step specializes one callee"
    );
    let callee = callee_step.out.func.as_str();
    for func in &step.funcs {
        let facts = StepFacts {
            const_args: func.facts.const_args.clone(),
            ..Default::default()
        };
        assert_eq!(
            func.facts, facts,
            "{}: facts other than const_args",
            func.out.func
        );
    }

    let in_callee = current[callee];
    let header = in_callee.text.lines().next().unwrap();
    let (attrs, _) = header.split_once(&format!(" %{callee}(")).unwrap();
    assert!(
        attrs.split(' ').any(|word| word == "private"),
        "{callee}: specialized but not private"
    );
    assert!(
        !roots.iter().any(|root| root == callee),
        "{callee}: specialized but a root of the section"
    );
    let address_refs = [
        format!("get_function_ptr %{callee};"),
        format!("sym_addr %{callee};"),
    ];
    for (name, snap) in current {
        for (_, lines) in block_lines(&snap.text) {
            for line in lines {
                assert!(
                    !address_refs
                        .iter()
                        .any(|addr| line.ends_with(addr.as_str())),
                    "{name}: takes the address of {callee}: `{line}`"
                );
            }
        }
    }

    let in_params = func_params(&in_callee.text);
    let param_names: Vec<&str> = in_params
        .iter()
        .map(|param| param.rsplit(' ').next().unwrap().split('.').next().unwrap())
        .collect();
    let mut removed = BTreeMap::new();
    for &(idx, imm) in &callee_step.facts.const_args {
        let idx = idx as usize;
        assert!(
            idx < in_params.len(),
            "{callee}: const_args index {idx} out of range for {} params",
            in_params.len()
        );
        assert!(
            removed.keys().next_back().is_none_or(|&prev| prev < idx),
            "{callee}: const_args indices must be strictly increasing"
        );
        // The text names an integer type as the lowercase name of its `Type`.
        let ty = in_params[idx].rsplit_once('.').unwrap().1;
        let imm_ty = format!("{:?}", imm.ty()).to_lowercase();
        assert_eq!(
            imm_ty, ty,
            "{callee}: the immediate at {idx} is of type {imm_ty}, not the parameter's {ty}"
        );
        removed.insert(idx, format!("{imm}.{ty}"));
    }
    let substitutes: BTreeMap<&str, &str> = removed
        .iter()
        .map(|(&idx, imm)| (param_names[idx], imm.as_str()))
        .collect();

    let kept_params: Vec<_> = in_params
        .iter()
        .enumerate()
        .filter(|(idx, _)| !removed.contains_key(idx))
        .map(|(_, &param)| param)
        .collect();
    let expected_header = header.replacen(&in_params.join(", "), &kept_params.join(", "), 1);
    assert_eq!(
        callee_step.out.text.lines().next().unwrap(),
        expected_header,
        "{callee}: the output header is not the input header without the removed parameters"
    );

    let out: BTreeMap<&str, &FuncSnap> = step
        .funcs
        .iter()
        .map(|func| (func.out.func.as_str(), &func.out))
        .collect();
    let mut witnessed: BTreeSet<usize> = BTreeSet::new();
    // Replay the step on every function of the input: substitute the
    // immediates for the removed parameters in the callee, and drop the
    // removed arguments of every call to it.
    for (&name, &input) in current {
        let mut changed = name == callee;
        let expected: Vec<(u32, Vec<String>)> = block_lines(&input.text)
            .into_iter()
            .map(|(block, lines)| {
                let lines = lines
                    .into_iter()
                    .map(|orig| {
                        let line: String = if name == callee {
                            orig.split_inclusive([' ', ',', ';', '(', ')'])
                                .map(|piece| {
                                    let token = piece.trim_end_matches([' ', ',', ';', '(', ')']);
                                    substitutes.get(token).map_or(piece.to_string(), |imm| {
                                        format!("{imm}{}", &piece[token.len()..])
                                    })
                                })
                                .collect()
                        } else {
                            orig.to_string()
                        };
                        let Some(orig_args) = call_args(orig, callee) else {
                            return line;
                        };
                        assert_eq!(
                            orig_args.len(),
                            in_params.len(),
                            "{name}: a call to {callee} has the wrong arity"
                        );
                        for (&idx, imm) in &removed {
                            let actual = orig_args[idx];
                            if name == callee && actual == param_names[idx] {
                                continue;
                            }
                            assert_eq!(
                                actual, imm,
                                "{name}: a call to {callee} passes `{actual}`, not `{imm}`, at {idx}"
                            );
                            witnessed.insert(idx);
                        }
                        changed = true;
                        let kept: String = call_args(&line, callee)
                            .unwrap()
                            .iter()
                            .enumerate()
                            .filter(|(idx, _)| !removed.contains_key(idx))
                            .map(|(_, arg)| format!(" {arg}"))
                            .collect();
                        let head = &line[..line.find("call %").unwrap()];
                        format!("{head}call %{callee}{kept};")
                    })
                    .collect();
                (block, lines)
            })
            .collect();
        let Some(output) = out.get(name) else {
            assert!(
                !changed,
                "{name}: calls {callee} but is missing from the step"
            );
            continue;
        };
        assert!(
            changed,
            "{name}: listed in the step for {callee} without calling it"
        );
        if name != callee {
            assert_eq!(
                output.text.lines().next(),
                input.text.lines().next(),
                "{name}: the header changed"
            );
        }
        let actual: Vec<(u32, Vec<String>)> = block_lines(&output.text)
            .into_iter()
            .map(|(block, lines)| (block, lines.into_iter().map(str::to_string).collect()))
            .collect();
        assert_eq!(
            actual, expected,
            "{name}: the step output is not the replay"
        );
        assert_eq!(
            output.insts, input.insts,
            "{name}: the instructions changed"
        );
    }
    assert!(
        out.keys().all(|name| current.contains_key(name)),
        "the step lists a function outside the section"
    );
    for idx in removed.keys() {
        assert!(
            witnessed.contains(idx),
            "{callee}: no call passes the immediate at {idx}"
        );
    }
}

/// Composing `lowered` with the steps gives the functions of `machine_ir`,
/// every snapshot passes `check_snap`, the facts of each step pass
/// `check_facts`, and the passes that read function behavior list it for
/// every function of the section.
fn check_steps(lowering: &SectionLowering) {
    let steps = &lowering.machine_steps;
    assert_eq!(
        steps
            .passes
            .iter()
            .any(|pass| pass.kind == MachinePassKind::ConstCallArgs),
        steps.profile != LateCleanupProfile::Off,
        "ConstCallArgs runs unless the profile is Off"
    );
    let mut current: BTreeMap<_, _> = steps
        .lowered
        .iter()
        .map(|snap| (snap.func.as_str(), snap))
        .collect();
    let order: BTreeMap<_, _> = steps
        .lowered
        .iter()
        .enumerate()
        .map(|(idx, snap)| (snap.func.as_str(), idx))
        .collect();
    let mut defs: BTreeMap<_, BTreeMap<_, _>> = BTreeMap::new();
    for snap in &steps.lowered {
        check_snap(snap, defs.entry(snap.func.as_str()).or_default());
    }
    let machine = func_texts(&lowering.machine_ir);
    for pass in &steps.passes {
        let reads_behavior = matches!(
            pass.kind,
            MachinePassKind::CfgCleanup
                | MachinePassKind::ScalarCanonicalize
                | MachinePassKind::Sccp
                | MachinePassKind::Gvn
                | MachinePassKind::Adce
        );
        assert_eq!(
            pass.func_behavior.is_some(),
            reads_behavior,
            "{:?}",
            pass.kind
        );
        if let Some(summaries) = &pass.func_behavior {
            let listed: BTreeSet<_> = summaries
                .iter()
                .map(|summary| summary.func.as_str())
                .collect();
            assert!(current.keys().all(|name| listed.contains(name)));
            assert!(
                summaries
                    .iter()
                    .all(|summary| !(summary.noreturn && summary.will_return))
            );
        }
        for step in &pass.steps {
            assert!(!step.funcs.is_empty(), "{:?}: an empty step", pass.kind);
            assert_eq!(
                pass.kind == MachinePassKind::ConstCallArgs,
                step.kind == StepKind::ConstCallArgs,
                "{:?} has a {:?} step",
                pass.kind,
                step.kind
            );
            assert!(
                step.funcs
                    .windows(2)
                    .all(|pair| order[pair[0].out.func.as_str()] < order[pair[1].out.func.as_str()]),
                "{:?}: a step lists its functions out of section order",
                step.kind
            );
            if step.kind == StepKind::ConstCallArgs {
                check_const_call_args_step(&current, step, &lowering.roots);
            } else {
                for func in &step.funcs {
                    assert!(
                        func.facts.const_args.is_empty(),
                        "{}: a {:?} step has const_args",
                        func.out.func,
                        step.kind
                    );
                }
            }
            for func in &step.funcs {
                let name = func.out.func.as_str();
                let input = current.get_mut(name).expect("a function of the section");
                assert_eq!(
                    func.out.func_ref, input.func_ref,
                    "{name}: the step changes its func_ref"
                );
                // A step that only renumbers instructions is a change too.
                assert_ne!(
                    **input, func.out,
                    "{name}: {:?} lists it unchanged",
                    step.kind
                );
                check_facts(
                    input,
                    &func.out,
                    &func.facts,
                    &lowering.machine_ir,
                    &machine[name],
                );
                *input = &func.out;
                check_snap(&func.out, defs.get_mut(name).unwrap());
            }
        }
    }
    assert_eq!(
        current.keys().collect::<Vec<_>>(),
        machine.keys().collect::<Vec<_>>()
    );
    for (name, snap) in current {
        assert_eq!(snap.text, machine[name], "{name}: the composed steps");
    }
}

/// The entry, then the includes, of section `section` of object `object` of
/// `source`, by name, as its directives list them.
fn directive_roots(source: &str, object: &str, section: &str) -> Vec<String> {
    let module = parse_module(source).unwrap().module;
    let section = module.objects[object]
        .sections
        .iter()
        .find(|candidate| candidate.name.0 == section)
        .unwrap();
    let entry = section
        .directives
        .iter()
        .filter_map(|directive| match directive {
            Directive::Entry(func) => Some(*func),
            _ => None,
        });
    let mut includes = Vec::new();
    for directive in &section.directives {
        if let Directive::Include(func) = directive
            && !includes.contains(func)
        {
            includes.push(*func);
        }
    }
    entry
        .chain(includes)
        .map(|func| module.ctx.func_sig(func, |sig| sig.name().to_string()))
        .collect()
}

/// The machine steps of each section of `artifacts`.
fn machine_steps(artifacts: &[ObjectArtifact]) -> Vec<&MachineSteps> {
    artifacts
        .iter()
        .flat_map(|artifact| artifact.sections.values())
        .map(|section| &section.lowering.as_ref().unwrap().machine_steps)
        .collect()
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/test_files/evm", glob: "*.sntn")]
fn machine_steps_compose_to_the_machine_ir(fixture: Fixture<&str>) {
    let source = fixture.content();
    if !source.contains("\nobject ") {
        return;
    }
    let one_thread = ThreadPoolBuilder::new().num_threads(1).build().unwrap();
    for opt in [OptLevel::O0, OptLevel::O1, OptLevel::Os, OptLevel::O2] {
        let Some(plain) = compile(source, opt, false) else {
            assert!(compile(source, opt, true).is_none());
            continue;
        };
        let recorded = compile(source, opt, true).expect("fixture compiles");
        for (plain, recorded) in plain.iter().zip(&recorded) {
            for ((name, plain), (_, section)) in plain.sections.iter().zip(&recorded.sections) {
                assert_eq!(plain.bytes, section.bytes, "{name:?} at {opt:?}");
                let lowering = section.lowering.as_ref().unwrap();
                assert_eq!(
                    lowering.roots,
                    directive_roots(source, &recorded.object.0, &name.0),
                    "{name:?}: the roots are not the entry and includes"
                );
                check_steps(lowering);
            }
        }
        let again = one_thread
            .install(|| compile(source, opt, true))
            .expect("fixture compiles");
        assert_eq!(
            machine_steps(&recorded),
            machine_steps(&again),
            "{opt:?}: the record differs between compilations"
        );
    }
}

/// `check_demanded` on the function `machine_steps_record_demanded_bits_of_dropped_mask`
/// records a demand round of, with the demanded bits of `v0`, `v1` and `v2`.
fn check_masked_byte_store(demanded: [u64; 3]) {
    let parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

func public %f(v0.i256, v1.i256) {
    block0:
        v2.i256 = and v1 255.i256;
        evm_mstore8 v0 v2;
        return;
}
"#,
    )
    .unwrap();
    let func = parsed.module.funcs()[0];
    let demanded = demanded
        .iter()
        .enumerate()
        .map(|(value, &bits)| {
            let bits = if bits == u64::MAX {
                U256::MAX
            } else {
                U256::from(bits)
            };
            (
                parsed.debug.value(func, &format!("v{value}")).unwrap(),
                bits,
            )
        })
        .collect();
    parsed
        .module
        .func_store
        .view(func, |function| check_demanded("f", function, &demanded));
}

#[test]
fn demanded_bits_of_a_masked_byte_store_are_a_post_fixpoint() {
    check_masked_byte_store([u64::MAX, 255, 255]);
}

/// The record omitted the arguments, which read as demanding nothing.
#[test]
#[should_panic(expected = "needs 0xff")]
fn demanded_bits_without_the_arguments_are_not() {
    check_masked_byte_store([0, 0, 255]);
}

/// The `ConstCallArgs` pass of the one section of `source` compiled at `opt`
/// with `policy`, after checking the record of every section and that
/// recording changes no byte.
fn const_call_args_lowering(
    source: &str,
    opt: OptLevel,
    policy: Option<EvmCostPolicy>,
) -> Vec<SectionLowering> {
    let compile = |record| {
        EvmCompile::new(parse_module(source).expect("source parses").module)
            .with_opt_level(opt)
            .with_cost_policy(policy)
            .with_lowering_record(record)
            .compile()
            .expect("compiles")
    };
    let (plain, recorded) = (compile(false), compile(true));
    let mut lowerings = Vec::new();
    for (plain, recorded) in plain.iter().zip(&recorded) {
        for ((name, plain), (_, section)) in plain.sections.iter().zip(&recorded.sections) {
            assert_eq!(plain.bytes, section.bytes, "{name:?}");
            let lowering = section.lowering.clone().unwrap();
            assert_eq!(
                lowering.roots,
                directive_roots(source, &recorded.object.0, &name.0)
            );
            check_steps(&lowering);
            lowerings.push(lowering);
        }
    }
    lowerings
}

fn const_call_args_steps(lowering: &SectionLowering) -> &[MachineStep] {
    &lowering
        .machine_steps
        .passes
        .iter()
        .find(|pass| pass.kind == MachinePassKind::ConstCallArgs)
        .expect("ConstCallArgs runs")
        .steps
}

/// `%leaf` takes the address of an `alloca` of `%entry`, a pointer in the IR
/// and a literal once placement lowers it, and a calldata word. `%other`
/// takes only the word.
const LEAF_SOURCE: &str = r#"
target = "evm-ethereum-osaka"
func inline(never) private %leaf(v0.i256, v1.i256) {
block0:
    v2.i256 = add v0 v1;
    evm_sstore 5.i256 v2;
    return;
}
func inline(never) private %other(v0.i256) {
block0:
    evm_sstore 6.i256 v0;
    return;
}
func public %entry() {
block0:
    v0.*i256 = alloca i256;
    v1.i256 = ptr_to_int v0 i256;
    v2.i256 = evm_calldata_load 0.i256;
    call %leaf v1 v2;
    call %other v2;
    evm_stop;
}
object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;

/// The input of the first `ConstCallArgs` step of `LEAF_SOURCE`, the step,
/// which specializes `%leaf`, and the section's roots, after checking it.
fn leaf_step() -> (Vec<FuncSnap>, MachineStep, Vec<String>) {
    let lowering = const_call_args_lowering(LEAF_SOURCE, OptLevel::O2, None).remove(0);
    let steps = &lowering.machine_steps;
    assert_eq!(steps.passes[0].kind, MachinePassKind::ConstCallArgs);
    let step = steps.passes[0].steps[0].clone();
    let current = steps
        .lowered
        .iter()
        .map(|snap| (snap.func.as_str(), snap))
        .collect();
    check_const_call_args_step(&current, &step, &lowering.roots);
    let leaf = step
        .funcs
        .iter()
        .find(|func| func.out.func == "leaf")
        .unwrap();
    assert_eq!(leaf.facts.const_args.len(), 1);
    assert_eq!(leaf.facts.const_args[0].0, 0);
    (steps.lowered.clone(), step, lowering.roots)
}

fn check_leaf_step(lowered: &[FuncSnap], step: &MachineStep, roots: &[String]) {
    let current = lowered
        .iter()
        .map(|snap| (snap.func.as_str(), snap))
        .collect();
    check_const_call_args_step(&current, step, roots);
}

#[test]
#[should_panic(expected = "leaf: the step output is not the replay")]
fn const_call_args_step_with_another_immediate_is_rejected() {
    let (lowered, mut step, roots) = leaf_step();
    let leaf = step
        .funcs
        .iter_mut()
        .find(|func| func.out.func == "leaf")
        .unwrap();
    let imm = format!("add {}.i256 ", leaf.facts.const_args[0].1);
    assert!(leaf.out.text.contains(&imm), "{}", leaf.out.text);
    leaf.out.text = leaf.out.text.replace(&imm, "add 12345.i256 ");
    check_leaf_step(&lowered, &step, &roots);
}

#[test]
#[should_panic(expected = "entry: calls leaf but is missing from the step")]
fn const_call_args_step_without_a_caller_is_rejected() {
    let (lowered, mut step, roots) = leaf_step();
    step.funcs.retain(|func| func.out.func != "entry");
    check_leaf_step(&lowered, &step, &roots);
}

#[test]
#[should_panic(expected = "other: listed in the step for leaf without calling it")]
fn const_call_args_step_with_an_extra_function_is_rejected() {
    let (lowered, mut step, roots) = leaf_step();
    let other = lowered.iter().find(|snap| snap.func == "other").unwrap();
    step.funcs.push(FuncStep {
        out: other.clone(),
        facts: StepFacts::default(),
    });
    check_leaf_step(&lowered, &step, &roots);
}

#[test]
#[should_panic(expected = "leaf: specialized but a root of the section")]
fn const_call_args_step_of_a_root_is_rejected() {
    let (lowered, step, mut roots) = leaf_step();
    roots.push("leaf".to_string());
    check_leaf_step(&lowered, &step, &roots);
}

/// `%middle` passes its second parameter at both positions of its call to
/// itself, so binding the second exposes the first, which `%leaf` takes.
#[test]
fn const_call_args_steps_check_a_self_call_and_its_callee() {
    let source = r#"
target = "evm-ethereum-osaka"
func inline(never) private %leaf(v0.i256) {
block0:
    v1.i256 = add v0 2.i256;
    evm_sstore 5.i256 v1;
    return;
}
func inline(never) private %middle(v0.i256, v1.i256) {
block0:
    v2.i1 = is_zero v1;
    br v2 block1 block2;
block1:
    call %middle v1 v1;
    return;
block2:
    v3.i1 = is_zero v0;
    br v3 block3 block4;
block3:
    evm_sstore 7.i256 9.i256;
    jump block4;
block4:
    call %leaf v0;
    return;
}
func public %entry() {
block0:
    v0.*i256 = alloca i256;
    v1.i256 = ptr_to_int v0 i256;
    call %middle v1 v1;
    evm_stop;
}
object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;
    let lowering = const_call_args_lowering(source, OptLevel::O2, None).remove(0);
    let callees: Vec<_> = const_call_args_steps(&lowering)
        .iter()
        .map(|step| {
            let callee = step
                .funcs
                .iter()
                .find(|func| !func.facts.const_args.is_empty())
                .unwrap();
            let indices: Vec<_> = callee
                .facts
                .const_args
                .iter()
                .map(|&(idx, _)| idx)
                .collect();
            (callee.out.func.as_str(), indices)
        })
        .collect();
    assert_eq!(
        callees,
        [("middle", vec![1]), ("middle", vec![0]), ("leaf", vec![0])]
    );
    let machine = func_texts(&lowering.machine_ir);
    for func in ["middle", "leaf"] {
        assert!(func_params(&machine[func]).is_empty(), "{}", machine[func]);
    }
}

/// The same self call, with no other callee: the second visit binds the
/// first parameter.
#[test]
fn const_call_args_steps_check_a_second_visit() {
    let source = r#"
target = "evm-ethereum-osaka"
func inline(never) private %middle(v0.i256, v1.i256) {
block0:
    v2.i1 = is_zero v1;
    br v2 block1 block2;
block1:
    call %middle v1 v1;
    return;
block2:
    v3.i1 = is_zero v0;
    br v3 block3 block4;
block3:
    evm_sstore 7.i256 9.i256;
    jump block4;
block4:
    v4.i256 = add v0 2.i256;
    evm_sstore 5.i256 v4;
    return;
}
func public %entry() {
block0:
    v0.*i256 = alloca i256;
    v1.i256 = ptr_to_int v0 i256;
    call %middle v1 v1;
    evm_stop;
}
object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;
    let lowering = const_call_args_lowering(source, OptLevel::O2, None).remove(0);
    assert_eq!(const_call_args_steps(&lowering).len(), 2);
    let machine = func_texts(&lowering.machine_ir);
    assert!(
        func_params(&machine["middle"]).is_empty(),
        "{}",
        machine["middle"]
    );
}

/// Each section specializes its own copy of `%helper` on the address of the
/// `alloca` it passes, and `%shared`, an include of `init`, only in
/// `runtime`.
#[test]
fn const_call_args_specialize_each_section_on_its_own() {
    let source = r#"
target = "evm-ethereum-osaka"
func inline(never) private %helper(v0.i256, v1.i256) {
block0:
    v2.i256 = add v0 v1;
    evm_sstore 5.i256 v2;
    return;
}
func inline(never) private %shared(v0.i256, v1.i256) {
block0:
    v2.i256 = add v0 v1;
    evm_sstore 6.i256 v2;
    return;
}
func public %init() {
block0:
    v0.*i256 = alloca i256;
    v1.i256 = ptr_to_int v0 i256;
    v2.*i256 = alloca i256;
    v3.i256 = ptr_to_int v2 i256;
    v4.i256 = evm_calldata_load 0.i256;
    call %helper v3 v4;
    call %shared v1 v4;
    evm_stop;
}
func public %runtime() {
block0:
    v0.*i256 = alloca i256;
    v1.i256 = ptr_to_int v0 i256;
    v2.i256 = evm_calldata_load 0.i256;
    call %helper v1 v2;
    call %shared v1 v2;
    evm_stop;
}
object @Contract {
    section init {
        entry %init;
        include %shared;
    }
    section runtime {
        entry %runtime;
    }
}
"#;
    let lowerings = const_call_args_lowering(source, OptLevel::O2, None);
    let [init, runtime] = &lowerings[..] else {
        panic!("two sections");
    };
    assert_eq!(init.roots, ["init", "shared"]);
    let helper_imm = |lowering: &SectionLowering| {
        const_call_args_steps(lowering)
            .iter()
            .flat_map(|step| &step.funcs)
            .find(|func| func.out.func == "helper")
            .map(|func| func.facts.const_args.clone())
            .unwrap()
    };
    let (init_args, runtime_args) = (helper_imm(init), helper_imm(runtime));
    assert_eq!(init_args.len(), 1);
    assert_eq!(runtime_args.len(), 1);
    assert_ne!(init_args, runtime_args);
    let params = |lowering: &SectionLowering, func: &str| {
        func_params(&func_texts(&lowering.machine_ir)[func]).len()
    };
    assert_eq!(params(init, "helper"), 1);
    assert_eq!(params(runtime, "helper"), 1);
    assert_eq!(params(init, "shared"), 2);
    assert_eq!(params(runtime, "shared"), 1);
}

/// The pass runs under the Speed and Size profiles, the latter also when
/// size recovery picks it for a runtime over its limit, and not under Off.
#[test]
fn const_call_args_run_unless_the_profile_is_off() {
    let runs = |opt, policy| {
        let lowering = const_call_args_lowering(LEAF_SOURCE, opt, policy).remove(0);
        let steps = lowering
            .machine_steps
            .passes
            .iter()
            .find(|pass| pass.kind == MachinePassKind::ConstCallArgs)
            .map(|pass| pass.steps.len());
        (lowering.machine_steps.profile, steps)
    };
    assert_eq!(runs(OptLevel::O0, None), (LateCleanupProfile::Off, None));
    assert_eq!(
        runs(OptLevel::O1, None),
        (LateCleanupProfile::Speed, Some(1))
    );
    assert_eq!(
        runs(OptLevel::O2, None),
        (LateCleanupProfile::Speed, Some(1))
    );
    assert_eq!(
        runs(OptLevel::Os, None),
        (LateCleanupProfile::Size, Some(1))
    );
    let recovery = EvmCostPolicy::for_runs(200).with_max_runtime_bytes(Some(1));
    assert_eq!(
        runs(OptLevel::O2, Some(recovery)),
        (LateCleanupProfile::Size, Some(1))
    );
}

/// The checked lowering of `LEAF_SOURCE` at O2.
fn leaf_lowering() -> SectionLowering {
    const_call_args_lowering(LEAF_SOURCE, OptLevel::O2, None).remove(0)
}

#[test]
#[should_panic(expected = "leaf: the immediate at 0 is of type i64, not the parameter's i256")]
fn const_call_args_step_with_an_immediate_of_another_type_is_rejected() {
    let (lowered, mut step, roots) = leaf_step();
    let leaf = step
        .funcs
        .iter_mut()
        .find(|func| func.out.func == "leaf")
        .unwrap();
    let imm = &mut leaf.facts.const_args[0].1;
    // The same number, so only the type tells them apart.
    *imm = Immediate::from_i256(imm.as_i256(), Type::I64);
    check_leaf_step(&lowered, &step, &roots);
}

#[test]
#[should_panic(expected = "the step changes its func_ref")]
fn step_with_another_func_ref_is_rejected() {
    let mut lowering = leaf_lowering();
    let other = lowering
        .machine_steps
        .lowered
        .iter()
        .find(|snap| snap.func == "other")
        .unwrap()
        .func_ref;
    lowering.machine_steps.passes[0].steps[0].funcs[0]
        .out
        .func_ref = other;
    check_steps(&lowering);
}

#[test]
#[should_panic(expected = "ConstCallArgs: a step lists its functions out of section order")]
fn step_out_of_section_order_is_rejected() {
    let mut lowering = leaf_lowering();
    let funcs = &mut lowering.machine_steps.passes[0].steps[0].funcs;
    assert_eq!(funcs.len(), 2);
    funcs.reverse();
    check_steps(&lowering);
}

/// `%pick` branches on whether the address it takes is zero, which folds once
/// `ConstCallArgs` substitutes the literal address.
#[test]
#[should_panic(expected = "has const_args")]
fn const_args_in_another_step_kind_are_rejected() {
    let source = r#"
target = "evm-ethereum-osaka"
func inline(never) private %pick(v0.i256, v1.i256) {
block0:
    v2.i1 = eq v0 0.i256;
    br v2 block1 block2;
block1:
    evm_sstore 1.i256 v1;
    return;
block2:
    evm_sstore 2.i256 v1;
    return;
}
func public %entry() {
block0:
    v0.*i256 = alloca i256;
    v1.i256 = ptr_to_int v0 i256;
    v2.i256 = evm_calldata_load 0.i256;
    call %pick v1 v2;
    evm_stop;
}
object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;
    let mut lowering = const_call_args_lowering(source, OptLevel::O2, None).remove(0);
    let const_args = lowering.machine_steps.passes[0].steps[0]
        .funcs
        .iter()
        .find(|func| func.out.func == "pick")
        .unwrap()
        .facts
        .const_args
        .clone();
    let step = lowering.machine_steps.passes[1..]
        .iter_mut()
        .flat_map(|pass| &mut pass.steps)
        .next()
        .expect("a later step");
    step.funcs[0].facts.const_args = const_args;
    check_steps(&lowering);
}
