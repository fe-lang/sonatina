use sonatina_ir::{
    Function, InstId, InstSetExt,
    inst::evm::machine_inst_set::EvmMachineInstKind,
    isa::{Isa, evm::EvmMachine},
};

/// For a reused destination, compute the address before hashing. This leaves
/// [hash, address, ...] on the stack, so DUP2 MSTORE preserves the address
/// for its next use. Constant hash operands add no live ranges to the move.
pub(super) fn schedule_hash_stores(func: &mut Function) -> bool {
    let isa = EvmMachine::new(func.ctx().triple);
    let mut moves = Vec::new();
    for inst in func.layout.iter_all_insts() {
        let EvmMachineInstKind::EvmMstore(store) = isa.inst_set().resolve_inst(func.dfg.inst(inst))
        else {
            continue;
        };
        let value = *store.value();
        let addr = *store.addr();
        let Some(hash) = func.dfg.value_inst(value) else {
            continue;
        };
        let EvmMachineInstKind::EvmKeccak256(k) = isa.inst_set().resolve_inst(func.dfg.inst(hash))
        else {
            continue;
        };
        if !func.dfg.value_is_imm(*k.addr())
            || !func.dfg.value_is_imm(*k.len())
            || func.dfg.users_num(value) != 1
            || func.dfg.users_num(addr) < 2
            || func.layout.prev_inst_of(inst) != func.dfg.value_inst(addr)
            || !can_sink_hash(func, hash, inst)
        {
            continue;
        }
        moves.push((hash, inst));
    }
    // Eligible moves are disjoint because neither hashes nor stores can be crossed.
    for &(hash, inst) in &moves {
        func.layout.remove_inst(hash);
        func.layout.insert_inst_before(hash, inst);
    }
    !moves.is_empty()
}

/// Stay in this block. The store is the hash's only user, so no intervening
/// instruction depends on its result. Use `can_speculate` to exclude calls,
/// since even a pure callee may use the scratch memory being hashed.
fn can_sink_hash(func: &Function, hash: InstId, store: InstId) -> bool {
    const MAX_GAP: usize = 8;
    let mut cursor = store;
    for _ in 0..=MAX_GAP {
        let Some(prev) = func.layout.prev_inst_of(cursor) else {
            return false;
        };
        if prev == hash {
            return true;
        }
        if !func.dfg.can_speculate(prev) {
            return false;
        }
        cursor = prev;
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isa::evm::machine::verify::verify_machine_function;
    use sonatina_parser::parse_module;

    #[test]
    fn schedule_hash_before_store_only_across_independent_arithmetic() {
        let body = "v1.i256 = evm_keccak256 0.i256 64.i256;
                    v2.i256 = and v0 1.i256;
                    v3.i256 = mul v2 20.i256;
                    v4.i256 = add v3 42.i256;
                    evm_mstore v4 v1;
                    return v4;";
        // The address calculation itself contributes three instructions.
        let gap = |extra: usize| {
            let padding = (5..5 + extra)
                .map(|i| format!("v{i}.i256 = add v0 {i}.i256;\n"))
                .collect::<String>();
            body.replace("v2.i256", &format!("{padding}v2.i256"))
        };
        for (body, expected) in [
            (body.to_owned(), true),
            (gap(5), true),
            (gap(6), false),
            (
                body.replace("v2.i256", "v5.i256 = call %id v0;\nv2.i256"),
                false,
            ),
            (
                body.replace("evm_mstore", "v5.i256 = add v0 1.i256;\nevm_mstore"),
                false,
            ),
            (body.replace("return v4", "return v0"), false),
            (
                body.replace("return v4", "v5.i256 = add v4 v1;\nreturn v5"),
                false,
            ),
            (body.replace("and v0", "and v1"), false),
            (
                body.replace("v2.i256", "v5.i256 = evm_gas;\nv2.i256"),
                false,
            ),
            (
                body.replace("v2.i256", "v5.i256 = evm_mload 0.i256;\nv2.i256"),
                false,
            ),
            (body.replace("0.i256 64.i256", "v0 64.i256"), false),
            (body.replace("64.i256", "v0"), false),
            (
                body.replace("v2.i256", "evm_mstore 0.i256 v0;\nv2.i256"),
                false,
            ),
            (
                body.replace("v2.i256", "v5.i256 = evm_msize;\nv2.i256"),
                false,
            ),
            (
                body.replace("v2.i256", "jump block1;\nblock1:\nv2.i256"),
                false,
            ),
        ] {
            let src = format!(
                r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x400
func public %entry(v0.i256) -> i256 {{
block0:
    {body}
}}
func private %id(v0.i256) -> i256 {{
block0:
    return v0;
}}
"#
            );
            let parsed = parse_module(&src).unwrap();
            let f = parsed.debug.func_order[0];
            let module = parsed.module;
            module.func_store.modify(f, |func| {
                let before: Vec<_> = func.layout.iter_all_insts().collect();
                assert_eq!(schedule_hash_stores(func), expected, "{body}");
                let mut order = before;
                if expected {
                    let store = order.len() - 2;
                    order[..store].rotate_left(1);
                }
                assert_eq!(func.layout.iter_all_insts().collect::<Vec<_>>(), order);
                assert!(!schedule_hash_stores(func));
                verify_machine_function(f, func).unwrap();
            });
        }
    }
}
