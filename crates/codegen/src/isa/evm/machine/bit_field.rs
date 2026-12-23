use sonatina_ir::{
    Function, I256, Immediate, InstId, Type, U256, ValueId,
    inst::{
        arith::{Shl, Shr},
        logic::And,
    },
};

use super::super::immediate::low_mask_bit_width;

// Unsigned fields strictly inside a word can be aligned at the high end,
// then shifted down. Both shift counts fit PUSH1, avoiding the wider mask.
pub(super) fn select_bit_fields(func: &mut Function) -> bool {
    let mut plans = Vec::new();
    for inst in func.layout.iter_all_insts() {
        let Some(and) = func.dfg.downcast::<&And>(inst) else {
            continue;
        };
        let (value, mask) = if let Some(mask) = func.dfg.value_imm(*and.rhs()) {
            (*and.lhs(), mask)
        } else if let Some(mask) = func.dfg.value_imm(*and.lhs()) {
            (*and.rhs(), mask)
        } else {
            continue;
        };
        if let Some(plan) = field(func, inst, value, mask) {
            plans.push((inst, value, plan));
        }
    }

    // These pairs cannot overlap. Keep the original result ids and positions.
    for &(inst, shifted, (producer, x, left, right)) in &plans {
        let left = func
            .dfg
            .make_imm_value(Immediate::from_i256(I256::from(left), Type::I256));
        let right = func
            .dfg
            .make_imm_value(Immediate::from_i256(I256::from(right), Type::I256));
        func.dfg.replace_inst(
            producer,
            Box::new(Shl::new_unchecked(func.inst_set(), left, x)),
        );
        func.dfg.replace_inst(
            inst,
            Box::new(Shr::new_unchecked(func.inst_set(), right, shifted)),
        );
    }
    !plans.is_empty()
}

fn field(
    func: &Function,
    inst: InstId,
    shifted: ValueId,
    mask: Immediate,
) -> Option<(InstId, ValueId, usize, usize)> {
    if func.dfg.value_ty(shifted) != Type::I256 || func.dfg.users_num(shifted) != 1 {
        return None;
    }
    let producer = func.dfg.value_inst(shifted)?;
    let shr = func.dfg.downcast::<&Shr>(producer)?;
    if func.layout.inst_block(producer) != func.layout.inst_block(inst) {
        return None;
    }
    let width = low_mask_bit_width(mask.as_i256().to_u256())? as usize;
    let count = func.dfg.value_imm(*shr.bits())?.as_i256().to_u256();
    let right = 256 - width;
    if width <= 8 || count.is_zero() || count >= U256::from(right) {
        return None;
    }
    Some((producer, *shr.value(), right - count.as_usize(), right))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isa::evm::machine::verify::verify_machine_function;
    use sonatina_parser::parse_module;

    #[test]
    fn extracts_only_interior_low_masks_with_one_use() {
        let input = "v1.i256 = shr 236.i256 v0;\n    v2.i256 = and v1 1023.i256;\n    return v2;";
        for (body, expected) in [
            (input.to_owned(), Some((10, 246))),
            (
                input.replace("v1 1023.i256", "1023.i256 v1"),
                Some((10, 246)),
            ),
            (input.replace("1023", "511"), Some((11, 247))),
            (input.replace("236", "245"), Some((1, 246))),
            (input.replace("236", "1"), Some((245, 246))),
            (input.replace("1023", "255"), None),
            (input.replace("1023", "1021"), None),
            (input.replace("1023", "0"), None),
            (input.replace("236", "0"), None),
            (input.replace("236", "246"), None),
            (input.replace("236", "247"), None),
            (input.replace("236", "256"), None),
            (input.replace("236", "-1"), None),
            (input.replace("236.i256", "v0"), None),
            (input.replace("1023.i256", "v0"), None),
            (input.replace("shr", "sar"), None),
            (
                input.replace("v2.i256 =", "jump block1;\nblock1:\n    v2.i256 ="),
                None,
            ),
            (
                input.replace("return v2", "v3.i256 = or v1 v2;\n    return v3"),
                None,
            ),
        ] {
            let text = format!(
                "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0x400\nfunc public %entry(v0.i256) -> i256 {{\nblock0:\n    {body}\n}}"
            );
            let parsed = parse_module(&text).unwrap();
            let f = parsed.debug.func_order[0];
            parsed.module.func_store.modify(f, |func| {
                assert_eq!(select_bit_fields(func), expected.is_some(), "{body}");
                if let Some((left, right)) = expected {
                    let mut insts = func.layout.iter_all_insts();
                    let a = insts.next().unwrap();
                    let b = insts.next().unwrap();
                    let shl = func.dfg.downcast::<&Shl>(a).unwrap();
                    let shr = func.dfg.downcast::<&Shr>(b).unwrap();
                    for (bits, n) in [(*shl.bits(), left), (*shr.bits(), right)] {
                        assert_eq!(
                            func.dfg.value_imm(bits).unwrap().as_i256(),
                            I256::from(n as usize),
                            "{body}"
                        );
                    }
                    assert_eq!(func.dfg.value_inst(*shr.value()), Some(a));
                }
                assert!(!select_bit_fields(func));
                verify_machine_function(f, func).unwrap();
            });
        }
    }
}
