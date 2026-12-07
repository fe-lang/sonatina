use sonatina_parser::parse_module;
use sonatina_verifier::{VerificationLevel, VerifierConfig, verify_module};

fn verifies(source: &str) -> bool {
    let parsed = parse_module(source).unwrap();
    verify_module(
        &parsed.module,
        &VerifierConfig::for_level(VerificationLevel::Full),
    )
    .is_ok()
}

fn function(body: &str) -> String {
    format!("target = \"evm-ethereum-osaka\"\nfunc public %entry() {{\nblock0:\n{body}\n}}")
}

#[test]
fn frame_transaction_instructions_accept_word_operands() {
    for body in [
        "v0.i256 = evm_tx_param 8.i256;\n evm_stop;",
        "v0.i256 = evm_frame_data_load 0.i256 1.i256;\n evm_stop;",
        "evm_frame_data_copy 0.i256 0.i256 32.i256 1.i256;\n evm_stop;",
        "v0.i256 = evm_frame_param 0.i256 4.i256;\n evm_stop;",
        "v0.i256 = evm_has_claim 1.i256 2.i256 3.i256;\n evm_stop;",
        "evm_approve 0.i256 0.i256 2.i256;",
    ] {
        assert!(verifies(&function(body)), "rejected: {body}");
    }
}

#[test]
fn results_are_words_or_pointers_not_aggregates() {
    for (inst, operands) in [
        ("evm_tx_param", "8.i256"),
        ("evm_frame_data_load", "0.i256 1.i256"),
        ("evm_frame_param", "0.i256 4.i256"),
        ("evm_has_claim", "1.i256 2.i256 3.i256"),
    ] {
        for (ty, ok) in [("i256", true), ("i8", true), ("[i8; 2]", false)] {
            let body = format!("v0.{ty} = {inst} {operands};\n evm_stop;");
            assert_eq!(verifies(&function(&body)), ok, "{inst} -> {ty}");
        }
    }
}

#[test]
fn operands_must_be_integral_or_pointer() {
    for body in [
        "v0.i256 = evm_tx_param zero.[i8; 2];\n evm_stop;",
        "evm_approve 0.i256 0.i256 zero.[i8; 2];",
    ] {
        assert!(!verifies(&function(body)), "accepted: {body}");
    }
}
