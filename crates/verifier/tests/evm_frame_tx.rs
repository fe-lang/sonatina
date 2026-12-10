use sonatina_parser::parse_module;
use sonatina_verifier::{VerificationLevel, VerificationReport, VerifierConfig, verify_module};

const RESULT_INSTS: &[(&str, &str)] = &[
    ("evm_tx_param", "8.i256"),
    ("evm_frame_data_load", "0.i256 1.i256"),
    ("evm_frame_param", "0.i256 4.i256"),
    ("evm_has_claim", "1.i256 2.i256 3.i256"),
];

fn verify_full(source: &str) -> VerificationReport {
    let parsed = parse_module(source).unwrap();
    verify_module(
        &parsed.module,
        &VerifierConfig::for_level(VerificationLevel::Full),
    )
}

fn function(body: &str) -> String {
    // The verifier checks types independently of fork availability, which codegen checks.
    format!("target = \"evm-ethereum-osaka\"\nfunc public %entry() {{\nblock0:\n{body}\n}}")
}

#[test]
fn frame_transaction_instructions_accept_word_operands() {
    for &(inst, operands) in RESULT_INSTS {
        let body = format!("v0.i256 = {inst} {operands};\n evm_stop;");
        let report = verify_full(&function(&body));
        assert!(report.is_ok(), "rejected: {body}\n{report}");
    }
    for body in [
        "evm_frame_data_copy 0.i256 0.i256 32.i256 1.i256;\n evm_stop;",
        "evm_approve 0.i256 0.i256 2.i256;",
    ] {
        let report = verify_full(&function(body));
        assert!(report.is_ok(), "rejected: {body}\n{report}");
    }
}

#[test]
fn results_are_words_or_pointers_not_aggregates() {
    for &(inst, operands) in RESULT_INSTS {
        for (ty, ok) in [("i256", true), ("i8", true), ("[i8; 2]", false)] {
            let body = format!("v0.{ty} = {inst} {operands};\n evm_stop;");
            let report = verify_full(&function(&body));
            assert_eq!(report.is_ok(), ok, "{inst} -> {ty}\n{report}");
        }
    }
}

#[test]
fn operands_must_be_integral_or_pointer() {
    for body in [
        "v0.i256 = evm_tx_param zero.[i8; 2];\n evm_stop;",
        "evm_approve 0.i256 0.i256 zero.[i8; 2];",
    ] {
        let report = verify_full(&function(body));
        assert!(!report.is_ok(), "accepted: {body}");
    }
}

#[test]
fn set_self_delegate_is_a_no_result_terminator() {
    let ok = verify_full(&function("evm_set_self_delegate 1.i256;"));
    assert!(ok.is_ok(), "rejected valid terminator:\n{ok}");

    for body in [
        "v0.i256 = evm_set_self_delegate 1.i256;",
        "v0.i256 = evm_set_self_delegate 1.i256;\n evm_stop;",
        "evm_set_self_delegate 1.i256;\n evm_stop;",
        "evm_set_self_delegate zero.[i8; 2];",
    ] {
        let report = verify_full(&function(body));
        assert!(!report.is_ok(), "accepted invalid form: {body}");
    }
}
