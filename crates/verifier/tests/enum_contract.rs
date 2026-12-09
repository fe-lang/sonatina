//! Executable specification for the enum verifier replacement.
//!
//! Concrete executions independently check rejection and required acceptance at
//! both semantic verification levels. Exploration exhaustion is not a proof.
#[path = "support/enum_contract.rs"]
mod contract;

use std::panic;

use contract::{concrete, execute};
use sonatina_parser::parse_module;
use sonatina_verifier::{VerificationLevel, VerifierConfig, verify_module};

const CASES: &[(&str, &str, usize)] = &[
    (
        "direct-unwritten-scalar",
        include_str!("fixtures/enum_contract/direct-unwritten-scalar.sntn"),
        1,
    ),
    (
        "phi-unwritten-scalar",
        include_str!("fixtures/enum_contract/phi-unwritten-scalar.sntn"),
        1,
    ),
    (
        "direct-inactive-scalar",
        include_str!("fixtures/enum_contract/direct-inactive-scalar.sntn"),
        1,
    ),
    (
        "phi-inactive-scalar",
        include_str!("fixtures/enum_contract/phi-inactive-scalar.sntn"),
        1,
    ),
    (
        "direct-inactive-payload",
        include_str!("fixtures/enum_contract/direct-inactive-payload.sntn"),
        1,
    ),
    (
        "descendant-inactive-payload",
        include_str!("fixtures/enum_contract/descendant-inactive-payload.sntn"),
        1,
    ),
    (
        "fresh-vs-input",
        include_str!("fixtures/enum_contract/fresh-vs-input.sntn"),
        0,
    ),
    (
        "fresh-no-input-write",
        include_str!("fixtures/enum_contract/fresh-no-input-write.sntn"),
        0,
    ),
    (
        "recovered-alias",
        include_str!("fixtures/enum_contract/recovered-alias.sntn"),
        1,
    ),
    (
        "private-container",
        include_str!("fixtures/enum_contract/private-container.sntn"),
        0,
    ),
    (
        "private-container-no-raw-write",
        include_str!("fixtures/enum_contract/private-container-no-raw-write.sntn"),
        0,
    ),
    (
        "exposed-container",
        include_str!("fixtures/enum_contract/exposed-container.sntn"),
        1,
    ),
    (
        "nested-same-tag",
        include_str!("fixtures/enum_contract/nested-same-tag.sntn"),
        0,
    ),
    (
        "nested-no-tag-write",
        include_str!("fixtures/enum_contract/nested-no-tag-write.sntn"),
        0,
    ),
    (
        "nested-payloadless-tag",
        include_str!("fixtures/enum_contract/nested-payloadless-tag.sntn"),
        0,
    ),
    (
        "nested-different-payload-tag",
        include_str!("fixtures/enum_contract/nested-different-payload-tag.sntn"),
        1,
    ),
    (
        "cross-variant-write",
        include_str!("fixtures/enum_contract/cross-variant-write.sntn"),
        1,
    ),
    (
        "cross-variant-write-retag",
        include_str!("fixtures/enum_contract/cross-variant-write-retag.sntn"),
        1,
    ),
    (
        "nested-cross-variant-tag-write",
        include_str!("fixtures/enum_contract/nested-cross-variant-tag-write.sntn"),
        1,
    ),
    (
        "same-variant-other-field",
        include_str!("fixtures/enum_contract/same-variant-other-field.sntn"),
        0,
    ),
];

#[test]
fn concrete_calls_have_independent_read_witnesses() {
    for (source, invalid) in [
        (
            include_str!("fixtures/enum_contract/call-returned-raw-alias.sntn"),
            1,
        ),
        (
            include_str!("fixtures/enum_contract/call-derived-holder.sntn"),
            1,
        ),
        (
            include_str!("fixtures/enum_contract/call-derived-return.sntn"),
            1,
        ),
        (
            include_str!("fixtures/enum_contract/private-unrelated-call.sntn"),
            0,
        ),
    ] {
        let run = concrete::execute(source, 128);
        assert_eq!(run.invalid_reads(), invalid, "{run:?}");
        assert_eq!(run.exhausted, 0);
        assert!(run.returned > 0);
    }
}

#[test]
fn calls_replace_reference_array_summaries_and_existing_cells() {
    let source = r#"
target = "evm-ethereum-osaka"
type @R = { i256 };
func private %replace(v0.objref<[objref<@R>; 2]>, v1.objref<@R>) {
block0:
 v2.objref<objref<@R>> = obj.index v0 0.i8;
 obj.store v2 v1;
 return;
}
func private %entry() -> i256 {
block0:
 v0.objref<@R> = obj.alloc @R;
 v1.objref<i256> = obj.proj v0 0.i8;
 obj.store v1 17.i256;
 v2.objref<[objref<@R>; 2]> = obj.alloc [objref<@R>; 2];
 v3.objref<objref<@R>> = obj.index v2 0.i8;
 obj.store v3 v0;
 v4.objref<objref<@R>> = obj.index v2 1.i8;
 obj.store v4 v0;
 call %replace v2 v0;
 v5.objref<objref<@R>> = obj.index v2 0.i8;
 v6.objref<@R> = obj.load v5;
 v7.objref<i256> = obj.proj v6 0.i8;
 v8.i256 = obj.load v7;
 return v8;
}
"#;
    for with_enum in [false, true] {
        let source = if with_enum {
            source
                .replace("type @R", "type @E = enum { #Some(i256) };\ntype @R")
                .replace(
                    "func private %entry() -> i256 {\nblock0:",
                    "func private %entry() -> i256 {\nblock0:\n v20.objref<@E> = obj.alloc @E;\n enum.write_variant v20 #Some (31.i256);",
                )
        } else {
            source.to_owned()
        };
        let run = execute(&source, 128);
        assert_eq!(run.invalid_reads(), 0);
        assert_eq!(run.returned, 1);
    }
}

#[test]
fn calls_preserve_private_objects_and_reference_cells() {
    let source = include_str!("fixtures/enum_contract/private-unrelated-call.sntn");
    for holder in [false, true] {
        let source = if holder {
            source
                .replace("func private %noise", "type @Holder = { objref<i256> };\nfunc private %noise")
                .replace(
                    " v2.i256 = call %noise",
                    " v40.objref<@Holder> = obj.alloc @Holder;\n v4.objref<objref<i256>> = obj.proj v40 0.i8;\n obj.store v4 v1;\n v2.i256 = call %noise",
                )
                .replace(" v3.i256 = obj.load v1;", " v5.objref<i256> = obj.load v4;\n v3.i256 = obj.load v5;")
        } else {
            source.to_owned()
        };
        let run = execute(&source, 128);
        assert_eq!(run.invalid_reads(), 0);
        assert_eq!(run.returned, 1);
    }
}

/// An entry that reads the payload of its argument `v0` after `effect`. `v9`
/// is a second enum argument, `v7` raw memory, `v8` a local holder of an enum
/// reference and `v6` a local raw slot for one.
fn noalias_entry(noalias: bool, effect: &str) -> String {
    let noalias = if noalias { "noalias " } else { "" };
    format!(
        r#"
target = "evm-ethereum-osaka"
type @E = enum {{ #None, #Some(i256) }};
type @Holder = {{ objref<@E> }};
func private %noise(v100.i256) -> i256 {{
block0:
 return v100;
}}
func private %consume(v100.objref<@E>) {{
block0:
 return;
}}
func private %retag(v100.objref<@E>) {{
block0:
 enum.set_tag v100 #None;
 return;
}}
func private %retag_held(v100.objref<@Holder>) {{
block0:
 v101.objref<objref<@E>> = obj.proj v100 0.i8;
 v102.objref<@E> = obj.load v101;
 enum.set_tag v102 #None;
 return;
}}
func private %stash(v100.objref<@E>, v101.*objref<@E>) {{
block0:
 mstore v101 v100 objref<@E>;
 return;
}}
func private %retag_stashed(v100.*objref<@E>) {{
block0:
 v101.objref<@E> = mload v100 objref<@E>;
 enum.set_tag v101 #None;
 return;
}}
func private %entry({noalias}v0.objref<@E>, v9.objref<@E>, v7.*i256) -> i256 {{
block0:
 v8.objref<@Holder> = obj.alloc @Holder;
 v5.objref<objref<@E>> = obj.proj v8 0.i8;
 v6.*objref<@E> = alloca objref<@E>;
 v1.objref<@E> = enum.assert_variant_ref v0 #Some;
 v2.objref<i256> = enum.proj v0 #Some 0.i8;
 {effect}
 v3.i256 = obj.load v2;
 return v3;
}}
"#
    )
}

// Until it is published, a `noalias` argument's object is reached only through
// the function's own references, so calls, raw writes and writes through other
// arguments leave its variant active.
#[test]
fn unpublished_noalias_arguments_keep_their_guards() {
    for effect in [
        "v4.i256 = call %noise 3.i256;",
        "call %retag v9;",
        "enum.set_tag v9 #None;",
        "mstore v7 0.i256 i256;",
        "obj.store v5 v9;\n call %retag_held v8;",
        "call %stash v9 v6;\n call %retag_stashed v6;",
    ] {
        let run = execute(&noalias_entry(true, effect), 256);
        assert_eq!(run.invalid_reads(), 0, "{effect}");
        assert!(run.returned > 0, "{effect}");
        // An argument without the mark may be the object those effects write.
        assert_eq!(
            errors(&noalias_entry(false, effect)),
            ["an ancestor enum variant is not proven active"],
            "{effect}"
        );
    }
}

// Publishing a `noalias` argument, or a reference to it, lets later effects
// reach it: by passing it to a call, storing it into a published holder or
// raw memory, or materializing it.
#[test]
fn published_noalias_arguments_lose_their_guards() {
    for effect in [
        "call %retag v0;",
        "call %retag v1;",
        "obj.store v5 v0;\n call %retag_held v8;",
        "call %stash v1 v6;\n call %retag_stashed v6;",
    ] {
        let run = execute(&noalias_entry(true, effect), 256);
        assert!(run.invalid_reads() > 0, "{effect}");
    }
    let incoming_holder = noalias_entry(
        true,
        "v11.objref<objref<@E>> = obj.proj v10 0.i8;\n obj.store v11 v0;\n v4.i256 = call %noise 3.i256;",
    )
    .replace("v7.*i256)", "v7.*i256, v10.objref<@Holder>)");
    for source in [
        noalias_entry(true, "call %consume v0;\n v4.i256 = call %noise 3.i256;"),
        noalias_entry(
            true,
            "v4.*@E = obj.materialize.stack v0;\n mstore v7 0.i256 i256;",
        ),
        incoming_holder,
    ] {
        assert_eq!(
            errors(&source),
            ["an ancestor enum variant is not proven active"],
            "{source}"
        );
    }
}

/// An entry that holds `v2`, a view of its local enum `v0`'s payload, through
/// `effect`. `v8` is a local holder of `v0` and `v7` raw memory.
fn nocapture_entry(nocapture: bool, effect: &str) -> String {
    let nocapture = if nocapture { "nocapture " } else { "" };
    format!(
        r#"
target = "evm-ethereum-osaka"
type @E = enum {{ #None, #Some(i256) }};
type @Holder = {{ objref<@E> }};
func private %peek({nocapture}v100.objref<@E>) {{
block0:
 return;
}}
func private %peek_held({nocapture}v100.objref<@Holder>) {{
block0:
 return;
}}
func private %retag({nocapture}v100.objref<@E>) {{
block0:
 enum.set_tag v100 #None;
 return;
}}
func private %keep(v100.objref<@E>) {{
block0:
 return;
}}
func private %entry(v7.*i256) -> i256 {{
block0:
 v0.objref<@E> = obj.alloc @E;
 enum.write_variant v0 #Some (17.i256);
 v8.objref<@Holder> = obj.alloc @Holder;
 v5.objref<objref<@E>> = obj.proj v8 0.i8;
 obj.store v5 v0;
 v2.objref<i256> = enum.proj v0 #Some 0.i8;
 {effect}
 v3.i256 = obj.load v2;
 return v3;
}}
"#
    )
}

// A call lends a `nocapture` argument, and the objects it reaches: they are
// exposed during the call, so it can change them, but not after it. Once the
// caller proves the variant again, a later raw write cannot reach the object.
#[test]
fn nocapture_arguments_are_exposed_only_during_the_call() {
    let reassert = "v1.objref<@E> = enum.assert_variant_ref v0 #Some;\n mstore v7 0.i256 i256;";
    for (effect, lent) in [
        (format!("call %peek v0;\n {reassert}"), true),
        (format!("call %peek_held v8;\n {reassert}"), true),
        // An exposed holder cannot come to hold the lent object.
        (
            format!(
                "v10.objref<@Holder> = obj.alloc @Holder;\n v11.*@Holder = obj.materialize.stack v10;\n call %peek v0;\n {reassert}"
            ),
            true,
        ),
        ("call %retag v0;".to_owned(), false),
        (
            format!("v9.*@E = obj.materialize.stack v0;\n call %peek v0;\n {reassert}"),
            false,
        ),
        (
            format!("call %peek v0;\n call %keep v0;\n {reassert}"),
            false,
        ),
    ] {
        let run = execute(&nocapture_entry(true, &effect), 256);
        assert_eq!(run.invalid_reads() == 0, lent, "{effect}");
        assert!(run.returned > 0, "{effect}");
        // Without the mark, the call publishes the object for good.
        let run = execute(&nocapture_entry(false, &effect), 256);
        assert!(run.invalid_reads() > 0, "{effect}");
    }
}

#[test]
fn call_eligibility_includes_unresolved_enum_reference_arguments() {
    // The only enum-typed value in the caller is the argument, loaded from an
    // unwritten cell: an unresolved reference, not an undefined one.
    let source = r#"
target = "evm-ethereum-osaka"
type @E = enum { #Some(i256) };
type @UnknownHolder = { objref<@E> };
func private %derive(v0.objref<@E>) -> objref<i256> {
block0:
 v1.objref<i256> = enum.proj v0 #Some 0.i8;
 return v1;
}
func private %entry() -> i256 {
block0:
 v20.objref<@UnknownHolder> = obj.alloc @UnknownHolder;
 v21.objref<objref<@E>> = obj.proj v20 0.i8;
 v22.objref<@E> = obj.load v21;
 v0.objref<i256> = call %derive v22;
 v1.i256 = obj.load v0;
 return v1;
}
"#;
    let parsed = parse_module(source).unwrap();
    for level in [VerificationLevel::Standard, VerificationLevel::Full] {
        let report = verify_module(&parsed.module, &VerifierConfig::for_level(level));
        let errors: Vec<_> = report
            .errors()
            .map(|error| error.message.as_str())
            .collect();
        assert_eq!(errors, ["unknown local reference provenance"], "{report}");
    }
}

#[test]
fn call_returned_reference_arrays_keep_unrelated_objects_private() {
    for publication in ["", "call %consume v10;\n"] {
        let source = include_str!("fixtures/enum_contract/private-unrelated-call.sntn")
        .replace(
            "func private %entry",
            r#"func private %consume(v100.[objref<i256>; 2]) {
block0:
 return;
}
func private %references() -> [objref<i256>; 2] {
block0:
 v0.objref<i256> = obj.alloc i256;
 obj.store v0 31.i256;
 v2.[objref<i256>; 2] = agg.make [objref<i256>; 2] v0 v0;
 return v2;
}
func private %entry"#,
        )
        .replace(
            " v2.i256 = call %noise",
            &format!(" v10.[objref<i256>; 2] = call %references;\n {publication} v2.i256 = call %noise"),
        );
        let run = execute(&source, 128);
        assert_eq!(run.invalid_reads(), 0);
        assert_eq!(run.returned, 1);
    }
}

#[test]
fn call_returned_objects_are_externally_reachable() {
    let source =
        include_str!("fixtures/enum_contract/call-returned-raw-alias.sntn").replace("\r\n", "\n");
    // include_str! retains checkout line endings; exercise both forms on every host.
    for source in [source.clone(), source.replace('\n', "\r\n")] {
        for write in [
            "",
            "mstore v100 0.i256 i256;",
            "v9.*i256 = alloca i256;\n mstore v9 0.i256 i256;",
        ] {
            for observed in [false, true] {
                let mut source = source.replace("mstore v100 0.i256 i256;", write);
                if observed {
                    source = source
                    .replace(" v2.objref<i256> = enum.proj v0 #Some 0.i8;", " v2.enumtag(@E) = enum.get_tag v1;")
                    .replace(" v3.i256 = obj.load v2;", " br_table v2 block2 (1.enumtag(@E) block1);\nblock1:\n v4.objref<i256> = enum.proj v0 #Some 0.i8;\n v3.i256 = obj.load v4;")
                    .replace(" return v3;", " return v3;\nblock2:\n return 0.i256;");
                }
                let run = execute(&source, 128);
                assert_eq!(
                    run.invalid_reads(),
                    usize::from(write.starts_with("mstore"))
                );
                assert!(run.returned > 0);
            }
        }
    }
}

#[test]
fn calls_derive_payload_aliases_without_caller_projections() {
    for source in [
        include_str!("fixtures/enum_contract/call-derived-holder.sntn"),
        include_str!("fixtures/enum_contract/call-derived-return.sntn"),
    ] {
        for before in [
            "",
            "v40.enumtag(@E) = enum.get_tag v0;",
            "v40.objref<i256> = enum.proj v0 #Some 0.i8;",
        ] {
            for initialize in [false, true] {
                let source = source
                    .replace(
                        " call %change v0 v1;",
                        &format!(" {before}\n call %change v0 v1;"),
                    )
                    .replace(
                        " v1.objref<i256> = call %derive v0;",
                        &format!(" {before}\n v1.objref<i256> = call %derive v0;"),
                    );
                let source = if initialize {
                    source
                        .replace(" v5.objref<i256> = obj.load v2;", " enum.write_variant v0 #Some (31.i256);\n v5.objref<i256> = obj.load v2;")
                        .replace(" v2.i256 = obj.load v1;", " enum.write_variant v0 #Some (31.i256);\n v2.i256 = obj.load v1;")
                } else {
                    source
                };
                let run = execute(&source, 128);
                assert_eq!(run.invalid_reads(), usize::from(!initialize));
                assert_eq!(run.returned, 1);
            }
        }
    }
}

#[test]
fn nested_call_holders_preserve_derived_reference_guards() {
    let source = include_str!("fixtures/enum_contract/call-derived-holder.sntn")
        .replace("func private %change", "type @Outer = { objref<@Holder> };\nfunc private %change")
        .replace("func private %entry", r#"func private %wrap(v100.objref<@E>, v101.objref<@Outer>) {
block0:
 v0.objref<objref<@Holder>> = obj.proj v101 0.i8;
 v1.objref<@Holder> = obj.load v0;
 call %change v100 v1;
 return;
}
func private %entry"#)
        .replace(" call %change v0 v1;", " v7.objref<@Outer> = obj.alloc @Outer;\n v8.objref<objref<@Holder>> = obj.proj v7 0.i8;\n obj.store v8 v1;\n call %wrap v0 v7;");
    for restored in [false, true] {
        let source = if restored {
            source.replace(
                " v5.objref<i256> = obj.load v2;",
                " enum.write_variant v0 #Some (31.i256);\n v5.objref<i256> = obj.load v2;",
            )
        } else {
            source.clone()
        };
        let run = execute(&source, 128);
        assert_eq!(run.invalid_reads(), usize::from(!restored));
        assert_eq!(run.returned, 1);
    }
}

#[test]
fn repeated_calls_rebind_derived_results_without_losing_guards() {
    let source = include_str!("fixtures/enum_contract/call-derived-return.sntn")
        .replace(" v1.objref<i256> = call %derive v0;", " jump block1;\nblock1:\n v3.i8 = phi (0.i8 block0) (v4 block1);\n v1.objref<i256> = call %derive v0;")
        .replace(" return v2;", " v4.i8 = add v3 1.i8;\n v5.i1 = lt v4 2.i8;\n br v5 block1 block2;\nblock2:\n return v2;");
    for restored in [false, true] {
        let source = if restored {
            source.replace(
                " v2.i256 = obj.load v1;",
                " enum.write_variant v0 #Some (31.i256);\n v2.i256 = obj.load v1;",
            )
        } else {
            source.clone()
        };
        let run = execute(&source, 128);
        assert_eq!(run.invalid_reads(), usize::from(!restored));
        assert_eq!(run.exhausted, 0);
        assert_eq!(run.returned, 1);
    }
}

#[test]
fn call_derived_array_subobjects_use_bounded_typed_summaries() {
    let source = r#"
target = "evm-ethereum-osaka"
type @E = enum { #None, #Some(i256) };
func private %derive(v100.objref<[@E; 2]>) -> objref<i256> {
block0:
 v0.objref<@E> = obj.index v100 0.i256;
 v1.objref<i256> = enum.proj v0 #Some 0.i8;
 enum.set_tag v0 #None;
 return v1;
}
func private %entry() -> i256 {
block0:
 v0.objref<[@E; 2]> = obj.alloc [@E; 2];
 v1.objref<@E> = obj.index v0 0.i256;
 enum.write_variant v1 #Some (17.i256);
 v2.objref<i256> = call %derive v0;
 v3.i256 = obj.load v2;
 return v3;
}
"#;
    assert_eq!(execute(source, 128).invalid_reads(), 1);
    let large = source.replace("[@E; 2]", "[@E; 1000000000]");
    let parsed = parse_module(&large).unwrap();
    for level in [VerificationLevel::Standard, VerificationLevel::Full] {
        let report = verify_module(&parsed.module, &VerifierConfig::for_level(level));
        assert!(
            report
                .errors()
                .any(|error| error.message.contains("ancestor enum variant")),
            "{report}"
        );
    }
}

#[test]
fn returned_opaque_holders_publish_later_stored_references() {
    let source = r#"
target = "evm-ethereum-osaka"
type @E = enum { #None, #Some(i256) };
type @Holder = { objref<@E> };
func private %holder() -> objref<@Holder> {
block0:
 v0.objref<@Holder> = obj.alloc @Holder;
 v1.*@Holder = obj.materialize.stack v0;
 return v0;
}
func private %entry(v100.*i256) -> i256 {
block0:
 v0.objref<@Holder> = call %holder;
 v1.objref<objref<@E>> = obj.proj v0 0.i8;
 v2.objref<@E> = obj.alloc @E;
 obj.store v1 v2;
 enum.write_variant v2 #Some (17.i256);
 v3.objref<i256> = enum.proj v2 #Some 0.i8;
 mstore v100 0.i256 i256;
 v4.i256 = obj.load v3;
 return v4;
}
"#;
    assert_eq!(execute(source, 128).invalid_reads(), 1);
    let safe = source.replace("mstore v100 0.i256 i256;", "");
    assert_eq!(execute(&safe, 128).invalid_reads(), 0);
}

#[test]
fn documented_controls_have_concrete_witnesses() {
    for &(name, source, invalid) in CASES {
        let run = execute(source, 128);
        assert_eq!(run.exhausted, 0, "{name}: {run:?}");
        assert!(run.returned > 0, "vacuous fixture {name}: {run:?}");
        assert!(!run.reads.is_empty(), "no covered read in {name}");
        assert_eq!(run.invalid_reads(), invalid, "{name}: {run:?}");
    }
}

#[test]
fn local_carriers_preserve_initialized_and_invalid_read_outcomes() {
    for (carrier, reference) in [
        ("", "v1"),
        (
            "jump block1;\nblock1:\n v2.objref<i256> = phi (v1 block0);",
            "v2",
        ),
        (
            "v2.@Holder = agg.make @Holder v1;\n v3.objref<i256> = extract_value v2 0.i8;",
            "v3",
        ),
        (
            "v2.@Carrier = enum.make @Carrier #Wrap (v1);\n v3.objref<i256> = enum.extract v2 #Wrap 0.i8;",
            "v3",
        ),
        (
            "v2.objref<@Holder> = obj.alloc @Holder;\n v3.objref<objref<i256>> = obj.proj v2 0.i8;\n obj.store v3 v1;\n v4.objref<i256> = obj.load v3;",
            "v4",
        ),
    ] {
        for (initialization, mutation, invalid) in [
            ("enum.set_tag v0 #Some;", "", 1),
            ("enum.write_variant v0 #Some (17.i256);", "", 0),
            (
                "enum.write_variant v0 #Some (17.i256);",
                "enum.set_tag v0 #None;",
                1,
            ),
        ] {
            let source = format!(
                r#"
target = "evm-ethereum-osaka"
type @Choice = enum {{ #None, #Some(i256) }};
type @Holder = {{ objref<i256> }};
type @Carrier = enum {{ #Wrap(objref<i256>) }};
func private %entry() -> i256 {{
block0:
 v0.objref<@Choice> = obj.alloc @Choice;
 {initialization}
 v1.objref<i256> = enum.proj v0 #Some 0.i8;
 {carrier}
 {mutation}
 v10.i256 = obj.load {reference};
 return v10;
}}
"#
            );
            let run = execute(&source, 128);
            assert_eq!(run.exhausted, 0, "{source}");
            assert_eq!(run.returned, 1, "{source}");
            assert_eq!(run.invalid_reads(), invalid, "{source}\n{run:?}");
        }
    }
}

#[test]
fn assertions_filter_executions_without_initializing_storage() {
    let source = r#"
target = "evm-ethereum-osaka"
type @Choice = enum { #None, #Some(i256) };
func private %entry() -> i256 {
block0:
 v0.objref<@Choice> = obj.alloc @Choice;
 enum.set_tag v0 #Some;
 v1.objref<@Choice> = enum.assert_variant_ref v0 #Some;
 v2.objref<i256> = enum.proj v1 #Some 0.i8;
 v3.i256 = obj.load v2;
 return v3;
}
"#;
    let run = execute(source, 128);
    assert_eq!(run.assumptions_pruned, 1);
    assert_eq!(run.returned, 0);
    assert!(run.reads.is_empty());
    let initialized = source.replace(
        "enum.set_tag v0 #Some;",
        "enum.write_variant v0 #Some (17.i256);",
    );
    let run = execute(&initialized, 128);
    assert_eq!(run.assumptions_pruned, 0);
    assert_eq!(run.returned, 1);
    assert_eq!(run.reads.len(), 1);
    assert_eq!(run.invalid_reads(), 0);
}

#[test]
fn phi_chooses_the_initialized_object_on_each_predecessor() {
    let source = r#"
target = "evm-ethereum-osaka"
type @Choice = enum { #None, #Some(i256) };
func private %entry(v100.i1) -> i256 {
block0:
 br v100 block1 block2;
block1:
 v0.objref<@Choice> = obj.alloc @Choice;
 enum.write_variant v0 #Some (17.i256);
 jump block3;
block2:
 v1.objref<@Choice> = obj.alloc @Choice;
 enum.write_variant v1 #Some (31.i256);
 jump block3;
block3:
 v2.objref<@Choice> = phi (v0 block1) (v1 block2);
 v3.objref<i256> = enum.proj v2 #Some 0.i8;
 v4.i256 = obj.load v3;
 return v4;
}
"#;
    let run = execute(source, 128);
    assert_eq!(run.returned, 2);
    assert_eq!(run.invalid_reads(), 0);
    let missing = source.replace(
        "enum.write_variant v1 #Some (31.i256);",
        "enum.set_tag v1 #Some;",
    );
    let run = execute(&missing, 128);
    assert_eq!(run.returned, 2);
    assert_eq!(run.invalid_reads(), 1);
}

#[test]
fn repeated_allocation_does_not_reinitialize_an_older_instance() {
    let source = r#"
target = "evm-ethereum-osaka"
type @Choice = enum { #None, #Some(i256) };
func private %entry() -> i256 {
block0:
 v0.objref<@Choice> = obj.alloc @Choice;
 enum.write_variant v0 #Some (17.i256);
 jump block1;
block1:
 v1.i8 = phi (0.i8 block0) (v2 block1);
 v3.objref<@Choice> = phi (v0 block0) (v4 block1);
 v4.objref<@Choice> = obj.alloc @Choice;
 enum.write_variant v4 #Some (31.i256);
 v5.objref<i256> = enum.proj v3 #Some 0.i8;
 v6.i256 = obj.load v5;
 enum.set_tag v4 #None;
 v2.i8 = add v1 1.i8;
 v7.i1 = lt v2 2.i8;
 br v7 block1 block2;
block2:
 return v6;
}
"#;
    let run = execute(source, 128);
    assert_eq!(run.exhausted, 0);
    assert_eq!(run.returned, 1);
    assert_eq!(run.max_objects, 3);
    assert_eq!(run.invalid_reads(), 1);
    let preserved = source.replace("enum.set_tag v4 #None;", "enum.set_tag v4 #Some;");
    assert_eq!(execute(&preserved, 128).invalid_reads(), 0);
    assert_eq!(concrete::execute(source, 4).exhausted, 1);
}

#[test]
fn containment_exposure_respects_store_order_and_exact_overwrites() {
    for order in ["before", "after"] {
        for overwrite in ["none", "before", "after"] {
            let expose = "v8.*@Outer = obj.materialize.stack v6;";
            let replace = "obj.store v3 v4;";
            let before = if order == "before" { expose } else { "" };
            let after = if order == "after" { expose } else { "" };
            let replace_before = if overwrite == "before" { replace } else { "" };
            let replace_after = if overwrite == "after" { replace } else { "" };
            let source = format!(
                r#"
target = "evm-ethereum-osaka"
type @Choice = enum {{ #None, #Some(i256) }};
type @Holder = {{ objref<@Choice> }};
type @Outer = {{ objref<@Holder> }};
func private %entry(v100.*i256) -> i256 {{
block0:
 v0.objref<@Choice> = obj.alloc @Choice;
 enum.write_variant v0 #Some (17.i256);
 v1.objref<i256> = enum.proj v0 #Some 0.i8;
 v2.objref<@Holder> = obj.alloc @Holder;
 v3.objref<objref<@Choice>> = obj.proj v2 0.i8;
 v4.objref<@Choice> = obj.alloc @Choice;
 enum.write_variant v4 #Some (31.i256);
 v6.objref<@Outer> = obj.alloc @Outer;
 v7.objref<objref<@Holder>> = obj.proj v6 0.i8;
 obj.store v7 v2;
 {before}
 obj.store v3 v0;
 {replace_before}
 {after}
 {replace_after}
 mstore v100 0.i256 i256;
 v10.i256 = obj.load v1;
 return v10;
}}
"#
            );
            let run = execute(&source, 128);
            assert_eq!(run.exhausted, 0);
            let remains_private = order == "after" && overwrite == "before";
            assert_eq!(
                run.invalid_reads(),
                usize::from(!remains_private),
                "{source}\n{run:?}"
            );
        }
    }
}

#[test]
fn snapshots_copy_values_and_retain_references_to_mutable_objects() {
    for reference in [false, true] {
        let (field_ty, field_value, read) = if reference {
            (
                "objref<i256>",
                "v1",
                "v5.objref<i256> = extract_value v4 0.i8;\n v6.i256 = obj.load v5;",
            )
        } else {
            ("i256", "17.i256", "v6.i256 = extract_value v4 0.i8;")
        };
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
type @Choice = enum {{ #None, #Some(i256) }};
type @Copy = {{ {field_ty} }};
func private %entry() -> i256 {{
block0:
 v0.objref<@Choice> = obj.alloc @Choice;
 enum.write_variant v0 #Some (17.i256);
 v1.objref<i256> = enum.proj v0 #Some 0.i8;
 v2.objref<@Copy> = obj.alloc @Copy;
 v3.@Copy = agg.make @Copy {field_value};
 obj.store v2 v3;
 v4.@Copy = obj.load v2;
 enum.set_tag v0 #None;
 {read}
 return v6;
}}
"#
        );
        let run = execute(&source, 128);
        assert_eq!(run.returned, 1);
        assert_eq!(run.invalid_reads(), usize::from(reference), "{source}");
    }
}

#[test]
fn descendant_reads_require_ancestors_but_not_unrelated_siblings() {
    for array in [false, true] {
        let (payload, projection) = if array {
            (
                "[i256; 2]",
                "v2.objref<i256> = obj.index v1 0.i256;\n v3.objref<i256> = obj.index v1 1.i8;",
            )
        } else {
            (
                "@Pair",
                "v2.objref<i256> = obj.proj v1 0.i256;\n v3.objref<i256> = obj.proj v1 1.i8;",
            )
        };
        for (mutation, invalid) in [("", 1), ("enum.set_tag v0 #None;", 2)] {
            let source = format!(
                r#"
target = "evm-ethereum-osaka"
type @Pair = {{ i256, i256 }};
type @Choice = enum {{ #None, #Some({payload}) }};
func private %entry() -> i256 {{
block0:
 v0.objref<@Choice> = obj.alloc @Choice;
 enum.set_tag v0 #Some;
 v1.objref<{payload}> = enum.proj v0 #Some 0.i8;
 {projection}
 obj.store v2 17.i256;
 {mutation}
 v4.i256 = obj.load v2;
 v5.i256 = obj.load v3;
 return v4;
}}
"#
            );
            let run = execute(&source, 128);
            assert_eq!(run.returned, 1);
            assert_eq!(run.invalid_reads(), invalid, "{source}");
        }
    }
}

#[test]
fn copying_an_unwritten_nested_enum_does_not_initialize_its_payload() {
    let source = include_str!("fixtures/enum_contract/copied-unwritten-nested-enum.sntn");
    for write in ["obj.store v3 v1;", "enum.write_variant v2 #Some (v1);"] {
        for initialized in [false, true] {
            let source = source.replace("obj.store v3 v1;", write);
            let source = if initialized {
                source.replace(
                    "enum.set_tag v0 #Some;",
                    "enum.write_variant v0 #Some (17.i256);",
                )
            } else {
                source
            };
            let run = execute(&source, 128);
            assert_eq!(run.returned, 1);
            assert_eq!(run.exhausted, 0);
            assert_eq!(run.reads.len(), 1);
            assert_eq!(run.invalid_reads(), usize::from(!initialized), "{source}");
        }
    }
}

#[test]
fn a_store_through_a_phi_establishes_the_selected_view() {
    for initialize in [true, false] {
        let write = if initialize {
            "obj.store v4 17.i256;"
        } else {
            ""
        };
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
type @E = enum {{ #None, #Some(i256) }};
func private %entry(v100.i1) -> i256 {{
block0:
 v0.objref<@E> = obj.alloc @E;
 enum.set_tag v0 #Some;
 v1.objref<@E> = obj.alloc @E;
 enum.set_tag v1 #Some;
 br v100 block1 block2;
block1:
 jump block3;
block2:
 jump block3;
block3:
 v2.objref<@E> = phi (v0 block1) (v1 block2);
 v4.objref<i256> = enum.proj v2 #Some 0.i8;
 {write}
 v5.objref<i256> = enum.proj v2 #Some 0.i256;
 v6.i256 = obj.load v5;
 return v6;
}}
"#
        );
        assert_eq!(
            execute(&source, 128).invalid_reads(),
            usize::from(!initialize)
        );
    }
}

#[test]
fn immutable_and_paired_phi_observations_refine_only_the_observed_value() {
    for immutable in [false, true] {
        for predicate in [false, true] {
            if predicate && !immutable {
                continue;
            }
            let (ty, left, right, tag_left, tag_right, tag_ty, branch, read) = if immutable {
                let (tag_left, tag_right, tag_ty, branch) = if predicate {
                    (
                        "v10.i1 = enum.is_variant v0 #Some;",
                        "v11.i1 = enum.is_variant v1 #Some;",
                        "i1",
                        "br v3 block4 block5;",
                    )
                } else {
                    (
                        "v10.enumtag(@E) = enum.tag v0;",
                        "v11.enumtag(@E) = enum.tag v1;",
                        "enumtag(@E)",
                        "br_table v3 block5 (1.enumtag(@E) block4);",
                    )
                };
                (
                    "@E",
                    "v0.@E = enum.make @E #Some (17.i256);",
                    "v1.@E = enum.make @E #None;",
                    tag_left,
                    tag_right,
                    tag_ty,
                    branch,
                    "v5.i256 = enum.extract v2 #Some 0.i8;",
                )
            } else {
                (
                    "objref<@E>",
                    "v0.objref<@E> = obj.alloc @E;\n enum.write_variant v0 #Some (17.i256);",
                    "v1.objref<@E> = obj.alloc @E;\n enum.set_tag v1 #None;",
                    "v10.enumtag(@E) = enum.get_tag v0;",
                    "v11.enumtag(@E) = enum.get_tag v1;",
                    "enumtag(@E)",
                    "br_table v3 block5 (1.enumtag(@E) block4);",
                    "v4.objref<i256> = enum.proj v2 #Some 0.i8;\n v5.i256 = obj.load v4;",
                )
            };
            let source = format!(
                r#"
target = "evm-ethereum-osaka"
type @E = enum {{ #None, #Some(i256) }};
func private %entry(v100.i1) -> i256 {{
block0:
 br v100 block1 block2;
block1:
 {left}
 {tag_left}
 jump block3;
block2:
 {right}
 {tag_right}
 jump block3;
block3:
 v2.{ty} = phi (v0 block1) (v1 block2);
 v3.{tag_ty} = phi (v10 block1) (v11 block2);
 {branch}
block4:
 {read}
 return v5;
block5:
 return 0.i256;
}}
"#
            );
            assert_eq!(execute(&source, 128).invalid_reads(), 0);
        }
    }
}

#[test]
fn loop_index_rebinding_does_not_initialize_another_element() {
    let source = r#"
target = "evm-ethereum-osaka"
type @E = enum { #Some([i256; 2]) };
func private %entry() -> i256 {
block0:
 v0.objref<@E> = obj.alloc @E;
 enum.set_tag v0 #Some;
 v1.objref<[i256; 2]> = enum.proj v0 #Some 0.i8;
 jump block1;
block1:
 v2.i8 = phi (0.i8 block0) (v3 block2);
 v4.objref<i256> = obj.index v1 v2;
 v5.i1 = lt v2 1.i8;
 br v5 block2 block3;
block2:
 obj.store v4 17.i256;
 v3.i8 = add v2 1.i8;
 jump block1;
block3:
 v6.i256 = obj.load v4;
 return v6;
}
"#;
    let computed_index = source.replace(
        "v4.objref<i256> = obj.index v1 v2;",
        "v10.i8 = add v2 0.i8;\n v4.objref<i256> = obj.index v1 v10;",
    );
    for source in [source, &computed_index] {
        assert_eq!(execute(source, 128).invalid_reads(), 1);
        let initialized = source.replace(
            "v6.i256 = obj.load v4;",
            "obj.store v4 31.i256;\n v6.i256 = obj.load v4;",
        );
        assert_eq!(execute(&initialized, 128).invalid_reads(), 0);
        for (source, invalid) in [(source, true), (initialized.as_str(), false)] {
            let parsed = parse_module(source).unwrap();
            for func in parsed.module.funcs() {
                parsed
                    .module
                    .func_store
                    .modify(func, |body| body.dfg.clear_users());
            }
            // Standard verifies enum semantics without requiring cached user
            // metadata. Index retirement must still use the actual operands.
            let report = verify_module(
                &parsed.module,
                &VerifierConfig::for_level(VerificationLevel::Standard),
            );
            assert_eq!(report.has_errors(), invalid, "{report}");
        }
    }
}

#[test]
fn inactive_reference_cells_survive_conditional_joins_and_exposure() {
    for retain in [true, false] {
        let write = if retain {
            "enum.write_variant v2 #Hold (v0);"
        } else {
            ""
        };
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
type @E = enum {{ #None, #Some(i256) }};
type @Holder = enum {{ #None, #Hold(objref<@E>) }};
func private %entry(v100.i1, v101.*i256) -> i256 {{
block0:
 v0.objref<@E> = obj.alloc @E;
 enum.write_variant v0 #Some (17.i256);
 v1.objref<i256> = enum.proj v0 #Some 0.i8;
 v2.objref<@Holder> = obj.alloc @Holder;
 enum.set_tag v2 #None;
 br v100 block1 block2;
block1:
 {write}
 enum.set_tag v2 #None;
 jump block3;
block2:
 jump block3;
block3:
 v3.*@Holder = obj.materialize.stack v2;
 mstore v101 0.i256 i256;
 v4.i256 = obj.load v1;
 return v4;
}}
"#
        );
        assert_eq!(execute(&source, 128).invalid_reads(), usize::from(retain));
    }
}

#[test]
fn repeated_allocations_preserve_the_older_instances_exposure() {
    let source = r#"
target = "evm-ethereum-osaka"
type @E = enum { #None, #Some(i256) };
func private %entry(v100.*i256) -> i256 {
block0:
 v0.objref<@E> = obj.alloc @E;
 enum.write_variant v0 #Some (17.i256);
 jump block1;
block1:
 v1.i8 = phi (0.i8 block0) (v2 block1);
 v3.objref<@E> = phi (v0 block0) (v4 block1);
 v4.objref<@E> = obj.alloc @E;
 enum.write_variant v4 #Some (31.i256);
 v8.*@E = obj.materialize.stack v4;
 v2.i8 = add v1 1.i8;
 v7.i1 = lt v2 2.i8;
 br v7 block1 block2;
block2:
 mstore v100 0.i256 i256;
 v5.objref<i256> = enum.proj v3 #Some 0.i8;
 v6.i256 = obj.load v5;
 return v6;
}
"#;
    assert_eq!(execute(source, 128).invalid_reads(), 1);
    let private = source.replace("v8.*@E = obj.materialize.stack v4;", "");
    assert_eq!(execute(&private, 128).invalid_reads(), 0);
}

#[test]
fn opaque_results_retain_local_guards() {
    for mutate in [false, true] {
        let mutation = if mutate { "enum.set_tag v0 #None;" } else { "" };
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
type @E = enum {{ #None, #Some(i256) }};
func private %identity(v100.objref<i256>) -> objref<i256> {{
block0:
 return v100;
}}
func private %entry() -> i256 {{
block0:
 v0.objref<@E> = obj.alloc @E;
 enum.write_variant v0 #Some (17.i256);
 v1.objref<i256> = enum.proj v0 #Some 0.i8;
 v2.objref<i256> = call %identity v1;
 v3.objref<@E> = enum.assert_variant_ref v0 #Some;
 {mutation}
 v4.i256 = obj.load v2;
 return v4;
}}
"#
        );
        let parsed = parse_module(&source).unwrap();
        for level in [VerificationLevel::Standard, VerificationLevel::Full] {
            let report = verify_module(&parsed.module, &VerifierConfig::for_level(level));
            // The call may return a different object, but its possible local
            // alias must still carry the guard of v1 after the parent retag.
            assert_eq!(report.has_errors(), mutate, "{source}\n{report}");
        }
    }
}

#[test]
fn imported_aggregate_references_predate_fresh_allocations() {
    let source = r#"
target = "evm-ethereum-osaka"
type @E = enum { #None, #Some(i256) };
type @Input = { objref<@E>, objref<@E> };
func private %entry(v100.@Input) -> i256 {
block0:
 v0.objref<@E> = obj.alloc @E;
 enum.write_variant v0 #Some (17.i256);
 v1.objref<@E> = extract_value v100 0.i8;
 enum.set_tag v1 #None;
 v2.objref<i256> = enum.proj v0 #Some 0.i8;
 v3.i256 = obj.load v2;
 return v3;
}
"#;
    for level in [VerificationLevel::Standard, VerificationLevel::Full] {
        let parsed = parse_module(source).unwrap();
        let report = verify_module(&parsed.module, &VerifierConfig::for_level(level));
        assert!(report.is_ok(), "{report}");
        let aliases = source.replace(
            "v0.objref<@E> = obj.alloc @E;",
            "v0.objref<@E> = extract_value v100 1.i8;",
        );
        let parsed = parse_module(&aliases).unwrap();
        let report = verify_module(&parsed.module, &VerifierConfig::for_level(level));
        assert!(report.has_errors(), "incoming fields can alias: {report}");
    }
}

#[test]
fn malformed_ssa_is_rejected_before_enum_dataflow_at_both_levels() {
    let source = r#"
target = "evm-ethereum-osaka"
type @E = enum { #None, #Some(i256) };
func private %entry() -> i256 {
block0:
 enum.write_variant v0 #Some (17.i256);
 v1.objref<i256> = enum.proj v0 #Some 0.i8;
 v0.objref<@E> = obj.alloc @E;
 v2.i256 = obj.load v1;
 return v2;
}
"#;
    for level in [VerificationLevel::Standard, VerificationLevel::Full] {
        let parsed = parse_module(source).unwrap();
        let report = verify_module(&parsed.module, &VerifierConfig::for_level(level));
        assert!(
            report
                .errors()
                .any(|diagnostic| diagnostic.code.as_str() == "IR0500"),
            "{report}"
        );
    }
}

#[test]
fn scalar_interface_loads_can_initialize_enum_fields() {
    let source = r#"
target = "evm-ethereum-osaka"
type @E = enum { #None, #Some(i256) };
func private %entry(v100.objref<i256>) -> i256 {
block0:
 v0.i256 = obj.load v100;
 v1.objref<@E> = obj.alloc @E;
 enum.write_variant v1 #Some (v0);
 v2.objref<i256> = enum.proj v1 #Some 0.i8;
 v3.i256 = obj.load v2;
 return v3;
}
"#;
    assert_eq!(execute(source, 128).invalid_reads(), 0);
}

#[test]
fn call_modified_reference_cells_preserve_possible_enum_obligations() {
    for guarded in [false, true] {
        let setup = if guarded {
            "v0.objref<@E> = obj.alloc @E;\n enum.write_variant v0 #Some (17.i256);\n v1.objref<i256> = enum.proj v0 #Some 0.i8;"
        } else {
            "v0.objref<@Pair> = obj.alloc @Pair;\n v1.objref<i256> = obj.proj v0 0.i8;\n obj.store v1 17.i256;"
        };
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
type @E = enum {{ #None, #Some(i256) }};
type @Pair = {{ i256 }};
type @Holder = {{ objref<i256> }};
func private %change(v100.objref<@Holder>, v101.objref<i256>) {{
block0:
 v0.objref<objref<i256>> = obj.proj v100 0.i8;
 obj.store v0 v101;
 return;
}}
func private %entry() -> i256 {{
block0:
 {setup}
 v2.objref<@Holder> = obj.alloc @Holder;
 v3.objref<objref<i256>> = obj.proj v2 0.i8;
 obj.store v3 v1;
 call %change v2 v1;
 v4.objref<i256> = obj.load v3;
 v5.i256 = obj.load v4;
 return v5;
}}
"#
        );
        for level in [VerificationLevel::Standard, VerificationLevel::Full] {
            let parsed = parse_module(&source).unwrap();
            let report = verify_module(&parsed.module, &VerifierConfig::for_level(level));
            // Calls invalidate mutable guarantees; the guarded candidate needs
            // a new caller-side proof even if this particular callee is benign.
            assert_eq!(report.has_errors(), guarded, "{source}\n{report}");
        }
    }
}

#[test]
fn projections_preceding_a_phi_target_write_observe_its_postcondition() {
    for write in [
        "enum.write_variant v2 #Some (31.i256);",
        "enum.set_tag v2 #Some;\n obj.store v3 31.i256;",
    ] {
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
type @E = enum {{ #None, #Some(i256) }};
func private %entry(v100.i1) -> i256 {{
block0:
 v0.objref<@E> = obj.alloc @E;
 enum.set_tag v0 #None;
 v1.objref<@E> = obj.alloc @E;
 enum.set_tag v1 #None;
 br v100 block1 block2;
block1:
 jump block3;
block2:
 jump block3;
block3:
 v2.objref<@E> = phi (v0 block1) (v1 block2);
 v3.objref<i256> = enum.proj v2 #Some 0.i8;
 {write}
 v4.i256 = obj.load v3;
 return v4;
}}
"#
        );
        assert_eq!(execute(&source, 128).invalid_reads(), 0);
    }
}

#[test]
fn simultaneous_object_and_payload_phis_keep_their_relationship() {
    for retag in [false, true] {
        let mutation = if retag { "enum.set_tag v4 #None;" } else { "" };
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
type @E = enum {{ #None, #Some(i256) }};
func private %entry() -> i256 {{
block0:
 v0.objref<@E> = obj.alloc @E;
 enum.set_tag v0 #None;
 v1.objref<@E> = obj.alloc @E;
 enum.set_tag v1 #None;
 v2.objref<i256> = enum.proj v0 #Some 0.i8;
 v3.objref<i256> = enum.proj v1 #Some 0.i8;
 jump block1;
block1:
 v4.objref<@E> = phi (v0 block0) (v1 block2);
 v5.objref<i256> = phi (v2 block0) (v3 block2);
 v6.i8 = phi (0.i8 block0) (v7 block2);
 enum.write_variant v4 #Some (31.i256);
 {mutation}
 v8.i256 = obj.load v5;
 v7.i8 = add v6 1.i8;
 v9.i1 = lt v7 2.i8;
 br v9 block2 block3;
block2:
 jump block1;
block3:
 return v8;
}}
"#
        );
        assert_eq!(execute(&source, 128).invalid_reads(), usize::from(retag));
    }
}

#[test]
fn calls_do_not_reclassify_unresolved_local_references_as_imports() {
    let source = r#"
target = "evm-ethereum-osaka"
type @E = enum { #None, #Some(i256) };
type @UnknownHolder = { objref<i256> };
func private %identity(v100.objref<i256>) -> objref<i256> {
block0:
 return v100;
}
func private %entry() -> i256 {
block0:
 v0.objref<@E> = obj.alloc @E;
 enum.set_tag v0 #Some;
 v1.objref<i256> = enum.proj v0 #Some 0.i8;
 v20.objref<@UnknownHolder> = obj.alloc @UnknownHolder;
 v21.objref<objref<i256>> = obj.proj v20 0.i8;
 v22.objref<i256> = obj.load v21;
 v2.objref<i256> = call %identity v22;
 v3.objref<@E> = enum.assert_variant_ref v0 #Some;
 v4.i256 = obj.load v2;
 return v4;
}
"#;
    for level in [VerificationLevel::Standard, VerificationLevel::Full] {
        let parsed = parse_module(source).unwrap();
        let report = verify_module(&parsed.module, &VerifierConfig::for_level(level));
        let errors: Vec<_> = report
            .errors()
            .map(|diagnostic| diagnostic.message.as_str())
            .collect();
        assert_eq!(errors, ["unknown local reference provenance"], "{report}");
        let known = source.replace("call %identity v22", "call %identity v1");
        let parsed = parse_module(&known).unwrap();
        let report = verify_module(&parsed.module, &VerifierConfig::for_level(level));
        assert!(report.is_ok(), "{report}");
    }
}

// A reference loaded from an unwritten cell is unresolved, and a phi with a
// defined reference keeps it so: a read through the phi is rejected, as one
// through the loaded reference alone is.
#[test]
fn phis_keep_loaded_unwritten_references_unresolved() {
    let source = r#"
target = "evm-ethereum-osaka"
type @E = enum { #None, #Some(i256) };
type @UnknownHolder = { objref<i256> };
func private %entry(v100.i1) -> i256 {
block0:
 v0.objref<@E> = obj.alloc @E;
 enum.write_variant v0 #Some (17.i256);
 br v100 block1 block2;
block1:
 v20.objref<@UnknownHolder> = obj.alloc @UnknownHolder;
 v21.objref<objref<i256>> = obj.proj v20 0.i8;
 v22.objref<i256> = obj.load v21;
 jump block3;
block2:
 v1.objref<i256> = obj.alloc i256;
 obj.store v1 5.i256;
 jump block3;
block3:
 v2.objref<i256> = phi (v22 block1) (v1 block2);
 v3.i256 = obj.load v2;
 return v3;
}
"#;
    assert_eq!(errors(source), ["unknown local reference provenance"]);
}

// A holder cell that one path stores and the other never writes may still be
// unwritten after the merge, whichever path reaches it first. The reference
// loaded from it is unresolved, by a scalar load or by `extract_value` of the
// loaded holder.
#[test]
fn loads_of_possibly_unwritten_cells_stay_unresolved() {
    for source in [
        include_str!("fixtures/enum_contract/unwritten-holder-load-left.sntn"),
        include_str!("fixtures/enum_contract/unwritten-holder-load-right.sntn"),
    ] {
        let extracted = source.replace(
            " v2.objref<i256> = obj.load v11;",
            " v12.@Holder = obj.load v1;\n v2.objref<i256> = extract_value v12 0.i8;",
        );
        assert_ne!(extracted, source);
        for source in [source, &extracted] {
            assert!(uses_unwritten_reference(source), "{source}");
            assert_eq!(
                errors(source),
                ["unknown local reference provenance"],
                "{source}"
            );
        }
    }
}

// A holder published on one path only, and then a call that is passed
// nothing. On the other path the call cannot reach the holder, so its cell
// may still be unwritten, whichever path reaches the call first.
#[test]
fn calls_leave_holders_published_on_some_paths_unwritten() {
    for source in [
        include_str!("fixtures/enum_contract/partly-exposed-holder-call-left.sntn"),
        include_str!("fixtures/enum_contract/partly-exposed-holder-call-right.sntn"),
    ] {
        assert!(uses_unwritten_reference(source), "{source}");
        assert_eq!(
            errors(source),
            ["unknown local reference provenance"],
            "{source}"
        );
    }
}

/// Loads the reference in holder `v0` and dereferences it into `v3`.
const READ_HOLDER: &str = " v1.objref<objref<i256>> = obj.proj v0 0.i8;
 v2.objref<i256> = obj.load v1;
 v3.i256 = obj.load v2;";

/// An entry that runs `body`, which returns `v3`, after allocating an enum.
/// `%init` and `%init_lent` store a fresh reference into the holder they are
/// passed, `%ro_lent` only takes it `readonly`, and `%ro_init` stores into
/// the holder it is passed second.
fn initializer_entry(body: &str) -> String {
    format!(
        r#"
target = "evm-ethereum-osaka"
type @E = enum {{ #A, #B(i256) }};
type @Holder = {{ objref<i256> }};
type @Outer = {{ i256, @Holder }};
func private %init(v100.objref<@Holder>) {{
block0:
 v101.objref<i256> = obj.alloc i256;
 obj.store v101 7.i256;
 v102.objref<objref<i256>> = obj.proj v100 0.i8;
 obj.store v102 v101;
 return;
}}
func private %init_lent(nocapture v100.objref<@Holder>) {{
block0:
 v101.objref<i256> = obj.alloc i256;
 obj.store v101 7.i256;
 v102.objref<objref<i256>> = obj.proj v100 0.i8;
 obj.store v102 v101;
 return;
}}
func private %ro_lent(nocapture readonly v100.objref<@Holder>) {{
block0:
 return;
}}
func private %ro_init(readonly v100.objref<@Holder>, v101.objref<@Holder>) {{
block0:
 v102.objref<i256> = obj.alloc i256;
 obj.store v102 7.i256;
 v103.objref<objref<i256>> = obj.proj v101 0.i8;
 obj.store v103 v102;
 return;
}}
func private %entry(v100.i1) -> i256 {{
block0:
 v10.objref<@E> = obj.alloc @E;
 enum.write_variant v10 #B 5.i256;
{body}
 return v3;
}}
"#
    )
}

// The design trusts a callee to write the objects it is passed, so an
// unwritten holder or field can be passed to an initializing helper: directly,
// lent, as a field read through its outer object, and through a phi of two
// fresh holders.
#[test]
fn callees_write_the_objects_they_are_passed() {
    for body in [
        format!(" v0.objref<@Holder> = obj.alloc @Holder;\n call %init v0;\n{READ_HOLDER}"),
        format!(" v0.objref<@Holder> = obj.alloc @Holder;\n call %init_lent v0;\n{READ_HOLDER}"),
        // The field projected before the call.
        " v0.objref<@Holder> = obj.alloc @Holder;
 v1.objref<objref<i256>> = obj.proj v0 0.i8;
 call %init v0;
 v2.objref<i256> = obj.load v1;
 v3.i256 = obj.load v2;"
            .to_owned(),
        " v0.objref<@Outer> = obj.alloc @Outer;
 v4.objref<@Holder> = obj.proj v0 1.i8;
 call %init v4;
 v1.objref<objref<i256>> = obj.proj v0 1.i8 0.i8;
 v2.objref<i256> = obj.load v1;
 v3.i256 = obj.load v2;"
            .to_owned(),
        format!(
            " br v100 block1 block2;
block1:
 v5.objref<@Holder> = obj.alloc @Holder;
 jump block3;
block2:
 v6.objref<@Holder> = obj.alloc @Holder;
 jump block3;
block3:
 v0.objref<@Holder> = phi (v5 block1) (v6 block2);
 call %init v0;
{READ_HOLDER}"
        ),
    ] {
        let source = initializer_entry(&body);
        assert_eq!(execute(&source, 128).returned, 2, "{source}");
    }
}

// A call passed one of two holders on each path writes neither for certain:
// the holder read directly may be the one it was not passed. Read through the
// phi, it is the one passed.
#[test]
fn callees_write_only_the_holder_they_are_passed_on_each_path() {
    let body = |holder: &str| {
        format!(
            " v5.objref<@Holder> = obj.alloc @Holder;
 v6.objref<@Holder> = obj.alloc @Holder;
 br v100 block1 block2;
block1:
 jump block3;
block2:
 jump block3;
block3:
 v0.objref<@Holder> = phi (v5 block1) (v6 block2);
 call %init v0;
 v1.objref<objref<i256>> = obj.proj {holder} 0.i8;
 v2.objref<i256> = obj.load v1;
 v3.i256 = obj.load v2;"
        )
    };
    assert_eq!(execute(&initializer_entry(&body("v0")), 128).returned, 2);
    let direct = initializer_entry(&body("v5"));
    assert!(uses_unwritten_reference(&direct));
    assert_eq!(errors(&direct), ["unknown local reference provenance"]);
}

// A callee writes nothing through a `readonly` argument, so a fresh holder
// passed only as one stays unwritten, lent or not. Passed as another,
// writable argument too, it is written through that one.
#[test]
fn callees_do_not_write_readonly_arguments() {
    for source in [
        include_str!("fixtures/enum_contract/readonly-argument-call.sntn").to_owned(),
        initializer_entry(&format!(
            " v0.objref<@Holder> = obj.alloc @Holder;\n call %ro_lent v0;\n{READ_HOLDER}"
        )),
    ] {
        assert!(uses_unwritten_reference(&source), "{source}");
        assert_eq!(
            errors(&source),
            ["unknown local reference provenance"],
            "{source}"
        );
    }
    let both = initializer_entry(&format!(
        " v0.objref<@Holder> = obj.alloc @Holder;\n call %ro_init v0 v0;\n{READ_HOLDER}"
    ));
    assert_eq!(execute(&both, 128).returned, 2, "{both}");
}

// `Some(r)` for a reference `r` asserted `#Some`, merged with `None`: the
// unwritten payload of `None` holds no reference, so under `Some` the merged
// payload keeps `r`'s assertion, directly or in a field.
#[test]
fn payload_merges_keep_asserted_references() {
    for source in [
        include_str!("fixtures/enum_contract/asserted-reference-payload-merge.sntn"),
        include_str!("fixtures/enum_contract/asserted-reference-pair-payload-merge.sntn"),
    ] {
        let run = execute(source, 128);
        assert_eq!(run.invalid_reads(), 0);
        assert!(run.returned > 0);
    }
}

// A holder a call returns may be a published local one. The verifier does not
// track the returned holder's field and takes it as possibly unwritten, so the
// reference loaded from it stays unresolved after the merge with the local
// holder's field. The concrete model reads a `#None` object through it.
#[test]
fn call_returned_holder_loads_stay_unresolved() {
    let source = include_str!("fixtures/enum_contract/call-returned-holder-load.sntn");
    assert_eq!(execute(source, 128).invalid_reads(), 1);
    assert_eq!(errors(source), ["unknown local reference provenance"]);
}

// A loop walks a list that ends in a `#Nil` node. When the branch on `#Cons`,
// or an assertion of it, narrows the loop's reference, each object it may
// name keeps its own variants: the `#Nil` node's unwritten `#Cons` payload
// does not make the next node's reference unresolved or unreadable.
#[test]
fn list_walks_narrow_each_candidate_to_its_own_variants() {
    for source in [
        include_str!("fixtures/enum_contract/list-walk-assert.sntn"),
        include_str!("fixtures/enum_contract/list-walk-branch.sntn"),
    ] {
        let run = execute(source, 128);
        assert_eq!(run.invalid_reads(), 0);
        assert_eq!(run.returned, 1);
    }
}

/// Whether a path of the concrete model uses a reference loaded from a cell
/// that no write reached, which names no object.
fn uses_unwritten_reference(source: &str) -> bool {
    let source = source.to_owned();
    panic::catch_unwind(move || concrete::execute(&source, 128)).is_err_and(|payload| {
        payload.downcast_ref::<&str>() == Some(&"concrete reference required")
    })
}

/// The verifier's error messages, which must agree at Standard and Full.
fn errors(source: &str) -> Vec<String> {
    let parsed = parse_module(source).unwrap();
    let [standard, full] = [VerificationLevel::Standard, VerificationLevel::Full].map(|level| {
        verify_module(&parsed.module, &VerifierConfig::for_level(level))
            .errors()
            .map(|error| error.message.clone())
            .collect::<Vec<_>>()
    });
    assert_eq!(standard, full, "{source}");
    standard
}

// A `None` inner enum stores no reference. Merged through a phi chain with a
// `Some` holding one, it must not make that reference unknown at the read,
// whichever arm reaches the merge first. A reference of unknown provenance
// in either arm still reaches the read.
#[test]
fn nested_enum_phi_chains_keep_payload_reference_provenance() {
    let unknown = " v60.objref<@UnknownHolder> = obj.alloc @UnknownHolder;
 v61.objref<objref<i256>> = obj.proj v60 0.i8;
 v62.objref<i256> = obj.load v61;
 v63.objref<i256> = call %identity v62;
";
    for source in [
        include_str!("fixtures/enum_contract/nested-enum-phi-chain.sntn"),
        include_str!("fixtures/enum_contract/nested-enum-tuple-phi-chain.sntn"),
    ] {
        let run = execute(source, 128);
        assert_eq!(run.invalid_reads(), 0);
        assert_eq!(run.returned, 4);
        let source = source
            .replace(
                "type @Inner",
                "type @UnknownHolder = { objref<i256> };\ntype @Inner",
            )
            .replace(
                "func private %entry",
                "func private %identity(v0.objref<i256>) -> objref<i256> {\nblock0:\n return v0;\n}\nfunc private %entry",
            );
        for value in ["v10", "v30"] {
            let none = format!(" {value}.@Inner = enum.make @Inner #None;");
            let some = format!("{unknown} {value}.@Inner = enum.make @Inner #Some v63;");
            assert_eq!(
                errors(&source.replace(&none, &some)),
                ["unknown local reference provenance"],
                "{value}: {source}"
            );
        }
    }
}

#[test]
fn undefined_reference_phi_takes_defined_provenance() {
    // An undefined reference names no location, so its merge with a defined
    // one has the defined one's provenance and certificate. The correlated
    // site tag keeps the undefined path away from the read, as in a slide of
    // an inlined projection with several yield sites.
    for (object, setup, projection) in [
        (
            "@S",
            " v1.objref<i256> = obj.proj v0 1.i8;\n obj.store v1 5.i256;",
            "obj.proj v2 1.i8",
        ),
        (
            "@E",
            " enum.write_variant v0 #Some (17.i256);",
            "enum.proj v2 #Some 0.i8",
        ),
    ] {
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
type @E = enum {{ #None, #Some(i256) }};
type @S = {{ i256, i256 }};
func private %entry(v100.i1) -> i256 {{
block0:
 v9.objref<@E> = obj.alloc @E;
 v0.objref<{object}> = obj.alloc {object};
{setup}
 br v100 block1 block2;
block1:
 jump block3;
block2:
 jump block3;
block3:
 v2.objref<{object}> = phi (zero.objref<{object}> block1) (v0 block2);
 v3.i8 = phi (0.i8 block1) (1.i8 block2);
 br_table v3 block5 (1.i8 block4);
block4:
 v4.objref<i256> = {projection};
 v5.i256 = obj.load v4;
 return v5;
block5:
 return 0.i256;
}}
"#
        );
        let run = execute(&source, 128);
        assert_eq!(run.invalid_reads(), 0);
        assert_eq!(run.returned, 2);
    }
}

#[test]
fn calls_are_not_strict_in_undefined_reference_arguments() {
    // A callee may ignore an undefined argument and return a usable reference.
    let ignored = r#"
target = "evm-ethereum-osaka"
type @E = enum { #None, #Some(i256) };
func private %ignore(v0.objref<@E>) -> objref<i256> {
block0:
 v1.objref<i256> = obj.alloc i256;
 obj.store v1 17.i256;
 return v1;
}
func private %entry() -> i256 {
block0:
 v0.objref<i256> = call %ignore zero.objref<@E>;
 v1.i256 = obj.load v0;
 return v1;
}
"#;
    let run = execute(ignored, 128);
    assert_eq!(run.invalid_reads(), 0);
    assert_eq!(run.returned, 1);
    // Ignoring an undefined argument does not hide the other argument's effects.
    let poked = r#"
target = "evm-ethereum-osaka"
type @E = enum { #None, #Some(i256) };
func private %poke(v0.objref<@E>, v1.objref<@E>) {
block0:
 enum.set_tag v1 #None;
 return;
}
func private %entry() -> i256 {
block0:
 v0.objref<@E> = obj.alloc @E;
 enum.write_variant v0 #Some (17.i256);
 v1.objref<i256> = enum.proj v0 #Some 0.i8;
 call %poke zero.objref<@E> v0;
 v2.i256 = obj.load v1;
 return v2;
}
"#;
    assert_eq!(execute(poked, 128).invalid_reads(), 1);
    assert_eq!(
        errors(poked),
        ["an ancestor enum variant is not proven active"]
    );
}

#[test]
fn havoc_replaces_an_undefined_reference_cell() {
    // A call can replace an exposed cell holding null: what is reloaded is
    // the call's reference alternative. Verifier-domain only, since `%noop`
    // leaves the cell undefined and the concrete load would have no meaning.
    let source = r#"
target = "evm-ethereum-osaka"
type @E = enum { #None, #Some(i256) };
type @Cell = { objref<i256> };
func private %noop(v0.objref<@Cell>) {
block0:
 return;
}
func private %entry() -> i256 {
block0:
 v0.objref<@E> = obj.alloc @E;
 v1.objref<@Cell> = obj.alloc @Cell;
 v2.objref<objref<i256>> = obj.proj v1 0.i8;
 obj.store v2 zero.objref<i256>;
 call %noop v1;
 v3.objref<i256> = obj.load v2;
 v4.i256 = obj.load v3;
 return v4;
}
"#;
    assert_eq!(errors(source), Vec::<String>::new());
}

#[test]
fn undefined_reference_strict_write_is_order_independent() {
    let source = include_str!("fixtures/enum_contract/undefined-merge-strict-write.sntn");
    let run = execute(source, 128);
    assert_eq!(run.invalid_reads(), 0);
    assert_eq!(run.returned, 2);
    // Setting the tag alone leaves the payload unwritten on the defined arm.
    let unwritten = source.replace(
        "enum.write_variant v2 #Some (17.i256);",
        "enum.set_tag v2 #Some;",
    );
    assert_eq!(execute(&unwritten, 128).invalid_reads(), 1);
    assert_eq!(
        errors(&unwritten),
        ["the demanded enum payload subtree is not proven initialized"; 2]
    );
}

#[test]
fn undefined_reference_guarded_view_is_kept_and_still_invalidated() {
    let source = include_str!("fixtures/enum_contract/undefined-merge-guarded-view.sntn");
    let run = execute(source, 128);
    assert_eq!(run.invalid_reads(), 0);
    assert_eq!(run.returned, 2);
    // A write to the object after the merge must reach the merged view.
    let retagged = source.replace(
        " v4.i256 = obj.load v2;",
        " enum.set_tag v0 #None;\n v4.i256 = obj.load v2;",
    );
    assert_eq!(execute(&retagged, 128).invalid_reads(), 1);
    assert_eq!(
        errors(&retagged),
        ["an ancestor enum variant is not proven active"; 2]
    );
}

#[test]
fn undefined_reference_strict_uses_are_reported() {
    // A strict use of a reference that is null on every path is reported
    // and ends the path, so the invalid read after it is not.
    const UNDEFINED: &str = "object reference operand is undefined";
    for (strict, expected) in [
        ("v9.i256 = obj.load zero.objref<i256>;", &[UNDEFINED][..]),
        ("obj.store zero.objref<i256> 1.i256;", &[UNDEFINED]),
        (
            "v9.enumtag(@E) = enum.get_tag zero.objref<@E>;",
            &[UNDEFINED],
        ),
        ("enum.set_tag zero.objref<@E> #None;", &[UNDEFINED]),
        (
            "enum.write_variant zero.objref<@E> #Some (1.i256);",
            &[UNDEFINED],
        ),
        (
            "v9.@P = const.load v8;\n obj.store zero.objref<@P> v9;",
            &[UNDEFINED],
        ),
        (
            "v9.*@E = obj.materialize.stack zero.objref<@E>;",
            &[UNDEFINED],
        ),
        // A trusted assumption about no location is contradicted, not a use.
        (
            "v9.objref<@E> = enum.assert_variant_ref zero.objref<@E> #Some;",
            &[],
        ),
    ] {
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
type @E = enum {{ #None, #Some(i256) }};
type @P = {{ i256 }};
global private const @P $p = {{1}};
func private %entry() {{
block0:
 v0.objref<@E> = obj.alloc @E;
 v8.constref<@P> = const.ref $p;
 {strict}
 v1.objref<i256> = enum.proj v0 #Some 0.i8;
 v2.i256 = obj.load v1;
 return;
}}
"#
        );
        assert_eq!(errors(&source), expected, "{strict}");
    }
    // Undefined on every path into a merge.
    let merged = r#"
target = "evm-ethereum-osaka"
type @E = enum { #None, #Some(i256) };
func private %entry(v100.i1) -> i256 {
block0:
 v0.objref<@E> = obj.alloc @E;
 br v100 block1 block2;
block1:
 jump block3;
block2:
 jump block3;
block3:
 v1.objref<i256> = phi (zero.objref<i256> block1) (zero.objref<i256> block2);
 v2.i256 = obj.load v1;
 return v2;
}
"#;
    assert_eq!(errors(merged), [UNDEFINED]);
    // A real cell holding null: loading the cell is fine, dereferencing the
    // loaded reference is not.
    let stored = r#"
target = "evm-ethereum-osaka"
type @E = enum { #None, #Some(i256) };
type @Cell = { objref<i256> };
func private %entry() -> i256 {
block0:
 v0.objref<@E> = obj.alloc @E;
 v1.objref<@Cell> = obj.alloc @Cell;
 v2.objref<objref<i256>> = obj.proj v1 0.i8;
 obj.store v2 zero.objref<i256>;
 v3.objref<i256> = obj.load v2;
 v4.i256 = obj.load v3;
 return v4;
}
"#;
    assert_eq!(errors(stored), [UNDEFINED]);
}

#[test]
fn undefined_reference_projection_is_transport() {
    // Address formation from null is not a use: the projection may run on
    // the fallback path ahead of the dispatch that guards the read.
    let source = r#"
target = "evm-ethereum-osaka"
type @E = enum { #None, #Some(i256) };
func private %entry(v100.i1) -> i256 {
block0:
 v0.objref<@E> = obj.alloc @E;
 enum.write_variant v0 #Some (17.i256);
 br v100 block1 block2;
block1:
 jump block3;
block2:
 jump block3;
block3:
 v2.objref<@E> = phi (zero.objref<@E> block1) (v0 block2);
 v3.i8 = phi (0.i8 block1) (1.i8 block2);
 v4.objref<i256> = enum.proj v2 #Some 0.i8;
 br_table v3 block5 (1.i8 block4);
block4:
 v5.i256 = obj.load v4;
 return v5;
block5:
 return 0.i256;
}
"#;
    let run = execute(source, 128);
    assert_eq!(run.invalid_reads(), 0);
    assert_eq!(run.returned, 2);
}

// A phi of three enum values joins them two at a time, in an order set by the
// worklist, and a chain of two phis in an association set by the CFG. Each
// pair below differs only in that association; the verdict must not depend on
// it. The cells of `zero`
// hold null references, which add nothing to a merge: in the first pair, those
// of an inactive payload; in the second, a struct field neither other side
// stores. In the last pair, an imported argument's inactive payload retains its
// references, which reach the read in either order.
#[test]
fn joins_do_not_depend_on_their_association() {
    for source in [
        include_str!("fixtures/enum_contract/zero-payload-merge-three.sntn"),
        include_str!("fixtures/enum_contract/zero-payload-merge-left.sntn"),
        include_str!("fixtures/enum_contract/zero-payload-merge-right.sntn"),
        include_str!("fixtures/enum_contract/zero-field-merge-left.sntn"),
        include_str!("fixtures/enum_contract/zero-field-merge-right.sntn"),
    ] {
        let run = execute(source, 128);
        assert_eq!(run.invalid_reads(), 0);
        assert!(run.returned > 0);
    }
    assert_eq!(
        errors(include_str!(
            "fixtures/enum_contract/imported-array-payload-merge-left.sntn"
        )),
        errors(include_str!(
            "fixtures/enum_contract/imported-array-payload-merge-right.sntn"
        )),
    );
}

// An assertion that an unwritten payload is readable holds on no execution, so
// the payload's cells hold no reference there, though the verifier now reads
// them as initialized. A call given the payload, merged with an unwritten one,
// publishes nothing, whichever arm reaches the merge first.
#[test]
fn asserted_unwritten_payloads_hold_no_reference() {
    for source in [
        include_str!("fixtures/enum_contract/asserted-unwritten-payload-call-left.sntn"),
        include_str!("fixtures/enum_contract/asserted-unwritten-payload-call-right.sntn"),
    ] {
        let run = execute(source, 128);
        assert_eq!(run.invalid_reads(), 0);
        assert_eq!(run.assumptions_pruned, 1);
        assert_eq!(run.returned, 1);
        assert!(errors(source).is_empty(), "{source}");
    }
}

// Valid programs: `agg.make` writes every element of an array, so a phi with
// it adds no unknown element to a dynamic read; a payload of `zero` holds null
// references, whichever tag is set, so a call captures none of them.
#[test]
fn fully_written_arrays_and_zero_payloads_hold_no_unknown_reference() {
    let payload = include_str!("fixtures/enum_contract/zero-payload-set-tag-call.sntn");
    for source in [
        include_str!("fixtures/enum_contract/agg-make-array-phi.sntn"),
        payload,
        &payload.replace("enum.set_tag v1 #Some;", "enum.set_tag v1 #None;"),
    ] {
        let run = execute(source, 128);
        assert_eq!(run.invalid_reads(), 0);
        assert!(run.returned > 0);
    }
}

// A store through a reference of unknown provenance may put a private
// object's reference in any cell, including those of a `zero` or unwritten
// aggregate that no child stores. A call given that aggregate's object, or
// external code given it after a `set_tag` leaves the cell unreadable, can
// then retag the private object, so its proof must not survive.
#[test]
fn forgotten_cells_hold_unknown_references() {
    for source in [
        include_str!("fixtures/enum_contract/forgotten-zero-cells-call.sntn"),
        include_str!("fixtures/enum_contract/forgotten-unwritten-cells-call.sntn"),
        include_str!("fixtures/enum_contract/forgotten-payload-set-tag-exposure.sntn"),
    ] {
        assert_eq!(execute(source, 128).invalid_reads(), 1);
    }
}
