use std::{
    env, fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::OnceLock,
};

use sonatina_codegen::object::ObjectArtifact;

pub(super) fn binary() -> Option<&'static Path> {
    static GEAS: OnceLock<Option<PathBuf>> = OnceLock::new();
    GEAS.get_or_init(|| match env::var_os("SONATINA_GEAS") {
        None => {
            eprintln!("Skipping geas round trips: set SONATINA_GEAS to the geas binary path");
            None
        }
        Some(path) => {
            let resolved = fs::canonicalize(&path)
                .unwrap_or_else(|err| panic!("invalid SONATINA_GEAS path {path:?}: {err}"));
            assert!(
                resolved.is_file(),
                "SONATINA_GEAS must name a binary file: {path:?}"
            );
            Some(resolved)
        }
    })
    .as_deref()
}

fn expected_stack_warning(fixture: &str, object: &str, section: &str) -> Option<&'static str> {
    if object != "Contract" || section != "runtime" {
        return None;
    }
    Some(match Path::new(fixture).file_name()?.to_str()? {
        "out_param_pointer_capture_compiles.sntn" => "entry returns through a caller-supplied PC",
        "fresh_equivalent_out_param_scalarizes.sntn" => "entry expects three stack arguments",
        "enum_object_ops.sntn" => "entry expects a stack argument and a return PC",
        "stack_materialize_helper_call_keeps_obj_load.sntn" => {
            "entry returns through a caller-supplied PC"
        }
        "returned_pair_helper_chain.sntn" => "entry expects two stack arguments and a return PC",
        _ => return None,
    })
}

pub(super) fn check_artifacts(fixture: &str, artifacts: &[ObjectArtifact]) {
    let Some(geas) = binary() else {
        return;
    };
    for artifact in artifacts {
        for (name, section) in &artifact.sections {
            let case = format!("{fixture} @{}.{}", artifact.object.0, name.0);
            let source = section.geas.as_ref().expect("geas listing").to_string();
            let dir = tempfile::tempdir().expect("create geas working directory");
            fs::write(dir.path().join("listing.geas"), &source).expect("write geas input");
            let output = assemble(geas, dir.path(), &[]);
            let diagnostics = String::from_utf8_lossy(&output.stderr);
            assert!(
                output.status.success(),
                "{case}: geas failed\n{diagnostics}\n{source}",
            );
            let exception = expected_stack_warning(fixture, &artifact.object.0, &name.0);
            let stack_check = if let Some(reason) = exception {
                assert!(
                    diagnostics.contains("stack underflow:"),
                    "{case}: expected an entry stack warning ({reason})\n{diagnostics}",
                );
                let unchecked = assemble(geas, dir.path(), &["-no-stackcheck"]);
                assert!(
                    unchecked.status.success() && unchecked.stderr.is_empty(),
                    "{case}: geas diagnostics with stack checking disabled\n{}\n{source}",
                    String::from_utf8_lossy(&unchecked.stderr)
                );
                assert_eq!(
                    output.stdout, unchecked.stdout,
                    "{case}: stack checking changed bytes"
                );
                println!("geas stack warning: {case}: {reason}\n{diagnostics}");
                "expected entry stack warning"
            } else {
                assert!(
                    diagnostics.is_empty(),
                    "{case}: unexpected geas diagnostics\n{diagnostics}\n{source}",
                );
                "stack checker clean"
            };
            assert!(
                output.stdout == section.bytes,
                "{case}: geas produced {} instead of {}\n{source}",
                hex::encode(output.stdout),
                hex::encode(&section.bytes)
            );
            println!(
                "geas round trip passed: {case} ({} bytes, {stack_check})",
                section.bytes.len()
            );
        }
    }
}

fn assemble(geas: &Path, dir: &Path, flags: &[&str]) -> Output {
    Command::new(geas)
        .current_dir(dir)
        .args(["-a", "-bin"])
        .args(flags)
        .arg("listing.geas")
        .output()
        .expect("run geas")
}
