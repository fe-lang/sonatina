use std::{env, path::Path, process::Command};

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-env-changed=SONATINA_BUILD_REV");

    let revision = match env::var("SONATINA_BUILD_REV") {
        Ok(revision) if !revision.chars().any(char::is_control) => Some(revision),
        Err(env::VarError::NotPresent) => git_revision(),
        _ => None,
    };
    println!(
        "cargo:rustc-env=SONATINA_CLI_BUILD_REV={}",
        revision.as_deref().unwrap_or_default()
    );
}

fn git_revision() -> Option<String> {
    let manifest = env::var_os("CARGO_MANIFEST_DIR")?;
    let workspace = Path::new(&manifest).join("../..").canonicalize().ok()?;
    let git = |args: &[&str]| {
        let output = Command::new("git")
            .current_dir(&workspace)
            .args(args)
            .output()
            .ok()?;
        output
            .status
            .success()
            .then(|| String::from_utf8(output.stdout).ok())
            .flatten()
    };

    let top_level = git(&["rev-parse", "--show-toplevel"])?;
    if Path::new(top_level.trim_end()).canonicalize().ok()? != workspace {
        return None;
    }

    let git_path = |name: &str| {
        git(&["rev-parse", "--git-path", name]).map(|path| workspace.join(path.trim_end()))
    };
    for name in ["HEAD", "index", "packed-refs"] {
        if let Some(path) = git_path(name).filter(|path| path.exists()) {
            println!("cargo:rerun-if-changed={}", path.display());
        }
    }
    if let Some(reference) = git(&["symbolic-ref", "-q", "HEAD"]) {
        // A branch held in packed-refs can get a loose ref on its next
        // commit. Watch the nearest existing directory until that file exists.
        if let Some(path) = git_path(reference.trim_end())
            && let Some(existing) = path.ancestors().find(|path| path.exists())
        {
            println!("cargo:rerun-if-changed={}", existing.display());
        }
    }
    // Track worktree edits as well as index changes for the dirty suffix.
    // Untracked files are omitted so generated artifacts cannot taint it.
    if let Some(files) = git(&["ls-files", "-z"]) {
        for file in files.split_terminator('\0') {
            if !file.chars().any(char::is_control) {
                println!("cargo:rerun-if-changed={}", workspace.join(file).display());
            }
        }
    }

    let commit = git(&["rev-parse", "--short=10", "HEAD"])?;
    let mut revision = commit.trim_end().to_owned();
    if !git(&["status", "--porcelain", "--untracked-files=no"])?.is_empty() {
        revision.push_str("-dirty");
    }
    Some(revision)
}
