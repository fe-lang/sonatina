use std::{fs, os::unix::process::ExitStatusExt, path::Path, process::Command};

use sonatina_codegen::{
    Compile,
    backend::{Backend, BackendOptions},
    compile::OptLevel,
};
use sonatina_cranelift::CraneliftObjectBackend;
use sonatina_ir::isa::Isa;
use sonatina_verifier::{VerificationLevel, VerifierConfig, verify_module};
use tempfile::Builder;

use super::{defined_functions, host_architecture, imports, native_isa};

#[test]
fn private_functions_leave_external_globals_their_names() {
    let triple = native_isa(host_architecture()).triple();
    let source = format!(
        r#"target = "{triple}"
global external *i8 $environ;
func inline(never) private %environ() -> i64 {{
block0:
    return 5.i64;
}}
func public %run() -> i64 {{
block0:
    v0.*i8 = mload $environ *i8;
    v1.i64 = ptr_to_int v0 i64;
    v2.i64 = call %environ;
    v3.i64 = add v1 v2;
    return v3;
}}
"#
    );
    for level in [OptLevel::O0, OptLevel::O2] {
        let module = sonatina_parser::parse_module(&source).unwrap().module;
        let artifact = Compile::new(module, CraneliftObjectBackend::new())
            .with_opt_level(level)
            .compile()
            .unwrap();
        assert!(imports(artifact.as_bytes(), "environ"), "{level:?}");
    }
}

#[test]
fn private_functions_do_not_capture_backend_calls() {
    // The copy and the fill exceed the inline limit, so they call `memcpy`
    // and `memset`, and the allocation calls `malloc`: the C library's, not
    // the module's private functions of those names.
    let triple = native_isa(host_architecture()).triple();
    let source = r#"
func inline(never) private %memcpy(v0.i64) -> i64 {
block0:
    v1.i64 = add v0 1.i64;
    return v1;
}
func inline(never) private %memset(v0.i64) -> i64 {
block0:
    v1.i64 = add v0 2.i64;
    return v1;
}
func inline(never) private %malloc(v0.i64) -> i64 {
block0:
    v1.i64 = add v0 3.i64;
    return v1;
}
func public %run(v0.*[i64; 64], v1.*[i64; 64], v2.i64) -> *i8 {
block0:
    v3.[i64; 64] = mload v0 [i64; 64];
    mstore v1 v3 [i64; 64];
    mstore v0 zero.[i64; 64] [i64; 64];
    v4.i64 = call %memcpy v2;
    v5.i64 = call %memset v4;
    v6.i64 = call %malloc v5;
    v7.*i8 = mem.alloc_dynamic v6;
    return v7;
}
"#;
    let c_source = r#"
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
extern void *run(int64_t *source, int64_t *destination, int64_t size);
int main(void) {
    static int64_t source[64], destination[64];
    for (int i = 0; i < 64; i++) source[i] = i + 1;
    void *allocation = run(source, destination, 10);
    if (!allocation) return 1;
    for (int i = 0; i < 64; i++) {
        if (destination[i] != i + 1 || source[i] != 0) return 2;
    }
    memset(allocation, 0xab, 16);
    free(allocation);
    return 0;
}
"#;
    for level in [OptLevel::O0, OptLevel::O2] {
        let module = sonatina_parser::parse_module(&format!("target = \"{triple}\"\n{source}"))
            .unwrap()
            .module;
        let report = verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        assert!(!report.has_errors(), "{report}");
        let artifact = Compile::new(module, CraneliftObjectBackend::new())
            .with_opt_level(level)
            .compile()
            .unwrap();
        for name in ["memcpy", "memset", "malloc"] {
            assert!(imports(artifact.as_bytes(), name), "{name} at {level:?}");
        }
        let directory = Builder::new()
            .prefix("sonatina-native-backend-calls-")
            .tempdir()
            .unwrap();
        let object = directory.path().join("run.o");
        let harness = directory.path().join("main.c");
        let executable = directory.path().join("run");
        fs::write(&object, artifact.as_bytes()).unwrap();
        fs::write(&harness, c_source).unwrap();
        let link = Command::new("cc")
            .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
            .arg(&harness)
            .arg(&object)
            .arg("-o")
            .arg(&executable)
            .output()
            .unwrap();
        assert!(
            link.status.success(),
            "{}",
            String::from_utf8_lossy(&link.stderr)
        );
        let run = Command::new(&executable).output().unwrap();
        assert!(run.status.success(), "{level:?}: {run:?}");
    }
}

#[test]
fn linked_c_executable_exercises_native_abi_and_shared_globals() {
    let triple = native_isa(host_architecture()).triple();
    let source = include_str!("../../test_files/linked_abi.sntn");
    let c_source = Path::new(env!("CARGO_MANIFEST_DIR")).join("test_files/linked_abi.c");
    for level in [OptLevel::O0, OptLevel::O2] {
        for optimize_ir in [false, true] {
            let module = sonatina_parser::parse_module(&format!("target = \"{triple}\"\n{source}"))
                .unwrap()
                .module;
            let report =
                verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
            assert!(!report.has_errors(), "{report}");
            // Test both the exact private aggregate ABI and the full pipeline,
            // which may specialize private signatures before native codegen.
            let artifact = if optimize_ir {
                Compile::new(module, CraneliftObjectBackend::new())
                    .with_opt_level(level)
                    .compile()
                    .unwrap()
            } else {
                CraneliftObjectBackend::new()
                    .compile_module(&module, &BackendOptions { opt_level: level })
                    .unwrap()
            };
            let directory = Builder::new()
                .prefix("sonatina-native-link-")
                .tempdir()
                .unwrap();
            let object = directory.path().join("native.o");
            let executable = directory.path().join("native-abi");
            fs::write(&object, artifact.as_bytes()).unwrap();
            let link = Command::new("cc")
                .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
                .arg(&c_source)
                .arg(&object)
                .arg("-o")
                .arg(&executable)
                .output()
                .expect("native object tests require a host C compiler (cc)");
            assert!(
                link.status.success(),
                "C link failed at {level:?} (optimize_ir={optimize_ir}):\n{}\n{}",
                String::from_utf8_lossy(&link.stdout),
                String::from_utf8_lossy(&link.stderr)
            );
            let run = Command::new(&executable)
                .output()
                .expect("linked native executable should run");
            assert!(
                run.status.success(),
                "native executable failed at {level:?} (optimize_ir={optimize_ir}): {}\n{}\n{}",
                run.status,
                String::from_utf8_lossy(&run.stdout),
                String::from_utf8_lossy(&run.stderr)
            );
        }
    }
}

#[test]
fn dynamic_allocation_handles_zero_size_and_traps_before_size_truncation() {
    let triple = native_isa(host_architecture()).triple();
    let source = r#"
func public %allocate256(v0.i64) -> *i8 {
block0:
    v1.i256 = zext v0 i256;
    v2.i256 = shl 64.i256 v1;
    v3.*i8 = mem.alloc_dynamic v2;
    return v3;
}
func public %allocate128(v0.i64) -> *i8 {
block0:
    v1.i128 = zext v0 i128;
    v2.i128 = shl 64.i128 v1;
    v3.*i8 = mem.alloc_dynamic v2;
    return v3;
}
"#;
    let c_source = r#"
#include <stdint.h>
#include <stdlib.h>
extern void *allocate256(uint64_t high);
extern void *allocate128(uint64_t high);
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    if (argv[1][0] == '0') {
        void *a = allocate256(0);
        void *b = allocate128(0);
        if (!a || !b || a == b) return 3;
        free(a);
        free(b);
    } else if (argv[1][0] == '1') {
        free(allocate256(1));
    } else {
        free(allocate128(1));
    }
    return 0;
}
"#;
    for level in [OptLevel::O0, OptLevel::O2] {
        let module = sonatina_parser::parse_module(&format!("target = \"{triple}\"\n{source}"))
            .unwrap()
            .module;
        let report = verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        assert!(!report.has_errors(), "{report}");
        let artifact = Compile::new(module, CraneliftObjectBackend::new())
            .with_opt_level(level)
            .compile()
            .unwrap();
        let directory = Builder::new()
            .prefix("sonatina-native-allocation-")
            .tempdir()
            .unwrap();
        let object = directory.path().join("allocate.o");
        let harness = directory.path().join("main.c");
        let executable = directory.path().join("allocate");
        fs::write(&object, artifact.as_bytes()).unwrap();
        fs::write(&harness, c_source).unwrap();
        let link = Command::new("cc")
            .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
            .arg(&harness)
            .arg(&object)
            .arg("-o")
            .arg(&executable)
            .output()
            .unwrap();
        assert!(
            link.status.success(),
            "{}",
            String::from_utf8_lossy(&link.stderr)
        );
        let zero = Command::new(&executable).arg("0").output().unwrap();
        assert!(zero.status.success(), "{level:?}: {zero:?}");
        for width in ["1", "2"] {
            let overflow = Command::new(&executable).arg(width).output().unwrap();
            assert!(
                overflow.status.signal().is_some(),
                "{level:?} {width}: {overflow:?}"
            );
        }
    }
}

#[test]
fn dead_aggregates_share_frame_slots() {
    // Sixteen 4 KiB snapshots, each dead before the next, need one slot.
    // A C probe measures the stack depth below the caller's frame.
    let triple = native_isa(host_architecture()).triple();
    let loads: String = (2..18)
        .map(|value| {
            format!("    v{value}.[i64; 512] = mload v0 [i64; 512];\n    mstore v1 v{value} [i64; 512];\n")
        })
        .collect();
    let source = format!(
        "target = \"{triple}\"\ndeclare external %probe();\nfunc public %copies(v0.*[i64; 512], v1.*[i64; 512]) {{\nblock0:\n{loads}    call %probe;\n    return;\n}}\n"
    );
    let c_source = r#"
#include <stdint.h>
#include <stdio.h>
extern void copies(int64_t *source, int64_t *destination);
static uintptr_t deepest;
void probe(void) {
    volatile char marker = 0;
    deepest = (uintptr_t)&marker;
}
int main(void) {
    static int64_t source[512], destination[512];
    for (int i = 0; i < 512; i++) source[i] = i;
    volatile char marker = 0;
    copies(source, destination);
    for (int i = 0; i < 512; i++) if (destination[i] != i) return 1;
    printf("%lu\n", (unsigned long)((uintptr_t)&marker - deepest));
    return 0;
}
"#;
    for level in [OptLevel::O0, OptLevel::O2] {
        let module = sonatina_parser::parse_module(&source).unwrap().module;
        let report = verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        assert!(!report.has_errors(), "{report}");
        let artifact = CraneliftObjectBackend::new()
            .compile_module(&module, &BackendOptions { opt_level: level })
            .unwrap();
        let directory = Builder::new()
            .prefix("sonatina-native-frame-")
            .tempdir()
            .unwrap();
        let object = directory.path().join("copies.o");
        let harness = directory.path().join("main.c");
        let executable = directory.path().join("copies");
        fs::write(&object, artifact.as_bytes()).unwrap();
        fs::write(&harness, c_source).unwrap();
        let link = Command::new("cc")
            .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
            .arg(&harness)
            .arg(&object)
            .arg("-o")
            .arg(&executable)
            .output()
            .unwrap();
        assert!(
            link.status.success(),
            "{}",
            String::from_utf8_lossy(&link.stderr)
        );
        let run = Command::new(&executable).output().unwrap();
        assert!(run.status.success(), "{level:?}: {run:?}");
        let depth: u64 = String::from_utf8_lossy(&run.stdout).trim().parse().unwrap();
        assert!(
            (4096..12 * 1024).contains(&depth),
            "{level:?}: copies used {depth} stack bytes"
        );
    }
}

#[test]
fn linked_tail_call_switches_relocate_their_tables() {
    // An interpreter whose dispatch tail-calls through a table of handler
    // addresses, which the linker relocates in an executable. `inc_again` is
    // `inc`, so its entry is `inc`'s.
    let triple = native_isa(host_architecture()).triple();
    let source = r#"
func private %dispatch(v0.*i8, v1.i64, v2.i64) -> i64 {
block0:
    v3.i64 = ptr_to_int v0 i64;
    v4.i64 = add v3 v1;
    v5.*i8 = int_to_ptr v4 *i8;
    v6.i8 = mload v5 i8;
    v7.i32 = zext v6 i32;
    br_table v7 block4 (0.i32 block1) (1.i32 block2) (2.i32 block3) (3.i32 block5);
block1:
    v8.i64 = call %halt v0 v1 v2;
    return v8;
block2:
    v9.i64 = call %inc v0 v1 v2;
    return v9;
block3:
    v10.i64 = call %double v0 v1 v2;
    return v10;
block4:
    v11.i64 = call %invalid v0 v1 v2;
    return v11;
block5:
    v12.i64 = call %inc_again v0 v1 v2;
    return v12;
}

func private %halt(v0.*i8, v1.i64, v2.i64) -> i64 {
block0:
    return v2;
}

func private %inc(v0.*i8, v1.i64, v2.i64) -> i64 {
block0:
    v3.i64 = add v1 1.i64;
    v4.i64 = add v2 1.i64;
    v5.i64 = call %dispatch v0 v3 v4;
    return v5;
}

func private %inc_again(v0.*i8, v1.i64, v2.i64) -> i64 {
block0:
    v3.i64 = add v1 1.i64;
    v4.i64 = add v2 1.i64;
    v5.i64 = call %dispatch v0 v3 v4;
    return v5;
}

func private %double(v0.*i8, v1.i64, v2.i64) -> i64 {
block0:
    v3.i64 = add v1 1.i64;
    v4.i64 = mul v2 2.i64;
    v5.i64 = call %dispatch v0 v3 v4;
    return v5;
}

func private %invalid(v0.*i8, v1.i64, v2.i64) -> i64 {
block0:
    return -1.i64;
}

func public %run(v0.*i8) -> i64 {
block0:
    v1.i64 = call %dispatch v0 0.i64 0.i64;
    return v1;
}
"#;
    let c_source = r#"
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
extern int64_t run(const uint8_t *code);
int main(void) {
    size_t n = 1000000;
    uint8_t *code = malloc(n);
    if (!code) return 2;
    memset(code, 1, n);
    memset(code + n / 4, 3, n / 4);
    code[n - 2] = 2;
    code[n - 1] = 0;
    if (run(code) != (int64_t)(n - 2) * 2) return 3;
    code[n / 2] = 7;
    if (run(code) != -1) return 4;
    free(code);
    return 0;
}
"#;
    for level in [OptLevel::O0, OptLevel::O2] {
        let module = sonatina_parser::parse_module(&format!("target = \"{triple}\"\n{source}"))
            .unwrap()
            .module;
        let report = verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        assert!(!report.has_errors(), "{report}");
        let artifact = Compile::new(module, CraneliftObjectBackend::new())
            .with_opt_level(level)
            .compile()
            .unwrap();
        // An unoptimized build keeps every function.
        assert_eq!(
            defined_functions(artifact.as_bytes()).contains(&"inc_again".to_string()),
            level == OptLevel::O0,
            "{level:?}"
        );
        let directory = Builder::new()
            .prefix("sonatina-native-tail-switch-")
            .tempdir()
            .unwrap();
        let object = directory.path().join("dispatch.o");
        let harness = directory.path().join("main.c");
        let executable = directory.path().join("dispatch");
        fs::write(&object, artifact.as_bytes()).unwrap();
        fs::write(&harness, c_source).unwrap();
        let link = Command::new("cc")
            .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
            .arg(&harness)
            .arg(&object)
            .arg("-o")
            .arg(&executable)
            .output()
            .unwrap();
        assert!(
            link.status.success(),
            "{}",
            String::from_utf8_lossy(&link.stderr)
        );
        let run = Command::new(&executable).output().unwrap();
        assert!(run.status.success(), "{level:?}: {run:?}");
    }
}

#[test]
fn frame_pointers_and_symtab_unwind_leaf_and_tail_frames() {
    let triple = native_isa(host_architecture()).triple();
    let source = r#"
declare external %__fe_native_frame_pointer() -> *i8;
declare external %__fe_native_symtab_entries() -> *i8;
declare external %__fe_native_symtab_len() -> i64;
declare external %__fe_native_symtab_names() -> *i8;
declare external %verify_unwind(*i8, *i8, i64, *i8) -> i64;

func inline(never) private %capture() -> i64 {
block0:
    v0.*i8 = call %__fe_native_frame_pointer;
    v1.*i8 = call %__fe_native_symtab_entries;
    v2.i64 = call %__fe_native_symtab_len;
    v3.*i8 = call %__fe_native_symtab_names;
    v4.i64 = call %verify_unwind v0 v1 v2 v3;
    return v4;
}

func inline(never) private %middle(v0.i64) -> i64 {
block0:
    v1.i64 = call %capture;
    v2.i64 = add v0 v1;
    return v2;
}

func inline(never) private %tail_b(v0.i64) -> i64 {
block0:
    v1.i1 = eq v0 0.i64;
    br v1 block1 block2;
block1:
    v2.i64 = call %middle 1.i64;
    v5.i64 = add v2 7.i64;
    return v5;
block2:
    v3.i64 = sub v0 1.i64;
    v4.i64 = call %tail_a v3;
    return v4;
}

func inline(never) private %tail_a(v0.i64) -> i64 {
block0:
    v1.i64 = call %tail_b v0;
    return v1;
}

func public %outer(v0.i64) -> i64 {
block0:
    v1.i64 = call %tail_a v0;
    return v1;
}
"#;
    let c_source = r#"
#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct SymEntry {
    uint64_t addr;
    uint32_t size;
    uint32_t name_off;
};

extern int64_t outer(int64_t n);

static const char *lookup(uintptr_t pc, const struct SymEntry *entries, int64_t len, const char *names) {
    uintptr_t lookup_pc = pc - 1;
    for (int64_t i = 0; i < len; i++) {
        uintptr_t start = (uintptr_t)entries[i].addr;
        uintptr_t end = start + (uintptr_t)entries[i].size;
        if (lookup_pc >= start && lookup_pc < end) {
            return names + entries[i].name_off;
        }
    }
    return NULL;
}

int64_t verify_unwind(uintptr_t fp, const struct SymEntry *entries, int64_t len, const char *names) {
    const char *seen[16];
    int count = 0;
    while (fp != 0 && count < 16) {
        uintptr_t next_fp = *(const uintptr_t *)fp;
        uintptr_t ret_pc = *(const uintptr_t *)(fp + sizeof(uintptr_t));
        const char *name = lookup(ret_pc, entries, len, names);
        if (!name) {
            break;
        }
        seen[count++] = name;
        if (next_fp <= fp || (next_fp & 7) != 0 || (next_fp - fp) > (16u << 20)) {
            return -10;
        }
        fp = next_fp;
    }
    if (count != 3) {
        return -1;
    }
    if (strcmp(seen[0], "middle") != 0) return -2;
    if (strcmp(seen[1], "tail_b") != 0) return -3;
    if (strcmp(seen[2], "outer") != 0) return -4;
    return count;
}

int main(void) {
    int64_t res = outer(4);
    int64_t count = res - 8;
    if (count != 3) {
        fprintf(stderr, "unexpected unwind result: raw=%lld count=%lld\n", (long long)res, (long long)count);
        return 1;
    }
    return 0;
}
"#;
    for level in [OptLevel::O0, OptLevel::O2] {
        let module = sonatina_parser::parse_module(&format!("target = \"{triple}\"\n{source}"))
            .unwrap()
            .module;
        let report = verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        assert!(!report.has_errors(), "{report}");
        let artifact = Compile::new(module, CraneliftObjectBackend::new())
            .with_opt_level(level)
            .compile()
            .unwrap();
        let directory = Builder::new()
            .prefix("sonatina-native-unwind-")
            .tempdir()
            .unwrap();
        let object = directory.path().join("unwind.o");
        let harness = directory.path().join("main.c");
        let executable = directory.path().join("unwind");
        fs::write(&object, artifact.as_bytes()).unwrap();
        fs::write(&harness, c_source).unwrap();
        let link = Command::new("cc")
            .args([
                "-std=c11",
                "-O2",
                "-fomit-frame-pointer",
                "-Wall",
                "-Wextra",
                "-Werror",
            ])
            .arg(&harness)
            .arg(&object)
            .arg("-o")
            .arg(&executable)
            .output()
            .unwrap();
        assert!(
            link.status.success(),
            "{}",
            String::from_utf8_lossy(&link.stderr)
        );
        let run = Command::new(&executable).output().unwrap();
        assert!(
            run.status.success(),
            "{level:?}: status={:?}, stderr={}",
            run.status,
            String::from_utf8_lossy(&run.stderr)
        );
    }
}
