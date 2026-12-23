use sonatina_codegen::{
    EvmCompile, OptLevel,
    optim::{Pass, PassObserver, Pipeline, Step},
};
use sonatina_ir::{Module, ir_writer::ModuleWriter};
use sonatina_parser::parse_module;

const SOURCE: &str = r#"
target = "evm-ethereum-osaka"

func private %unused() {
block0:
    return;
}

func public %runtime() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = add v0 0.i256;
    mstore 0.i256 v1 i256;
    evm_return 0.i256 32.i256;
}

object @Contract {
    section runtime {
        entry %runtime;
    }
}
"#;

fn input() -> Module {
    parse_module(SOURCE).unwrap().module
}
fn text(m: &Module) -> String {
    ModuleWriter::new(m).dump_string()
}
fn bytes(m: Module) -> Vec<u8> {
    EvmCompile::new(m).compile().unwrap()[0].sections[0]
        .bytes
        .clone()
}

#[derive(Default, Debug, PartialEq)]
struct Log {
    events: Vec<(usize, &'static str, Option<bool>, String)>,
    retries: usize,
}
impl PassObserver for Log {
    fn pre_pass(&mut self, i: usize, name: &'static str, m: &Module) {
        assert_eq!(self.events.len(), 2 * i);
        self.events.push((i, name, None, text(m)));
        // A shared reference alone does not protect the live FuncStore.
        for f in m.funcs() {
            m.remove_func(f);
        }
    }
    fn post_pass(&mut self, i: usize, name: &'static str, m: &Module, changed: bool) {
        assert_eq!(self.events.len(), 2 * i + 1);
        assert_eq!(self.events.last().unwrap().1, name);
        self.events.push((i, name, Some(changed), text(m)));
        for f in m.funcs() {
            m.remove_func(f);
        }
    }
    fn on_retry(&mut self) {
        self.retries += 1;
    }
}

fn check(p: &Pipeline) -> Log {
    let mut plain = input();
    p.run(&mut plain);
    let mut reported = input();
    let report = p.run_with_report(&mut reported);
    let mut observed = input();
    let mut log = Log::default();
    assert_eq!(report, p.run_with_observer(&mut observed, &mut log));
    assert_eq!(text(&plain), text(&observed));
    assert_eq!(text(&reported), text(&observed));
    assert_eq!(bytes(plain), bytes(observed));
    log
}

#[test]
fn observer_is_isolated_and_flattens_function_rounds() {
    let mut p = Pipeline::new();
    assert!(check(&p).events.is_empty());
    p.add_step(Step::DeadFuncElim);
    let single = check(&p);
    assert_eq!(single.events.len(), 2);
    assert_eq!(single.events[1].2, Some(true));
    p.add_step(Step::DeadFuncElim)
        .add_step(Step::FuncPasses(vec![Pass::CfgCleanup, Pass::Sccp]))
        .add_step(Step::Inline);
    let log = check(&p);
    assert_eq!(log.events[3].2, Some(false));
    assert_eq!(
        log.events
            .iter()
            .step_by(2)
            .map(|e| e.1)
            .collect::<Vec<_>>(),
        [
            "dead_func_elim",
            "dead_func_elim",
            "cfg_cleanup",
            "sccp",
            "inline"
        ]
    );
    assert_eq!(log, check(&p));
    assert_eq!(check(&Pipeline::speed()), check(&Pipeline::speed()));
}

#[test]
fn evm_forwarding_does_not_replay_optimization() {
    let compiler = || EvmCompile::new(input()).with_opt_level(OptLevel::O1);
    let mut plain = compiler();
    let mut observed = compiler();
    let mut log = Log::default();
    assert_eq!(
        text(plain.optimize()),
        text(observed.optimize_with_observer(&mut log))
    );
    assert!(!log.events.is_empty());
    let mut repeated = Log::default();
    observed.optimize_with_observer(&mut repeated);
    assert!(repeated.events.is_empty());
    let expected = plain.compile().unwrap();
    let mut direct = Log::default();
    let actual = compiler().compile_with_observer(&mut direct).unwrap();
    assert_eq!(log, direct);
    assert_eq!(expected[0].sections[0].bytes, actual[0].sections[0].bytes);
}

#[test]
fn size_fallback_marks_a_new_attempt_without_restarting_indices() {
    let compiler = || {
        EvmCompile::new(input())
            .with_opt_level(OptLevel::O1)
            .with_optimize_runs(Some(sonatina_codegen::RunsTarget::MaxRuntime))
            .with_max_runtime_bytes(Some(1))
    };
    let expected = compiler().compile().unwrap();
    let mut log = Log::default();
    let actual = compiler().compile_with_observer(&mut log).unwrap();
    assert_eq!(log.retries, 1);
    assert_eq!(expected[0].sections[0].bytes, actual[0].sections[0].bytes);
}
