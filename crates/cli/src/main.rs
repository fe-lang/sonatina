use std::{
    cmp::Reverse,
    collections::{HashMap, HashSet},
    fs,
    io::{self, BufWriter, IsTerminal, Write},
    path::{Path, PathBuf},
    process,
    sync::{Arc, Mutex},
    time::{Duration, Instant},
};

use clap::{Parser, Subcommand};
use sonatina_codegen::{
    Compile, EvmCompile, GeasOutput, OptLevel as CodegenOptLevel, RunsTarget,
    object::{ObjectArtifact, SectionArtifact},
    optim::pipeline::Pipeline,
    runtime_section_overflows,
};
use sonatina_cranelift::CraneliftObjectBackend;
use sonatina_ir::{ir_writer::ModuleWriter, module::Module};
use sonatina_parser::{ParsedModule, parse_module};
use sonatina_triple::Architecture;
use sonatina_verifier::{VerificationLevel, VerifierConfig, verify_module};
use tracing::span::Id;
use tracing_subscriber::{
    Registry,
    layer::{Context, Layer, SubscriberExt},
    registry::LookupSpan,
};

#[derive(Debug, Parser)]
#[command(name = "sonatina")]
#[command(about = "Sonatina command-line tool")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Debug, Subcommand)]
enum Command {
    /// Parse and verify Sonatina IR
    Verify {
        /// Input Sonatina IR file
        input: PathBuf,
    },

    /// Optimize Sonatina IR and write <input>.opt.sntn
    Optimize {
        /// Emit profile timing from tracing spans
        #[arg(short = 'p', long = "profile")]
        profile: bool,

        /// Input Sonatina IR file
        input: PathBuf,
    },

    /// Build EVM bytecode and write <input>.evm.bin, or for a native target
    /// an object file <input>.o
    Build {
        /// Emit profile timing from tracing spans
        #[arg(short = 'p', long = "profile")]
        profile: bool,

        /// Build optimization level: 0, 1, 2, or s (defaults to 0, or 2 when
        /// --optimize-runs is set; cannot be combined with 0 or s when
        /// --optimize-runs is set)
        #[arg(short = 'O', long = "opt-level", value_name = "LEVEL", value_parser = parse_build_opt_level)]
        opt_level: Option<BuildOptLevel>,

        /// Expected number of executions of deployed EVM runtime code, or `max`
        /// to maximize runtime gas savings within the runtime byte cap (defaults
        /// to -O 2 when -O is omitted; incompatible with -O 0 and -O s)
        #[arg(long = "optimize-runs", value_name = "RUNS|max", value_parser = parse_optimize_runs)]
        optimize_runs: Option<RunsTarget>,

        /// Maximum deployed EVM runtime section size in bytes, or `none` to
        /// disable EIP-170 budget recovery (defaults to 24576 on -O 2 and
        /// --optimize-runs builds)
        #[arg(long = "max-runtime-bytes", value_name = "BYTES|none", value_parser = parse_max_runtime_bytes)]
        max_runtime_bytes: Option<MaxRuntimeBytesArg>,

        #[command(flatten)]
        geas: GeasArgs,

        /// Input Sonatina IR file
        input: PathBuf,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum MaxRuntimeBytesArg {
    Limit(usize),
    Unlimited,
}

impl MaxRuntimeBytesArg {
    fn into_option(self) -> Option<usize> {
        match self {
            Self::Limit(n) => Some(n),
            Self::Unlimited => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BuildOptLevel {
    O0,
    O1,
    Os,
    O2,
}

impl BuildOptLevel {
    fn codegen(self) -> CodegenOptLevel {
        match self {
            Self::O0 => CodegenOptLevel::O0,
            Self::O1 => CodegenOptLevel::O1,
            Self::Os => CodegenOptLevel::Os,
            Self::O2 => CodegenOptLevel::O2,
        }
    }
}

#[derive(clap::Args, Debug, Default)]
struct GeasArgs {
    /// Also write the selected EVM section as <input>.evm.geas
    #[arg(long)]
    emit_geas: bool,

    /// Write <input>.evm.geas with block entry stacks, loop headers and reusable macros
    #[arg(long, conflicts_with = "emit_geas")]
    emit_geas_structured: bool,
}

impl GeasArgs {
    fn output(&self) -> GeasOutput {
        if self.emit_geas_structured {
            GeasOutput::Structured
        } else if self.emit_geas {
            GeasOutput::Flat
        } else {
            GeasOutput::Off
        }
    }
}

fn main() {
    let cli = Cli::parse();
    let exit_code = match cli.command {
        Command::Verify { input } => run_verify(&input),
        Command::Optimize { input, profile } => run_optimize(&input, profile),
        Command::Build {
            input,
            profile,
            opt_level,
            geas,
            optimize_runs,
            max_runtime_bytes,
        } => run_build(
            &input,
            profile,
            opt_level,
            geas,
            optimize_runs,
            max_runtime_bytes,
        ),
    };
    process::exit(exit_code);
}

fn resolve_build_opt_level(
    opt_level: Option<BuildOptLevel>,
    optimize_runs: Option<RunsTarget>,
    max_runtime_bytes: Option<MaxRuntimeBytesArg>,
) -> Result<BuildOptLevel, String> {
    let resolved = match (opt_level, optimize_runs) {
        (Some(BuildOptLevel::O0), Some(_)) => {
            return Err("--optimize-runs cannot be used with -O 0".to_string());
        }
        (Some(BuildOptLevel::Os), Some(_)) => {
            return Err(
                "--optimize-runs cannot be used with -O s; use --optimize-runs 0 to minimize deploy size"
                    .to_string(),
            );
        }
        (Some(level), _) => level,
        (None, Some(_)) => BuildOptLevel::O2,
        (None, None) => BuildOptLevel::O0,
    };
    if resolved == BuildOptLevel::O0 && max_runtime_bytes.is_some() {
        return Err(
            "--max-runtime-bytes cannot be used with -O 0 (specify -O 1, -O 2, -O s, or --optimize-runs)"
                .to_string(),
        );
    }
    Ok(resolved)
}

fn parse_optimize_runs(value: &str) -> Result<RunsTarget, String> {
    value.parse()
}

fn parse_max_runtime_bytes(value: &str) -> Result<MaxRuntimeBytesArg, String> {
    if value.eq_ignore_ascii_case("none") {
        return Ok(MaxRuntimeBytesArg::Unlimited);
    }
    value
        .parse::<usize>()
        .map(MaxRuntimeBytesArg::Limit)
        .map_err(|_| format!("expected a non-negative byte count or `none`, got `{value}`"))
}

fn parse_build_opt_level(level: &str) -> Result<BuildOptLevel, String> {
    match level.strip_prefix('O').unwrap_or(level) {
        "0" => Ok(BuildOptLevel::O0),
        "1" => Ok(BuildOptLevel::O1),
        "s" => Ok(BuildOptLevel::Os),
        "2" => Ok(BuildOptLevel::O2),
        _ => Err("supported build optimization levels are 0, 1, 2, and s".to_string()),
    }
}

fn run_verify(input: &Path) -> i32 {
    let source = match read_source(input) {
        Ok(source) => source,
        Err(code) => return code,
    };
    let parsed = match parse_or_report(input, &source) {
        Ok(parsed) => parsed,
        Err(code) => return code,
    };

    let report = verify_module(
        &parsed.module,
        &VerifierConfig::for_level(VerificationLevel::Full),
    );
    if report.diagnostics.is_empty() {
        println!("ok");
        return 0;
    }

    println!("{report}");
    if report.has_errors() { 1 } else { 0 }
}

fn run_optimize(input: &Path, profile: bool) -> i32 {
    let profiler = Profiler::start(profile);
    let total_start = Instant::now();
    let mut stages = Vec::new();

    let source = match measure_stage(&mut stages, "read", || read_source(input)) {
        Ok(source) => source,
        Err(code) => return code,
    };
    let mut parsed = match measure_stage(&mut stages, "parse", || parse_or_report(input, &source)) {
        Ok(parsed) => parsed,
        Err(code) => return code,
    };
    if let Err(code) = measure_stage(&mut stages, "verify", || {
        verify_or_report(&parsed.module, VerificationLevel::Fast)
    }) {
        return code;
    }

    measure_stage(&mut stages, "optimize", || {
        Pipeline::size().run(&mut parsed.module);
    });

    let optimized = measure_stage(&mut stages, "emit_ir", || {
        ModuleWriter::with_debug_provider(&parsed.module, &parsed.debug).dump_string()
    });

    let output_path = optimized_output_path(input);
    if let Err(err) = measure_stage(&mut stages, "write", || {
        fs::write(&output_path, optimized.as_bytes())
    }) {
        eprintln!("error: failed to write `{}`: {err}", output_path.display(),);
        return 2;
    }

    println!("wrote {}", output_path.display());
    profiler.print("optimize", &stages, total_start.elapsed());
    0
}

fn run_build(
    input: &Path,
    profile: bool,
    opt_level: Option<BuildOptLevel>,
    geas: GeasArgs,
    optimize_runs: Option<RunsTarget>,
    max_runtime_bytes: Option<MaxRuntimeBytesArg>,
) -> i32 {
    let opt_level = match resolve_build_opt_level(opt_level, optimize_runs, max_runtime_bytes) {
        Ok(level) => level,
        Err(err) => {
            eprintln!("error: {err}");
            return 1;
        }
    };
    let profiler = Profiler::start(profile);
    let total_start = Instant::now();
    let mut stages = Vec::new();

    let source = match measure_stage(&mut stages, "read", || read_source(input)) {
        Ok(source) => source,
        Err(code) => return code,
    };
    let parsed = match measure_stage(&mut stages, "parse", || parse_or_report(input, &source)) {
        Ok(parsed) => parsed,
        Err(code) => return code,
    };
    if let Err(code) = measure_stage(&mut stages, "verify", || {
        verify_or_report(&parsed.module, VerificationLevel::Fast)
    }) {
        return code;
    }

    if parsed.module.ctx.triple.architecture != Architecture::Evm {
        if geas.output() != GeasOutput::Off {
            eprintln!("error: Geas output requires an EVM target");
            return 1;
        }
        if optimize_runs.is_some() {
            eprintln!("error: --optimize-runs requires an EVM target");
            return 1;
        }
        if max_runtime_bytes.is_some() {
            eprintln!("error: --max-runtime-bytes requires an EVM target");
            return 1;
        }
        let object = match measure_stage(&mut stages, "codegen", || {
            Compile::new(parsed.module, CraneliftObjectBackend::new())
                .with_opt_level(opt_level.codegen())
                .compile()
        }) {
            Ok(object) => object,
            Err(errors) => {
                eprintln!("error: native compilation failed:");
                for error in errors {
                    eprintln!("  {error:?}");
                }
                return 1;
            }
        };
        let output_path = output_path(input, "o");
        if let Err(err) = measure_stage(&mut stages, "write", || {
            fs::write(&output_path, object.as_bytes())
        }) {
            eprintln!("error: failed to write `{}`: {err}", output_path.display());
            return 2;
        }
        println!(
            "wrote {} ({} bytes)",
            output_path.display(),
            object.as_bytes().len()
        );
        profiler.print("build", &stages, total_start.elapsed());
        return 0;
    }

    let artifacts = match measure_stage(&mut stages, "codegen", || {
        compile_artifacts(
            parsed.module,
            opt_level,
            geas.output(),
            optimize_runs,
            max_runtime_bytes,
        )
    }) {
        Ok(artifacts) => artifacts,
        Err(code) => return code,
    };
    let artifact = match select_artifact(&artifacts) {
        Ok(artifact) => artifact,
        Err(err) => {
            eprintln!("error: {err}");
            return 1;
        }
    };
    let (section_name, section) = match select_section(artifact) {
        Ok(selection) => selection,
        Err(err) => {
            eprintln!("error: {err}");
            return 1;
        }
    };

    let bytecode_path = output_path(input, "evm.bin");
    if let Err(err) = measure_stage(&mut stages, "write", || {
        fs::write(&bytecode_path, &section.bytes)
    }) {
        eprintln!(
            "error: failed to write `{}`: {err}",
            bytecode_path.display()
        );
        return 2;
    }

    println!(
        "wrote {} (object `{}`, section `{}`, {} bytes)",
        bytecode_path.display(),
        artifact.object.0,
        section_name,
        section.bytes.len()
    );
    if geas.output() != GeasOutput::Off {
        let source = section
            .geas
            .as_ref()
            .expect("Geas output populates SectionArtifact::geas");
        let generator = geas_generator(env!("SONATINA_CLI_BUILD_REV"));
        let path = output_path(input, "evm.geas");
        if let Err(err) = measure_stage(&mut stages, "write_geas", || {
            let mut file = BufWriter::new(fs::File::create(&path)?);
            write!(file, "{}", source.display_with_header(Some(&generator)))?;
            file.flush()
        }) {
            eprintln!("error: failed to write `{}`: {err}", path.display());
            return 2;
        }
        println!("wrote {}", path.display());
    }
    profiler.print("build", &stages, total_start.elapsed());
    0
}

fn geas_generator(revision: &str) -> String {
    if revision.is_empty() {
        "Generated by Sonatina (https://github.com/fe-lang/sonatina)".to_owned()
    } else {
        format!("Generated by Sonatina {revision} (https://github.com/fe-lang/sonatina)")
    }
}

fn read_source(input: &Path) -> Result<String, i32> {
    fs::read_to_string(input).map_err(|err| {
        eprintln!("error: failed to read `{}`: {err}", input.display());
        2
    })
}

fn parse_or_report(input: &Path, source: &str) -> Result<ParsedModule, i32> {
    match parse_module(source) {
        Ok(parsed) => Ok(parsed),
        Err(errors) => {
            let mut stderr = io::stderr();
            let use_colors = stderr.is_terminal();
            let path = input.display().to_string();
            for error in errors {
                if error.print(&mut stderr, &path, source, use_colors).is_err() {
                    eprintln!("parse error: {error:?}");
                }
            }
            Err(1)
        }
    }
}

fn verify_or_report(module: &Module, level: VerificationLevel) -> Result<(), i32> {
    let report = verify_module(module, &VerifierConfig::for_level(level));
    if report.diagnostics.is_empty() {
        return Ok(());
    }

    eprintln!("{report}");
    if report.has_errors() { Err(1) } else { Ok(()) }
}

fn compile_artifacts(
    module: Module,
    opt_level: BuildOptLevel,
    geas: GeasOutput,
    optimize_runs: Option<RunsTarget>,
    max_runtime_bytes: Option<MaxRuntimeBytesArg>,
) -> Result<Vec<ObjectArtifact>, i32> {
    let mut compile = EvmCompile::new(module)
        .with_opt_level(opt_level.codegen())
        .with_geas_output(geas)
        .with_optimize_runs(optimize_runs);
    if let Some(limit) = max_runtime_bytes {
        compile = compile.with_max_runtime_bytes(limit.into_option());
    }
    let effective_limit = compile.effective_max_runtime_bytes();
    let artifacts = compile.compile_with_post_opt(|_| {}).map_err(|errors| {
        eprintln!("error: object compilation failed:");
        for error in errors {
            eprintln!("  {error:?}");
        }
        1
    })?;
    if let Some(limit) = effective_limit {
        for overflow in runtime_section_overflows(compile.module(), &artifacts, limit) {
            eprintln!(
                "warning: object `{}` section `{}` is {} bytes, exceeding max runtime limit of {} bytes",
                overflow.object, overflow.section, overflow.bytes, overflow.limit
            );
        }
    }
    Ok(artifacts)
}

fn select_artifact(artifacts: &[ObjectArtifact]) -> Result<&ObjectArtifact, String> {
    if artifacts.is_empty() {
        return Err("no objects were compiled".to_string());
    }
    if artifacts.len() == 1 {
        return Ok(&artifacts[0]);
    }

    let mut matching = artifacts
        .iter()
        .filter(|artifact| artifact.object.0.as_str() == "Contract");
    match (matching.next(), matching.next()) {
        (Some(artifact), None) => Ok(artifact),
        _ => {
            let names = artifacts
                .iter()
                .map(|artifact| artifact.object.0.as_str().to_string())
                .collect::<Vec<_>>()
                .join(", ");
            Err(format!(
                "multiple objects found ({names}); unable to choose output object"
            ))
        }
    }
}

fn select_section(artifact: &ObjectArtifact) -> Result<(&str, &SectionArtifact), String> {
    if let Some((name, section)) = artifact
        .sections
        .iter()
        .find(|(name, _)| name.0.as_str() == "init")
    {
        return Ok((name.0.as_str(), section));
    }
    if let Some((name, section)) = artifact
        .sections
        .iter()
        .find(|(name, _)| name.0.as_str() == "runtime")
    {
        return Ok((name.0.as_str(), section));
    }
    if artifact.sections.len() == 1
        && let Some((name, section)) = artifact.sections.iter().next()
    {
        return Ok((name.0.as_str(), section));
    }

    let names = artifact
        .sections
        .keys()
        .map(|name| name.0.as_str().to_string())
        .collect::<Vec<_>>()
        .join(", ");
    Err(format!(
        "object `{}` has multiple sections ({names}); unable to choose output section",
        artifact.object.0
    ))
}

fn optimized_output_path(input: &Path) -> PathBuf {
    with_suffix_before_ext(input, ".opt", "sntn")
}

fn output_path(input: &Path, ext: &str) -> PathBuf {
    let parent = input.parent().unwrap_or_else(|| Path::new("."));
    let stem = input
        .file_stem()
        .and_then(|stem| stem.to_str())
        .unwrap_or("output");
    parent.join(format!("{stem}.{ext}"))
}

fn with_suffix_before_ext(input: &Path, suffix: &str, fallback_ext: &str) -> PathBuf {
    let parent = input.parent().unwrap_or_else(|| Path::new("."));
    let stem = input
        .file_stem()
        .and_then(|stem| stem.to_str())
        .unwrap_or("output");
    let ext = input.extension().and_then(|ext| ext.to_str());
    match ext {
        Some(ext) => parent.join(format!("{stem}{suffix}.{ext}")),
        None => parent.join(format!("{stem}{suffix}.{fallback_ext}")),
    }
}

#[derive(Debug)]
struct StageTiming {
    name: &'static str,
    elapsed: Duration,
}

fn measure_stage<T>(stages: &mut Vec<StageTiming>, name: &'static str, f: impl FnOnce() -> T) -> T {
    let start = Instant::now();
    let result = f();
    stages.push(StageTiming {
        name,
        elapsed: start.elapsed(),
    });
    result
}

struct Profiler {
    enabled: bool,
    layer: SpanStatsLayer,
}

impl Profiler {
    fn start(enabled: bool) -> Self {
        let layer = SpanStatsLayer::default();
        if enabled {
            let subscriber = Registry::default().with(layer.clone());
            if let Err(err) = tracing::subscriber::set_global_default(subscriber) {
                eprintln!("warning: failed to install tracing subscriber for profile mode: {err}");
                return Self {
                    enabled: false,
                    layer,
                };
            }
        }
        Self { enabled, layer }
    }

    fn print(&self, command: &str, stages: &[StageTiming], total: Duration) {
        if !self.enabled {
            return;
        }

        println!("profile `{command}`:");
        println!("  total {:>12.3} ms", to_ms(total));
        for stage in stages {
            println!("  {:<8} {:>12.3} ms", stage.name, to_ms(stage.elapsed));
        }

        let mut snapshot = self.layer.snapshot();
        snapshot.stats.sort_by_key(|right| Reverse(right.1.total));

        println!("  top spans:");
        for (name, stat) in snapshot
            .stats
            .iter()
            .filter(|(name, _)| name.starts_with("sonatina."))
            .take(20)
        {
            println!(
                "    {:<52} total={:>10.3} ms count={:>6} avg={:>8.3} ms max={:>8.3} ms",
                name,
                to_ms(stat.total),
                stat.count,
                to_ms(stat.avg()),
                to_ms(stat.max),
            );
        }

        let mut pass_stats = snapshot
            .stats
            .iter()
            .filter(|(name, _)| name.starts_with("sonatina.optim.pipeline.pass."))
            .collect::<Vec<_>>();
        pass_stats.sort_by_key(|right| Reverse(right.1.total));

        if !pass_stats.is_empty() {
            println!("  optimization passes:");
            for (name, stat) in pass_stats {
                println!(
                    "    {:<52} total={:>10.3} ms count={:>6} avg={:>8.3} ms max={:>8.3} ms",
                    name,
                    to_ms(stat.total),
                    stat.count,
                    to_ms(stat.avg()),
                    to_ms(stat.max),
                );
            }
        }

        print_span_timeline(&snapshot.spans);
    }
}

fn to_ms(duration: Duration) -> f64 {
    duration.as_secs_f64() * 1000.0
}

#[derive(Default, Clone)]
struct SpanStatsLayer {
    state: Arc<Mutex<SpanState>>,
}

impl SpanStatsLayer {
    fn snapshot(&self) -> ProfileSnapshot {
        let state = self.state.lock().unwrap();
        ProfileSnapshot {
            stats: state
                .stats
                .iter()
                .map(|(name, stat)| (name.clone(), *stat))
                .collect(),
            spans: state.spans.clone(),
        }
    }
}

#[derive(Default)]
struct SpanState {
    next_serial: u64,
    live: HashMap<Id, SpanOpen>,
    stats: HashMap<String, SpanStat>,
    spans: Vec<CompletedSpan>,
}

struct ProfileSnapshot {
    stats: Vec<(String, SpanStat)>,
    spans: Vec<CompletedSpan>,
}

#[derive(Debug)]
struct SpanOpen {
    serial: u64,
    parent_serial: Option<u64>,
    name: String,
    opened: Instant,
}

#[derive(Debug, Clone)]
struct CompletedSpan {
    serial: u64,
    parent_serial: Option<u64>,
    name: String,
    opened: Instant,
    elapsed: Duration,
}

#[derive(Debug, Default, Clone, Copy)]
struct SpanStat {
    count: u64,
    total: Duration,
    max: Duration,
}

impl SpanStat {
    fn add_sample(&mut self, sample: Duration) {
        self.count += 1;
        self.total += sample;
        if sample > self.max {
            self.max = sample;
        }
    }

    fn avg(self) -> Duration {
        if self.count == 0 {
            return Duration::ZERO;
        }
        Duration::from_secs_f64(self.total.as_secs_f64() / self.count as f64)
    }
}

impl<S> Layer<S> for SpanStatsLayer
where
    S: tracing::Subscriber + for<'span> LookupSpan<'span>,
{
    fn on_new_span(&self, attrs: &tracing::span::Attributes<'_>, id: &Id, ctx: Context<'_, S>) {
        let parent_id = attrs.parent().cloned().or_else(|| {
            if attrs.is_contextual() {
                ctx.current_span().id().cloned()
            } else {
                None
            }
        });

        let mut state = self.state.lock().unwrap();
        let parent_serial = parent_id
            .as_ref()
            .and_then(|parent_id| state.live.get(parent_id).map(|span| span.serial));
        let serial = state.next_serial;
        state.next_serial += 1;
        let span = SpanOpen {
            serial,
            parent_serial,
            name: attrs.metadata().name().to_string(),
            opened: Instant::now(),
        };
        state.live.insert(id.clone(), span);
    }

    fn on_close(&self, id: Id, _ctx: Context<'_, S>) {
        let mut state = self.state.lock().unwrap();
        let Some(open) = state.live.remove(&id) else {
            return;
        };
        let elapsed = open.opened.elapsed();
        state
            .stats
            .entry(open.name.clone())
            .or_default()
            .add_sample(elapsed);
        state.spans.push(CompletedSpan {
            serial: open.serial,
            parent_serial: open.parent_serial,
            name: open.name,
            opened: open.opened,
            elapsed,
        });
    }
}

fn print_span_timeline(spans: &[CompletedSpan]) {
    let mut ordered = spans
        .iter()
        .filter(|span| span.name.starts_with("sonatina."))
        .cloned()
        .collect::<Vec<_>>();
    ordered.sort_by(|left, right| {
        left.opened
            .cmp(&right.opened)
            .then(left.serial.cmp(&right.serial))
    });
    if ordered.is_empty() {
        return;
    }

    let parent_map = spans
        .iter()
        .map(|span| (span.serial, span.parent_serial))
        .collect::<HashMap<_, _>>();
    let included = ordered
        .iter()
        .map(|span| span.serial)
        .collect::<HashSet<_>>();
    let start = ordered[0].opened;

    println!(
        "  span timeline (execution order, {} spans):",
        ordered.len()
    );
    for span in ordered {
        let depth = span_depth(span.serial, &parent_map, &included);
        let indent = "  ".repeat(depth);
        let start_offset = to_ms(span.opened.duration_since(start));
        println!(
            "    +{:>10.3} ms {}{} ({:>9.3} ms)",
            start_offset,
            indent,
            span.name,
            to_ms(span.elapsed),
        );
    }
}

fn span_depth(
    serial: u64,
    parent_map: &HashMap<u64, Option<u64>>,
    included: &HashSet<u64>,
) -> usize {
    let mut depth = 0;
    let mut parent = parent_map.get(&serial).copied().flatten();
    while let Some(current) = parent {
        if included.contains(&current) {
            depth += 1;
        }
        parent = parent_map.get(&current).copied().flatten();
    }
    depth
}

#[cfg(test)]
mod tests {
    use std::{fs, path::PathBuf};

    use clap::Parser;
    use object::{Object, ObjectSymbol};

    use super::{
        BuildOptLevel, Cli, Command, MaxRuntimeBytesArg, RunsTarget, geas_generator,
        resolve_build_opt_level, run_build,
    };

    #[test]
    fn geas_cli_header_with_revision_and_without_it() {
        assert_eq!(
            geas_generator("012345abcd-dirty"),
            "Generated by Sonatina 012345abcd-dirty (https://github.com/fe-lang/sonatina)"
        );
        assert_eq!(
            geas_generator(""),
            "Generated by Sonatina (https://github.com/fe-lang/sonatina)"
        );
    }

    #[test]
    fn geas_cli_flag_is_opt_in_and_requires_evm() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        let evm = dir.join("stop.sntn");
        fs::write(
            &evm,
            r#"
target = "evm-ethereum-osaka"
func public %runtime() {
    block0:
        evm_stop;
}
object @Contract {
    section runtime {
        entry %runtime;
    }
}
"#,
        )
        .unwrap();
        let build = |input: &std::path::Path, flag: Option<&str>| {
            let mut args = vec!["sonatina", "build", input.to_str().unwrap()];
            if let Some(flag) = flag {
                args.push(flag);
            }
            let Cli {
                command:
                    Command::Build {
                        input,
                        profile,
                        opt_level,
                        geas,
                        optimize_runs,
                        max_runtime_bytes,
                    },
            } = Cli::try_parse_from(args).unwrap()
            else {
                panic!("expected build command")
            };
            assert_eq!(geas.emit_geas, flag == Some("--emit-geas"));
            assert_eq!(
                geas.emit_geas_structured,
                flag == Some("--emit-geas-structured")
            );
            run_build(
                &input,
                profile,
                opt_level,
                geas,
                optimize_runs,
                max_runtime_bytes,
            )
        };
        let listing = dir.join("stop.evm.geas");
        assert_eq!(build(&evm, None), 0);
        assert!(!listing.exists());
        let bytecode = fs::read(dir.join("stop.evm.bin")).unwrap();
        assert_eq!(build(&evm, Some("--emit-geas")), 0);
        assert_eq!(fs::read(dir.join("stop.evm.bin")).unwrap(), bytecode);
        let source = fs::read_to_string(&listing).unwrap();
        assert!(source.starts_with(";; Generated by Sonatina"));
        assert!(source.contains("#pragma target \"osaka\"\n"));
        assert!(source.ends_with("    stop\n"));

        assert!(!source.contains(";; block"));
        assert_eq!(build(&evm, Some("--emit-geas-structured")), 0);
        assert_eq!(fs::read(dir.join("stop.evm.bin")).unwrap(), bytecode);
        assert!(fs::read_to_string(listing).unwrap().contains(";; block"));
        assert!(
            Cli::try_parse_from([
                "sonatina",
                "build",
                "--emit-geas",
                "--emit-geas-structured",
                "stop.sntn"
            ])
            .is_err()
        );

        let native = dir.join("native.sntn");
        fs::write(
            &native,
            "target = \"x86_64-unknown-native\"\n\nfunc public %entry() {\n    block0:\n        return;\n}\n",
        )
        .unwrap();
        assert_eq!(build(&native, Some("--emit-geas")), 1);
        assert_eq!(build(&native, Some("--emit-geas-structured")), 1);
        assert!(!dir.join("native.o").exists());
        assert!(!dir.join("native.evm.geas").exists());
    }

    #[test]
    fn build_writes_an_object_file_for_a_native_target() {
        let arch = if cfg!(target_arch = "aarch64") {
            "aarch64"
        } else {
            "x86_64"
        };
        let dir = std::env::temp_dir().join(format!("sonatina-cli-native-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let input = dir.join("add.sntn");
        fs::write(
            &input,
            format!(
                "target = \"{arch}-unknown-native\"\n\nfunc public %add(v0.i64, v1.i64) -> i64 {{\n    block0:\n        v2.i64 = add v0 v1;\n        return v2;\n}}\n"
            ),
        )
        .unwrap();
        assert_eq!(
            run_build(
                &input,
                false,
                Some(BuildOptLevel::O2),
                Default::default(),
                None,
                None
            ),
            0
        );
        let bytes = fs::read(dir.join("add.o")).unwrap();
        let object = object::File::parse(&*bytes).unwrap();
        assert!(object.symbols().any(|symbol| {
            symbol
                .name()
                .is_ok_and(|name| name.trim_start_matches('_') == "add")
        }));
    }

    #[test]
    fn build_defaults_to_o0() {
        let cli = Cli::try_parse_from(["sonatina", "build", "foo.sntn"]).unwrap();
        match cli.command {
            Command::Build {
                input,
                opt_level,
                optimize_runs,
                max_runtime_bytes,
                ..
            } => {
                assert_eq!(input, PathBuf::from("foo.sntn"));
                assert_eq!(
                    resolve_build_opt_level(opt_level, optimize_runs, max_runtime_bytes),
                    Ok(BuildOptLevel::O0)
                );
            }
            _ => panic!("expected build command"),
        }
    }

    #[test]
    fn build_accepts_concatenated_o2() {
        let cli = Cli::try_parse_from(["sonatina", "build", "foo.sntn", "-O2"]).unwrap();
        match cli.command {
            Command::Build {
                input,
                opt_level,
                optimize_runs,
                max_runtime_bytes,
                ..
            } => {
                assert_eq!(input, PathBuf::from("foo.sntn"));
                assert_eq!(
                    resolve_build_opt_level(opt_level, optimize_runs, max_runtime_bytes),
                    Ok(BuildOptLevel::O2)
                );
            }
            _ => panic!("expected build command"),
        }
    }

    #[test]
    fn build_accepts_o1_and_os() {
        let cli = Cli::try_parse_from(["sonatina", "build", "foo.sntn", "-O1"]).unwrap();
        match cli.command {
            Command::Build {
                opt_level,
                optimize_runs,
                max_runtime_bytes,
                ..
            } => assert_eq!(
                resolve_build_opt_level(opt_level, optimize_runs, max_runtime_bytes),
                Ok(BuildOptLevel::O1)
            ),
            _ => panic!("expected build command"),
        }

        let cli = Cli::try_parse_from(["sonatina", "build", "foo.sntn", "-Os"]).unwrap();
        match cli.command {
            Command::Build {
                opt_level,
                optimize_runs,
                max_runtime_bytes,
                ..
            } => assert_eq!(
                resolve_build_opt_level(opt_level, optimize_runs, max_runtime_bytes),
                Ok(BuildOptLevel::Os)
            ),
            _ => panic!("expected build command"),
        }
    }

    #[test]
    fn build_accepts_optimize_runs_finite_and_max_and_max_runtime_bytes() {
        let cli = Cli::try_parse_from([
            "sonatina",
            "build",
            "foo.sntn",
            "--optimize-runs",
            "max",
            "--max-runtime-bytes",
            "20000",
        ])
        .unwrap();
        match cli.command {
            Command::Build {
                opt_level,
                optimize_runs,
                max_runtime_bytes,
                ..
            } => {
                assert_eq!(optimize_runs, Some(RunsTarget::MaxRuntime));
                assert_eq!(max_runtime_bytes, Some(MaxRuntimeBytesArg::Limit(20_000)));
                assert_eq!(
                    resolve_build_opt_level(opt_level, optimize_runs, max_runtime_bytes),
                    Ok(BuildOptLevel::O2)
                );
            }
            _ => panic!("expected build command"),
        }

        let cli = Cli::try_parse_from([
            "sonatina",
            "build",
            "foo.sntn",
            "-O2",
            "--optimize-runs",
            "200",
            "--max-runtime-bytes",
            "none",
        ])
        .unwrap();
        match cli.command {
            Command::Build {
                opt_level,
                optimize_runs,
                max_runtime_bytes,
                ..
            } => {
                assert_eq!(optimize_runs, Some(RunsTarget::Finite(200)));
                assert_eq!(max_runtime_bytes, Some(MaxRuntimeBytesArg::Unlimited));
                assert_eq!(
                    resolve_build_opt_level(opt_level, optimize_runs, max_runtime_bytes),
                    Ok(BuildOptLevel::O2)
                );
            }
            _ => panic!("expected build command"),
        }

        assert!(
            resolve_build_opt_level(Some(BuildOptLevel::O0), Some(RunsTarget::Finite(200)), None)
                .is_err()
        );
        assert!(
            resolve_build_opt_level(Some(BuildOptLevel::Os), Some(RunsTarget::Finite(0)), None)
                .is_err()
        );
        assert!(
            resolve_build_opt_level(
                Some(BuildOptLevel::O0),
                None,
                Some(MaxRuntimeBytesArg::Limit(100))
            )
            .is_err()
        );
        assert!(
            resolve_build_opt_level(None, None, Some(MaxRuntimeBytesArg::Limit(100))).is_err(),
            "implicit -O 0 with --max-runtime-bytes must be rejected"
        );
    }

    #[test]
    fn build_rejects_unsupported_opt_level() {
        let err = Cli::try_parse_from(["sonatina", "build", "foo.sntn", "-O3"]).unwrap_err();
        assert!(
            err.to_string()
                .contains("supported build optimization levels are 0, 1, 2, and s")
        );
    }
}
