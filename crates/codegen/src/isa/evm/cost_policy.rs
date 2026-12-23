//! Unified EVM deploy-size vs. runtime-gas cost policy.
//!
//! Deploying one byte of EVM runtime bytecode costs 200 gas once
//! (`G_codedeposit`), and EIP-170 caps runtime bytecode at 24,576 bytes.
//! Under a finite expected execution count `N` (`RunsTarget::Finite(N)`),
//! a transformation that saves `gas_saved` gas per execution and changes
//! runtime size by `bytes_added` reduces lifecycle gas (`deploy + N * exec`)
//! when:
//!
//! ```text
//! gas_saved * N > 200 * bytes_added
//! ```
//!
//! Under `RunsTarget::MaxRuntime`, any gas-saving transformation is eligible
//! and ranked by gas saved per added byte within `max_runtime_bytes`.

use std::{cmp::Ordering, fmt, str::FromStr};

use sonatina_ir::module::FuncHints;

/// Deployment gas charged per byte of runtime bytecode (`G_codedeposit`).
pub const EVM_CODE_DEPOSIT_GAS_PER_BYTE: i128 = 200;

/// EIP-170 maximum deployed runtime bytecode size in bytes.
pub const EIP170_RUNTIME_LIMIT: usize = 24_576;

/// Headroom for finite run counts, subtracted during IR-level
/// budgeting so layout and stack scheduling land below 24,576 bytes on the
/// first pass.
pub const INITIAL_RUNTIME_BUDGET_HEADROOM: usize = 1_024;

/// Default proactive IR byte budget for a finite run count.
pub const INITIAL_RUNTIME_BUDGET: usize = EIP170_RUNTIME_LIMIT - INITIAL_RUNTIME_BUDGET_HEADROOM;

/// Divisor applied to `RunsTarget` for functions marked `FuncHints::COLD`.
pub const COLD_FUNC_RUNS_DIVISOR: u64 = 16;

/// Effective finite runs assigned to `FuncHints::COLD` functions under
/// `RunsTarget::MaxRuntime` so cold helpers stay compact instead of consuming
/// EIP-170 headroom needed by hot paths.
pub const COLD_FUNC_MAX_RUNTIME_RUNS: u64 = 16;

/// How the EVM optimizer trades runtime gas against deployed bytecode size.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RunsTarget {
    /// Minimize total lifecycle gas: `200 * deploy_bytes + runs * exec_gas`.
    /// - `0`: pure deploy-size minimization (matches `-Os`).
    /// - `200`: balanced default.
    /// - `10_000+`: runtime-gas-focused.
    Finite(u64),
    /// Maximize runtime gas savings subject to `max_runtime_bytes` (knapsack
    /// mode: rank profitable transforms by `gas_saved / bytes_added` until the
    /// runtime size budget is filled).
    MaxRuntime,
}

impl RunsTarget {
    pub const fn is_min_size(self) -> bool {
        matches!(self, Self::Finite(0))
    }

    pub const fn is_max_runtime(self) -> bool {
        matches!(self, Self::MaxRuntime)
    }

    /// Returns whether a transformation with `gas_saved` per execution and
    /// `bytes_added` runtime bytes is profitable under `self`.
    pub const fn pays(self, gas_saved: i64, bytes_added: i64) -> bool {
        match self {
            Self::Finite(runs) => {
                let runtime_gain = (gas_saved as i128) * (runs as i128);
                let deploy_cost = EVM_CODE_DEPOSIT_GAS_PER_BYTE * (bytes_added as i128);
                runtime_gain > deploy_cost
            }
            Self::MaxRuntime => gas_saved > 0 || (bytes_added < 0 && gas_saved >= 0),
        }
    }

    /// Exact fixed-point version of [`Self::pays`] where `gas_saved_scaled` is
    /// `gas_saved * freq_scale`.
    pub const fn pays_scaled(
        self,
        gas_saved_scaled: i128,
        bytes_added: i64,
        freq_scale: i128,
    ) -> bool {
        match self {
            Self::Finite(runs) => {
                let runtime_gain = gas_saved_scaled.saturating_mul(runs as i128);
                let deploy_cost = EVM_CODE_DEPOSIT_GAS_PER_BYTE
                    .saturating_mul(bytes_added as i128)
                    .saturating_mul(freq_scale);
                runtime_gain > deploy_cost
            }
            Self::MaxRuntime => gas_saved_scaled > 0 || (bytes_added < 0 && gas_saved_scaled >= 0),
        }
    }

    /// Returns whether replacing a sequence of `(old_gas, old_bytes)` with
    /// `(new_gas, new_bytes)` strictly improves lifecycle cost under `self`.
    pub fn compare_cost(self, a: (u32, u32), b: (u32, u32)) -> Ordering {
        let (a_gas, a_bytes) = a;
        let (b_gas, b_bytes) = b;
        match self {
            Self::Finite(0) => a_bytes.cmp(&b_bytes).then_with(|| a_gas.cmp(&b_gas)),
            Self::Finite(runs) => {
                let score = |gas: u32, bytes: u32| -> u128 {
                    u128::from(gas)
                        .saturating_mul(u128::from(runs))
                        .saturating_add(u128::from(bytes).saturating_mul(200))
                };
                score(a_gas, a_bytes)
                    .cmp(&score(b_gas, b_bytes))
                    .then_with(|| a_bytes.cmp(&b_bytes))
                    .then_with(|| a_gas.cmp(&b_gas))
            }
            Self::MaxRuntime => a_gas.cmp(&b_gas).then_with(|| a_bytes.cmp(&b_bytes)),
        }
    }

    /// Scales `self` by a function's static hints (`FuncHints::COLD`).
    pub const fn for_func_hints(self, hints: FuncHints) -> Self {
        if !hints.contains(FuncHints::COLD) {
            return self;
        }
        match self {
            Self::Finite(0) => Self::Finite(0),
            Self::Finite(n) => Self::Finite(n / COLD_FUNC_RUNS_DIVISOR),
            Self::MaxRuntime => Self::Finite(COLD_FUNC_MAX_RUNTIME_RUNS),
        }
    }
}

impl fmt::Display for RunsTarget {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Finite(n) => write!(f, "{n}"),
            Self::MaxRuntime => write!(f, "max"),
        }
    }
}

impl FromStr for RunsTarget {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        if s.eq_ignore_ascii_case("max") {
            return Ok(Self::MaxRuntime);
        }
        s.parse::<u64>()
            .map(Self::Finite)
            .map_err(|_| format!("expected a non-negative integer or `max`, got `{s}`"))
    }
}

/// Unified EVM optimization policy shared across IR passes and backend lowering.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct EvmCostPolicy {
    pub target_runs: RunsTarget,
    /// Hard ceiling per deployed runtime section (default: `Some(24_576)` for EIP-170).
    pub max_runtime_bytes: Option<usize>,
}

impl Default for EvmCostPolicy {
    fn default() -> Self {
        Self::balanced()
    }
}

impl EvmCostPolicy {
    /// Pure deploy-size minimization (`runs = 0`), subject to EIP-170.
    pub const fn min_size() -> Self {
        Self {
            target_runs: RunsTarget::Finite(0),
            max_runtime_bytes: Some(EIP170_RUNTIME_LIMIT),
        }
    }

    /// Balanced lifecycle optimization (`runs = 200`), subject to EIP-170.
    pub const fn balanced() -> Self {
        Self {
            target_runs: RunsTarget::Finite(200),
            max_runtime_bytes: Some(EIP170_RUNTIME_LIMIT),
        }
    }

    /// Lifecycle optimization for an explicit expected execution count `runs`.
    pub const fn for_runs(runs: u64) -> Self {
        Self {
            target_runs: RunsTarget::Finite(runs),
            max_runtime_bytes: Some(EIP170_RUNTIME_LIMIT),
        }
    }

    /// Lifecycle optimization for a [`RunsTarget`] (`Finite(N)` or `MaxRuntime`).
    pub const fn for_target(target_runs: RunsTarget) -> Self {
        Self {
            target_runs,
            max_runtime_bytes: Some(EIP170_RUNTIME_LIMIT),
        }
    }

    /// Maximize runtime gas savings subject to EIP-170.
    pub const fn max_runtime() -> Self {
        Self {
            target_runs: RunsTarget::MaxRuntime,
            max_runtime_bytes: Some(EIP170_RUNTIME_LIMIT),
        }
    }

    pub const fn with_max_runtime_bytes(mut self, max_runtime_bytes: Option<usize>) -> Self {
        self.max_runtime_bytes = max_runtime_bytes;
        self
    }

    pub const fn is_min_size(&self) -> bool {
        self.target_runs.is_min_size()
    }

    /// Returns a size-recovery copy of `self` (`Finite(0)`) preserving the same
    /// `max_runtime_bytes` ceiling.
    pub const fn for_size_recovery(&self) -> Self {
        Self {
            target_runs: RunsTarget::Finite(0),
            max_runtime_bytes: self.max_runtime_bytes,
        }
    }

    /// Initial IR budget for runtime growth. Maximum runs allows profitable
    /// expansions up to the full estimate. The backend checks emitted sizes
    /// and retries on overflow. Finite runs reserve space for layout and stack
    /// routing to reduce the chance of needing a second compilation.
    pub const fn proactive_runtime_budget(&self) -> usize {
        match self.max_runtime_bytes {
            Some(limit) if self.target_runs.is_max_runtime() => limit,
            Some(0) => 0,
            Some(limit) => {
                let headroom = if limit > INITIAL_RUNTIME_BUDGET_HEADROOM {
                    INITIAL_RUNTIME_BUDGET_HEADROOM
                } else {
                    limit / 8
                };
                let budget = limit.saturating_sub(headroom);
                if budget == 0 { 1 } else { budget }
            }
            None => usize::MAX,
        }
    }

    pub const fn pays(&self, gas_saved: i64, bytes_added: i64) -> bool {
        self.target_runs.pays(gas_saved, bytes_added)
    }

    pub const fn effective_runs_for_hints(&self, hints: FuncHints) -> RunsTarget {
        self.target_runs.for_func_hints(hints)
    }
}

/// Returns the smallest `runs` value at which a gas-saving transformation
/// becomes profitable (`gas_saved * runs > 200 * bytes_added`).
///
/// Returns `Some(0)` if the transformation shrinks code without losing gas,
/// `Some(1)` if it saves gas with zero growth, and `None` when `gas_saved <= 0`
/// (including size-saving transforms with negative `gas_saved`, which only pay
/// *below* an upper-bound run count rather than above a minimum).
pub fn breakeven_runs(gas_saved: i64, bytes_added: i64) -> Option<u64> {
    if bytes_added < 0 && gas_saved >= 0 {
        return Some(0);
    }
    if bytes_added == 0 {
        return (gas_saved > 0).then_some(1);
    }
    if gas_saved <= 0 {
        return None;
    }
    let deploy_cost = EVM_CODE_DEPOSIT_GAS_PER_BYTE * i128::from(bytes_added);
    let g = i128::from(gas_saved);
    let needed = deploy_cost / g + 1;
    u64::try_from(needed).ok()
}

/// Returns whether a section named `name` inside an object is a deployed
/// runtime section subject to EIP-170's 24,576-byte limit.
///
/// Sections named `"init"` are initcode (subject to EIP-3860's 49,152-byte
/// limit, not EIP-170), even when embedded by a factory contract.
pub fn is_runtime_section_name(
    name: &str,
    has_init_section: bool,
    is_embedded_by_another: bool,
) -> bool {
    name != "init" && (name == "runtime" || is_embedded_by_another || has_init_section)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn runs_target_parsing_and_display() {
        assert_eq!("0".parse::<RunsTarget>(), Ok(RunsTarget::Finite(0)));
        assert_eq!("200".parse::<RunsTarget>(), Ok(RunsTarget::Finite(200)));
        assert_eq!("max".parse::<RunsTarget>(), Ok(RunsTarget::MaxRuntime));
        assert_eq!("MAX".parse::<RunsTarget>(), Ok(RunsTarget::MaxRuntime));
        assert!("bogus".parse::<RunsTarget>().is_err());
        assert_eq!(RunsTarget::Finite(200).to_string(), "200");
        assert_eq!(RunsTarget::MaxRuntime.to_string(), "max");
    }

    #[test]
    fn payoff_threshold_matches_economic_formula() {
        // 10 bytes added -> 2,000 deploy gas; 50 gas saved per run -> breakeven at 41 runs
        assert_eq!(breakeven_runs(50, 10), Some(41));
        assert!(!RunsTarget::Finite(40).pays(50, 10));
        assert!(RunsTarget::Finite(41).pays(50, 10));
        assert!(RunsTarget::MaxRuntime.pays(50, 10));

        // 100 bytes added -> 20,000 deploy gas; 100 gas saved -> breakeven at 201 runs
        assert_eq!(breakeven_runs(100, 100), Some(201));
        assert!(!RunsTarget::Finite(200).pays(100, 100));
        assert!(RunsTarget::Finite(201).pays(100, 100));

        // Shrinking code pays even at runs = 0 and MaxRuntime
        assert!(RunsTarget::Finite(0).pays(0, -1));
        assert!(RunsTarget::MaxRuntime.pays(0, -1));
        assert!(RunsTarget::Finite(1).pays(10, -5));
        assert_eq!(breakeven_runs(10, -5), Some(0));

        // Zero growth with positive savings pays at runs >= 1, not runs = 0
        assert!(!RunsTarget::Finite(0).pays(10, 0));
        assert!(RunsTarget::Finite(1).pays(10, 0));
        assert!(RunsTarget::MaxRuntime.pays(10, 0));
        assert_eq!(breakeven_runs(10, 0), Some(1));

        // Size-saving transform costing 12 gas to save 10 bytes pays up to 166 runs
        assert!(RunsTarget::Finite(166).pays(-12, -10));
        assert!(!RunsTarget::Finite(167).pays(-12, -10));
        assert!(!RunsTarget::MaxRuntime.pays(-12, -10));

        // Positive growth with zero or negative gas saved never pays
        assert!(!RunsTarget::Finite(u64::MAX).pays(0, 1));
        assert!(!RunsTarget::MaxRuntime.pays(0, 1));
        assert!(!RunsTarget::MaxRuntime.pays(-10, 1));
        assert_eq!(breakeven_runs(0, 1), None);
        assert_eq!(breakeven_runs(-10, 1), None);
    }

    #[test]
    fn compare_cost_respects_runs_target() {
        // Plan A: 3 gas, 32 bytes (plain PUSH31); Plan B: 9 gas, 5 bytes (SHL)
        let plain = (3, 32);
        let shifted = (9, 5);
        // At runs = 0 (min size): shifted (5 B) beats plain (32 B).
        assert_eq!(
            RunsTarget::Finite(0).compare_cost(shifted, plain),
            Ordering::Less
        );
        // At runs = 200: shifted = 1800 + 1000 = 2800 vs plain = 600 + 6400 = 7000 -> shifted wins.
        assert_eq!(
            RunsTarget::Finite(200).compare_cost(shifted, plain),
            Ordering::Less
        );
        // At runs = 1000: shifted = 9000 + 1000 = 10000 vs plain = 3000 + 6400 = 9400 -> plain wins.
        assert_eq!(
            RunsTarget::Finite(1000).compare_cost(plain, shifted),
            Ordering::Less
        );
        // At MaxRuntime: plain (3 gas) beats shifted (9 gas).
        assert_eq!(
            RunsTarget::MaxRuntime.compare_cost(plain, shifted),
            Ordering::Less
        );
    }

    #[test]
    fn cold_hints_scale_target_down() {
        assert_eq!(
            RunsTarget::Finite(320).for_func_hints(FuncHints::COLD),
            RunsTarget::Finite(20)
        );
        assert_eq!(
            RunsTarget::MaxRuntime.for_func_hints(FuncHints::COLD),
            RunsTarget::Finite(COLD_FUNC_MAX_RUNTIME_RUNS)
        );
        assert_eq!(
            RunsTarget::Finite(320).for_func_hints(FuncHints::empty()),
            RunsTarget::Finite(320)
        );
    }

    #[test]
    fn maximum_runs_uses_the_full_runtime_budget() {
        let policy = EvmCostPolicy::max_runtime();
        assert_eq!(policy.proactive_runtime_budget(), EIP170_RUNTIME_LIMIT);
        for limit in [0, 500, 18_432] {
            let capped = policy.with_max_runtime_bytes(Some(limit));
            assert_eq!(capped.proactive_runtime_budget(), limit);
        }
        assert_eq!(
            policy
                .with_max_runtime_bytes(None)
                .proactive_runtime_budget(),
            usize::MAX
        );
        assert_eq!(
            EvmCostPolicy::for_runs(u64::MAX).proactive_runtime_budget(),
            INITIAL_RUNTIME_BUDGET
        );
    }

    #[test]
    fn proactive_runtime_budget_handles_small_caps() {
        assert_eq!(
            EvmCostPolicy::balanced().proactive_runtime_budget(),
            EIP170_RUNTIME_LIMIT - INITIAL_RUNTIME_BUDGET_HEADROOM
        );
        assert_eq!(
            EvmCostPolicy::balanced()
                .with_max_runtime_bytes(Some(500))
                .proactive_runtime_budget(),
            438
        );
        assert_eq!(
            EvmCostPolicy::balanced()
                .with_max_runtime_bytes(Some(1))
                .proactive_runtime_budget(),
            1
        );
        assert_eq!(
            EvmCostPolicy::balanced()
                .with_max_runtime_bytes(Some(0))
                .proactive_runtime_budget(),
            0
        );
        assert_eq!(
            EvmCostPolicy::balanced()
                .with_max_runtime_bytes(None)
                .proactive_runtime_budget(),
            usize::MAX
        );
    }
}
