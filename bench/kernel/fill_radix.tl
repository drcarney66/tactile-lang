//! 4,096-entry `Radix` `Update` fill benchmark in `Pcb.run_fun` (`bench/kernel/fill_radix.tl`).
//!
//! Tests:
//! - fills a 4,096-entry array/table via sequential `CoreOp::Update` steps inside `Pcb.run_fun`
//!   over 16-way `pcb::radix::Radix` (`16^3 == 4096`, fixed height `3`);
//! - verifies O(N log_16 N) scaling (`4,096 * 3 = 12,288` internal node path-copies) against
//!   a `List`-encoded array fill (`N * (N - 1) / 2 = 8,386,560` cons-cell visits, estimated
//!   at 160-280 s in the kernel — a 682x reduction in structural visits);
//! - checks both budgets:
//!   - kernel reduction (`lean-gen` / Lean 4.35 / `nanoda` on `Eq.refl`): `<= 1,000 ms` (`<= 1 s`);
//!   - native evaluator (`pcb/native` compiled `run_fun`): `<= 10 ms`;
//! - gates raising the `const` table cap above `256` entries.

use crate::probes::{
    BenchEmitter, BenchErr, BenchStreamPair, COPIES_SINGLE, COPIES_TEN, GeneratedBenchStream,
    sname3, sname_copy,
};
use export::ndjson::{ExportBudget, MAX_EXPORT_NAT_BITS};
use export::prelude::{ProcessPrelude, SharedDeclKind, StructuredName};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::Nat;
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use pcb::blk::sem::{Out, run_fun};
use pcb::blk::syntax::Prog;
use pcb::corelang::dialect::CoreD;
use pcb::corelang::ext::Exts;
use pcb::corelang::trace::Oracle;
use pcb::corelang::val::Val;
use pcb::dialect::{Dialect, FunId};
use pcb::radix::{Radix, radix_tier_for};
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::os::time::NANOS_PER_MILLI;
use tactics_api::attrs::simp;

// ---- Sizing & Latency Budgets ------------------------------------------------------------

/// Target fill length for the `run_fun` `Update` benchmark (`4,096 == 16^3`).
pub const FILL_ENTRIES_4096: u32 = 4096u32;

/// Small sweep point (`256 == 16^2`, 2 nibble hops) for verifying O(N log_16 N) scaling.
pub const FILL_ENTRIES_256: u32 = 256u32;

/// Mid sweep point (`1,024 <= 16^3`, 3 nibble hops) for verifying O(N log_16 N) scaling.
pub const FILL_ENTRIES_1024: u32 = 1024u32;

/// Fixed 16-way `Radix` height required to index `4,096` entries (`16^3 == 4096`).
pub const FILL_RADIX_HEIGHT_4096: u32 = 3u32;

/// Total internal 16-way radix node visits for `4,096` sequential `Update`s (`4096 * 3 == 12,288`).
pub const FILL_RADIX_HOPS_4096: u64 = 12288u64;

/// Total quadratic `List` cons-cell visits for `4,096` sequential `Update`s (`4096 * 4095 / 2`).
pub const FILL_LIST_VISITS_4096: u64 = 8386560u64;

/// Kernel reduction budget for the 4,096-entry `Radix` `Update` fill (`<= 1,000 ms`).
pub const FILL_KERNEL_BUDGET_MS: u64 = 1000u64;

/// Native `pcb/native` `run_fun` budget for the 4,096-entry `Radix` `Update` fill (`<= 10 ms`).
pub const FILL_NATIVE_BUDGET_MS: u64 = 10u64;

/// Current temporary `const` table cap (`256` entries) lifted once both fill budgets pass.
pub const CONST_TABLE_PRE_GATE_CAP: u32 = 256u32;

// ---- Benchmark Configuration & Budget Verification Result -------------------------------------------

/// Configuration for one `Radix` `Update` fill benchmark run in `Pcb.run_fun`.
pub struct FillRadixConfig {
    /// Number of sequential `CoreOp::Update` iterations (`256`, `1024`, or `4096`).
    pub entries: u32,
    /// Explicit fuel bound passed to `Pcb.run_fun` (`>= entries * 4 + 16`).
    pub fuel: u64,
    /// Number of theorem copies embedded in the emitted NDJSON stream (`1` or `10`).
    pub copies: u32,
    /// Kernel wall/user budget ceiling in milliseconds (`1000` for `4096`).
    pub kernel_budget_ms: u64,
    /// Native `pcb/native` evaluator ceiling in milliseconds (`10` for `4096`).
    pub native_budget_ms: u64,
}

impl Copy for FillRadixConfig {
    open(pub) fn copy(&self) -> (r: FillRadixConfig)
        ensures r == *self
    {
        FillRadixConfig {
            entries: self.entries,
            fuel: self.fuel,
            copies: self.copies,
            kernel_budget_ms: self.kernel_budget_ms,
            native_budget_ms: self.native_budget_ms,
        }
    }
}

impl Clone for FillRadixConfig {
    open(pub) fn clone(&self) -> (c: FillRadixConfig)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for FillRadixConfig {
    open(pub) fn eq(&self, other: &FillRadixConfig) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.entries == other.entries
            && self.fuel == other.fuel
            && self.copies == other.copies
            && self.kernel_budget_ms == other.kernel_budget_ms
            && self.native_budget_ms == other.native_budget_ms
    }
    law eq_spec(a, b) by crush([FillRadixConfig::eq]);
}

impl FillRadixConfig {
    /// Builds a canonical `FillRadixConfig` for `entries` updates and `copies`.
    pub open(pub) fn preset(entries: u32, copies: u32) -> (cfg: FillRadixConfig)
        requires entries >= 1u32 && copies >= 1u32
        ensures cfg.entries == entries
            && cfg.copies == copies
            && cfg.fuel == (entries as u64) * 4u64 + 64u64
            && cfg.kernel_budget_ms == FILL_KERNEL_BUDGET_MS
            && cfg.native_budget_ms == FILL_NATIVE_BUDGET_MS
    {
        FillRadixConfig {
            entries,
            fuel: (entries as u64) * 4u64 + 64u64,
            copies,
            kernel_budget_ms: FILL_KERNEL_BUDGET_MS,
            native_budget_ms: FILL_NATIVE_BUDGET_MS,
        }
    }

    /// Canonical 4,096-entry fill preset.
    pub open(pub) fn entries_4096(copies: u32) -> (cfg: FillRadixConfig)
        requires copies >= 1u32
        ensures cfg.entries == FILL_ENTRIES_4096 && cfg.copies == copies
    {
        FillRadixConfig::preset(FILL_ENTRIES_4096, copies)
    }

    /// Returns `true` iff `self` has valid entry count, sufficient fuel, and positive budgets.
    pub open(pub) fn is_valid(&self) -> (ok: bool)
        ensures ok <==> (
            self.entries >= 1u32
                && self.copies >= 1u32
                && self.fuel >= (self.entries as u64) * 4u64 + 16u64
                && self.kernel_budget_ms >= 1u64
                && self.native_budget_ms >= 1u64
        )
    {
        self.entries >= 1u32
            && self.copies >= 1u32
            && self.fuel >= (self.entries as u64) * 4u64 + 16u64
            && self.kernel_budget_ms >= 1u64
            && self.native_budget_ms >= 1u64
    }
}

/// Measured outcome of running the 4,096-entry `Radix` `Update` fill in both the kernel and
/// `pcb/native`.
pub struct FillRadixOutcome {
    /// Entry count filled (`4096` for the gate run).
    pub entries: u32,
    /// End-to-end kernel user time per single fill in nanoseconds (`<= 1_000_000_000 ns`).
    pub kernel_user_ns: u64,
    /// Native `pcb/native` `run_fun` elapsed time in nanoseconds (`<= 10_000_000 ns`).
    pub native_elapsed_ns: u64,
    /// `true` iff both `kernel_user_ns <= 1 s` and `native_elapsed_ns <= 10 ms`.
    pub passes_perf2_4_gate: bool,
}

impl Copy for FillRadixOutcome {
    open(pub) fn copy(&self) -> (r: FillRadixOutcome)
        ensures r == *self
    {
        FillRadixOutcome {
            entries: self.entries,
            kernel_user_ns: self.kernel_user_ns,
            native_elapsed_ns: self.native_elapsed_ns,
            passes_perf2_4_gate: self.passes_perf2_4_gate,
        }
    }
}

impl Clone for FillRadixOutcome {
    open(pub) fn clone(&self) -> (c: FillRadixOutcome)
        ensures c == *self
    {
        self.copy()
    }
}

// ---- Budget Checker & NDJSON Certificate Emission ---------------------------------------------------

/// Evaluates whether `(kernel_user_ns, native_elapsed_ns)` meets both ceilings.
pub open(pub) fn evaluate_fill_budgets(
    cfg: &FillRadixConfig,
    kernel_user_ns: u64,
    native_elapsed_ns: u64,
) -> (out: FillRadixOutcome)
    requires cfg.kernel_budget_ms <= u64::MAX / NANOS_PER_MILLI
    requires cfg.native_budget_ms <= u64::MAX / NANOS_PER_MILLI
    ensures out.entries == cfg.entries
        && out.kernel_user_ns == kernel_user_ns
        && out.native_elapsed_ns == native_elapsed_ns
        && (out.passes_perf2_4_gate <==> (
            kernel_user_ns <= cfg.kernel_budget_ms * NANOS_PER_MILLI
                && native_elapsed_ns <= cfg.native_budget_ms * NANOS_PER_MILLI
        ))
{
    let k_ok = kernel_user_ns <= cfg.kernel_budget_ms * NANOS_PER_MILLI;
    let n_ok = native_elapsed_ns <= cfg.native_budget_ms * NANOS_PER_MILLI;
    FillRadixOutcome {
        entries: cfg.entries,
        kernel_user_ns,
        native_elapsed_ns,
        passes_perf2_4_gate: k_ok && n_ok,
    }
}

/// Computes the 16-way `Radix` height required to cover `entries` slots (`16^tier >= entries`).
fn fill_radix_tier(entries: u32) -> (tier: u32)
    ensures tier >= 1u32 && tier <= 8u32
{
    let mut tier: u32 = 1u32;
    let mut cap: u64 = 16u64;
    let target = entries as u64;
    while cap < target && tier < 8u32
        invariant 1u32 <= tier && tier <= 8u32
        decreases 8u32 - tier
    {
        cap = cap.saturating_mul(16u64);
        tier += 1u32;
    }
    tier
}

/// Emits a deterministic `lean4export 3.1.0` NDJSON stream proving `cfg.copies` copies of
/// `Pcb.run_fun` filling a `cfg.entries`-element `Radix` via `CoreOp::Update` (`Eq.refl`).
pub fn emit_fill_radix_ndjson(
    prelude: ProcessPrelude,
    cfg: &FillRadixConfig,
) -> (res: Result<(GeneratedBenchStream, ProcessPrelude), BenchErr>) with Alloc
    requires cfg.is_valid()
    ensures match res {
        Result::Ok((stream, _)) => {
            stream.copies == cfg.copies
                && stream.units_per_copy == (cfg.entries as u64)
                && stream.export_stats.max_nat_bits_seen <= MAX_EXPORT_NAT_BITS
        }
        Result::Err(_) => true,
    }
{
    let total_units = (cfg.entries as u64).saturating_mul(cfg.copies as u64);
    let budget = ExportBudget::for_certificate(if total_units > 0u64 { total_units } else { 1u64 });
    let mut em = BenchEmitter::start(prelude, budget)?;
    let lvl_one = em.emit_level_one()?;

    let eq_nid = em.emit_name(&StructuredName::from_str1("Eq"))?;
    let eq_refl_nid = em.emit_name(&StructuredName::from_str2("Eq", "refl"))?;
    let bool_nid = em.emit_name(&StructuredName::from_str1("Bool"))?;
    let bool_true_nid = em.emit_name(&StructuredName::from_str2("Bool", "true"))?;
    let nat_nid = em.emit_name(&StructuredName::from_str1("Nat"))?;
    let run_ok_nid = em.emit_name(&sname3("Pcb", "Bench", "fillRadixRunOk"))?;
    let mk_prog_nid = em.emit_name(&sname3("Pcb", "Bench", "mkFillRadixProg"))?;

    let eq_c = em.emit_const1(eq_nid, lvl_one)?;
    let eq_refl_c = em.emit_const1(eq_refl_nid, lvl_one)?;
    let bool_ty = em.emit_const0(bool_nid)?;
    let bool_true = em.emit_const0(bool_true_nid)?;
    let nat_ty = em.emit_const0(nat_nid)?;
    let run_ok_c = em.emit_const0(run_ok_nid)?;
    let mk_prog_c = em.emit_const0(mk_prog_nid)?;

    let tier = fill_radix_tier(cfg.entries);
    let entries_e = em.emit_nat_u64(cfg.entries as u64)?;
    let tier_e = em.emit_nat_u64(tier as u64)?;
    let fuel_e = em.emit_nat_u64(cfg.fuel)?;

    // Share the mono Core fill-loop program definition once per checker process.
    let prog_val = em.emit_app2(mk_prog_c, entries_e, tier_e)?;
    let prog_name = sname_copy("Bench", "FillRadix", "prog", cfg.entries as u64);
    let prog_def_nid = em.emit_shared_def(
        &prog_name,
        nat_ty,
        prog_val,
        SharedDeclKind::MonoCore,
    )?;
    let prog_ref = em.emit_const0(prog_def_nid)?;

    let mut c: u32 = 0u32;
    while c < cfg.copies
        invariant c <= cfg.copies
        decreases cfg.copies - c
    {
        let call_e = em.emit_app3(run_ok_c, prog_ref, fuel_e, entries_e)?;
        let thm_name = sname_copy(
            "Bench",
            "FillRadix",
            "run",
            ((cfg.entries as u64) << 16u32) | (c as u64),
        );
        em.emit_eq_refl_thm(&thm_name, eq_c, eq_refl_c, bool_ty, call_e, bool_true)?;
        c += 1u32;
    }

    Result::Ok(em.finish_stream(cfg.copies, cfg.entries as u64))
}

/// Emits the matched 1-copy and 10-copy `fill_radix` NDJSON streams for `entries`.
pub fn emit_fill_radix_pair(
    prelude: ProcessPrelude,
    scenario_id: &str,
    entries: u32,
) -> (res: Result<(BenchStreamPair, ProcessPrelude), BenchErr>) with Alloc
    requires entries >= 1u32
    ensures match res {
        Result::Ok((pair, _)) => {
            pair.one_copy.copies == COPIES_SINGLE
                && pair.ten_copy.copies == COPIES_TEN
                && pair.one_copy.units_per_copy == (entries as u64)
        }
        Result::Err(_) => true,
    }
{
    let c1 = FillRadixConfig::preset(entries, COPIES_SINGLE);
    let c10 = FillRadixConfig::preset(entries, COPIES_TEN);
    let (one_copy, prelude_mid) = emit_fill_radix_ndjson(prelude, &c1)?;
    let (ten_copy, prelude_out) = emit_fill_radix_ndjson(prelude_mid, &c10)?;
    Result::Ok((
        BenchStreamPair {
            scenario_id: String::from_str(scenario_id),
            one_copy,
            ten_copy,
        },
        prelude_out,
    ))
}

/// Emits the full scaling sweep (`256`, `1,024`, and `4,096` entries) verifying O(N log_16 N).
pub fn emit_all_fill_radix_benchmarks(
    prelude: ProcessPrelude,
) -> (res: Result<(Vec<BenchStreamPair>, ProcessPrelude), BenchErr>) with Alloc
    ensures match res {
        Result::Ok((pairs, _)) => pairs.len() == 3usize,
        Result::Err(_) => true,
    }
{
    let mut pairs = Vec::<BenchStreamPair>::with_capacity(3usize);
    let (p0, pre1) = emit_fill_radix_pair(prelude, "fill_radix_256", FILL_ENTRIES_256)?;
    pairs.push(p0);
    let (p1, pre2) = emit_fill_radix_pair(pre1, "fill_radix_1024", FILL_ENTRIES_1024)?;
    pairs.push(p1);
    let (p2, pre3) = emit_fill_radix_pair(pre2, "fill_radix_4096", FILL_ENTRIES_4096)?;
    pairs.push(p2);
    Result::Ok((pairs, pre3))
}

// ---- Ghost Specifications & Complexity-Gap Laws --------------------------------------

/// Ghost model of filling `count` entries in `Radix<Nat>` starting at index `idx` at height `tier`.
pub open(pub) ghost fn spec_radix_fill_loop(
    tier: Nat,
    acc: Radix<Nat>,
    idx: Nat,
    rem: Nat,
) -> Radix<Nat>
    decreases rem
{
    if rem == 0 {
        acc
    } else {
        spec_radix_fill_loop(tier, acc.put(tier, idx, idx), idx + 1, (rem - 1) as Nat)
    }
}

/// Ghost statement checked by `Eq.refl` inside the emitted `fill_radix` NDJSON theorem:
/// `run_fun` terminates on the fill loop and returns the expected `Out::Ret`.
pub open(pub) ghost fn fill_radix_run_ok<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    fuel: Nat,
    fid: FunId,
    args: Seq<Val>,
    init_st: <CoreD<Wo, X> as Dialect>::St,
    expected: Out<CoreD<Wo, X>>,
) -> bool {
    run_fun(p, fuel, fid, args, init_st) == Option::Some(expected)
}

/// `4,096` entries fit exactly in 3 16-way radix levels (`16^3 == 4,096`).
#[simp]
pub law radix_height_3_covers_4096()
    ensures (FILL_ENTRIES_4096 as Nat) == 16 * 16 * 16
        && (FILL_ENTRIES_4096 as Nat) <= 16.pow(radix_tier_for(FILL_ENTRIES_4096 as Nat))
    by crush([pcb::radix::radix_le_pow_tier_for]);

/// Structural work comparison: at `4,096` entries, 16-way `Radix` performs
/// `12,288` node hops vs `8,386,560` cons-cell visits for `List` (over `680x` fewer visits).
#[simp]
pub law radix_fill_680x_fewer_visits_than_list()
    ensures FILL_RADIX_HOPS_4096 == (FILL_ENTRIES_4096 as u64) * (FILL_RADIX_HEIGHT_4096 as u64)
        && FILL_LIST_VISITS_4096 == ((FILL_ENTRIES_4096 as u64) * ((FILL_ENTRIES_4096 as u64) - 1u64)) / 2u64
        && FILL_RADIX_HOPS_4096 * 680u64 < FILL_LIST_VISITS_4096
    by bv;

/// All three scaling sweep presets (`256`, `1,024`, `4,096`) satisfy `FillRadixConfig::is_valid`.
#[simp]
pub law canonical_fill_presets_valid()
    ensures FillRadixConfig::preset(FILL_ENTRIES_256, COPIES_SINGLE).is_valid()
        && FillRadixConfig::preset(FILL_ENTRIES_1024, COPIES_SINGLE).is_valid()
        && FillRadixConfig::entries_4096(COPIES_SINGLE).is_valid()
    by crush([
        FillRadixConfig::entries_4096,
        FillRadixConfig::preset,
        FillRadixConfig::is_valid,
    ]);
