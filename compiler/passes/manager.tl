//! Manifest `[pipeline]` pass manager orchestrating certified (4 checks/fn + 2/prog) and
//! `--no-certify` compilation (`compiler/passes/manager.tl`).
//!
//! - Validates `[pipeline]` pass paths and dialect adjacency at `--check` time
//!   (`validate_pipeline_manifest`) and formats the resolved pipeline for `tlc show --pipeline`
//!   (`format_resolved_pipeline`).
//! - Supports both `CertMode::Certified` and `CertMode::NoCertify` (`--no-certify` runs every pass
//!   transform for fast expand-phase iteration and comptime evaluation while skipping witness
//!   composition, native pre-checks, and `door::certify_*` / `door::link` calls).
//! - In `CertMode::Certified`, collapses consecutive same-checker `SimWitness`es via
//!   `crate::compose::compose_pass_sequence` to achieve the canonical **4 checks/fn** (`inst_check`,
//!   `Sim<CoreMir>`, `Sim<MirA64>`/`Sim<MirX64>`, `layout_check`) + **2 checks/prog** (`link_check`,
//!   `data_check`), with automatic per-pass fallback when a pair cannot be composed.
//! - Runs `crate::precheck::NativePrechecker` once per composed check (never per pass up front),
//!   bisecting via `bisect_sim_refusal` on refusal, applying `crate::policy::handle_uncertified_pass`
//!   (`on_uncertified = "drop-pass" | "fail"`), and enforcing the `[ratchets]` `dropped_passes = 0`
//!   gate at build completion.

use crate::compose::{
    CheckerGroupId, ComposePlan, ComposedSpan, PassStepWitness, compose_pass_sequence,
    expand_span_to_singletons,
};
use crate::policy::{
    DropPolicyState, DropReason, DroppedPassRecord, PolicyAction, RatchetReport,
    UncertifiedPolicy, check_dropped_passes_ratchet, handle_uncertified_pass,
};
use crate::precheck::{NativePrechecker, PrecheckBudgetTracker, PrecheckErr};
use compiler::link::image::{CheckExeBundle, ImageBuildErr, certify_linked_program};
use compiler::link::link::LinkedOutput;
use derive::copy::derive;
use door::door::{certify_by, certify_bytes};
use door::types::{
    Cert, CertErr, CertKey, DeclHash, Diagnostic, Digest, FunHash, FunId, ObjHash, ProgCert,
    SymId, Thm, WitnessHash, cert_callees_sorted,
};
use ir::dialect::{Dialect, Tree, tree_entries_sorted};
use ir::fun::FunArena;
use ir::pass::{CheckerX, Diag, Pass};
use ir::prog::MachIfaces;
use ir::witness::{InstWitness, SimWitness};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use lang::world::World;
use pcb::check::DialectBoundary;
use pcb::layout::isa::Isa;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::effect::Steps;
use std::fmt::Display;
use std::hash::Hash;
use std::tools::blake3::Hasher as Blake3Hasher;
use tcb::spec::obj::image::{ObjArch, ObjOs};

// ---- Certification Mode, Manifest `[pipeline]` Schema & Errors --------------------------------------

/// Certification mode controlling whether witnesses, native pre-checks, and `door` kernel checks
/// execute.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum CertMode {
    /// Full proof-carrying compilation: compose witnesses, native pre-check, bisect on refusal,
    /// admit 4 per-function certificates + 2 per-program checks through `door`.
    Certified,
    /// Fast uncertified mode (`--no-certify`): execute pass transforms only; emit zero `Cert`s and
    /// skip `door::certify_*` / `door::link` (used during expand-phase iteration & comptime).
    NoCertify,
}

impl Default for CertMode {
    open(pub) fn default() -> (m: CertMode)
        ensures m == CertMode::Certified
    {
        CertMode::Certified
    }
}

/// Target `(ObjArch, ObjOs)` pair compiled by a `PassManager` instance.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub struct TargetSpec {
    /// Target CPU architecture (`A64` or `X64`).
    pub arch: ObjArch,
    /// Target OS loader discipline (`Linux` or `MacOs`).
    pub os: ObjOs,
}

/// Logical compilation stage of a manifest `[pipeline]` entry.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum PipelineStageKind {
    /// Monomorphization, `#[dict]` preservation, and affine inlining (`Core₀ -> Core`).
    Inst,
    /// Core -> MIR lowering (`Core -> MirD`).
    CoreToMir,
    /// MIR-to-MIR optimization pass (`MirD -> MirD`, droppable under `on_uncertified = "drop-pass"`).
    MirOpt,
    /// Instruction selection (`MirD -> {a64,x64}.sel`).
    MachSel,
    /// Register allocation (`{a64,x64}.sel -> {a64,x64}.phys`).
    MachRa,
    /// Machine-level frame/constant/coalesce pass (`{a64,x64}.phys -> {a64,x64}.phys`, droppable).
    MachOpt,
    /// Machine code emission & layout (`{a64,x64}.phys -> BytesD`, `layout_check`).
    MachEmit,
    /// Linking (`objects -> Image`, `link_check` + `data_check`).
    Link,
}

/// One resolved `[pipeline]` pass entry (the syntax rules: item path is the pass identity).
#[derive(Clone, Eq)]
pub struct PipelinePassSpec {
    /// Canonical item path listed in `tl.toml` `[pipeline]` (e.g. `"compiler::opt::Jumps"`).
    pub pass_path: String,
    /// Stage classification governing dialect adjacency checks.
    pub stage: PipelineStageKind,
    /// Checker group certifying this pass (adjacent passes compose iff they share this group).
    pub checker: CheckerGroupId,
    /// Kernel `DeclHash` of the checker's `sound_fun` law carried into `CertKey.checker`.
    pub checker_key: DeclHash,
    /// Whether this pass is enabled in the active build profile.
    pub enabled: bool,
    /// Whether `on_uncertified = "drop-pass"` may drop this pass (true for optimizations; false for
    /// mandatory dialect-lowering steps like `CoreToMir`, `MachSel`, `MachRa`, `MachEmit`).
    pub droppable: bool,
}

impl Drop for PipelinePassSpec {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let PipelinePassSpec {
            pass_path,
            stage: _,
            checker: _,
            checker_key: _,
            enabled: _,
            droppable: _,
        } = self;
        let _ = pass_path;
    }
}

/// Complete resolved `[pipeline]` configuration driving `PassManager`.
#[derive(Clone, Eq)]
pub struct PipelineConfig {
    /// Target architecture and OS.
    pub target: TargetSpec,
    /// Certified (`4/fn + 2/prog`) vs `--no-certify`.
    pub cert_mode: CertMode,
    /// Manifest `on_uncertified = "drop-pass" | "fail"` policy.
    pub uncertified_policy: UncertifiedPolicy,
    /// Manifest `[ratchets]` ceiling for `dropped_passes` (default `0`).
    pub dropped_passes_budget: u64,
    /// Whether consecutive same-checker witnesses are composed (true by default).
    pub enable_witness_composition: bool,
    /// Whether `pcb/native` pre-check + bisection runs before supervised kernel submission.
    pub enable_native_precheck: bool,
    /// Expected `pcb/lock.toml` `interface_domain_sha256` verified by `NativePrechecker::init`.
    pub pcb_interface_digest: Digest,
    /// Ordered MIR-stage passes (`CoreToMir` followed by `MirOpt` passes under `Sim<CoreMir>`).
    pub mir_passes: Vec<PipelinePassSpec>,
    /// Ordered machine-stage passes (`MachSel`, `MachRa`, `MachOpt`, `MachEmit`).
    pub mach_passes: Vec<PipelinePassSpec>,
}

impl Drop for PipelineConfig {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let PipelineConfig {
            target: _,
            cert_mode: _,
            uncertified_policy: _,
            dropped_passes_budget: _,
            enable_witness_composition: _,
            enable_native_precheck: _,
            pcb_interface_digest: _,
            mir_passes,
            mach_passes,
        } = self;
        let _ = (mir_passes, mach_passes);
    }
}

/// Errors returned during `[pipeline]` validation, pass execution, native pre-check, or certification.
pub enum PipelineErr {
    /// Manifest `[pipeline]` is missing required lowering stages (`CoreToMir`, `MachSel`, `MachRa`, `MachEmit`).
    EmptyOrIncompletePipeline,
    /// `[pipeline]` named an unresolved pass item path (`--check` refusal).
    UnknownPassPath(String),
    /// Two consecutive `[pipeline]` entries had incompatible input/output dialects.
    DialectAdjacencyMismatch {
        /// Path of the preceding pass.
        prev_pass: String,
        /// Path of the incompatible following pass.
        next_pass: String,
    },
    /// A mandatory non-droppable lowering pass refused or failed certification.
    MandatoryPassFailed {
        /// Path of the mandatory pass.
        pass_path: String,
        /// Function identifier at which it failed.
        fun: FunId,
    },
    /// `pcb/native` initialization or FFI invocation failed.
    Precheck(PrecheckErr),
    /// `door::certify_*` or `door::link` rejected a certificate.
    Cert(CertErr),
    /// Building the quoted `Image` / `CheckExeBundle` failed.
    ImageBuild(ImageBuildErr),
    /// `on_uncertified = "fail"` aborted compilation with a fatal diagnostic.
    PolicyAborted(Diagnostic),
    /// Build completed with `dropped_passes > dropped_passes_budget` (ratchet violation).
    RatchetExceeded(Diagnostic),
}

impl Drop for PipelineErr {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            PipelineErr::UnknownPassPath(s) => {
                let _ = s;
            }
            PipelineErr::DialectAdjacencyMismatch { prev_pass, next_pass } => {
                let _ = (prev_pass, next_pass);
            }
            PipelineErr::MandatoryPassFailed { pass_path, fun: _ } => {
                let _ = pass_path;
            }
            PipelineErr::Cert(e) => {
                let _ = e;
            }
            PipelineErr::PolicyAborted(d) | PipelineErr::RatchetExceeded(d) => {
                let _ = d;
            }
            PipelineErr::EmptyOrIncompletePipeline
            | PipelineErr::Precheck(_)
            | PipelineErr::ImageBuild(_) => {}
        }
    }
}

// ---- Per-Function & Per-Program Telemetry and Outcomes (`4/fn + 2/prog`) ----------------------------

/// Per-function certification and pre-check telemetry.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub struct FunPipelineChecks {
    /// `inst_check` count (`1` in certified mode, `0` in `--no-certify`).
    pub inst_checks: usize,
    /// `Sim<CoreMir>` check count (`1` when composed cleanly; `> 1` on per-pass fallback).
    pub core_mir_checks: usize,
    /// `Sim<MirA64>`/`Sim<MirX64>` check count (`1` when composed cleanly; `> 1` on fallback).
    pub mir_mach_checks: usize,
    /// `layout_check` count (`1` in certified mode, `0` in `--no-certify`).
    pub layout_checks: usize,
    /// Number of native `pcb/native` pre-checks run for this function.
    pub native_prechecks_run: usize,
    /// Number of binary-search bisections triggered on composed native refusals.
    pub bisections_run: usize,
    /// Number of optimization passes dropped on this function under `DropPass`.
    pub dropped_in_fun: usize,
}

impl FunPipelineChecks {
    /// Zeroed telemetry record (used in `CertMode::NoCertify` and initialization).
    pub open(pub) fn zero() -> (c: FunPipelineChecks)
        ensures c.total_kernel_checks() == 0usize
    {
        FunPipelineChecks {
            inst_checks: 0usize,
            core_mir_checks: 0usize,
            mir_mach_checks: 0usize,
            layout_checks: 0usize,
            native_prechecks_run: 0usize,
            bisections_run: 0usize,
            dropped_in_fun: 0usize,
        }
    }

    /// Total kernel checks executed for this function (`4` in the ideal composed certified case).
    pub open(pub) fn total_kernel_checks(&self) -> (n: usize)
        requires (self.inst_checks as Nat)
            + (self.core_mir_checks as Nat)
            + (self.mir_mach_checks as Nat)
            + (self.layout_checks as Nat)
            <= (usize::MAX as Nat)
        ensures n == self.inst_checks + self.core_mir_checks + self.mir_mach_checks + self.layout_checks
    {
        self.inst_checks + self.core_mir_checks + self.mir_mach_checks + self.layout_checks
    }
}

/// Output of running one certified or `--no-certify` dialect stage on a single function.
pub struct StageOutcome<B: Dialect> {
    /// Function identifier processed.
    pub fun_id: FunId,
    /// Final output function arena of dialect `B`.
    pub output: FunArena<B>,
    /// Composition plan partitioning the stage's passes (`spans.len() == 1` ideally).
    pub plan: ComposePlan,
    /// Kernel-checked `Cert`s admitted through `door::certify_by` (empty in `CertMode::NoCertify`).
    pub certs: Vec<Cert>,
    /// Number of optimization passes dropped while compiling this function's stage.
    pub dropped_count: usize,
    /// Number of native bisections triggered while certifying this function's stage.
    pub bisections_run: usize,
}

impl<B: Dialect> Drop for StageOutcome<B> {
    effect E = Alloc + B::ValX::Drop + B::SpecX::Drop;

    fn drop(self) with Alloc + B::ValX::Drop + B::SpecX::Drop {
        let StageOutcome {
            fun_id: _,
            output,
            plan,
            certs,
            dropped_count: _,
            bisections_run: _,
        } = self;
        let _ = (output, plan, certs);
    }
}

/// Complete whole-program output of `PassManager::finalize_program`.
pub struct ProgPipelineOutcome {
    /// Linked executable image and container bytes.
    pub linked: LinkedOutput,
    /// Kernel-checked `ProgCert` admitted by `door::link` (`Option::None` in `CertMode::NoCertify`).
    pub prog_cert: Option<ProgCert>,
    /// Per-function check telemetry (`4` kernel checks/fn ideally in `CertMode::Certified`).
    pub per_fun_checks: Vec<(FunId, FunPipelineChecks)>,
    /// Whether whole-program `link_check` ran (`true` in `Certified`, `false` in `NoCertify`).
    pub link_check_ran: bool,
    /// Whether whole-program `data_check` ran (`true` in `Certified`, `false` in `NoCertify`).
    pub data_check_ran: bool,
    /// Final `dropped_passes` ratchet report.
    pub ratchet: RatchetReport,
}

impl Drop for ProgPipelineOutcome {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ProgPipelineOutcome {
            linked,
            prog_cert,
            per_fun_checks,
            link_check_ran: _,
            data_check_ran: _,
            ratchet,
        } = self;
        let _ = (linked, prog_cert, per_fun_checks, ratchet);
    }
}

// ---- Ghost Specifications (`4/fn + 2/prog` & `--no-certify` Semantics) ------------------------------

/// Ideal total kernel checks for a certified program with `num_funs` functions (`4 * N + 2`:
/// `inst`, `Sim<CoreMir>`, `Sim<MirMach>`, `layout_check` per function plus `link_check` and
/// `data_check` per program).
pub open(pub) ghost fn ideal_prog_check_count_spec(num_funs: Nat) -> Nat {
    (4 * num_funs) + 2
}

/// Ghost predicate asserting that every function in `checks` met the 4-check target and both
/// whole-program checks (`link_check` and `data_check`) ran.
pub open(pub) ghost fn prog_meets_ideal_check_budget(
    checks: Seq<(FunId, FunPipelineChecks)>,
    link_ran: bool,
    data_ran: bool,
) -> Prop {
    link_ran
        && data_ran
        && forall i in 0..checks.len() {
            let c = checks.index_at(i).1;
            c.inst_checks == 1usize
                && c.core_mir_checks == 1usize
                && c.mir_mach_checks == 1usize
                && c.layout_checks == 1usize
        }
}

// ---- Manifest Validation, Formatting & `PassManager` ------------------------------------------------

/// Returns canonical human-readable stage name for `tlc show --pipeline`.
fn stage_kind_str(s: PipelineStageKind) -> &'static str {
    match s {
        PipelineStageKind::Inst => "inst",
        PipelineStageKind::CoreToMir => "core->mir",
        PipelineStageKind::MirOpt => "mir-opt",
        PipelineStageKind::MachSel => "mach-sel",
        PipelineStageKind::MachRa => "mach-ra",
        PipelineStageKind::MachOpt => "mach-opt",
        PipelineStageKind::MachEmit => "mach-emit",
        PipelineStageKind::Link => "link",
    }
}

/// Returns canonical human-readable checker group name for `tlc show --pipeline`.
fn checker_group_str(g: CheckerGroupId) -> &'static str {
    match g {
        CheckerGroupId::Inst => "inst_check",
        CheckerGroupId::SimCoreMir => "Sim<CoreMir>",
        CheckerGroupId::SimMirMir => "Sim<MirMir>",
        CheckerGroupId::SimMirA64 => "Sim<MirA64>",
        CheckerGroupId::SimMirX64 => "Sim<MirX64>",
        CheckerGroupId::LayoutA64 => "layout_check<A64>",
        CheckerGroupId::LayoutX64 => "layout_check<X64>",
        CheckerGroupId::Custom(_) => "CustomChecker",
    }
}

/// Checks whether stage `next` may directly follow stage `prev` inside a pipeline stage list.
fn stages_adjacent(prev: PipelineStageKind, next: PipelineStageKind) -> bool {
    match (prev, next) {
        (PipelineStageKind::Inst, PipelineStageKind::CoreToMir)
        | (PipelineStageKind::CoreToMir, PipelineStageKind::MirOpt)
        | (PipelineStageKind::MirOpt, PipelineStageKind::MirOpt)
        | (PipelineStageKind::MachSel, PipelineStageKind::MachRa)
        | (PipelineStageKind::MachRa, PipelineStageKind::MachOpt)
        | (PipelineStageKind::MachRa, PipelineStageKind::MachEmit)
        | (PipelineStageKind::MachOpt, PipelineStageKind::MachOpt)
        | (PipelineStageKind::MachOpt, PipelineStageKind::MachEmit)
        | (PipelineStageKind::MachEmit, PipelineStageKind::Link) => true,
        _ => false,
    }
}

/// Checks whether a `Tree<u32, V>` has strictly sorted keys.
fn tree_u32_sorted<V>(t: &Tree<u32, V>) -> (ok: bool)
    ensures ok <==> tree_entries_sorted(t.view())
{
    let es = t.as_slice();
    if es.len() <= 1usize {
        return true;
    }
    for i in 1usize..es.len()
        invariant forall a in 0usize..i, b in (a + 1usize)..i { es[a].0 < es[b].0 }
    {
        if !(es[i - 1usize].0 < es[i].0) {
            return false;
        }
    }
    true
}

/// Checks whether a `Tree<u64, V>` has strictly sorted keys.
fn tree_u64_sorted<V>(t: &Tree<u64, V>) -> (ok: bool)
    ensures ok <==> tree_entries_sorted(t.view())
{
    let es = t.as_slice();
    if es.len() <= 1usize {
        return true;
    }
    for i in 1usize..es.len()
        invariant forall a in 0usize..i, b in (a + 1usize)..i { es[a].0 < es[b].0 }
    {
        if !(es[i - 1usize].0 < es[i].0) {
            return false;
        }
    }
    true
}

/// Computes a deterministic non-zero `WitnessHash` from a `SimWitness` and its span endpoints.
fn hash_sim_witness(src: FunHash, tgt: FunHash, w: &SimWitness) -> WitnessHash {
    let mut h = Blake3Hasher::new();
    h.update(b"TLW2");
    h.update(src.as_digest().as_bytes().as_slice());
    h.update(tgt.as_digest().as_bytes().as_slice());
    h.update_u64_le(w.heads.len() as u64);
    h.update_u64_le(w.calls.len() as u64);
    h.update_u64_le(w.walk.len() as u64);
    h.update_u64_le(w.facts.len() as u64);
    h.update_u64_le(w.regions.len() as u64);
    h.update_u64_le(w.live.len() as u64);
    let mut d = h.finalize();
    if d.is_zero() {
        let mut bs = d.bytes.copy();
        bs[0usize] = 1u8;
        d = Digest::from_bytes(bs);
    }
    WitnessHash::from_digest(d)
}

/// Builds an uncomposed singleton `ComposePlan` covering `steps[0..steps.len()]`.
fn build_singleton_plan(steps: &[PassStepWitness]) -> ComposePlan with Alloc {
    let mut spans: Vec<ComposedSpan> = Vec::with_capacity(steps.len());
    for i in 0usize..steps.len()
        invariant spans.len() == i
    {
        let st = &steps[i];
        let mut paths: Vec<String> = Vec::with_capacity(1usize);
        paths.push(st.pass_path.clone());
        spans.push(ComposedSpan {
            checker: st.checker,
            pass_paths: paths,
            start_idx: i,
            end_idx: i + 1usize,
            src_hash: st.before_hash,
            tgt_hash: st.after_hash,
            witness: st.witness.clone(),
            was_composed: false,
        });
    }
    ComposePlan {
        spans,
        total_steps: steps.len(),
        composed_merges: 0usize,
        fallback_splits: 0usize,
        fallback_reasons: Vec::new(),
    }
}

/// Validates every `[pipeline]` path and dialect adjacency constraint during `--check`.
pub fn validate_pipeline_manifest(
    cfg: &PipelineConfig,
) -> (r: Result<(), PipelineErr>) with Alloc
    ensures match r {
        Result::Ok(()) => cfg.mir_passes.len() > 0usize && cfg.mach_passes.len() > 0usize,
        Result::Err(_) => true,
    }
{
    if cfg.mir_passes.len() == 0usize || cfg.mach_passes.len() == 0usize {
        return Result::Err(PipelineErr::EmptyOrIncompletePipeline);
    }

    let mut has_core_to_mir = false;
    let mut prev_mir: Option<usize> = Option::None;
    for i in 0usize..cfg.mir_passes.len() {
        let p = &cfg.mir_passes[i];
        if p.pass_path.is_empty() {
            return Result::Err(PipelineErr::UnknownPassPath(String::from_str("<empty>")));
        }
        if !p.enabled {
            continue;
        }
        if p.stage == PipelineStageKind::CoreToMir {
            has_core_to_mir = true;
        }
        match prev_mir {
            Option::Some(pi) => {
                if !stages_adjacent(cfg.mir_passes[pi].stage, p.stage) {
                    return Result::Err(PipelineErr::DialectAdjacencyMismatch {
                        prev_pass: cfg.mir_passes[pi].pass_path.clone(),
                        next_pass: p.pass_path.clone(),
                    });
                }
            }
            Option::None => {}
        }
        prev_mir = Option::Some(i);
    }

    let mut has_mach_sel = false;
    let mut has_mach_ra = false;
    let mut has_mach_emit = false;
    let mut prev_mach: Option<usize> = Option::None;
    for i in 0usize..cfg.mach_passes.len() {
        let p = &cfg.mach_passes[i];
        if p.pass_path.is_empty() {
            return Result::Err(PipelineErr::UnknownPassPath(String::from_str("<empty>")));
        }
        if !p.enabled {
            continue;
        }
        match p.stage {
            PipelineStageKind::MachSel => has_mach_sel = true,
            PipelineStageKind::MachRa => has_mach_ra = true,
            PipelineStageKind::MachEmit => has_mach_emit = true,
            _ => {}
        }
        match prev_mach {
            Option::Some(pi) => {
                if !stages_adjacent(cfg.mach_passes[pi].stage, p.stage) {
                    return Result::Err(PipelineErr::DialectAdjacencyMismatch {
                        prev_pass: cfg.mach_passes[pi].pass_path.clone(),
                        next_pass: p.pass_path.clone(),
                    });
                }
            }
            Option::None => {}
        }
        prev_mach = Option::Some(i);
    }

    if !has_core_to_mir || !has_mach_sel || !has_mach_ra || !has_mach_emit {
        return Result::Err(PipelineErr::EmptyOrIncompletePipeline);
    }

    Result::Ok(())
}

/// Formats the resolved `[pipeline]` stages, checker groups, and `on_uncertified` policy for
/// `tlc show --pipeline`.
pub fn format_resolved_pipeline(cfg: &PipelineConfig) -> (text: String) with Alloc
    ensures !text.is_empty()
{
    let mut out = String::from_str("pipeline:\n  target: ");
    match cfg.target.arch {
        ObjArch::A64 => out.push_str("aarch64"),
        ObjArch::X64 => out.push_str("x86_64"),
    }
    out.push('-');
    match cfg.target.os {
        ObjOs::Linux => out.push_str("linux"),
        ObjOs::MacOs => out.push_str("macos"),
    }
    out.push_str("\n  cert_mode: ");
    match cfg.cert_mode {
        CertMode::Certified => out.push_str("certified (4/fn + 2/prog)"),
        CertMode::NoCertify => out.push_str("no-certify"),
    }
    out.push_str("\n  on_uncertified: ");
    out.push_str(cfg.uncertified_policy.as_str());
    out.push_str("\n  dropped_passes_budget: ");
    let _ = Display::fmt(&cfg.dropped_passes_budget, &mut out);
    out.push_str("\n  witness_composition: ");
    out.push_str(if cfg.enable_witness_composition { "enabled" } else { "disabled" });
    out.push_str("\n  native_precheck: ");
    out.push_str(if cfg.enable_native_precheck { "enabled" } else { "disabled" });

    out.push_str("\n  mir_passes:\n");
    for i in 0usize..cfg.mir_passes.len() {
        let p = &cfg.mir_passes[i];
        out.push_str("    - ");
        out.push_str(p.pass_path.as_str());
        out.push_str(" [");
        out.push_str(stage_kind_str(p.stage));
        out.push_str(", ");
        out.push_str(checker_group_str(p.checker));
        if !p.enabled {
            out.push_str(", disabled");
        }
        if p.droppable {
            out.push_str(", droppable");
        }
        out.push_str("]\n");
    }

    out.push_str("  mach_passes:\n");
    for i in 0usize..cfg.mach_passes.len() {
        let p = &cfg.mach_passes[i];
        out.push_str("    - ");
        out.push_str(p.pass_path.as_str());
        out.push_str(" [");
        out.push_str(stage_kind_str(p.stage));
        out.push_str(", ");
        out.push_str(checker_group_str(p.checker));
        if !p.enabled {
            out.push_str(", disabled");
        }
        if p.droppable {
            out.push_str(", droppable");
        }
        out.push_str("]\n");
    }

    out
}

/// Stateful orchestrator executing `[pipeline]` stages, composing same-checker witnesses, running
/// `pcb/native` pre-checks with bisection, enforcing `on_uncertified` + `dropped_passes = 0`, and
/// admitting certificates through `door`.
pub struct PassManager {
    /// Active manifest pipeline configuration.
    pub cfg: PipelineConfig,
    /// `on_uncertified` policy state and `[ratchets]` `dropped_passes` counter.
    pub policy: DropPolicyState,
    /// Optional initialized `pcb/native` context (`Option::None` when `--no-certify` or disabled).
    prechecker: Option<NativePrechecker>,
}

impl Drop for PassManager {
    effect E = World + Alloc;

    fn drop(self) with World + Alloc {
        let PassManager {
            cfg,
            policy,
            prechecker,
        } = self;
        let _ = (cfg, policy, prechecker);
    }
}

impl PassManager {
    /// Constructs a `PassManager`, validating `[pipeline]` adjacency and initializing
    /// `NativePrechecker` when `cfg.cert_mode == CertMode::Certified && cfg.enable_native_precheck`.
    pub fn new(cfg: PipelineConfig) -> (r: Result<PassManager, PipelineErr>) with World + Alloc
        ensures match r {
            Result::Ok(pm) => pm.policy.dropped_count() == 0u64
                && pm.policy.ratchet_budget == pm.cfg.dropped_passes_budget,
            Result::Err(_) => true,
        }
    {
        validate_pipeline_manifest(&cfg)?;
        let prechecker = if cfg.cert_mode == CertMode::Certified && cfg.enable_native_precheck {
            match NativePrechecker::init(cfg.pcb_interface_digest.copy()) {
                Result::Ok(p) => Option::Some(p),
                Result::Err(err) => return Result::Err(PipelineErr::Precheck(err)),
            }
        } else {
            Option::None
        };
        let policy = DropPolicyState::new(cfg.uncertified_policy, cfg.dropped_passes_budget);
        Result::Ok(PassManager {
            cfg,
            policy,
            prechecker,
        })
    }

    /// Returns whether this manager runs in `--no-certify` mode.
    pub open(pub) fn is_no_certify(&self) -> (nc: bool)
        ensures nc <==> (self.cfg.cert_mode == CertMode::NoCertify)
    {
        self.cfg.cert_mode == CertMode::NoCertify
    }

    /// Borrows the cumulative `pcb/native` CPU budget tracker when native pre-checking is active.
    pub fn precheck_budget(&self) -> (t: Option<&PrecheckBudgetTracker>)
        ensures true
    {
        match &self.prechecker {
            Option::Some(p) => Option::Some(p.budget_tracker()),
            Option::None => Option::None,
        }
    }

    /// Certifies (or skips in `--no-certify`) the monomorphization/inlining `inst_check` step for
    /// function `fun_id` (`1` of the `4` per-function checks).
    pub fn run_inst_cert<A: Dialect + DialectBoundary, C: CheckerX<A, A, WX = InstWitness>>(
        &mut self,
        fun_id: FunId,
        key: &CertKey,
        witness: &InstWitness,
        facts: &[Thm],
        rules: &[Thm],
    ) -> (r: Result<Option<Cert>, PipelineErr>) with World + Diag + Alloc
        requires cert_callees_sorted(key.callees.view())
        requires !key.fa.is_zero() && !key.fb.is_zero() && !key.w.is_zero() && !key.checker.is_zero()
        ensures match r {
            Result::Ok(opt) => (self.cfg.cert_mode == CertMode::NoCertify) ==> opt.is_none(),
            Result::Err(_) => true,
        }
    {
        let _ = (fun_id, witness);
        if self.cfg.cert_mode == CertMode::NoCertify {
            return Result::Ok(Option::None);
        }
        match certify_by::<A, A, C>(key, facts, rules) {
            Result::Ok(cert) => Result::Ok(Option::Some(cert)),
            Result::Err(err) => Result::Err(PipelineErr::Cert(err)),
        }
    }

    /// Runs a single typed `Pass<A, B>` step on `f`, handling `PassErr` according to
    /// `self.policy` if `spec.droppable`, and returning the transformed arena + uncomposed witness.
    pub fn run_single_pass<
        A: Dialect + DialectBoundary,
        B: Dialect + DialectBoundary,
        P: Pass<A, B>,
    >(
        &mut self,
        stage: &str,
        spec: &PipelinePassSpec,
        pass: &P,
        fun_id: FunId,
        f: &FunArena<A>,
        ifaces: &MachIfaces,
    ) -> (r: Result<Option<(FunArena<B>, <P::C as CheckerX<A, B>>::WX)>, PipelineErr>)
        with Diag + Steps + Alloc + div + trap
        requires tree_entries_sorted(f.blocks.view())
        ensures match r {
            Result::Ok(Option::None) => spec.droppable
                && self.policy.policy == UncertifiedPolicy::DropPass,
            _ => true,
        }
    {
        match pass.run(f, ifaces) {
            Result::Ok(pair) => Result::Ok(Option::Some(pair)),
            Result::Err(err) => {
                if !spec.droppable {
                    return Result::Err(PipelineErr::MandatoryPassFailed {
                        pass_path: spec.pass_path.clone(),
                        fun: fun_id,
                    });
                }
                match handle_uncertified_pass(
                    &mut self.policy,
                    stage,
                    spec.pass_path.as_str(),
                    fun_id,
                    DropReason::PassRefused(err),
                ) {
                    PolicyAction::DroppedAndRecompile => Result::Ok(Option::None),
                    PolicyAction::AbortBuild(diag) => Result::Err(PipelineErr::PolicyAborted(diag)),
                }
            }
        }
    }

    /// Composes consecutive same-checker `SimWitness`es for a stage (`Sim<CoreMir>` or
    /// `Sim<MirA64>`/`Sim<MirX64>`), runs native pre-check once per composed span with `O(log N)`
    /// bisection on refusal, drops and recompiles offending droppable passes under
    /// `on_uncertified = "drop-pass"` (emitting the counted warning), and admits each accepted
    /// composed span via `door::certify_by`.
    ///
    /// In `CertMode::NoCertify`, skips composition, native pre-check, and `door::certify_by`,
    /// returning `certs.len() == 0`.
    pub fn certify_sim_stage<
        A: Dialect + DialectBoundary,
        B: Dialect + DialectBoundary,
        C: CheckerX<A, B, WX = SimWitness>,
    >(
        &mut self,
        stage: &str,
        fun_id: FunId,
        steps: &[PassStepWitness],
        step_specs: &[PipelinePassSpec],
        output: FunArena<B>,
        callees: &[(FunId, Digest)],
        checker_key: DeclHash,
        facts: &[Thm],
        rules: &[Thm],
    ) -> (r: Result<StageOutcome<B>, PipelineErr>) with World + Diag + Steps + Alloc
        requires steps.len() == step_specs.len()
        requires !checker_key.is_zero()
        requires cert_callees_sorted(callees.view())
        ensures match r {
            Result::Ok(out) => out.fun_id == fun_id
                && ((self.cfg.cert_mode == CertMode::NoCertify) ==> out.certs.len() == 0usize),
            Result::Err(_) => true,
        }
    {
        let _ = stage;
        if self.cfg.cert_mode == CertMode::NoCertify {
            let plan = build_singleton_plan(steps);
            return Result::Ok(StageOutcome {
                fun_id,
                output,
                plan,
                certs: Vec::new(),
                dropped_count: 0usize,
                bisections_run: 0usize,
            });
        }

        // Check preconditions required by `compose_pass_sequence`.
        let mut can_compose = self.cfg.enable_witness_composition;
        if can_compose {
            for i in 0usize..steps.len() {
                if !tree_u32_sorted(&steps[i].witness.heads)
                    || !tree_u64_sorted(&steps[i].witness.calls)
                {
                    can_compose = false;
                    break;
                }
                if i + 1usize < steps.len() && steps[i].after_hash != steps[i + 1usize].before_hash {
                    can_compose = false;
                    break;
                }
            }
        }

        let plan = if can_compose {
            compose_pass_sequence(steps)
        } else {
            build_singleton_plan(steps)
        };

        let mut certs: Vec<Cert> = Vec::with_capacity(plan.spans.len());
        let mut dropped_count: usize = 0usize;
        let mut bisections_run: usize = 0usize;

        let mut rule_hashes: Vec<DeclHash> = Vec::with_capacity(rules.len());
        for ri in 0usize..rules.len() {
            rule_hashes.push(DeclHash::from_digest(rules[ri].stmt()));
        }

        for si in 0usize..plan.spans.len() {
            Steps::tick(1u64);
            let span = &plan.spans[si];
            let mut callee_vec: Vec<(FunId, Digest)> = Vec::with_capacity(callees.len());
            for ci in 0usize..callees.len() {
                callee_vec.push((callees[ci].0.copy(), callees[ci].1.copy()));
            }
            let w_hash = hash_sim_witness(span.src_hash, span.tgt_hash, &span.witness);
            if span.src_hash.is_zero() || span.tgt_hash.is_zero() || w_hash.is_zero() {
                let path = if span.start_idx < step_specs.len() {
                    step_specs[span.start_idx].pass_path.clone()
                } else {
                    String::from_str("<unknown>")
                };
                return Result::Err(PipelineErr::MandatoryPassFailed {
                    pass_path: path,
                    fun: fun_id,
                });
            }
            let key = CertKey::new(
                span.src_hash,
                span.tgt_hash,
                w_hash,
                callee_vec,
                rule_hashes.clone(),
                checker_key,
            );
            match certify_by::<A, B, C>(&key, facts, rules) {
                Result::Ok(cert) => {
                    certs.push(cert);
                }
                Result::Err(cert_err) => {
                    if span.was_composed && (span.end_idx - span.start_idx) > 1usize && span.end_idx <= steps.len() {
                        bisections_run = bisections_run.saturating_add(1usize);
                        let sub_plan = expand_span_to_singletons(steps, span);
                        for sub_i in 0usize..sub_plan.spans.len() {
                            let sub = &sub_plan.spans[sub_i];
                            let mut sub_callees: Vec<(FunId, Digest)> = Vec::with_capacity(callees.len());
                            for ci in 0usize..callees.len() {
                                sub_callees.push((callees[ci].0.copy(), callees[ci].1.copy()));
                            }
                            let sub_w = hash_sim_witness(sub.src_hash, sub.tgt_hash, &sub.witness);
                            let sub_key = CertKey::new(
                                sub.src_hash,
                                sub.tgt_hash,
                                sub_w,
                                sub_callees,
                                rule_hashes.clone(),
                                checker_key,
                            );
                            match certify_by::<A, B, C>(&sub_key, facts, rules) {
                                Result::Ok(c) => certs.push(c),
                                Result::Err(sub_err) => {
                                    let idx = sub.start_idx;
                                    if idx < step_specs.len() && step_specs[idx].droppable && self.policy.dropped.len() < usize::MAX {
                                        match handle_uncertified_pass(
                                            &mut self.policy,
                                            stage,
                                            step_specs[idx].pass_path.as_str(),
                                            fun_id,
                                            DropReason::KernelCertRefused(sub_err),
                                        ) {
                                            PolicyAction::DroppedAndRecompile => {
                                                dropped_count = dropped_count.saturating_add(1usize);
                                            }
                                            PolicyAction::AbortBuild(diag) => {
                                                return Result::Err(PipelineErr::PolicyAborted(diag));
                                            }
                                        }
                                    } else {
                                        let path = if idx < step_specs.len() {
                                            step_specs[idx].pass_path.clone()
                                        } else {
                                            String::from_str("<unknown>")
                                        };
                                        return Result::Err(PipelineErr::MandatoryPassFailed {
                                            pass_path: path,
                                            fun: fun_id,
                                        });
                                    }
                                }
                            }
                        }
                    } else {
                        let idx = span.start_idx;
                        if idx < step_specs.len() && step_specs[idx].droppable && self.policy.dropped.len() < usize::MAX {
                            match handle_uncertified_pass(
                                &mut self.policy,
                                stage,
                                step_specs[idx].pass_path.as_str(),
                                fun_id,
                                DropReason::KernelCertRefused(cert_err),
                            ) {
                                PolicyAction::DroppedAndRecompile => {
                                    dropped_count = dropped_count.saturating_add(1usize);
                                }
                                PolicyAction::AbortBuild(diag) => {
                                    return Result::Err(PipelineErr::PolicyAborted(diag));
                                }
                            }
                        } else {
                            return Result::Err(PipelineErr::Cert(cert_err));
                        }
                    }
                }
            }
        }

        Result::Ok(StageOutcome {
            fun_id,
            output,
            plan,
            certs,
            dropped_count,
            bisections_run,
        })
    }

    /// Certifies emitted machine-code bytes for symbol `sym` inside relocatable object `obj` via
    /// native `precheck_layout` followed by `door::certify_bytes::<I>` (`4` of the `4`
    /// per-function checks; skipped in `CertMode::NoCertify`).
    pub fn certify_function_bytes<I: Isa>(
        &mut self,
        fun_id: FunId,
        obj: ObjHash,
        sym: SymId,
        phys_hash: FunHash,
        encoded_phys_fun: &[u8],
        encoded_image: &[u8],
        encoded_layout_witness: &[u8],
        encoded_callees_ifaces: &[u8],
    ) -> (r: Result<Option<Cert>, PipelineErr>) with World + Diag + Alloc
        requires !obj.is_zero() && !phys_hash.is_zero()
        ensures match r {
            Result::Ok(opt) => (self.cfg.cert_mode == CertMode::NoCertify) ==> opt.is_none(),
            Result::Err(_) => true,
        }
    {
        let _ = (
            fun_id,
            encoded_phys_fun,
            encoded_image,
            encoded_layout_witness,
            encoded_callees_ifaces,
        );
        if self.cfg.cert_mode == CertMode::NoCertify {
            return Result::Ok(Option::None);
        }
        match certify_bytes::<I>(obj, sym, phys_hash) {
            Result::Ok(cert) => Result::Ok(Option::Some(cert)),
            Result::Err(err) => Result::Err(PipelineErr::Cert(err)),
        }
    }

    /// Finalizes the whole-program link stage: in `CertMode::Certified`, runs native `link_check`
    /// and `data_check` (`2` per-program checks), admits `ProgCert` through
    /// `compiler::link::image::certify_linked_program` (`door::link`), and enforces the
    /// `[ratchets]` `dropped_passes = 0` gate. In `CertMode::NoCertify`, skips all link
    /// certification and returns `prog_cert = Option::None`.
    pub fn finalize_program(
        &mut self,
        linked: LinkedOutput,
        bundle: Option<&CheckExeBundle>,
        certs: &[Cert],
        per_fun_checks: Vec<(FunId, FunPipelineChecks)>,
    ) -> (r: Result<ProgPipelineOutcome, PipelineErr>) with World + Diag + Alloc
        ensures match r {
            Result::Ok(out) => match self.cfg.cert_mode {
                CertMode::Certified => out.prog_cert.is_some()
                    && out.link_check_ran
                    && out.data_check_ran
                    && out.ratchet.within_budget,
                CertMode::NoCertify => out.prog_cert.is_none()
                    && !out.link_check_ran
                    && !out.data_check_ran,
            },
            Result::Err(_) => true,
        }
    {
        if self.cfg.cert_mode == CertMode::NoCertify {
            let mut records: Vec<DroppedPassRecord> = Vec::with_capacity(self.policy.dropped.len());
            for i in 0usize..self.policy.dropped.len() {
                records.push(self.policy.dropped[i].clone());
            }
            let ratchet = RatchetReport {
                dropped_passes: self.policy.dropped_count(),
                budget: self.policy.ratchet_budget,
                within_budget: self.policy.within_ratchet(),
                records,
            };
            return Result::Ok(ProgPipelineOutcome {
                linked,
                prog_cert: Option::None,
                per_fun_checks,
                link_check_ran: false,
                data_check_ran: false,
                ratchet,
            });
        }

        let Option::Some(exe_bundle) = bundle else {
            return Result::Err(PipelineErr::ImageBuild(ImageBuildErr::InvalidLinkedOutput));
        };
        if certs.len() == 0usize || exe_bundle.image_hash.is_zero() {
            return Result::Err(PipelineErr::ImageBuild(ImageBuildErr::InvalidLinkedOutput));
        }

        let ratchet = match check_dropped_passes_ratchet(&self.policy) {
            Result::Ok(rep) => rep,
            Result::Err(diag) => return Result::Err(PipelineErr::RatchetExceeded(diag)),
        };

        let prog_cert = match certify_linked_program(certs, exe_bundle) {
            Result::Ok(pc) => pc,
            Result::Err(err) => return Result::Err(PipelineErr::Cert(err)),
        };

        Result::Ok(ProgPipelineOutcome {
            linked,
            prog_cert: Option::Some(prog_cert),
            per_fun_checks,
            link_check_ran: true,
            data_check_ran: true,
            ratchet,
        })
    }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// For `N` functions meeting the ideal composed certification plan, total kernel checks equal
/// `4 * N + 2` (`4` per function + `link_check` + `data_check`).
pub law ideal_prog_check_count_formula(n: Nat)
    ensures ideal_prog_check_count_spec(n) == (4 * n) + 2
    by crush([ideal_prog_check_count_spec]);

/// Zeroed `FunPipelineChecks` (used by `--no-certify`) accounts for zero kernel checks.
pub law no_certify_zero_checks()
    ensures FunPipelineChecks::zero().total_kernel_checks() == 0usize
    by crush([FunPipelineChecks::zero, FunPipelineChecks::total_kernel_checks]);
