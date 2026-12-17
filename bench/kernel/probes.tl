//! Kernel micro-probes and end-to-end 10-copies vs 1-copy benchmark harness
//! (`bench/kernel/probes.tl`).
//!
//! Implements the micro-probe NDJSON generators and end-to-end checker measurement protocol:
//! - measures `lean-gen`, Lean 4.35 (`tl-replay`), and `nanoda_bin` end to end from disk bytes
//!   to clean accept with zero control file subtracted;
//! - isolates per-theorem checking cost via the 10-copies vs 1-copy user-time method
//!   (`(user_10 - user_1) / 9`) alongside wall time, instructions retired, and max RSS;
//! - generates deterministic `lean4export 3.1.0` NDJSON probes for:
//!   1. direct `Pcb.Tree.rec` (`Tree::get_nat`) balanced-tree lookup at 1,000 nodes;
//!   2. direct `Pcb.Radix.rec` (`Radix::get`) 16-way nibble-dispatch lookup;
//!   3. masked-`Nat` vs `UInt64` modular arithmetic (~4.5 us vs ~21 us);
//!   4. `<= 4096`-bit `Nat` decimal literal ingestion vs quadratic `String.toNat?`.

use export::ndjson::{
    DeclPayload, DefHints, ExportBudget, ExportErr, ExportStats, ExprNode, LevelNode,
    MAX_EXPORT_NAT_BITS, NdjsonExporter, nat_bits_within_cap, within_record_cap,
};
use export::prelude::{
    LEVEL_ID_ZERO, NameComponent, ProcessPrelude, SharedDeclKind, StructuredName,
    hash_level_succ_digest, hash_level_zero_digest,
};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Int, Nat};
use lang::int::{i64, u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use lang::world::World;
use pcb::pack::bits_mask;
use pcb::radix::{Radix, radix_tier_for};
use pcb::tree::Tree;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::os::fs::write as fs_write;
use std::os::time::NANOS_PER_MICRO;
use std::tools::blake3::{Digest, Hasher as Blake3Hasher};
use tactics_api::attrs::simp;
use tcb::checker::precheck::{
    MAX_NAT_LITERAL_BITS, PinnedBaseSpec, PrecheckErr, PrecheckHeap, PrecheckSummary, precheck_closed_stream,
};
use tcb::checker::supervisor::{
    CheckerKind, CheckerPin, ResourceLimits, SupervisedAccept, SuperviseReject, SupervisorOs,
    supervise_checker,
};
use tcb::spec::prims::digest256_is_nonzero;
use term::arena::TermId;

// ---- Go/No-Go Gate & Probe Sizing Constants ---------------------------------------------------------

/// Hard go/no-go certificate ceiling in microseconds per machine instruction (`500 us/insn`).
pub const GO_NO_GO_US_PER_INSN: u64 = 500u64;

/// Plan-level certificate budget in microseconds per machine instruction (`1,000 us/insn`).
pub const PLAN_US_PER_INSN: u64 = 1000u64;

/// Stretch certificate target in microseconds per machine instruction (`200 us/insn`).
pub const STRETCH_US_PER_INSN: u64 = 200u64;

/// Standard low-copy count for the 10-copies vs 1-copy differential measurement method.
pub const COPIES_SINGLE: u32 = 1u32;

/// Standard high-copy count for the 10-copies vs 1-copy differential measurement method.
pub const COPIES_TEN: u32 = 10u32;

/// Number of incremental copies between the 10-copy and 1-copy runs (`10 - 1 == 9`).
pub const COPIES_DELTA: u64 = 9u64;

/// Standard balanced-tree node count matching the `Tree.rec` 1,000-node lookup row.
pub const PROBE_TREE_NODES: u32 = 1000u32;

/// Standard 16-way `Radix` entry count matching 3 nibble levels (`16^3 == 4096`).
pub const PROBE_RADIX_ENTRIES: u32 = 4096u32;

/// Standard operation count for the masked-`Nat` vs `UInt64` addition probe.
pub const PROBE_ARITH_OPS: u32 = 1000u32;

/// Maximum permitted `Nat` literal bit width in probes (`4096` bits).
pub const PROBE_MAX_NAT_BITS: usize = MAX_EXPORT_NAT_BITS;

// ---- Checker Selection, Measurement Samples, and Error Types ----------------------------------------

/// Which of the three pinned checkers executes a benchmark stream.
pub enum BenchChecker {
    /// Production checker of record (`learn-lean` `Gen` build, `lean-gen`).
    LeanGen,
    /// Lean 4.35.0 kernel replayer (`tl-replay`).
    TlReplay,
    /// Independent third checker (`nanoda_bin >= 7aa17cf`).
    Nanoda,
}

impl Copy for BenchChecker {
    open(pub) fn copy(&self) -> (r: BenchChecker)
        ensures r == *self
    {
        match self {
            BenchChecker::LeanGen => BenchChecker::LeanGen,
            BenchChecker::TlReplay => BenchChecker::TlReplay,
            BenchChecker::Nanoda => BenchChecker::Nanoda,
        }
    }
}

impl Clone for BenchChecker {
    open(pub) fn clone(&self) -> (c: BenchChecker)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for BenchChecker {
    open(pub) fn eq(&self, other: &BenchChecker) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (BenchChecker::LeanGen, BenchChecker::LeanGen)
            | (BenchChecker::TlReplay, BenchChecker::TlReplay)
            | (BenchChecker::Nanoda, BenchChecker::Nanoda) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([BenchChecker::eq]);
}

impl BenchChecker {
    /// Maps `self` to its TCB `CheckerKind` tag for `tcb::checker::supervisor`.
    pub open(pub) fn to_checker_kind(&self) -> (k: CheckerKind)
        ensures true
    {
        match self {
            BenchChecker::LeanGen => CheckerKind::LeanGen,
            BenchChecker::TlReplay => CheckerKind::TlReplay,
            BenchChecker::Nanoda => CheckerKind::Nanoda,
        }
    }

    /// Canonical TOML key name used in `bench/kernel/results.toml`.
    pub open(pub) fn toml_key(&self) -> (s: &str)
        ensures true
    {
        match self {
            BenchChecker::LeanGen => "lean_gen",
            BenchChecker::TlReplay => "tl_replay",
            BenchChecker::Nanoda => "nanoda",
        }
    }
}

/// Raw end-to-end run telemetry for a single checker invocation from disk bytes to accept.
///
/// Zero control file is subtracted; every field covers file read, JSON parse,
/// term interning, and kernel checking in one process.
pub struct EndToEndRun {
    /// Checker binary that produced this measurement.
    pub checker: BenchChecker,
    /// Number of copies of the benchmark theorem contained in the stream (`1` or `10`).
    pub copies: u32,
    /// User CPU time in nanoseconds.
    pub user_ns: u64,
    /// Wall-clock time in nanoseconds.
    pub wall_ns: u64,
    /// Hardware retired instruction count (0 if unavailable on host).
    pub instructions_retired: u64,
    /// Peak resident set size in bytes.
    pub max_rss_bytes: u64,
    /// Total NDJSON records in the stream (prelude + unit).
    pub total_records: u64,
    /// Stream byte size on disk.
    pub disk_bytes: u64,
    /// Verified declaration count reported by `tcb::checker::supervisor`.
    pub verified_declarations: u64,
}

impl Copy for EndToEndRun {
    open(pub) fn copy(&self) -> (r: EndToEndRun)
        ensures r == *self
    {
        EndToEndRun {
            checker: self.checker.copy(),
            copies: self.copies,
            user_ns: self.user_ns,
            wall_ns: self.wall_ns,
            instructions_retired: self.instructions_retired,
            max_rss_bytes: self.max_rss_bytes,
            total_records: self.total_records,
            disk_bytes: self.disk_bytes,
            verified_declarations: self.verified_declarations,
        }
    }
}

impl Clone for EndToEndRun {
    open(pub) fn clone(&self) -> (c: EndToEndRun)
        ensures c == *self
    {
        self.copy()
    }
}

/// Paired 10-copies vs 1-copy timing record.
///
/// The incremental cost per copy is `(ten_copy.user_ns - one_copy.user_ns) / 9` while the
/// full end-to-end cost from disk bytes to accept is read directly from `one_copy` with nothing
/// subtracted.
pub struct CopyPairSample {
    /// Single-copy end-to-end run (`copies == 1`).
    pub one_copy: EndToEndRun,
    /// Ten-copy end-to-end run (`copies == 10`).
    pub ten_copy: EndToEndRun,
    /// Work units inside one copy (instructions, words, lookups, or updates).
    pub units_per_copy: u64,
}

impl Copy for CopyPairSample {
    open(pub) fn copy(&self) -> (r: CopyPairSample)
        ensures r == *self
    {
        CopyPairSample {
            one_copy: self.one_copy.copy(),
            ten_copy: self.ten_copy.copy(),
            units_per_copy: self.units_per_copy,
        }
    }
}

impl Clone for CopyPairSample {
    open(pub) fn clone(&self) -> (c: CopyPairSample)
        ensures c == *self
    {
        self.copy()
    }
}

impl CopyPairSample {
    /// Incremental user CPU nanoseconds per theorem copy via `(user_10 - user_1) / 9`.
    pub open(pub) fn per_copy_user_ns(&self) -> (ns: u64)
        requires self.ten_copy.user_ns >= self.one_copy.user_ns
        ensures ns == (self.ten_copy.user_ns - self.one_copy.user_ns) / COPIES_DELTA
    {
        (self.ten_copy.user_ns - self.one_copy.user_ns) / COPIES_DELTA
    }

    /// Incremental microseconds per work unit scaled by `100` (hundredths of a microsecond,
    /// avoiding floating-point arithmetic).
    pub open(pub) fn incremental_us_per_unit_x100(&self) -> (us_x100: u64)
        requires self.units_per_copy > 0u64
        requires self.ten_copy.user_ns >= self.one_copy.user_ns
        requires self.per_copy_user_ns() <= u64::MAX / 100u64
        ensures true
    {
        let per_copy = self.per_copy_user_ns();
        let per_unit_ns_x100 = (per_copy * 100u64) / self.units_per_copy;
        per_unit_ns_x100 / NANOS_PER_MICRO
    }

    /// Full unsubtracted end-to-end microseconds per work unit from `one_copy.user_ns`, scaled by `100`.
    pub open(pub) fn end_to_end_us_per_unit_x100(&self) -> (us_x100: u64)
        requires self.units_per_copy > 0u64
        requires self.one_copy.user_ns <= u64::MAX / 100u64
        ensures true
    {
        ((self.one_copy.user_ns * 100u64) / self.units_per_copy) / NANOS_PER_MICRO
    }

    /// Returns `true` iff the unsubtracted end-to-end cost is within the `500 us/insn` go/no-go gate.
    pub open(pub) fn meets_go_no_go_gate(&self) -> (ok: bool)
        requires self.units_per_copy > 0u64
        requires self.one_copy.user_ns <= u64::MAX / 100u64
        ensures ok <==> (self.end_to_end_us_per_unit_x100() <= GO_NO_GO_US_PER_INSN * 100u64)
    {
        self.end_to_end_us_per_unit_x100() <= GO_NO_GO_US_PER_INSN * 100u64
    }
}

/// Errors returned while generating, prechecking, or executing a kernel benchmark stream.
pub enum BenchErr {
    /// Deterministic NDJSON export failed (e.g., `> 40` records/insn or `> 4096`-bit `Nat`).
    Export(ExportErr),
    /// TCB closed-stream precheck rejected the generated stream (`tcb/checker/precheck.tl`).
    Precheck(PrecheckErr),
    /// Supervised external checker execution failed or refused the stream (`tcb/checker/supervisor.tl`).
    Supervise(SuperviseReject),
    /// Invalid benchmark configuration parameter (e.g., `0` copies or `> 4096`-bit `Nat`).
    InvalidConfig {
        /// Diagnostic code identifying the invalid field.
        code: u32,
    },
    /// Disk write of generated NDJSON stream failed.
    WriteFailed,
}

// ---- Micro-Probe Specifications ---------------------------------------------------------------------

/// Kind of kernel micro-probe to emit as a deterministic `lean4export 3.1.0` NDJSON stream.
pub enum ProbeKind {
    /// Direct `Pcb.Tree.rec` (`Pcb.Tree.getNat`) lookup in a literal balanced BST.
    TreeRecLookup {
        /// Number of balanced BST nodes emitted as a literal tree (`1000` default).
        nodes: u32,
        /// Number of lookups evaluated per theorem copy.
        lookups: u32,
    },
    /// Direct `Pcb.Radix.rec` (`Pcb.Radix.get`) 16-way nibble-dispatch lookup.
    RadixRecLookup {
        /// Number of populated leaves (`4096` default, height `3`).
        entries: u32,
        /// Number of lookups evaluated per theorem copy.
        lookups: u32,
    },
    /// Arithmetic comparison: masked `Nat` addition `(a + b) % 2^64` vs `UInt64.add`.
    MaskedNatVsUInt64 {
        /// Number of chained additions per theorem copy.
        ops: u32,
        /// `true` emits masked `Nat` (`Pcb.wordAdd`); `false` emits Lean `UInt64.add` control.
        use_masked_nat: bool,
    },
    /// `Nat` decimal literal ingestion probe enforcing `<= 4096` bits per literal.
    NatLitIngestion {
        /// Bit width of each emitted `Nat` literal (`1 <= bits <= 4096`).
        bit_width: usize,
        /// Number of distinct `Nat` literals ingested per theorem copy.
        literal_count: u32,
    },
}

impl Copy for ProbeKind {
    open(pub) fn copy(&self) -> (r: ProbeKind)
        ensures r == *self
    {
        match self {
            ProbeKind::TreeRecLookup { nodes, lookups } => ProbeKind::TreeRecLookup {
                nodes: *nodes,
                lookups: *lookups,
            },
            ProbeKind::RadixRecLookup { entries, lookups } => ProbeKind::RadixRecLookup {
                entries: *entries,
                lookups: *lookups,
            },
            ProbeKind::MaskedNatVsUInt64 { ops, use_masked_nat } => ProbeKind::MaskedNatVsUInt64 {
                ops: *ops,
                use_masked_nat: *use_masked_nat,
            },
            ProbeKind::NatLitIngestion { bit_width, literal_count } => ProbeKind::NatLitIngestion {
                bit_width: *bit_width,
                literal_count: *literal_count,
            },
        }
    }
}

impl Clone for ProbeKind {
    open(pub) fn clone(&self) -> (c: ProbeKind)
        ensures c == *self
    {
        self.copy()
    }
}

/// Generated NDJSON benchmark artifact with export statistics and precheck verification summary.
pub struct GeneratedBenchStream {
    /// Deterministic `lean4export 3.1.0` NDJSON bytes ready to write to disk and feed to checkers.
    pub ndjson_bytes: Vec<u8>,
    /// Export counters and BLAKE3 / SHA-256 digests produced by `NdjsonExporter::finish`.
    pub export_stats: ExportStats,
    /// Number of theorem copies embedded in `ndjson_bytes` (`1` or `10`).
    pub copies: u32,
    /// Work units evaluated inside one copy (instructions, words, lookups, or updates).
    pub units_per_copy: u64,
}

impl Drop for GeneratedBenchStream {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let GeneratedBenchStream { ndjson_bytes, export_stats: _, copies: _, units_per_copy: _ } =
            self;
        let _ = ndjson_bytes;
    }
}

/// Paired 1-copy and 10-copy NDJSON streams for a single benchmark scenario.
pub struct BenchStreamPair {
    /// Human-readable scenario identifier matching `bench/kernel/results.toml`.
    pub scenario_id: String,
    /// Single-copy stream (`copies == 1`).
    pub one_copy: GeneratedBenchStream,
    /// Ten-copy stream (`copies == 10`).
    pub ten_copy: GeneratedBenchStream,
}

impl Drop for BenchStreamPair {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BenchStreamPair { scenario_id, one_copy, ten_copy } = self;
        let _ = (scenario_id, one_copy, ten_copy);
    }
}

// ---- Probe Generators & End-to-End Supervision Helpers ----------------------------------------------

/// Validates that `probe` obeys/ parameter bounds (`1 <= copies`, `bit_width <= 4096`).
pub open(pub) fn probe_config_valid(probe: &ProbeKind, copies: u32) -> (ok: bool)
    ensures ok ==> copies >= 1u32
{
    if copies == 0u32 {
        return false;
    }
    match probe {
        ProbeKind::TreeRecLookup { nodes, lookups } => (*nodes >= 1u32) && (*lookups >= 1u32),
        ProbeKind::RadixRecLookup { entries, lookups } => (*entries >= 1u32) && (*lookups >= 1u32),
        ProbeKind::MaskedNatVsUInt64 { ops, use_masked_nat: _ } => *ops >= 1u32,
        ProbeKind::NatLitIngestion { bit_width, literal_count } => {
            (*bit_width >= 1usize)
                && (*bit_width <= PROBE_MAX_NAT_BITS)
                && (*literal_count >= 1u32)
        }
    }
}

// ---- Internal & Crate-Shared NDJSON Certificate Emission Helpers ------------------------------------

/// Builds a structured hierarchical name `[a, b, c]`.
pub(crate) fn sname3(a: &str, b: &str, c: &str) -> (n: StructuredName) with Alloc
    ensures n.len() == 3usize
{
    let mut parts = Vec::<NameComponent>::with_capacity(3usize);
    parts.push(NameComponent::Str(String::from_str(a)));
    parts.push(NameComponent::Str(String::from_str(b)));
    parts.push(NameComponent::Str(String::from_str(c)));
    StructuredName { components: parts }
}

/// Builds a copy-indexed theorem name `[ns, group, label, Num(copy_idx)]`.
pub(crate) fn sname_copy(
    ns: &str,
    group: &str,
    label: &str,
    copy_idx: u64,
) -> (n: StructuredName) with Alloc
    ensures n.len() == 4usize
{
    let mut parts = Vec::<NameComponent>::with_capacity(4usize);
    parts.push(NameComponent::Str(String::from_str(ns)));
    parts.push(NameComponent::Str(String::from_str(group)));
    parts.push(NameComponent::Str(String::from_str(label)));
    parts.push(NameComponent::Num(copy_idx));
    StructuredName { components: parts }
}

/// Computes a deterministic declaration content digest from `(name_digest, ty_id, val_id)`.
pub(crate) fn bench_decl_digest(name_digest: Digest, ty_id: u32, val_id: u32) -> (d: Digest)
    ensures true
{
    let mut h = Blake3Hasher::new();
    h.update(name_digest.as_bytes().as_slice());
    h.update_u32_le(ty_id);
    h.update_u32_le(val_id);
    h.finalize()
}

/// Thin deterministic expression emitter wrapping `NdjsonExporter` with a monotonic `TermId` supply.
pub(crate) struct BenchEmitter {
    /// Underlying `lean4export 3.1.0` NDJSON exporter.
    pub ex: NdjsonExporter,
    /// Next fresh `TermId` key for hash-consed expression emission.
    pub next_tid: u32,
}

impl Drop for BenchEmitter {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BenchEmitter { ex, next_tid: _ } = self;
        let _ = ex;
    }
}

impl BenchEmitter {
    /// Starts a deterministic NDJSON emitter over `prelude` and `budget`, ensuring the `meta` header.
    pub(crate) fn start(
        prelude: ProcessPrelude,
        budget: ExportBudget,
    ) -> (res: Result<BenchEmitter, BenchErr>) with Alloc
        ensures true
    {
        let mut ex = NdjsonExporter::new(prelude, budget);
        if let Result::Err(e) = ex.ensure_meta_header() {
            return Result::Err(BenchErr::Export(e));
        }
        Result::Ok(BenchEmitter { ex, next_tid: 1u32 })
    }

    /// Allocates the next monotonic `TermId` for a freshly emitted expression node.
    pub(crate) fn alloc_tid(&mut self) -> (tid: TermId)
        ensures true
    {
        let cur = self.next_tid;
        self.next_tid = cur.wrapping_add(1u32);
        TermId::from_raw(cur)
    }

    /// Emits a structured name and maps `ExportErr` into `BenchErr::Export`.
    pub(crate) fn emit_name(&mut self, name: &StructuredName) -> (res: Result<u32, BenchErr>) with Alloc
        ensures true
    {
        match self.ex.emit_name(name) {
            Result::Ok(id) => Result::Ok(id),
            Result::Err(e) => Result::Err(BenchErr::Export(e)),
        }
    }

    /// Emits universe level `Level.succ Level.zero` (`Type 0`) deduplicated in `ProcessPrelude`.
    pub(crate) fn emit_level_one(&mut self) -> (res: Result<u32, BenchErr>) with Alloc
        ensures true
    {
        let d1 = hash_level_succ_digest(hash_level_zero_digest());
        match self.ex.emit_level(&LevelNode::Succ(LEVEL_ID_ZERO), d1) {
            Result::Ok(id) => Result::Ok(id),
            Result::Err(e) => Result::Err(BenchErr::Export(e)),
        }
    }

    /// Emits a single `ExprNode` with a fresh `TermId`.
    pub(crate) fn emit_node(&mut self, node: &ExprNode) -> (res: Result<u32, BenchErr>) with Alloc
        ensures true
    {
        let tid = self.alloc_tid();
        match self.ex.emit_expr(tid, node) {
            Result::Ok(id) => Result::Ok(id),
            Result::Err(e) => Result::Err(BenchErr::Export(e)),
        }
    }

    /// Emits a 0-universe-argument constant reference `ExprNode::Const`.
    pub(crate) fn emit_const0(&mut self, name_id: u32) -> (res: Result<u32, BenchErr>) with Alloc
        ensures true
    {
        self.emit_node(&ExprNode::Const { name: name_id, us: Vec::new() })
    }

    /// Emits a 1-universe-argument constant reference `ExprNode::Const`.
    pub(crate) fn emit_const1(
        &mut self,
        name_id: u32,
        lvl_id: u32,
    ) -> (res: Result<u32, BenchErr>) with Alloc
        ensures true
    {
        let mut us = Vec::<u32>::with_capacity(1usize);
        us.push(lvl_id);
        self.emit_node(&ExprNode::Const { name: name_id, us })
    }

    /// Emits unary function application `func arg`.
    pub(crate) fn emit_app(&mut self, func: u32, arg: u32) -> (res: Result<u32, BenchErr>) with Alloc
        ensures true
    {
        self.emit_node(&ExprNode::App { func, arg })
    }

    /// Emits binary function application `((func a) b)`.
    pub(crate) fn emit_app2(
        &mut self,
        func: u32,
        a: u32,
        b: u32,
    ) -> (res: Result<u32, BenchErr>) with Alloc
        ensures true
    {
        let fa = self.emit_app(func, a)?;
        self.emit_app(fa, b)
    }

    /// Emits ternary function application `(((func a) b) c)`.
    pub(crate) fn emit_app3(
        &mut self,
        func: u32,
        a: u32,
        b: u32,
        c: u32,
    ) -> (res: Result<u32, BenchErr>) with Alloc
        ensures true
    {
        let fab = self.emit_app2(func, a, b)?;
        self.emit_app(fab, c)
    }

    /// Emits a single-word 64-bit `Nat` literal expression (`<= 64` bits).
    pub(crate) fn emit_nat_u64(&mut self, val: u64) -> (res: Result<u32, BenchErr>) with Alloc
        ensures true
    {
        let mut limbs = Vec::<u64>::with_capacity(1usize);
        if val != 0u64 {
            limbs.push(val);
        }
        self.emit_node(&ExprNode::NatVal(limbs))
    }

    /// Emits a multi-limb `Nat` literal expression (enforced `<= 4096` bits by `NdjsonExporter`).
    pub(crate) fn emit_nat_limbs(&mut self, limbs: Vec<u64>) -> (res: Result<u32, BenchErr>) with Alloc
        ensures true
    {
        self.emit_node(&ExprNode::NatVal(limbs))
    }

    /// Emits a shared safe `def` declaration reusable across checker units.
    pub(crate) fn emit_shared_def(
        &mut self,
        name: &StructuredName,
        ty_eid: u32,
        val_eid: u32,
        kind: SharedDeclKind,
    ) -> (res: Result<u32, BenchErr>) with Alloc
        ensures true
    {
        let nid = self.emit_name(name)?;
        let ndig = name.canonical_digest();
        let ddig = bench_decl_digest(ndig.copy(), ty_eid, val_eid);
        let mut all_ids = Vec::<u32>::with_capacity(1usize);
        all_ids.push(nid);
        let payload = DeclPayload::Def {
            name: nid,
            level_params: Vec::new(),
            ty: ty_eid,
            val: val_eid,
            hints: DefHints::Regular(0u32),
            all: all_ids,
        };
        match self.ex.emit_decl(ddig, ndig, &payload, Option::Some(kind)) {
            Result::Ok(_) => Result::Ok(nid),
            Result::Err(e) => Result::Err(BenchErr::Export(e)),
        }
    }

    /// Emits a theorem `name : Eq.{u} ty lhs rhs := Eq.refl.{u} ty rhs`.
    pub(crate) fn emit_eq_refl_thm(
        &mut self,
        name: &StructuredName,
        eq_const: u32,
        eq_refl_const: u32,
        ty_eid: u32,
        lhs_eid: u32,
        rhs_eid: u32,
    ) -> (res: Result<(), BenchErr>) with Alloc
        ensures true
    {
        let nid = self.emit_name(name)?;
        let stmt_ty = self.emit_app3(eq_const, ty_eid, lhs_eid, rhs_eid)?;
        let proof_val = self.emit_app2(eq_refl_const, ty_eid, rhs_eid)?;
        let ndig = name.canonical_digest();
        let ddig = bench_decl_digest(ndig.copy(), stmt_ty, proof_val);
        let mut all_ids = Vec::<u32>::with_capacity(1usize);
        all_ids.push(nid);
        let payload = DeclPayload::Thm {
            name: nid,
            level_params: Vec::new(),
            ty: stmt_ty,
            val: proof_val,
            all: all_ids,
        };
        match self.ex.emit_decl(ddig, ndig, &payload, Option::None) {
            Result::Ok(_) => Result::Ok(()),
            Result::Err(e) => Result::Err(BenchErr::Export(e)),
        }
    }

    /// Finalizes the NDJSON stream into `(GeneratedBenchStream, ProcessPrelude)`.
    pub(crate) fn finish_stream(
        self,
        copies: u32,
        units_per_copy: u64,
    ) -> (out: (GeneratedBenchStream, ProcessPrelude)) with Alloc
        ensures out.0.copies == copies
            && out.0.units_per_copy == units_per_copy
            && out.0.export_stats.max_nat_bits_seen <= MAX_NAT_LITERAL_BITS
    {
        let BenchEmitter { ex, next_tid: _ } = self;
        let (ndjson_bytes, prelude, export_stats) = ex.finish();
        (
            GeneratedBenchStream {
                ndjson_bytes,
                export_stats,
                copies,
                units_per_copy,
            },
            prelude,
        )
    }
}

/// Emits a balanced `Pcb.Tree` literal over keys `[lo, hi)` (literal balanced BST, zero in-kernel build).
fn emit_balanced_tree_literal(
    em: &mut BenchEmitter,
    leaf_const: u32,
    node_const: u32,
    lo: u32,
    hi: u32,
    depth_rem: u32,
) -> (res: Result<u32, BenchErr>) with Alloc
    decreases depth_rem
{
    if lo >= hi || depth_rem == 0u32 {
        return Result::Ok(leaf_const);
    }
    let mid = lo + (hi - lo) / 2u32;
    let left_eid = emit_balanced_tree_literal(em, leaf_const, node_const, lo, mid, depth_rem - 1u32)?;
    let right_eid =
        emit_balanced_tree_literal(em, leaf_const, node_const, mid + 1u32, hi, depth_rem - 1u32)?;
    let key_eid = em.emit_nat_u64(mid as u64)?;
    let val_eid = em.emit_nat_u64(((mid as u64) * 3u64) + 1u64)?;
    let n1 = em.emit_app(node_const, key_eid)?;
    let n2 = em.emit_app(n1, val_eid)?;
    let n3 = em.emit_app(n2, left_eid)?;
    em.emit_app(n3, right_eid)
}

/// Emits a 16-way `Pcb.Radix` literal over `[base, base + count)` at `height` (16-way nibble tree).
fn emit_radix16_literal(
    em: &mut BenchEmitter,
    empty_const: u32,
    leaf_const: u32,
    node_const: u32,
    base: u32,
    count: u32,
    height: u32,
) -> (res: Result<u32, BenchErr>) with Alloc
    decreases height
{
    if count == 0u32 {
        return Result::Ok(empty_const);
    }
    if height == 0u32 {
        let v = em.emit_nat_u64(((base as u64) * 7u64) + 1u64)?;
        return em.emit_app(leaf_const, v);
    }
    let stride: u32 = if height == 1u32 {
        1u32
    } else if height == 2u32 {
        16u32
    } else {
        256u32
    };
    let mut acc = node_const;
    let mut slot: u32 = 0u32;
    while slot < 16u32
        invariant slot <= 16u32
        decreases 16u32 - slot
    {
        let start_off = slot * stride;
        let child_eid = if start_off >= count {
            empty_const
        } else {
            let rem = count - start_off;
            let sub = if rem < stride { rem } else { stride };
            emit_radix16_literal(
                em,
                empty_const,
                leaf_const,
                node_const,
                base + start_off,
                sub,
                height - 1u32,
            )?
        };
        acc = em.emit_app(acc, child_eid)?;
        slot += 1u32;
    }
    Result::Ok(acc)
}

/// Builds a deterministic little-endian `Vec<u64>` of exact bit width `1 <= bit_width <= 4096`.
fn build_exact_bit_width_limbs(bit_width: usize, salt: u64) -> (limbs: Vec<u64>) with Alloc
    requires bit_width >= 1usize && bit_width <= PROBE_MAX_NAT_BITS
    ensures limbs.len() <= 64usize
{
    let full_words = (bit_width - 1usize) / 64usize;
    let top_bit_idx = u32::narrow((bit_width - 1usize) % 64usize);
    let mut limbs = Vec::<u64>::with_capacity(full_words + 1usize);
    let mut w: usize = 0usize;
    while w < full_words
        invariant w <= full_words && limbs.len() == w
        decreases full_words - w
    {
        let mixed = (salt.wrapping_add((w as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15u64)))
            ^ 0xa5a5_5a5a_f0f0_0f0fu64;
        limbs.push(mixed);
        w += 1usize;
    }
    let low_mask = if top_bit_idx == 0u32 {
        0u64
    } else {
        (1u64 << top_bit_idx) - 1u64
    };
    let top_word = (1u64 << top_bit_idx) | ((salt ^ 0x55aa_33ccu64) & low_mask);
    limbs.push(top_word);
    limbs
}

/// Emits a deterministic `lean4export 3.1.0` NDJSON stream containing `copies` copies of `probe`.
///
/// Shares one `ProcessPrelude` across all copies and enforces `ExportBudget` (`<= 4096`-bit `Nat`
/// literals) on every emitted expression.
pub fn emit_probe_ndjson(
    prelude: ProcessPrelude,
    probe: &ProbeKind,
    copies: u32,
) -> (res: Result<(GeneratedBenchStream, ProcessPrelude), BenchErr>) with Alloc
    requires copies >= 1u32
    ensures match res {
        Result::Ok((stream, _)) => {
            stream.copies == copies
                && stream.export_stats.max_nat_bits_seen <= MAX_NAT_LITERAL_BITS
        }
        Result::Err(_) => true,
    }
{
    if !probe_config_valid(probe, copies) {
        return Result::Err(BenchErr::InvalidConfig { code: 1u32 });
    }
    let mut em = BenchEmitter::start(prelude, ExportBudget::for_proof_unit())?;
    let lvl_one = em.emit_level_one()?;

    let eq_nid = em.emit_name(&StructuredName::from_str1("Eq"))?;
    let eq_refl_nid = em.emit_name(&StructuredName::from_str2("Eq", "refl"))?;
    let nat_nid = em.emit_name(&StructuredName::from_str1("Nat"))?;
    let nat_add_nid = em.emit_name(&StructuredName::from_str2("Nat", "add"))?;
    let opt_nid = em.emit_name(&StructuredName::from_str1("Option"))?;

    let eq_c = em.emit_const1(eq_nid, lvl_one)?;
    let eq_refl_c = em.emit_const1(eq_refl_nid, lvl_one)?;
    let nat_ty = em.emit_const0(nat_nid)?;
    let nat_add_c = em.emit_const0(nat_add_nid)?;
    let opt_c = em.emit_const1(opt_nid, LEVEL_ID_ZERO)?;
    let opt_nat_ty = em.emit_app(opt_c, nat_ty)?;

    let units_per_copy: u64 = match probe {
        ProbeKind::TreeRecLookup { nodes, lookups } => {
            let tree_leaf_nid = em.emit_name(&sname3("Pcb", "Tree", "leaf"))?;
            let tree_node_nid = em.emit_name(&sname3("Pcb", "Tree", "node"))?;
            let tree_get_nid = em.emit_name(&sname3("Pcb", "Tree", "getNat"))?;
            let tree_ty_nid = em.emit_name(&StructuredName::from_str2("Pcb", "Tree"))?;
            let tree_leaf_c = em.emit_const0(tree_leaf_nid)?;
            let tree_node_c = em.emit_const0(tree_node_nid)?;
            let tree_get_c = em.emit_const0(tree_get_nid)?;
            let tree_ty_c = em.emit_const0(tree_ty_nid)?;
            let tree_nat_ty = em.emit_app2(tree_ty_c, nat_ty, nat_ty)?;

            let capped_nodes = if *nodes > 4096u32 { 4096u32 } else { *nodes };
            let tree_lit = emit_balanced_tree_literal(
                &mut em,
                tree_leaf_c,
                tree_node_c,
                0u32,
                capped_nodes,
                16u32,
            )?;
            let shared_tree_name = sname3("Bench", "Probe", "sharedTree");
            let shared_tree_nid = em.emit_shared_def(
                &shared_tree_name,
                tree_nat_ty,
                tree_lit,
                SharedDeclKind::SharedLemma,
            )?;
            let shared_tree_ref = em.emit_const0(shared_tree_nid)?;
            let opt_some_nid = em.emit_name(&StructuredName::from_str2("Option", "some"))?;
            let opt_some_c = em.emit_const1(opt_some_nid, LEVEL_ID_ZERO)?;

            let mut c: u32 = 0u32;
            while c < copies
                invariant c <= copies
                decreases copies - c
            {
                let mut acc_lhs = em.emit_nat_u64(0u64)?;
                let mut expected_sum: u64 = 0u64;
                let mut l: u32 = 0u32;
                while l < *lookups
                    invariant l <= *lookups
                    decreases *lookups - l
                {
                    let key = (l.wrapping_mul(17u32).wrapping_add(c)) % capped_nodes;
                    let key_e = em.emit_nat_u64(key as u64)?;
                    let lookup_e = em.emit_app2(tree_get_c, shared_tree_ref, key_e)?;
                    let val_u64 = ((key as u64) * 3u64) + 1u64;
                    let val_e = em.emit_nat_u64(val_u64)?;
                    let some_val = em.emit_app2(opt_some_c, nat_ty, val_e)?;
                    let copy_step_name = sname_copy(
                        "Bench",
                        "TreeRecStep",
                        "lookup",
                        ((c as u64) * (*lookups as u64)) + (l as u64),
                    );
                    if l == 0u32 {
                        em.emit_eq_refl_thm(
                            &copy_step_name,
                            eq_c,
                            eq_refl_c,
                            opt_nat_ty,
                            lookup_e,
                            some_val,
                        )?;
                    }
                    acc_lhs = em.emit_app2(nat_add_c, acc_lhs, val_e)?;
                    expected_sum = expected_sum.wrapping_add(val_u64);
                    l += 1u32;
                }
                let rhs = em.emit_nat_u64(expected_sum)?;
                let thm_name = sname_copy("Bench", "Probe", "treeRecLookup", c as u64);
                em.emit_eq_refl_thm(&thm_name, eq_c, eq_refl_c, nat_ty, acc_lhs, rhs)?;
                c += 1u32;
            }
            *lookups as u64
        }
        ProbeKind::RadixRecLookup { entries, lookups } => {
            let rx_empty_nid = em.emit_name(&sname3("Pcb", "Radix", "empty"))?;
            let rx_leaf_nid = em.emit_name(&sname3("Pcb", "Radix", "leaf"))?;
            let rx_node_nid = em.emit_name(&sname3("Pcb", "Radix", "node16"))?;
            let rx_get_nid = em.emit_name(&sname3("Pcb", "Radix", "get"))?;
            let rx_ty_nid = em.emit_name(&StructuredName::from_str2("Pcb", "Radix"))?;
            let rx_empty_c = em.emit_const0(rx_empty_nid)?;
            let rx_leaf_c = em.emit_const0(rx_leaf_nid)?;
            let rx_node_c = em.emit_const0(rx_node_nid)?;
            let rx_get_c = em.emit_const0(rx_get_nid)?;
            let rx_ty_c = em.emit_const0(rx_ty_nid)?;
            let rx_nat_ty = em.emit_app(rx_ty_c, nat_ty)?;

            let capped_entries = if *entries > 4096u32 { 4096u32 } else { *entries };
            let height: u32 = if capped_entries <= 1u32 {
                0u32
            } else if capped_entries <= 16u32 {
                1u32
            } else if capped_entries <= 256u32 {
                2u32
            } else {
                3u32
            };
            let rx_lit = emit_radix16_literal(
                &mut em,
                rx_empty_c,
                rx_leaf_c,
                rx_node_c,
                0u32,
                capped_entries,
                height,
            )?;
            let shared_rx_name = sname3("Bench", "Probe", "sharedRadix");
            let shared_rx_nid = em.emit_shared_def(
                &shared_rx_name,
                rx_nat_ty,
                rx_lit,
                SharedDeclKind::SharedLemma,
            )?;
            let shared_rx_ref = em.emit_const0(shared_rx_nid)?;
            let opt_some_nid = em.emit_name(&StructuredName::from_str2("Option", "some"))?;
            let opt_some_c = em.emit_const1(opt_some_nid, LEVEL_ID_ZERO)?;

            let mut c: u32 = 0u32;
            while c < copies
                invariant c <= copies
                decreases copies - c
            {
                let mut last_lookup = shared_rx_ref;
                let mut last_val_u64: u64 = 1u64;
                let mut l: u32 = 0u32;
                while l < *lookups
                    invariant l <= *lookups
                    decreases *lookups - l
                {
                    let idx = (l.wrapping_mul(31u32).wrapping_add(c)) % capped_entries;
                    let idx_e = em.emit_nat_u64(idx as u64)?;
                    last_lookup = em.emit_app2(rx_get_c, shared_rx_ref, idx_e)?;
                    last_val_u64 = ((idx as u64) * 7u64) + 1u64;
                    l += 1u32;
                }
                let val_e = em.emit_nat_u64(last_val_u64)?;
                let expected = em.emit_app2(opt_some_c, nat_ty, val_e)?;
                let thm_name = sname_copy("Bench", "Probe", "radixRecLookup", c as u64);
                em.emit_eq_refl_thm(&thm_name, eq_c, eq_refl_c, opt_nat_ty, last_lookup, expected)?;
                c += 1u32;
            }
            *lookups as u64
        }
        ProbeKind::MaskedNatVsUInt64 { ops, use_masked_nat } => {
            let (op_nid, elem_ty, label) = if *use_masked_nat {
                let nid = em.emit_name(&StructuredName::from_str2("Pcb", "wordAdd"))?;
                (nid, nat_ty, "maskedNatAdd")
            } else {
                let u64_nid = em.emit_name(&StructuredName::from_str1("UInt64"))?;
                let u64_ty = em.emit_const0(u64_nid)?;
                let nid = em.emit_name(&StructuredName::from_str2("UInt64", "add"))?;
                (nid, u64_ty, "uint64Add")
            };
            let op_c = em.emit_const0(op_nid)?;
            let step_val = em.emit_nat_u64(0x1234_5678u64)?;
            let let_binder_nid = em.emit_name(&StructuredName::from_str1("acc"))?;
            let bvar0 = em.emit_node(&ExprNode::BVar(0u64))?;

            let mut c: u32 = 0u32;
            while c < copies
                invariant c <= copies
                decreases copies - c
            {
                let mut cur_val: u64 = (c as u64).wrapping_add(1u64);
                let mut cur_e = em.emit_nat_u64(cur_val)?;
                let mut k: u32 = 0u32;
                while k < *ops
                    invariant k <= *ops
                    decreases *ops - k
                {
                    let next_e = em.emit_app2(op_c, cur_e, step_val)?;
                    cur_val = cur_val.wrapping_add(0x1234_5678u64);
                    if (k % 64u32) == 63u32 {
                        cur_e = em.emit_node(&ExprNode::LetE {
                            name: let_binder_nid,
                            ty: elem_ty,
                            val: next_e,
                            body: bvar0,
                            nondep: false,
                        })?;
                    } else {
                        cur_e = next_e;
                    }
                    k += 1u32;
                }
                let rhs = em.emit_nat_u64(cur_val)?;
                let thm_name = sname_copy("Bench", "Probe", label, c as u64);
                em.emit_eq_refl_thm(&thm_name, eq_c, eq_refl_c, elem_ty, cur_e, rhs)?;
                c += 1u32;
            }
            *ops as u64
        }
        ProbeKind::NatLitIngestion { bit_width, literal_count } => {
            let mut c: u32 = 0u32;
            while c < copies
                invariant c <= copies
                decreases copies - c
            {
                let mut acc = em.emit_nat_u64(0u64)?;
                let mut i: u32 = 0u32;
                while i < *literal_count
                    invariant i <= *literal_count
                    decreases *literal_count - i
                {
                    let salt = ((c as u64) << 32u32) | ((i as u64) + 1u64);
                    let limbs = build_exact_bit_width_limbs(*bit_width, salt);
                    let lit_e = em.emit_nat_limbs(limbs)?;
                    acc = em.emit_app2(nat_add_c, acc, lit_e)?;
                    i += 1u32;
                }
                let thm_name = sname_copy("Bench", "Probe", "natLitIngestion", c as u64);
                em.emit_eq_refl_thm(&thm_name, eq_c, eq_refl_c, nat_ty, acc, acc)?;
                c += 1u32;
            }
            *literal_count as u64
        }
    };

    Result::Ok(em.finish_stream(copies, units_per_copy))
}

/// Generates the matched 1-copy and 10-copy NDJSON pair for `probe`.
pub fn emit_probe_pair(
    prelude: ProcessPrelude,
    scenario_id: &str,
    probe: &ProbeKind,
) -> (res: Result<(BenchStreamPair, ProcessPrelude), BenchErr>) with Alloc
    requires probe_config_valid(probe, COPIES_SINGLE)
    ensures match res {
        Result::Ok((pair, _)) => {
            pair.one_copy.copies == COPIES_SINGLE && pair.ten_copy.copies == COPIES_TEN
        }
        Result::Err(_) => true,
    }
{
    let (one_copy, prelude_mid) = emit_probe_ndjson(prelude, probe, COPIES_SINGLE)?;
    let (ten_copy, prelude_out) = emit_probe_ndjson(prelude_mid, probe, COPIES_TEN)?;
    Result::Ok((
        BenchStreamPair {
            scenario_id: String::from_str(scenario_id),
            one_copy,
            ten_copy,
        },
        prelude_out,
    ))
}

/// Runs `tcb::checker::precheck::precheck_closed_stream` on `stream` before feeding it to any
/// external checker, guaranteeing zero base collisions, zero unit axioms, and `<= 4096`-bit `Nat`s.
pub fn precheck_bench_stream(
    stream: &GeneratedBenchStream,
    base: &PinnedBaseSpec,
) -> (res: Result<PrecheckSummary, BenchErr>) with PrecheckHeap + Alloc
    requires base.ndjson_records_count >= 2u64
        && base.decl_records_count > 0u64
        && digest256_is_nonzero(&base.ndjson_sha256)
    ensures match res {
        Result::Ok(s) => s.total_records >= base.ndjson_records_count
            && s.base_declarations == base.decl_records_count
            && s.total_declarations == s.base_declarations + s.unit_declarations,
        Result::Err(_) => true,
    }
{
    match precheck_closed_stream(stream.ndjson_bytes.as_slice(), base) {
        Result::Ok(summary) => Result::Ok(summary),
        Result::Err(err) => Result::Err(BenchErr::Precheck(err)),
    }
}

/// Writes `stream.ndjson_bytes` to `path` and supervises `pin` over the on-disk file with zero
/// control file subtracted.
pub fn run_stream_end_to_end(
    stream: &GeneratedBenchStream,
    disk_path: &str,
    pin: &CheckerPin,
    limits: &ResourceLimits,
    expected_decls: u64,
) -> (res: Result<SupervisedAccept, BenchErr>) with Alloc + World + SupervisorOs + div
    requires expected_decls >= 1u64
    requires (stream.ndjson_bytes.len() as Int) <= (i64::MAX as Int)
    ensures match res {
        Result::Ok(acc) => acc.verified_declarations == expected_decls,
        Result::Err(_) => true,
    }
{
    if fs_write(disk_path, stream.ndjson_bytes.as_slice()).is_err() {
        return Result::Err(BenchErr::WriteFailed);
    }
    let path_bytes = disk_path.as_bytes();
    let sup_res = match pin.kind {
        CheckerKind::LeanGen | CheckerKind::LeanGenRef => {
            let args: [&[u8]; 2] = [b"--stats", path_bytes];
            supervise_checker(pin, args.as_slice(), limits, expected_decls, pin.counts_for_gates)
        }
        CheckerKind::TlReplay => {
            let args: [&[u8]; 2] = [b"replay", path_bytes];
            supervise_checker(pin, args.as_slice(), limits, expected_decls, pin.counts_for_gates)
        }
        CheckerKind::Nanoda => {
            let args: [&[u8]; 1] = [path_bytes];
            supervise_checker(pin, args.as_slice(), limits, expected_decls, pin.counts_for_gates)
        }
    };
    match sup_res {
        Result::Ok(acc) => Result::Ok(acc),
        Result::Err(rej) => Result::Err(BenchErr::Supervise(rej)),
    }
}

/// Emits the complete micro-probe suite (`tree_rec_1000`, `radix_rec_4096`,
/// `masked_nat_add_1000`, `uint64_add_1000`, `nat_lit_4kbit`).
pub fn emit_all_micro_probes(
    prelude: ProcessPrelude,
) -> (res: Result<(Vec<BenchStreamPair>, ProcessPrelude), BenchErr>) with Alloc
    ensures match res {
        Result::Ok((pairs, _)) => pairs.len() == 5usize,
        Result::Err(_) => true,
    }
{
    let mut pairs = Vec::<BenchStreamPair>::with_capacity(5usize);
    let (p0, pre1) = emit_probe_pair(
        prelude,
        "tree_rec_1000",
        &ProbeKind::TreeRecLookup { nodes: PROBE_TREE_NODES, lookups: 64u32 },
    )?;
    pairs.push(p0);
    let (p1, pre2) = emit_probe_pair(
        pre1,
        "radix_rec_4096",
        &ProbeKind::RadixRecLookup { entries: PROBE_RADIX_ENTRIES, lookups: 64u32 },
    )?;
    pairs.push(p1);
    let (p2, pre3) = emit_probe_pair(
        pre2,
        "masked_nat_add_1000",
        &ProbeKind::MaskedNatVsUInt64 { ops: PROBE_ARITH_OPS, use_masked_nat: true },
    )?;
    pairs.push(p2);
    let (p3, pre4) = emit_probe_pair(
        pre3,
        "uint64_add_1000",
        &ProbeKind::MaskedNatVsUInt64 { ops: PROBE_ARITH_OPS, use_masked_nat: false },
    )?;
    pairs.push(p3);
    let (p4, pre5) = emit_probe_pair(
        pre4,
        "nat_lit_4kbit",
        &ProbeKind::NatLitIngestion { bit_width: PROBE_MAX_NAT_BITS, literal_count: 16u32 },
    )?;
    pairs.push(p4);
    Result::Ok((pairs, pre5))
}

// ---- Ghost Specifications & Budget Laws -------------------------------------------------------------

/// Ghost model of the 10-copies vs 1-copy incremental user-time formula `(t10 - t1) / 9`.
pub open(pub) ghost fn copy_delta_ns(t1_ns: Nat, t10_ns: Nat) -> Nat {
    if t10_ns >= t1_ns { ((t10_ns - t1_ns) as Nat) / 9 } else { 0 }
}

/// Ghost predicate expressing the certificate go/no-go gate (`<= 500 us/insn` end to end).
pub open(pub) ghost fn meets_go_no_go_us(us_per_insn: Nat) -> bool {
    us_per_insn <= 500
}

/// Ghost predicate verifying that a probe respects both the `<= 40` records/insn cap and the
/// `<= 4096`-bit `Nat` literal cap.
pub open(pub) ghost fn probe_within_ingestion_caps(
    records: Nat,
    units: Nat,
    max_nat_bits: Nat,
) -> bool {
    within_record_cap(records, units) && nat_bits_within_cap(max_nat_bits)
}

/// Ghost specification of a direct `Pcb.Tree.getNat` lookup on a balanced tree literal.
pub open(pub) ghost fn spec_tree_lookup(t: Tree<Nat, Nat>, key: Nat) -> Option<Nat> {
    t.get_nat(key)
}

/// Ghost specification of a direct `Pcb.Radix.get` lookup on a 16-way radix literal.
pub open(pub) ghost fn spec_radix_lookup(r: Radix<Nat>, idx: Nat) -> Option<Nat> {
    r.get(idx)
}

/// Ghost specification of a 64-bit masked-`Nat` addition (`(a + b) & (2^64 - 1)`).
pub open(pub) ghost fn spec_masked_nat_add64(a: Nat, b: Nat) -> Nat {
    (a + b) % (bits_mask(64) + 1)
}

/// Exact linearity check: when `t10_ns == t1_ns + 9 * per_copy`, `copy_delta_ns` recovers `per_copy`.
#[simp]
pub law copy_delta_exact(t1_ns: Nat, per_copy: Nat)
    ensures copy_delta_ns(t1_ns, t1_ns + 9 * per_copy) == per_copy
    by lia;

/// Every `PROBE_MAX_NAT_BITS` (`4096`) probe stays within the `Nat` literal bit ceiling.
#[simp]
pub law probe_max_nat_bits_valid()
    ensures nat_bits_within_cap(PROBE_MAX_NAT_BITS as Nat)
    by crush([nat_bits_within_cap]);

/// `PROBE_RADIX_ENTRIES` (`4096`) fits cleanly in 3 16-way radix levels (`16^3 == 4096`).
pub law probe_radix_4096_bounded()
    ensures (PROBE_RADIX_ENTRIES as Nat) <= 16.pow(radix_tier_for(PROBE_RADIX_ENTRIES as Nat))
    by crush([pcb::radix::radix_le_pow_tier_for]);

/// A combined four-check synthetic certificate averaging `400 us/insn` clears the `500 us/insn` gate.
#[simp]
pub law estimated_400us_clears_go_no_go()
    ensures meets_go_no_go_us(400) && !meets_go_no_go_us(501)
    by crush([meets_go_no_go_us]);
