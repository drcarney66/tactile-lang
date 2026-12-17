//! Stable, versioned read-only view of compiled object files, linked images, binary sizes,
//! residual check sites, `std` codegen diagnostics, `tcb/spec` line budgets, and `/// cost:`
//! metadata (`tools/query/objects.tl`).
//!
//! Part of the L9 `[api]` `tools/query` crate:
//! - Sits strictly in the **stable, versioned** tier (`OBJECT_VIEW_VERSION = 1.0`,
//!   `StabilityTier::StableVersioned`), never exposing raw AST nodes or mutable build state.
//! - Projects content-addressed `ObjectFileRecord` (`ObjHash`) and `ImageRecord` (`ImageHash`)
//!   artifacts from `store/schema.tl` into read-only query records (`ObjectFileView`,
//!   `LinkedImageView`).
//! - Surfaces post-proof residual trap/check sites (`ResidualCheckEntry`), `std` known codegen
//!   rejections (`StdCodegenErrorEntry`), `tcb/spec` and `lang` line-count metrics
//!   (`SourceLineBudgetEntry`), and item-attached `/// cost: <spec> [<bench_path>]` declarations
//!   (`CostLineEntry`) so `tools/policy` lints and ratchets read them cleanly through `&Queries`.

use compiler::query::hir::{ItemId, StabilityTier, ViewVersion};
use door::types::{Digest, FunId, ImageHash, ObjHash, SourceSpan};
use ir::dialect::TrapKind;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use std::tools::store::{ObjectKey, ObjectKind};
use store::schema::{ImageRecord, ObjReloc, ObjSymbol, ObjectFileRecord};
use tactics_api::attrs::simp;

// ---- Stable Schema Version --------------------------------------------------------------------------

/// Current stable schema version of `ObjectView` (`1.0`).
pub const OBJECT_VIEW_VERSION: ViewVersion = ViewVersion { major: 1u16, minor: 0u16 };

// ---- Target Architecture & `/// cost:` Stable Value Views -------------------------------------------

/// Supported native compilation targets for object files and linked images.
pub enum TargetArchKind {
    /// Apple Silicon macOS (`aarch64-macos`, Mach-O).
    Aarch64Macos,
    /// Linux x86_64 (`x86_64-linux`, static `ET_EXEC` ELF64).
    X86_64Linux,
    /// Linux AArch64 (`aarch64-linux`, static `ET_EXEC` ELF64).
    Aarch64Linux,
}

impl TargetArchKind {
    /// Canonical single-byte discriminant (`0..=2`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 2u8
    {
        match self {
            TargetArchKind::Aarch64Macos => 0u8,
            TargetArchKind::X86_64Linux => 1u8,
            TargetArchKind::Aarch64Linux => 2u8,
        }
    }

    /// Canonical target triple string matching `ObjectFileRecord::target_arch`.
    pub open(pub) fn as_str(self) -> (s: &'static str)
        ensures !s.is_empty()
    {
        match self {
            TargetArchKind::Aarch64Macos => "aarch64-macos",
            TargetArchKind::X86_64Linux => "x86_64-linux",
            TargetArchKind::Aarch64Linux => "aarch64-linux",
        }
    }

    /// Parses a canonical target triple string into `TargetArchKind`.
    pub open(pub) fn parse(raw: &str) -> (res: Option<TargetArchKind>)
        ensures match res {
            Option::Some(k) => k.as_str() == raw,
            Option::None => true,
        }
    {
        if raw == "aarch64-macos" {
            Option::Some(TargetArchKind::Aarch64Macos)
        } else if raw == "x86_64-linux" {
            Option::Some(TargetArchKind::X86_64Linux)
        } else if raw == "aarch64-linux" {
            Option::Some(TargetArchKind::Aarch64Linux)
        } else {
            Option::None
        }
    }
}

impl Copy for TargetArchKind {
    open(pub) fn copy(&self) -> (r: TargetArchKind)
        ensures r == *self
    {
        match self {
            TargetArchKind::Aarch64Macos => TargetArchKind::Aarch64Macos,
            TargetArchKind::X86_64Linux => TargetArchKind::X86_64Linux,
            TargetArchKind::Aarch64Linux => TargetArchKind::Aarch64Linux,
        }
    }
}

impl Clone for TargetArchKind {
    open(pub) fn clone(&self) -> (c: TargetArchKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for TargetArchKind {
    open(pub) fn eq(&self, other: &TargetArchKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([TargetArchKind::eq, TargetArchKind::tag]);
}

/// Stable measurement unit for a tool-owned `/// cost:` specification.
pub enum CostUnitKind {
    /// Retired instructions (`insn` / `insns`).
    Insn,
    /// Memory loads (`load` / `loads`).
    Load,
    /// Memory stores (`store` / `stores`).
    Store,
    /// Heap allocations (`alloc` / `allocs`).
    Alloc,
    /// Kernel reduction steps for `decide` benches (`step` / `steps`).
    Step,
}

impl CostUnitKind {
    /// Canonical single-byte discriminant (`0..=4`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 4u8
    {
        match self {
            CostUnitKind::Insn => 0u8,
            CostUnitKind::Load => 1u8,
            CostUnitKind::Store => 2u8,
            CostUnitKind::Alloc => 3u8,
            CostUnitKind::Step => 4u8,
        }
    }
}

impl Copy for CostUnitKind {
    open(pub) fn copy(&self) -> (r: CostUnitKind)
        ensures r == *self
    {
        match self {
            CostUnitKind::Insn => CostUnitKind::Insn,
            CostUnitKind::Load => CostUnitKind::Load,
            CostUnitKind::Store => CostUnitKind::Store,
            CostUnitKind::Alloc => CostUnitKind::Alloc,
            CostUnitKind::Step => CostUnitKind::Step,
        }
    }
}

impl Clone for CostUnitKind {
    open(pub) fn clone(&self) -> (c: CostUnitKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for CostUnitKind {
    open(pub) fn eq(&self, other: &CostUnitKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([CostUnitKind::eq, CostUnitKind::tag]);
}

/// One counted `(count, unit)` entry in a stable `CostSpecView` (the grammar `CostCounts`).
pub struct CostCountView {
    /// Measured count.
    pub count: u64,
    /// Measured resource unit.
    pub unit: CostUnitKind,
}

impl Copy for CostCountView {
    open(pub) fn copy(&self) -> (r: CostCountView)
        ensures r == *self
    {
        CostCountView { count: self.count, unit: self.unit }
    }
}

impl Clone for CostCountView {
    open(pub) fn clone(&self) -> (c: CostCountView)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for CostCountView {
    open(pub) fn eq(&self, other: &CostCountView) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.count == other.count && self.unit == other.unit
    }
    law eq_spec(a, b) by crush([CostCountView::eq, CostUnitKind::eq_spec]);
}

/// Stable post-proof runtime check count clause in a `/// cost:` line (the grammar `CostChecks`).
pub enum CostChecksView {
    /// `; no check after proof`.
    NoCheck,
    /// `; <n> check(s) after proof`.
    Checks(u64),
}

impl Copy for CostChecksView {
    open(pub) fn copy(&self) -> (r: CostChecksView)
        ensures r == *self
    {
        match self {
            CostChecksView::NoCheck => CostChecksView::NoCheck,
            CostChecksView::Checks(n) => CostChecksView::Checks(*n),
        }
    }
}

impl Clone for CostChecksView {
    open(pub) fn clone(&self) -> (c: CostChecksView)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for CostChecksView {
    open(pub) fn eq(&self, other: &CostChecksView) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (CostChecksView::NoCheck, CostChecksView::NoCheck) => true,
            (CostChecksView::Checks(a), CostChecksView::Checks(b)) => *a == *b,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([CostChecksView::eq]);
}

/// Stable parsed specification of a `/// cost: <CostSpec> [<bench_path>]` line.
///
/// Compared directly against measured bench records in `TestOutcomeView` by `tools/policy/kernel_data_lint`.
pub struct CostSpecView {
    /// True when the line specifies `zero-cost`.
    pub is_zero_cost: bool,
    /// Measured `(count, unit)` items when `!is_zero_cost`.
    pub counts: Vec<CostCountView>,
    /// Optional `per <ident>` denominator unit (e.g. `"probe"`, `"limb"`).
    pub per_unit: Option<String>,
    /// Optional post-proof residual check clause (`no check` or `<n> check(s)`).
    pub checks: Option<CostChecksView>,
}

impl Drop for CostSpecView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CostSpecView { is_zero_cost: _, counts, per_unit, checks: _ } = self;
        let _ = (counts, per_unit);
    }
}

impl Eq for CostSpecView {
    fn eq(&self, other: &CostSpecView) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        if self.is_zero_cost != other.is_zero_cost {
            return false;
        }
        let checks_eq = match (&self.checks, &other.checks) {
            (Option::Some(a), Option::Some(c)) => a.eq(c),
            (Option::None, Option::None) => true,
            _ => false,
        };
        if !checks_eq {
            return false;
        }
        let per_eq = match (&self.per_unit, &other.per_unit) {
            (Option::Some(a), Option::Some(c)) => a.as_str() == c.as_str(),
            (Option::None, Option::None) => true,
            _ => false,
        };
        if !per_eq {
            return false;
        }
        if self.counts.len() != other.counts.len() {
            return false;
        }
        let mut i: usize = 0usize;
        while i < self.counts.len()
            invariant i <= self.counts.len()
            invariant forall j in 0usize..i { self.counts[j] == other.counts[j] }
            decreases self.counts.len() - i
        {
            if !self.counts[i].eq(&other.counts[i]) {
                return false;
            }
            i += 1usize;
        }
        true
    }
    law eq_spec(a, b) by crush([CostSpecView::eq::ensures(&a, &b)]);
}

/// One tool-owned `/// cost: <spec> [<bench_path>]` doc line attached to a resolved item.
pub struct CostLineEntry {
    /// Stable `ItemId` decorated by this `/// cost:` line.
    pub item_id: ItemId,
    /// Parsed `CostSpecView` claimed by the doc line.
    pub spec: CostSpecView,
    /// Canonical `[<bench_path>]` text naming the backing zero-cost test or bench.
    pub bench_path: String,
    /// True when the line failed the grammar `CostLine` lexical parsing.
    pub parse_error: bool,
    /// Source span of the `/// cost:` doc line.
    pub span: SourceSpan,
}

impl Drop for CostLineEntry {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CostLineEntry { item_id: _, spec, bench_path, parse_error: _, span: _ } = self;
        let _ = (spec, bench_path);
    }
}

// ---- Object File, Linked Image, Residual Check & Budget Views ---------------------------------------

/// Read-only view of one compiled object file (`ObjectKind::ObjectFile`, `ObjHash`).
pub struct ObjectFileView {
    /// Content-addressed store key (`obj_key.kind == ObjectKind::ObjectFile`).
    pub obj_key: ObjectKey,
    /// Typed `ObjHash` digest of the object file.
    pub obj_hash: ObjHash,
    /// Owning crate name.
    pub crate_name: String,
    /// Target triple for which the object was emitted.
    pub target_arch: TargetArchKind,
    /// Total raw ELF64 or Mach-O object size in bytes.
    pub byte_size: u64,
    /// Emitted `.text` / `__text` code section bytes.
    pub text_bytes: u64,
    /// Emitted `.rodata` / `__const` read-only data section bytes.
    pub rodata_bytes: u64,
    /// Emitted `.data` + `.bss` writable data section bytes.
    pub data_bytes: u64,
    /// Exported and referenced object symbol table entries.
    pub symbols: Vec<ObjSymbol>,
    /// All relocations checked by `link_check`.
    pub relocs: Vec<ObjReloc>,
}

impl Drop for ObjectFileView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ObjectFileView {
            obj_key: _,
            obj_hash: _,
            crate_name,
            target_arch: _,
            byte_size: _,
            text_bytes: _,
            rodata_bytes: _,
            data_bytes: _,
            symbols,
            relocs,
        } = self;
        let _ = (crate_name, symbols, relocs);
    }
}

/// Read-only view of one linked executable or library image (`ObjectKind::Image`, `ImageHash`).
pub struct LinkedImageView {
    /// Content-addressed store key (`image_key.kind == ObjectKind::Image`).
    pub image_key: ObjectKey,
    /// Typed `ImageHash` digest bound by `--check-exe`.
    pub image_hash: ImageHash,
    /// Target triple for this linked image.
    pub target_arch: TargetArchKind,
    /// Entry symbol name (`"_start"` for executables).
    pub entry_symbol: String,
    /// Total linked executable/library size on disk in bytes (feeds `binary_size_bytes` metric).
    pub byte_size: u64,
    /// Number of constituent per-function certificates in `ProgCertRecord.cert_keys`.
    pub cert_count: usize,
    /// Canonical digest of the linked `top_exe` / `exe_satisfies` theorem.
    pub link_thm_digest: Digest,
    /// True iff `tl-replay --check-exe` confirmed `image(FILE)` equals the statement literal.
    pub check_exe_passed: bool,
}

impl Drop for LinkedImageView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LinkedImageView {
            image_key: _,
            image_hash: _,
            target_arch: _,
            entry_symbol,
            byte_size: _,
            cert_count: _,
            link_thm_digest: _,
            check_exe_passed: _,
        } = self;
        let _ = entry_symbol;
    }
}

/// Read-only audit record for one runtime check / trap site after lowering and `NoTrap` elimination.
///
/// Undischarged entries (`discharged_by_notrap == false`) count toward the `residual_check_sites`
/// policy metric and zero-cost regression checks.
pub struct ResidualCheckEntry {
    /// Core₀ / lowered function symbol ID.
    pub fun_id: FunId,
    /// Optional stable HIR `ItemId` of the owning function.
    pub item_id: Option<ItemId>,
    /// Numbered `@site` identifier in `FunArena.sites`.
    pub site_id: u32,
    /// Specific `TrapKind` checked at this site (`Overflow`, `Bounds`, `DivZero`, `Narrow`, etc.).
    pub trap_kind: TrapKind,
    /// True iff a `NoTrap { fun, site }` theorem eliminated the runtime trap check during lowering.
    pub discharged_by_notrap: bool,
    /// Optional originating source span for diagnostics.
    pub span: Option<SourceSpan>,
}

impl Copy for ResidualCheckEntry {
    open(pub) fn copy(&self) -> (r: ResidualCheckEntry)
        ensures r == *self
    {
        ResidualCheckEntry {
            fun_id: self.fun_id,
            item_id: self.item_id.copy(),
            site_id: self.site_id,
            trap_kind: self.trap_kind,
            discharged_by_notrap: self.discharged_by_notrap,
            span: self.span.copy(),
        }
    }
}

impl Clone for ResidualCheckEntry {
    open(pub) fn clone(&self) -> (c: ResidualCheckEntry)
        ensures c == *self
    {
        self.copy()
    }
}

/// One `std` item rejected by native code generation (`std_known_codegen_errors`).
///
/// Tactile starts this count at `0`; any non-zero count is surfaced to `tools/policy/ratchets`.
pub struct StdCodegenErrorEntry {
    /// Optional stable `ItemId` of the rejected `std` item.
    pub item_id: Option<ItemId>,
    /// Canonical symbol path of the rejected `std` item.
    pub symbol: String,
    /// Human-readable backend rejection reason.
    pub reason: String,
    /// Optional source span of the rejected item.
    pub span: Option<SourceSpan>,
}

impl Drop for StdCodegenErrorEntry {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let StdCodegenErrorEntry { item_id: _, symbol, reason, span: _ } = self;
        let _ = (symbol, reason);
    }
}

/// Category of a size-budgeted source tree tracked by `tools/policy` (`tcb/spec` and `lang`).
pub enum LineBudgetScope {
    /// Trusted specifications under `tcb/spec/` (≤ 3,500 lines).
    TcbSpec,
    /// `lang` crate under `lang/` (≤ 4,000 lines).
    LangCrate,
}

impl Copy for LineBudgetScope {
    open(pub) fn copy(&self) -> (r: LineBudgetScope)
        ensures r == *self
    {
        match self {
            LineBudgetScope::TcbSpec => LineBudgetScope::TcbSpec,
            LineBudgetScope::LangCrate => LineBudgetScope::LangCrate,
        }
    }
}

impl Clone for LineBudgetScope {
    open(pub) fn clone(&self) -> (c: LineBudgetScope)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for LineBudgetScope {
    open(pub) fn eq(&self, other: &LineBudgetScope) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (LineBudgetScope::TcbSpec, LineBudgetScope::TcbSpec)
            | (LineBudgetScope::LangCrate, LineBudgetScope::LangCrate) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([LineBudgetScope::eq]);
}

/// Measured source line count for one file inside a size-budgeted tree (`tcb/spec` or `lang`).
pub struct SourceLineBudgetEntry {
    /// Which size-budgeted scope (`TcbSpec` or `LangCrate`) this file belongs to.
    pub scope: LineBudgetScope,
    /// Workspace-relative file path (e.g. `"tcb/spec/top.tl"`).
    pub rel_path: String,
    /// Total physical lines in the file.
    pub total_lines: u64,
    /// Non-blank, non-comment code/spec lines in the file.
    pub code_lines: u64,
}

impl Drop for SourceLineBudgetEntry {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let SourceLineBudgetEntry { scope: _, rel_path, total_lines: _, code_lines: _ } = self;
        let _ = rel_path;
    }
}

// ---- Ghost Specifications ---------------------------------------------------------------------------

/// Ghost predicate: every `ObjectFileView` in `objs` carries an `ObjectKind::ObjectFile` key and
/// distinct `obj_hash` values.
pub open(pub) ghost fn object_views_well_formed_spec(objs: Seq<ObjectFileView>) -> Prop {
    forall i: Nat {
        i < objs.len() ==> objs.index_at(i).obj_key.kind == ObjectKind::ObjectFile
    }
    && forall i: Nat, j: Nat {
        (i < objs.len() && j < objs.len() && objs.index_at(i).obj_hash == objs.index_at(j).obj_hash)
            ==> (i == j)
    }
}

/// Ghost predicate: every `LinkedImageView` in `imgs` carries an `ObjectKind::Image` key.
pub open(pub) ghost fn linked_images_well_formed_spec(imgs: Seq<LinkedImageView>) -> Prop {
    forall i: Nat {
        i < imgs.len() ==> imgs.index_at(i).image_key.kind == ObjectKind::Image
    }
}

/// Ghost recursive count of undischarged (`!discharged_by_notrap`) entries in `checks`.
pub open(pub) ghost fn residual_undischarged_count_spec(checks: Seq<ResidualCheckEntry>) -> Nat
    decreases checks.len()
{
    if checks.len() == 0 {
        0
    } else {
        let rest = residual_undischarged_count_spec(checks.subrange(1, checks.len()));
        if checks.index_at(0).discharged_by_notrap { rest } else { rest + 1 }
    }
}

/// Ghost recursive sum of `total_lines` across entries matching `scope`.
pub open(pub) ghost fn scope_total_lines_spec(
    entries: Seq<SourceLineBudgetEntry>,
    scope: LineBudgetScope,
) -> Nat
    decreases entries.len()
{
    if entries.len() == 0 {
        0
    } else {
        let rest = scope_total_lines_spec(entries.subrange(1, entries.len()), scope);
        let head = entries.index_at(0);
        if head.scope == scope { rest + (head.total_lines as Nat) } else { rest }
    }
}

// ---- Private Helpers for Line Sums, Record Cloning & Deterministic Ordering -------------------------

fn cmp_bytes_lex(a: &[u8], b: &[u8]) -> Ordering {
    let min_len = if a.len() < b.len() { a.len() } else { b.len() };
    let mut i: usize = 0usize;
    while i < min_len
        invariant i <= min_len
        decreases min_len - i
    {
        if a[i] < b[i] {
            return Ordering::Less;
        }
        if a[i] > b[i] {
            return Ordering::Greater;
        }
        i += 1usize;
    }
    if a.len() < b.len() {
        Ordering::Less
    } else if a.len() > b.len() {
        Ordering::Greater
    } else {
        Ordering::Equal
    }
}

fn cmp_object_view_order(a: &ObjectFileView, b: &ObjectFileView) -> Ordering {
    match cmp_bytes_lex(a.crate_name.as_bytes(), b.crate_name.as_bytes()) {
        Ordering::Equal => a.obj_hash.0.cmp(&b.obj_hash.0),
        non_eq => non_eq,
    }
}

fn clone_obj_symbols(xs: &[ObjSymbol]) -> (out: Vec<ObjSymbol>) with Alloc
    ensures out.len() == xs.len()
{
    let mut out: Vec<ObjSymbol> = Vec::with_capacity(xs.len());
    let mut i: usize = 0usize;
    while i < xs.len()
        invariant i <= xs.len() && out.len() == i
        decreases xs.len() - i
    {
        let s = &xs[i];
        out.push(ObjSymbol {
            sym_id: s.sym_id,
            fun_id: s.fun_id,
            name: s.name.clone(),
            offset: s.offset,
            size: s.size,
        });
        i += 1usize;
    }
    out
}

fn clone_obj_relocs(xs: &[ObjReloc]) -> (out: Vec<ObjReloc>) with Alloc
    ensures out.len() == xs.len()
{
    let mut out: Vec<ObjReloc> = Vec::with_capacity(xs.len());
    let mut i: usize = 0usize;
    while i < xs.len()
        invariant i <= xs.len() && out.len() == i
        decreases xs.len() - i
    {
        out.push(xs[i].copy());
        i += 1usize;
    }
    out
}

fn parse_target_arch_or_default(raw: &str) -> TargetArchKind {
    match TargetArchKind::parse(raw) {
        Option::Some(k) => k,
        Option::None => TargetArchKind::Aarch64Macos,
    }
}

fn has_obj_hash(objs: &[ObjectFileView], hash: ObjHash) -> (found: bool)
    ensures found <==> exists i: Nat {
        i < objs.view().len() && objs.view().index_at(i).obj_hash == hash
    }
{
    let mut i: usize = 0usize;
    while i < objs.len()
        invariant i <= objs.len()
        invariant forall k: Nat { k < (i as Nat) ==> objs.view().index_at(k).obj_hash != hash }
        decreases objs.len() - i
    {
        if objs[i].obj_hash == hash {
            return true;
        }
        i += 1usize;
    }
    false
}

fn sum_scope_total_lines(entries: &[SourceLineBudgetEntry], scope: LineBudgetScope) -> (total: u64)
    ensures (total as Nat) == scope_total_lines_spec(entries.view(), scope)
{
    let mut acc: u64 = 0u64;
    let mut i: usize = entries.len();
    while i > 0usize
        invariant i <= entries.len()
        invariant (acc as Nat)
            == scope_total_lines_spec(entries.view().subrange(i as Nat, entries.view().len()), scope)
        decreases i
    {
        i -= 1usize;
        if entries[i].scope == scope {
            acc = acc + entries[i].total_lines;
        }
    }
    acc
}

// ---- `ObjectView` (Stable, Versioned Read-Only Build-Output Facade) ---------------------------------

/// Stable, versioned read-only view of compiled objects, linked images, residual check sites,
/// `std` codegen errors, `/// cost:` entries, and `tcb/spec` / `lang` line budgets.
pub struct ObjectView {
    version: ViewVersion,
    objects: Vec<ObjectFileView>,
    images: Vec<LinkedImageView>,
    residual_checks: Vec<ResidualCheckEntry>,
    std_codegen_errors: Vec<StdCodegenErrorEntry>,
    cost_lines: Vec<CostLineEntry>,
    line_budgets: Vec<SourceLineBudgetEntry>,
}

impl Drop for ObjectView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ObjectView {
            version: _,
            objects,
            images,
            residual_checks,
            std_codegen_errors,
            cost_lines,
            line_budgets,
        } = self;
        let _ = (objects, images, residual_checks, std_codegen_errors, cost_lines, line_budgets);
    }
}

impl ObjectView {
    /// Constructs an empty `ObjectView` at `OBJECT_VIEW_VERSION`.
    pub fn empty() -> (v: ObjectView)
        ensures v.stability_tier().is_stable()
            && v.version() == OBJECT_VIEW_VERSION
            && v.objects().len() == 0usize
            && v.images().len() == 0usize
            && v.std_codegen_error_count() == 0u64
    {
        ObjectView {
            version: OBJECT_VIEW_VERSION,
            objects: Vec::new(),
            images: Vec::new(),
            residual_checks: Vec::new(),
            std_codegen_errors: Vec::new(),
            cost_lines: Vec::new(),
            line_budgets: Vec::new(),
        }
    }

    /// Stability tier of `ObjectView` (always `StabilityTier::StableVersioned`).
    pub fn stability_tier(&self) -> (tier: StabilityTier)
        ensures tier.is_stable() && tier.version() == self.version()
    {
        StabilityTier::StableVersioned { version: self.version }
    }

    /// Schema version of this `ObjectView` instance (currently `OBJECT_VIEW_VERSION`).
    pub fn version(&self) -> (v: ViewVersion)
        ensures true
    {
        self.version
    }

    /// Read-only slice of all compiled object files in deterministic crate order.
    pub fn objects(&self) -> (xs: &[ObjectFileView])
        ensures true
    {
        self.objects.as_slice()
    }

    /// Looks up a compiled object file by its `ObjHash`.
    pub fn object_by_hash(&self, hash: ObjHash) -> (o: Option<&ObjectFileView>)
        ensures match o {
            Option::Some(v) => v.obj_hash == hash,
            Option::None => true,
        }
    {
        let mut i: usize = 0usize;
        while i < self.objects.len()
            invariant i <= self.objects.len()
            decreases self.objects.len() - i
        {
            if self.objects[i].obj_hash == hash {
                return Option::Some(&self.objects[i]);
            }
            i += 1usize;
        }
        Option::None
    }

    /// Read-only slice of all linked executable and library images.
    pub fn images(&self) -> (xs: &[LinkedImageView])
        ensures true
    {
        self.images.as_slice()
    }

    /// Looks up a linked image by its `ImageHash`.
    pub fn image_by_hash(&self, hash: ImageHash) -> (img: Option<&LinkedImageView>)
        ensures match img {
            Option::Some(v) => v.image_hash == hash,
            Option::None => true,
        }
    {
        let mut i: usize = 0usize;
        while i < self.images.len()
            invariant i <= self.images.len()
            decreases self.images.len() - i
        {
            if self.images[i].image_hash == hash {
                return Option::Some(&self.images[i]);
            }
            i += 1usize;
        }
        Option::None
    }

    /// Total emitted byte size across all compiled object files in this view.
    pub fn total_object_bytes(&self) -> (bytes: u64)
        ensures true
    {
        let mut total: u64 = 0u64;
        let mut i: usize = 0usize;
        while i < self.objects.len()
            invariant i <= self.objects.len()
            decreases self.objects.len() - i
        {
            total = total.saturating_add(self.objects[i].byte_size);
            i += 1usize;
        }
        total
    }

    /// Largest linked executable/library image size in bytes (`0` when no image was linked).
    pub fn max_image_bytes(&self) -> (bytes: u64)
        ensures (self.images().len() == 0usize) ==> (bytes == 0u64)
    {
        let mut max_bytes: u64 = 0u64;
        let mut i: usize = 0usize;
        while i < self.images.len()
            invariant i <= self.images.len()
            decreases self.images.len() - i
        {
            if self.images[i].byte_size > max_bytes {
                max_bytes = self.images[i].byte_size;
            }
            i += 1usize;
        }
        max_bytes
    }

    /// Read-only slice of all post-lowering check/trap sites (both discharged and residual).
    pub fn residual_checks(&self) -> (xs: &[ResidualCheckEntry])
        ensures true
    {
        self.residual_checks.as_slice()
    }

    /// Count of remaining undischarged runtime trap check sites (`!discharged_by_notrap`).
    pub fn residual_check_count(&self) -> (n: u64)
        ensures (n as Nat) == residual_undischarged_count_spec(self.residual_checks().view())
    {
        let mut count: u64 = 0u64;
        let mut i: usize = self.residual_checks.len();
        while i > 0usize
            invariant i <= self.residual_checks.len()
            invariant (count as Nat)
                == residual_undischarged_count_spec(
                    self.residual_checks.view().subrange(i as Nat, self.residual_checks.view().len()),
                )
            decreases i
        {
            i -= 1usize;
            if !self.residual_checks[i].discharged_by_notrap {
                count = count + 1u64;
            }
        }
        count
    }

    /// Collects all check sites (discharged or residual) belonging to function `fun_id`.
    pub fn residual_checks_for_fun(&self, fun_id: FunId) -> (xs: Vec<&ResidualCheckEntry>) with Alloc
        ensures xs.len() <= self.residual_checks().len()
    {
        let mut out: Vec<&ResidualCheckEntry> = Vec::new();
        let mut i: usize = 0usize;
        while i < self.residual_checks.len()
            invariant i <= self.residual_checks.len() && out.len() <= i
            decreases self.residual_checks.len() - i
        {
            if self.residual_checks[i].fun_id == fun_id {
                out.push(&self.residual_checks[i]);
            }
            i += 1usize;
        }
        out
    }

    /// Read-only slice of all `std` items rejected by native code generation.
    pub fn std_codegen_errors(&self) -> (xs: &[StdCodegenErrorEntry])
        ensures true
    {
        self.std_codegen_errors.as_slice()
    }

    /// Count of `std` items rejected by code generation (`std_known_codegen_errors` metric).
    pub fn std_codegen_error_count(&self) -> (n: u64)
        ensures (n as Nat) == self.std_codegen_errors().view().len()
    {
        self.std_codegen_errors.len() as u64
    }

    /// Read-only slice of every `/// cost:` doc line discovered across the crate.
    pub fn cost_lines(&self) -> (xs: &[CostLineEntry])
        ensures true
    {
        self.cost_lines.as_slice()
    }

    /// Collects all `/// cost:` doc lines attached to stable item `item`.
    pub fn cost_lines_for_item(&self, item: ItemId) -> (xs: Vec<&CostLineEntry>) with Alloc
        ensures xs.len() <= self.cost_lines().len()
    {
        let mut out: Vec<&CostLineEntry> = Vec::new();
        let mut i: usize = 0usize;
        while i < self.cost_lines.len()
            invariant i <= self.cost_lines.len() && out.len() <= i
            decreases self.cost_lines.len() - i
        {
            if self.cost_lines[i].item_id == item {
                out.push(&self.cost_lines[i]);
            }
            i += 1usize;
        }
        out
    }

    /// Read-only slice of measured file line counts for `tcb/spec` and `lang` budgets.
    pub fn line_budgets(&self) -> (xs: &[SourceLineBudgetEntry])
        ensures true
    {
        self.line_budgets.as_slice()
    }

    /// Total physical lines in `tcb/spec/` (`tcb_spec_lines` ratchet metric).
    pub fn tcb_spec_total_lines(&self) -> (n: u64)
        ensures (n as Nat) == scope_total_lines_spec(self.line_budgets().view(), LineBudgetScope::TcbSpec)
    {
        sum_scope_total_lines(self.line_budgets.as_slice(), LineBudgetScope::TcbSpec)
    }

    /// Total physical lines in `lang/` (`lang_crate_lines` ratchet metric).
    pub fn lang_crate_total_lines(&self) -> (n: u64)
        ensures (n as Nat) == scope_total_lines_spec(self.line_budgets().view(), LineBudgetScope::LangCrate)
    {
        sum_scope_total_lines(self.line_budgets.as_slice(), LineBudgetScope::LangCrate)
    }

    /// Constructs a stable read-only `ObjectView` from content-addressed store records and build
    /// telemetry tables.
    pub fn from_store_records(
        objects: &[(ObjectKey, String, ObjectFileRecord)],
        images: &[(ObjectKey, ImageRecord, bool)],
        residual_checks: Vec<ResidualCheckEntry>,
        std_codegen_errors: Vec<StdCodegenErrorEntry>,
        cost_lines: Vec<CostLineEntry>,
        line_budgets: Vec<SourceLineBudgetEntry>,
    ) -> (view: ObjectView) with Alloc + Steps
        ensures view.stability_tier().is_stable()
        ensures view.version() == OBJECT_VIEW_VERSION
        ensures object_views_well_formed_spec(view.objects().view())
        ensures linked_images_well_formed_spec(view.images().view())
    {
        let mut obj_views: Vec<ObjectFileView> = Vec::new();
        let mut i: usize = 0usize;
        while i < objects.len()
            invariant i <= objects.len()
            invariant object_views_well_formed_spec(obj_views.view())
            decreases objects.len() - i
        {
            Steps::tick(1u64);
            let row = &objects[i];
            let key = row.0;
            let crate_name = &row.1;
            let rec = &row.2;
            let obj_hash = ObjHash(key.digest.copy());
            if key.kind == ObjectKind::ObjectFile && !has_obj_hash(obj_views.as_slice(), obj_hash) {
                let mut text_bytes: u64 = 0u64;
                let mut s_idx: usize = 0usize;
                while s_idx < rec.symbols.len()
                    invariant s_idx <= rec.symbols.len()
                    decreases rec.symbols.len() - s_idx
                {
                    text_bytes = text_bytes.saturating_add(rec.symbols[s_idx].size);
                    s_idx += 1usize;
                }
                let byte_size = rec.obj_bytes.len() as u64;
                let non_text = if byte_size >= text_bytes { byte_size - text_bytes } else { 0u64 };
                obj_views.push(ObjectFileView {
                    obj_key: key,
                    obj_hash,
                    crate_name: crate_name.clone(),
                    target_arch: parse_target_arch_or_default(rec.target_arch.as_str()),
                    byte_size,
                    text_bytes,
                    rodata_bytes: non_text,
                    data_bytes: 0u64,
                    symbols: clone_obj_symbols(rec.symbols.as_slice()),
                    relocs: clone_obj_relocs(rec.relocs.as_slice()),
                });
            }
            i += 1usize;
        }
        // Sort deterministically by `(crate_name, obj_hash)`.
        let n_obj = obj_views.len();
        let mut si: usize = 1usize;
        while si < n_obj
            invariant obj_views.len() == n_obj
            invariant object_views_well_formed_spec(obj_views.view())
            decreases n_obj - si
        {
            let mut sj: usize = si;
            while sj > 0usize
                invariant sj <= si
                invariant obj_views.len() == n_obj
                invariant object_views_well_formed_spec(obj_views.view())
                decreases sj
            {
                Steps::tick(1u64);
                if cmp_object_view_order(&obj_views[sj - 1usize], &obj_views[sj]) == Ordering::Greater {
                    obj_views.swap(sj - 1usize, sj);
                    sj -= 1usize;
                } else {
                    break;
                }
            }
            si += 1usize;
        }
        let mut img_views: Vec<LinkedImageView> = Vec::new();
        let mut j: usize = 0usize;
        while j < images.len()
            invariant j <= images.len()
            invariant linked_images_well_formed_spec(img_views.view())
            decreases images.len() - j
        {
            Steps::tick(1u64);
            let row = &images[j];
            let key = row.0;
            let rec = &row.1;
            let check_exe_passed = row.2;
            if key.kind == ObjectKind::Image {
                img_views.push(LinkedImageView {
                    image_key: key,
                    image_hash: ImageHash(rec.prog_cert.image_hash.copy()),
                    target_arch: parse_target_arch_or_default(rec.target_arch.as_str()),
                    entry_symbol: rec.entry_symbol.clone(),
                    byte_size: rec.image_bytes.len() as u64,
                    cert_count: rec.prog_cert.cert_keys.len(),
                    link_thm_digest: rec.prog_cert.link_thm_digest.copy(),
                    check_exe_passed,
                });
            }
            j += 1usize;
        }
        ObjectView {
            version: OBJECT_VIEW_VERSION,
            objects: obj_views,
            images: img_views,
            residual_checks,
            std_codegen_errors,
            cost_lines,
            line_budgets,
        }
    }
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// `ObjectView` always advertises the stable, versioned tier.
#[simp]
pub law object_view_is_stable(v: &ObjectView)
    ensures v.stability_tier().is_stable()
    by crush([ObjectView::stability_tier::ensures(v)]);

/// `TargetArchKind::parse` is a right inverse of `TargetArchKind::as_str`.
#[simp]
pub law target_arch_roundtrip(k: TargetArchKind)
    ensures TargetArchKind::parse(k.as_str()) == Option::Some(k)
    by crush([TargetArchKind::as_str, TargetArchKind::parse]);

/// Undischarged residual check count is always bounded by total recorded check sites.
pub law residual_undischarged_bounded(checks: Seq<ResidualCheckEntry>)
    ensures residual_undischarged_count_spec(checks) <= checks.len()
    decreases checks.len()
{
    if checks.len() == 0 {
        by crush([residual_undischarged_count_spec])
    } else {
        let tail = checks.subrange(1, checks.len());
        residual_undischarged_bounded(tail);
        by crush([residual_undischarged_count_spec])
    }
}
