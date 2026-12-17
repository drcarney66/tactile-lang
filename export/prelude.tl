//! Shared `lean4export 3.1.0` NDJSON prelude and per-process table sharing (`export/prelude.tl`).
//!
//! Emits the `meta` header and one shared `in`/`il` name-and-level prelude per checker process,
//! pins the Lean 4.35.0 `Init`
//! base closure (`tcb/checker/base/manifest.toml`, `481` decls / `18533` records) so base names
//! cannot be redeclared, and tracks mono Core/MIR declarations shared across per-function checks
//! inside one checker process.

use lang::bool::bool;
use lang::char::char;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Nat;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::tools::blake3::{Digest, Hasher as Blake3Hasher, hash as blake3_hash};
use std::tools::json::JsonWriter;
use tactics_api::attrs::simp;
use tcb::checker::precheck::{MAX_BVAR_INDEX, PinnedBaseSpec, sha256_bytes};
use tcb::spec::prims::{
    Digest256, KernelName, NameSeg, WellKnown, bytes_eq, digest256_eq, digest256_is_nonzero,
    well_known_entry,
};

// ---- Format and pinned Lean 4.35.0 `Init` base constants --------------------------------------------

/// Required `lean4export` wire format version verified by `tcb::checker::precheck`.
pub const LEAN4EXPORT_FORMAT_VERSION: &str = "3.1.0";

/// Exporter tool identifier written in the `meta` header record.
pub const TACTILE_EXPORTER_NAME: &str = "tactile-export";

/// Exporter tool version written in the `meta` header record.
pub const TACTILE_EXPORTER_VERSION: &str = "2.0.0";

/// Pinned Lean 4 toolchain version for the `Init` base closure (`tcb/checker/base/manifest.toml`).
pub const PINNED_LEAN_VERSION: &str = "4.35.0";

/// Pinned Lean 4.35.0 `Init` base declaration count (`tcb/checker/base/manifest.toml`).
pub const PINNED_BASE_DECL_COUNT: u64 = 481u64;

/// Pinned Lean 4.35.0 `Init` base NDJSON record count (`tcb/checker/base/manifest.toml`).
pub const PINNED_BASE_RECORD_COUNT: u64 = 18533u64;

/// Reserved `in` table ID `0` denoting `Name.anonymous`.
pub const NAME_ID_ANON: u32 = 0u32;

/// Reserved `il` table ID `0` denoting `Level.zero`.
pub const LEVEL_ID_ZERO: u32 = 0u32;

/// Table kind tag for `in` (names) in `PreludeErr::TableIndexOverflow`.
pub const TABLE_KIND_NAME: u8 = 1u8;

/// Table kind tag for `il` (universe levels) in `PreludeErr::TableIndexOverflow`.
pub const TABLE_KIND_LEVEL: u8 = 2u8;

/// Table kind tag for `ie` (expressions) in `PreludeErr::TableIndexOverflow`.
pub const TABLE_KIND_EXPR: u8 = 3u8;

/// Domain-separation tag matching `term::merkle::TAG_NAME_ANON`.
pub const TAG_NAME_ANON: u8 = 0x00u8;
/// Domain-separation tag matching `term::merkle::TAG_NAME_STR`.
pub const TAG_NAME_STR: u8 = 0x01u8;
/// Domain-separation tag matching `term::merkle::TAG_NAME_NUM`.
pub const TAG_NAME_NUM: u8 = 0x02u8;

/// Domain-separation tag for `Level.zero` prelude deduplication.
pub const TAG_LVL_ZERO: u8 = 0x10u8;
/// Domain-separation tag for `Level.succ` prelude deduplication.
pub const TAG_LVL_SUCC: u8 = 0x11u8;
/// Domain-separation tag for `Level.max` prelude deduplication.
pub const TAG_LVL_MAX: u8 = 0x12u8;
/// Domain-separation tag for `Level.imax` prelude deduplication.
pub const TAG_LVL_IMAX: u8 = 0x13u8;
/// Domain-separation tag for `Level.param` prelude deduplication.
pub const TAG_LVL_PARAM: u8 = 0x15u8;

/// Canonical injective BLAKE3 digest of `Name.anonymous` (identical to `term::merkle::hash_name_anon`).
pub fn hash_anon_name_digest() -> (d: Digest)
    ensures true
{
    let mut h = Blake3Hasher::new();
    let tag: [u8; 1] = [TAG_NAME_ANON];
    h.update(tag.as_slice());
    h.finalize()
}

/// One structured `Name.str(parent, seg)` Merkle hashing step (identical to `term::merkle::hash_name_str_step`).
pub fn hash_name_str_child(parent_digest: Digest, seg: &[u8]) -> (d: Digest)
    ensures true
{
    let mut h = Blake3Hasher::new();
    let tag: [u8; 1] = [TAG_NAME_STR];
    h.update(tag.as_slice());
    h.update(parent_digest.as_bytes().as_slice());
    h.update_u32_le(u32::truncate(seg.len()));
    h.update(seg);
    h.finalize()
}

/// One structured `Name.num(parent, num)` Merkle hashing step (identical to `term::merkle::hash_name_num_step`).
pub fn hash_name_num_child(parent_digest: Digest, num: u64) -> (d: Digest)
    ensures true
{
    let mut h = Blake3Hasher::new();
    let tag: [u8; 1] = [TAG_NAME_NUM];
    h.update(tag.as_slice());
    h.update(parent_digest.as_bytes().as_slice());
    h.update_u64_le(num);
    h.finalize()
}

/// Canonical injective BLAKE3 digest for `Level.zero`.
pub fn hash_level_zero_digest() -> (d: Digest)
    ensures true
{
    let mut h = Blake3Hasher::new();
    let tag: [u8; 1] = [TAG_LVL_ZERO];
    h.update(tag.as_slice());
    h.finalize()
}

/// Canonical injective BLAKE3 digest for `Level.succ(u)`.
pub fn hash_level_succ_digest(u: Digest) -> (d: Digest)
    ensures true
{
    let mut h = Blake3Hasher::new();
    let tag: [u8; 1] = [TAG_LVL_SUCC];
    h.update(tag.as_slice());
    h.update(u.as_bytes().as_slice());
    h.finalize()
}

/// Canonical injective BLAKE3 digest for `Level.max(u, v)`.
pub fn hash_level_max_digest(u: Digest, v: Digest) -> (d: Digest)
    ensures true
{
    let mut h = Blake3Hasher::new();
    let tag: [u8; 1] = [TAG_LVL_MAX];
    h.update(tag.as_slice());
    h.update(u.as_bytes().as_slice());
    h.update(v.as_bytes().as_slice());
    h.finalize()
}

/// Canonical injective BLAKE3 digest for `Level.imax(u, v)`.
pub fn hash_level_imax_digest(u: Digest, v: Digest) -> (d: Digest)
    ensures true
{
    let mut h = Blake3Hasher::new();
    let tag: [u8; 1] = [TAG_LVL_IMAX];
    h.update(tag.as_slice());
    h.update(u.as_bytes().as_slice());
    h.update(v.as_bytes().as_slice());
    h.finalize()
}

/// Canonical injective BLAKE3 digest for `Level.param(name_digest)`.
pub fn hash_level_param_digest(name_digest: Digest) -> (d: Digest)
    ensures true
{
    let mut h = Blake3Hasher::new();
    let tag: [u8; 1] = [TAG_LVL_PARAM];
    h.update(tag.as_slice());
    h.update(name_digest.as_bytes().as_slice());
    h.finalize()
}

/// Canonical wire-expression hashes keyed by wire IDs (for global `ie` deduplication matching `nanoda`).
pub fn hash_wire_bvar(idx: u64) -> Digest {
    let mut h = Blake3Hasher::new();
    let t: [u8; 1] = [0x61u8];
    h.update(t.as_slice());
    h.update_u64_le(idx);
    h.finalize()
}

pub fn hash_wire_sort(lvl_id: u32) -> Digest {
    let mut h = Blake3Hasher::new();
    let t: [u8; 1] = [0x62u8];
    h.update(t.as_slice());
    h.update_u64_le(lvl_id as u64);
    h.finalize()
}

pub fn hash_wire_const(name_id: u32, us: &[u32]) -> Digest {
    let mut h = Blake3Hasher::new();
    let t: [u8; 1] = [0x63u8];
    h.update(t.as_slice());
    h.update_u64_le(name_id as u64);
    h.update_u64_le(us.len() as u64);
    for i in 0usize..us.len() {
        h.update_u64_le(us[i] as u64);
    }
    h.finalize()
}

pub fn hash_wire_app(fn_id: u32, arg_id: u32) -> Digest {
    let mut h = Blake3Hasher::new();
    let t: [u8; 1] = [0x64u8];
    h.update(t.as_slice());
    h.update_u64_le(fn_id as u64);
    h.update_u64_le(arg_id as u64);
    h.finalize()
}

pub fn hash_wire_binder(is_forall: bool, bi_tag: u8, ty_id: u32, body_id: u32) -> Digest {
    let mut h = Blake3Hasher::new();
    let t: [u8; 2] = [if is_forall { 0x66u8 } else { 0x65u8 }, bi_tag];
    h.update(t.as_slice());
    h.update_u64_le(ty_id as u64);
    h.update_u64_le(body_id as u64);
    h.finalize()
}

pub fn hash_wire_let(nondep: bool, ty_id: u32, val_id: u32, body_id: u32) -> Digest {
    let mut h = Blake3Hasher::new();
    let t: [u8; 2] = [0x67u8, if nondep { 1u8 } else { 0u8 }];
    h.update(t.as_slice());
    h.update_u64_le(ty_id as u64);
    h.update_u64_le(val_id as u64);
    h.update_u64_le(body_id as u64);
    h.finalize()
}

pub fn hash_wire_nat_val(dec: &[u8]) -> Digest {
    let mut h = Blake3Hasher::new();
    let t: [u8; 1] = [0x68u8];
    h.update(t.as_slice());
    h.update_u64_le(dec.len() as u64);
    h.update(dec);
    h.finalize()
}

pub fn hash_wire_str_val(s: &[u8]) -> Digest {
    let mut h = Blake3Hasher::new();
    let t: [u8; 1] = [0x69u8];
    h.update(t.as_slice());
    h.update_u64_le(s.len() as u64);
    h.update(s);
    h.finalize()
}

pub fn hash_wire_proj(type_name: u32, idx: u64, struct_expr: u32) -> Digest {
    let mut h = Blake3Hasher::new();
    let t: [u8; 1] = [0x6au8];
    h.update(t.as_slice());
    h.update_u64_le(type_name as u64);
    h.update_u64_le(idx);
    h.update_u64_le(struct_expr as u64);
    h.finalize()
}

// ---- Structured hierarchical Lean `Name` (never flattened with `.`) ---------------------------------

/// One owned segment of a hierarchical Lean kernel `Name` (`Name.str` vs `Name.num`).
///
/// Keeping string and numeric segments disjoint prevents `["Quot", "sound"]` from ever colliding
/// with a single-segment escaped name `["Quot.sound"]` (`«Quot.sound»`).
pub enum NameComponent {
    /// String component (`Name.str parent s`).
    Str(String),
    /// Numeric component (`Name.num parent n`).
    Num(u64),
}

impl Drop for NameComponent {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            NameComponent::Str(s) => {
                let _ = s;
            }
            NameComponent::Num(_) => {}
        }
    }
}

impl Clone for NameComponent {
    effect E = Alloc;

    fn clone(&self) -> (c: NameComponent) with Alloc
        ensures c == *self
    {
        match self {
            NameComponent::Str(s) => NameComponent::Str(s.clone()),
            NameComponent::Num(n) => NameComponent::Num(*n),
        }
    }
}

impl Eq for NameComponent {
    open fn eq(&self, other: &NameComponent) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (NameComponent::Str(a), NameComponent::Str(b)) => a.eq(b),
            (NameComponent::Num(a), NameComponent::Num(b)) => *a == *b,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([NameComponent::eq, String::eq_spec]);
}

impl NameComponent {
    /// Compares `self` against a static TCB `NameSeg` without flattening.
    pub fn matches_tcb_seg(&self, seg: &NameSeg) -> (ok: bool)
        ensures match (self, seg) {
            (NameComponent::Str(_), NameSeg::Num(_)) | (NameComponent::Num(_), NameSeg::Str(_)) => !ok,
            _ => true,
        }
    {
        match (self, seg) {
            (NameComponent::Str(s), NameSeg::Str(bs)) => bytes_eq(s.as_bytes(), *bs),
            (NameComponent::Num(a), NameSeg::Num(b)) => *a == *b,
            _ => false,
        }
    }
}

/// Owned structured hierarchical Lean kernel `Name` represented as root-to-leaf components.
///
/// An empty component sequence denotes `Name.anonymous` (`in = 0`).
pub struct StructuredName {
    /// Ordered hierarchical components from outermost namespace to leaf identifier.
    pub components: Vec<NameComponent>,
}

impl View for StructuredName {
    ghost type V = Seq<NameComponent>;

    open(pub) ghost fn view(&self) -> Seq<NameComponent> {
        self.components.view()
    }
}

impl Drop for StructuredName {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let StructuredName { components } = self;
        let _ = components;
    }
}

impl Clone for StructuredName {
    effect E = Alloc;

    fn clone(&self) -> (c: StructuredName) with Alloc
        ensures c.view() == self.view()
    {
        StructuredName { components: self.components.clone() }
    }
}

impl Eq for StructuredName {
    open fn eq(&self, other: &StructuredName) -> (b: bool)
        ensures b <==> (self.view() == other.view())
    {
        self.components.eq(&other.components)
    }
    law eq_spec(a, b) by crush([StructuredName::eq]);
}

impl StructuredName {
    /// Constructs `Name.anonymous` (empty component sequence).
    pub fn anonymous() -> (n: StructuredName)
        ensures n.view() == Seq::empty()
    {
        StructuredName { components: Vec::<NameComponent>::new() }
    }

    /// Constructs a 1-component structured string name `[a]`.
    pub fn from_str1(a: &str) -> (n: StructuredName) with Alloc
        ensures n.view().len() == 1
    {
        let mut components = Vec::<NameComponent>::with_capacity(1usize);
        components.push(NameComponent::Str(String::from_str(a)));
        StructuredName { components }
    }

    /// Constructs a 2-component structured string name `[a, b]`.
    pub fn from_str2(a: &str, b: &str) -> (n: StructuredName) with Alloc
        ensures n.view().len() == 2
    {
        let mut components = Vec::<NameComponent>::with_capacity(2usize);
        components.push(NameComponent::Str(String::from_str(a)));
        components.push(NameComponent::Str(String::from_str(b)));
        StructuredName { components }
    }

    /// Number of hierarchical components (`0` for `Name.anonymous`).
    pub fn len(&self) -> (k: usize)
        ensures (k as Nat) == self.view().len()
    {
        self.components.len()
    }

    /// Whether `self` is `Name.anonymous`.
    pub open(pub) fn is_anonymous(&self) -> (anon: bool)
        ensures anon <==> (self.len() == 0usize)
    {
        self.len() == 0usize
    }

    /// Component-wise match against a TCB `KernelName` (`1..=4` segments, never flattened).
    pub fn matches_kernel_name(&self, target: &KernelName) -> (ok: bool)
        ensures ok ==> (self.len() == (target.len as usize) && 1u8 <= target.len && target.len <= 4u8)
    {
        if target.len == 0u8 || target.len > 4u8 || self.components.len() != (target.len as usize) {
            return false;
        }
        let n = target.len as usize;
        for i in 0usize..n {
            if !self.components[i].matches_tcb_seg(&target.segs[i]) {
                return false;
            }
        }
        true
    }

    /// Strict two-axiom allowlist check (`[["propext"], ["Quot", "sound"]]`) by structured segments.
    ///
    /// Rejects single-component `["Quot.sound"]` (`«Quot.sound»`) and `["evil.ax"]`.
    pub fn is_allowed_axiom(&self) -> (ok: bool)
        ensures ok ==> (self.len() == 1usize || self.len() == 2usize)
    {
        let propext = well_known_entry(&WellKnown::Propext).kernel_name;
        let quot_sound = well_known_entry(&WellKnown::QuotSound).kernel_name;
        self.matches_kernel_name(&propext) || self.matches_kernel_name(&quot_sound)
    }

    /// Computes the canonical injective BLAKE3 digest of `self` by segment kind and payload.
    pub fn canonical_digest(&self) -> (d: Digest) with Alloc
        ensures true
    {
        let mut cur = hash_anon_name_digest();
        for i in 0usize..self.components.len() {
            match &self.components[i] {
                NameComponent::Str(s) => {
                    cur = hash_name_str_child(cur, s.as_bytes());
                }
                NameComponent::Num(n) => {
                    cur = hash_name_num_child(cur, *n);
                }
            }
        }
        cur
    }
}

// ---- `meta` header record and shared-declaration tracking -------------------------------------------

/// `lean4export 3.1.0` `meta` header emitted strictly once at line 1 of a checker stream.
pub struct ExportMeta {
    /// Wire format version (must be `"3.1.0"`).
    pub format_version: String,
    /// Exporter tool name (`"tactile-export"`).
    pub exporter_name: String,
    /// Exporter tool version (`"2.0.0"`).
    pub exporter_version: String,
    /// Target Lean 4 toolchain version (`"4.35.0"`).
    pub lean_version: String,
    /// Target Lean 4 git commit hash.
    pub lean_githash: String,
}

impl Drop for ExportMeta {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ExportMeta { format_version, exporter_name, exporter_version, lean_version, lean_githash } = self;
        let _ = (format_version, exporter_name, exporter_version, lean_version, lean_githash);
    }
}

impl ExportMeta {
    /// Constructs the pinned `ExportMeta` targeting `lean4export 3.1.0` and Lean `4.35.0`.
    pub fn default_meta() -> (m: ExportMeta) with Alloc
        ensures m.format_version.view() == LEAN4EXPORT_FORMAT_VERSION.view()
            && m.lean_version.view() == PINNED_LEAN_VERSION.view()
    {
        ExportMeta {
            format_version: String::from_str(LEAN4EXPORT_FORMAT_VERSION),
            exporter_name: String::from_str(TACTILE_EXPORTER_NAME),
            exporter_version: String::from_str(TACTILE_EXPORTER_VERSION),
            lean_version: String::from_str(PINNED_LEAN_VERSION),
            lean_githash: String::from_str("4.35.0"),
        }
    }

    /// Writes the single-line `{"meta":{...}}\n` NDJSON record into `w` in canonical key order.
    pub fn write_meta_line(&self, w: &mut JsonWriter) with Alloc
        ensures w.view().len() > old(w).view().len()
    {
        w.begin_object();
        w.write_key("meta");
        w.begin_object();
        w.write_key("exporter");
        w.begin_object();
        w.write_key("name");
        w.write_str(self.exporter_name.as_str());
        w.write_comma();
        w.write_key("version");
        w.write_str(self.exporter_version.as_str());
        w.end_object();
        w.write_comma();
        w.write_key("format");
        w.begin_object();
        w.write_key("version");
        w.write_str(self.format_version.as_str());
        w.end_object();
        w.write_comma();
        w.write_key("lean");
        w.begin_object();
        w.write_key("githash");
        w.write_str(self.lean_githash.as_str());
        w.write_comma();
        w.write_key("version");
        w.write_str(self.lean_version.as_str());
        w.end_object();
        w.end_object();
        w.end_object();
        w.write_newline();
    }
}

/// Snapshot of dense table watermarks and pinned base digests after seeding the shared prelude.
pub struct PreludeAnchor {
    /// Next available `in` name record ID (`>= 1`; `0` is `Name.anonymous`).
    pub next_name_id: u32,
    /// Next available `il` universe-level record ID (`>= 1`; `0` is `Level.zero`).
    pub next_level_id: u32,
    /// Next available `ie` expression record ID (`>= 0`).
    pub next_expr_id: u32,
    /// Total NDJSON records occupied by the shared prelude (`meta` + base + shared tables).
    pub prelude_records: u64,
    /// Number of declarations inside the pinned `Init` base closure.
    pub base_decl_count: u64,
    /// SHA-256 digest of the pinned `Init` base NDJSON bytes (matches `PinnedBaseSpec`).
    pub base_sha256: Digest256,
    /// BLAKE3 digest of the pinned `Init` base NDJSON bytes.
    pub base_blake3: Digest,
}

impl Copy for PreludeAnchor {
    open(pub) fn copy(&self) -> (r: PreludeAnchor)
        ensures r == *self
    {
        PreludeAnchor {
            next_name_id: self.next_name_id,
            next_level_id: self.next_level_id,
            next_expr_id: self.next_expr_id,
            prelude_records: self.prelude_records,
            base_decl_count: self.base_decl_count,
            base_sha256: Digest256 {
                w0: self.base_sha256.w0,
                w1: self.base_sha256.w1,
                w2: self.base_sha256.w2,
                w3: self.base_sha256.w3,
            },
            base_blake3: self.base_blake3.copy(),
        }
    }
}

impl Clone for PreludeAnchor {
    open(pub) fn clone(&self) -> (c: PreludeAnchor)
        ensures c == *self
    {
        self.copy()
    }
}

/// Category of a shared declaration reused across per-function checks in one checker process.
pub enum SharedDeclKind {
    /// Pinned Lean 4.35.0 `Init` base declaration (locked against redeclaration).
    BaseInit,
    /// Monomorphized Core function arena ingested once and shared by all passes/checks.
    MonoCore,
    /// MIR function arena ingested once and shared by lowering, opt, and isel checks.
    Mir,
    /// Target selection / physical dialect function arena (`a64.sel`, `a64.phys`, `x64.*`).
    MachineDialect,
    /// Shared library law or checker definition reused across units.
    SharedLemma,
}

impl Copy for SharedDeclKind {
    open(pub) fn copy(&self) -> (r: SharedDeclKind)
        ensures r == *self
    {
        match self {
            SharedDeclKind::BaseInit => SharedDeclKind::BaseInit,
            SharedDeclKind::MonoCore => SharedDeclKind::MonoCore,
            SharedDeclKind::Mir => SharedDeclKind::Mir,
            SharedDeclKind::MachineDialect => SharedDeclKind::MachineDialect,
            SharedDeclKind::SharedLemma => SharedDeclKind::SharedLemma,
        }
    }
}

impl Clone for SharedDeclKind {
    open(pub) fn clone(&self) -> (c: SharedDeclKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for SharedDeclKind {
    open(pub) fn eq(&self, other: &SharedDeclKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (SharedDeclKind::BaseInit, SharedDeclKind::BaseInit)
            | (SharedDeclKind::MonoCore, SharedDeclKind::MonoCore)
            | (SharedDeclKind::Mir, SharedDeclKind::Mir)
            | (SharedDeclKind::MachineDialect, SharedDeclKind::MachineDialect)
            | (SharedDeclKind::SharedLemma, SharedDeclKind::SharedLemma) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([SharedDeclKind::eq]);
}

/// Index record for one declaration already emitted into the active checker process stream.
pub struct SharedDeclEntry {
    /// Canonical declaration key (BLAKE3 digest).
    pub decl_digest: Digest,
    /// Structured-name digest of the declaration's kernel name.
    pub name_digest: Digest,
    /// Assigned `in` table ID in the active checker process.
    pub name_id: u32,
    /// Classification of the shared declaration.
    pub kind: SharedDeclKind,
    /// 1-based NDJSON record line where this declaration was emitted.
    pub emitted_at_record: u64,
}

impl Copy for SharedDeclEntry {
    open(pub) fn copy(&self) -> (r: SharedDeclEntry)
        ensures r == *self
    {
        SharedDeclEntry {
            decl_digest: self.decl_digest.copy(),
            name_digest: self.name_digest.copy(),
            name_id: self.name_id,
            kind: self.kind.copy(),
            emitted_at_record: self.emitted_at_record,
        }
    }
}

impl Clone for SharedDeclEntry {
    open(pub) fn clone(&self) -> (c: SharedDeclEntry)
        ensures c == *self
    {
        self.copy()
    }
}

/// Error returned while initializing or extending a per-process `ProcessPrelude`.
pub enum PreludeErr {
    /// Attempted to emit the `meta` header a second time in the same checker stream.
    MetaAlreadyEmitted,
    /// Attempted to seed the pinned `Init` base closure more than once.
    BaseAlreadySeeded,
    /// Pinned `Init` base NDJSON bytes did not match `PinnedBaseSpec::ndjson_sha256`.
    BaseHashMismatch {
        /// Expected SHA-256 from `tcb/checker/base/manifest.toml`.
        expected: Digest256,
        /// Actual SHA-256 computed over the supplied base bytes.
        actual: Digest256,
    },
    /// Pinned `Init` base record count did not match `PinnedBaseSpec::ndjson_records_count`.
    BaseRecordCountMismatch {
        /// Expected record count (`18533`).
        expected: u64,
        /// Actual newline-delimited record count observed.
        actual: u64,
    },
    /// Unit attempted to declare a structured name already locked by the pinned `Init` base.
    BaseNameCollision {
        /// Canonical digest of the colliding structured name.
        name_digest: Digest,
    },
    /// Dense table ID would exceed `MAX_BVAR_INDEX` (`2^32 - 2`, blocking `+ 1` wrap).
    TableIndexOverflow {
        /// Which table overflowed (`TABLE_KIND_NAME`, `TABLE_KIND_LEVEL`, or `TABLE_KIND_EXPR`).
        table_kind: u8,
        /// Offending next ID.
        next_id: u64,
    },
}

// ---- Terminating base-closure NDJSON line scanner (for `seed_pinned_base`, zero `div`) --------------

struct BaseCur {
    hi: usize,
    pos: usize,
    ok: bool,
} invariant {
    self.pos <= self.hi
}

fn base_ws(src: &[u8], c: &mut BaseCur) {
    while c.pos < c.hi && c.pos < src.len()
        && (src[c.pos] == b' ' || src[c.pos] == b'\t' || src[c.pos] == b'\r')
        invariant c.pos <= c.hi
        decreases c.hi - c.pos
    {
        c.pos += 1usize;
    }
}

fn base_peek(src: &[u8], c: &mut BaseCur) -> u8 {
    base_ws(src, c);
    if c.pos < c.hi && c.pos < src.len() { src[c.pos] } else { 0u8 }
}

fn base_expect(src: &[u8], c: &mut BaseCur, want: u8) {
    base_ws(src, c);
    if c.pos < c.hi && c.pos < src.len() && src[c.pos] == want {
        c.pos += 1usize;
    } else {
        c.ok = false;
    }
}

fn base_hex4(src: &[u8], p: usize, hi: usize) -> Option<u32> {
    if hi < p || (hi - p) < 4usize || hi > src.len() {
        return Option::None;
    }
    let mut acc: u32 = 0u32;
    for k in 0usize..4usize {
        let b = src[p + k];
        let v: u32 = if b'0' <= b && b <= b'9' {
            (b - b'0') as u32
        } else if b'a' <= b && b <= b'f' {
            ((b - b'a') + 10u8) as u32
        } else if b'A' <= b && b <= b'F' {
            ((b - b'A') + 10u8) as u32
        } else {
            return Option::None;
        };
        acc = (acc << 4u32) | v;
    }
    Option::Some(acc)
}

fn base_read_str_span(src: &[u8], c: &mut BaseCur) -> (usize, usize) {
    base_expect(src, c, b'"');
    if !c.ok {
        return (0usize, 0usize);
    }
    let start = c.pos;
    while c.pos < c.hi && c.pos < src.len() && src[c.pos] != b'"'
        invariant start <= c.pos && c.pos <= c.hi
        decreases c.hi - c.pos
    {
        if src[c.pos] == b'\\' {
            c.pos += 1usize;
            if c.pos >= c.hi {
                c.ok = false;
                return (0usize, 0usize);
            }
        }
        c.pos += 1usize;
    }
    let end = c.pos;
    base_expect(src, c, b'"');
    (start, end)
}

fn base_decode_str(src: &[u8], c: &mut BaseCur) -> Vec<u8> with Alloc {
    let (lo, hi) = base_read_str_span(src, c);
    let mut out = Vec::<u8>::new();
    if !c.ok || lo > hi || hi > src.len() {
        c.ok = false;
        return out;
    }
    let mut i = lo;
    while i < hi
        invariant lo <= i && i <= hi
        decreases hi - i
    {
        let b = src[i];
        i += 1usize;
        if b != b'\\' {
            out.push(b);
        } else if i >= hi {
            c.ok = false;
            return out;
        } else {
            let esc = src[i];
            i += 1usize;
            if esc == b'"' || esc == b'\\' || esc == b'/' {
                out.push(esc);
            } else if esc == b'b' {
                out.push(0x08u8);
            } else if esc == b'f' {
                out.push(0x0cu8);
            } else if esc == b'n' {
                out.push(b'\n');
            } else if esc == b'r' {
                out.push(b'\r');
            } else if esc == b't' {
                out.push(b'\t');
            } else if esc == b'u' {
                let Option::Some(u0) = base_hex4(src, i, hi) else {
                    c.ok = false;
                    return out;
                };
                i += 4usize;
                let mut cp: u32 = u0;
                if 0xd800u32 <= u0 && u0 <= 0xdbffu32 {
                    if (hi - i) < 6usize || src[i] != b'\\' || src[i + 1usize] != b'u' {
                        c.ok = false;
                        return out;
                    }
                    let Option::Some(u1) = base_hex4(src, i + 2usize, hi) else {
                        c.ok = false;
                        return out;
                    };
                    if u1 < 0xdc00u32 || u1 > 0xdfffu32 {
                        c.ok = false;
                        return out;
                    }
                    i += 6usize;
                    cp = 0x10000u32 + ((u0 - 0xd800u32) << 10u32) + (u1 - 0xdc00u32);
                } else if 0xdc00u32 <= u0 && u0 <= 0xdfffu32 {
                    c.ok = false;
                    return out;
                }
                if let Option::Some(ch) = char::from_u32(cp) {
                    let (enc, elen) = ch.encode_utf8_array();
                    out.extend_from_slice(enc.as_slice().sub_slice(0usize, elen));
                } else {
                    c.ok = false;
                    return out;
                }
            } else {
                c.ok = false;
                return out;
            }
        }
    }
    out
}

fn base_read_u64(src: &[u8], c: &mut BaseCur) -> u64 {
    base_ws(src, c);
    if c.pos >= c.hi || c.pos >= src.len() || src[c.pos] < b'0' || src[c.pos] > b'9' {
        c.ok = false;
        return 0u64;
    }
    let mut acc: u64 = 0u64;
    while c.pos < c.hi && c.pos < src.len() && b'0' <= src[c.pos] && src[c.pos] <= b'9'
        invariant c.pos <= c.hi
        decreases c.hi - c.pos
    {
        let d = (src[c.pos] - b'0') as u64;
        if acc > (0xffff_ffff_ffff_ffffu64 - d) / 10u64 {
            c.ok = false;
            return 0u64;
        }
        acc = (acc * 10u64) + d;
        c.pos += 1usize;
    }
    acc
}

fn base_skip_val(src: &[u8], c: &mut BaseCur, rem_depth: usize)
    decreases rem_depth
{
    if rem_depth == 0usize {
        c.ok = false;
        return;
    }
    let b = base_peek(src, c);
    if b == b'"' {
        let _ = base_read_str_span(src, c);
    } else if b == b'{' || b == b'[' {
        let close: u8 = if b == b'{' { b'}' } else { b']' };
        base_expect(src, c, b);
        let mut first = true;
        while c.ok && c.pos < c.hi && base_peek(src, c) != close
            invariant c.pos <= c.hi
            decreases c.hi - c.pos
        {
            let before = c.pos;
            if !first {
                base_expect(src, c, b',');
            }
            first = false;
            if b == b'{' {
                let _ = base_read_str_span(src, c);
                base_expect(src, c, b':');
            }
            base_skip_val(src, c, rem_depth - 1usize);
            if c.pos <= before {
                c.ok = false;
                break;
            }
        }
        base_expect(src, c, close);
    } else if b == b't' && c.pos <= c.hi && c.hi <= src.len() && (c.hi - c.pos) >= 4usize
        && bytes_eq(&src[c.pos..c.pos + 4usize], b"true")
    {
        c.pos += 4usize;
    } else if b == b'f' && c.pos <= c.hi && c.hi <= src.len() && (c.hi - c.pos) >= 5usize
        && bytes_eq(&src[c.pos..c.pos + 5usize], b"false")
    {
        c.pos += 5usize;
    } else if b == b'n' && c.pos <= c.hi && c.hi <= src.len() && (c.hi - c.pos) >= 4usize
        && bytes_eq(&src[c.pos..c.pos + 4usize], b"null")
    {
        c.pos += 4usize;
    } else {
        let _ = base_read_u64(src, c);
    }
}

fn base_next_key(src: &[u8], c: &mut BaseCur, first: &mut bool) -> (usize, usize) {
    if !*first {
        base_expect(src, c, b',');
    }
    *first = false;
    let sp = base_read_str_span(src, c);
    base_expect(src, c, b':');
    sp
}

fn base_extract_decl_name_id(src: &[u8], c: &mut BaseCur) -> Option<u32> {
    base_expect(src, c, b'{');
    let mut first = true;
    let mut found: Option<u32> = Option::None;
    while c.ok && c.pos < c.hi && base_peek(src, c) != b'}'
        invariant c.pos <= c.hi
        decreases c.hi - c.pos
    {
        let before = c.pos;
        let (klo, khi) = base_next_key(src, c, &mut first);
        if !c.ok || klo > khi || khi > src.len() {
            c.ok = false;
            break;
        }
        if bytes_eq(&src[klo..khi], b"name") {
            let v = base_read_u64(src, c);
            if c.ok && v > 0u64 && v <= MAX_BVAR_INDEX {
                found = Option::Some(u32::narrow(v));
            }
        } else {
            base_skip_val(src, c, 16usize);
        }
        if c.pos <= before {
            c.ok = false;
            break;
        }
    }
    base_expect(src, c, b'}');
    found
}

fn base_extract_inductive_names(src: &[u8], c: &mut BaseCur, out: &mut Vec<u32>) with Alloc {
    base_expect(src, c, b'{');
    let mut first = true;
    while c.ok && c.pos < c.hi && base_peek(src, c) != b'}'
        invariant c.pos <= c.hi
        decreases c.hi - c.pos
    {
        let before = c.pos;
        let (klo, khi) = base_next_key(src, c, &mut first);
        if !c.ok || klo > khi || khi > src.len() {
            c.ok = false;
            break;
        }
        let k = &src[klo..khi];
        if bytes_eq(k, b"types") || bytes_eq(k, b"ctors") || bytes_eq(k, b"recs") {
            base_expect(src, c, b'[');
            let mut item_first = true;
            while c.ok && c.pos < c.hi && base_peek(src, c) != b']'
                invariant c.pos <= c.hi
                decreases c.hi - c.pos
            {
                let ib = c.pos;
                if !item_first {
                    base_expect(src, c, b',');
                }
                item_first = false;
                if let Option::Some(nid) = base_extract_decl_name_id(src, c) {
                    out.push(nid);
                }
                if c.pos <= ib {
                    c.ok = false;
                    break;
                }
            }
            base_expect(src, c, b']');
        } else {
            base_skip_val(src, c, 16usize);
        }
        if c.pos <= before {
            c.ok = false;
            break;
        }
    }
    base_expect(src, c, b'}');
}

// ---- Per-process shared prelude state (`ProcessPrelude`) --------------------------------------------

/// Per-checker-process shared name/level table and mono Core/MIR declaration registry.
///
/// One `ProcessPrelude` lives for the duration of a single `lean-gen`, `tl-replay`, or `nanoda`
/// closed stream so the pinned `Init` base, common structured names, universe levels, and shared
/// mono Core/MIR declarations are emitted once rather than repeated per fragment.
pub struct ProcessPrelude {
    meta: ExportMeta,
    anchor: PreludeAnchor,
    name_ids: HashMap<Digest, u32>,
    level_ids: HashMap<Digest, u32>,
    expr_ids: HashMap<Digest, u32>,
    base_name_digests: HashMap<Digest, bool>,
    shared_decls: HashMap<Digest, SharedDeclEntry>,
    base_seeded: bool,
    meta_emitted: bool,
} invariant {
    self.anchor.next_name_id >= 1u32
        && self.anchor.next_level_id >= 1u32
        && (self.anchor.next_name_id as u64) <= MAX_BVAR_INDEX + 1u64
        && (self.anchor.next_level_id as u64) <= MAX_BVAR_INDEX + 1u64
        && (self.anchor.next_expr_id as u64) <= MAX_BVAR_INDEX + 1u64
        && (forall d: Digest, id: u32 {
            self.name_ids.view().get(d) == Option::Some(id)
                ==> (id >= 1u32 && (id as u64) <= MAX_BVAR_INDEX)
        })
        && (forall d: Digest, id: u32 {
            self.level_ids.view().get(d) == Option::Some(id)
                ==> (id >= 1u32 && (id as u64) <= MAX_BVAR_INDEX)
        })
}

impl Drop for ProcessPrelude {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ProcessPrelude {
            meta,
            anchor: _,
            name_ids,
            level_ids,
            expr_ids,
            base_name_digests,
            shared_decls,
            base_seeded: _,
            meta_emitted: _,
        } = self;
        let _ = (meta, name_ids, level_ids, expr_ids, base_name_digests, shared_decls);
    }
}

impl ProcessPrelude {
    /// Creates a fresh empty `ProcessPrelude` with ID `0` reserved for `Name.anonymous` and `Level.zero`.
    pub fn new(meta: ExportMeta) -> (p: ProcessPrelude)
        ensures p.anchor().next_name_id == 1u32
            && p.anchor().next_level_id == 1u32
            && p.anchor().next_expr_id == 0u32
            && !p.is_base_seeded()
            && !p.is_meta_emitted()
    {
        ProcessPrelude {
            meta,
            anchor: PreludeAnchor {
                next_name_id: 1u32,
                next_level_id: 1u32,
                next_expr_id: 0u32,
                prelude_records: 0u64,
                base_decl_count: 0u64,
                base_sha256: Digest256 { w0: 0u64, w1: 0u64, w2: 0u64, w3: 0u64 },
                base_blake3: Digest::ZERO,
            },
            name_ids: HashMap::<Digest, u32>::new(),
            level_ids: HashMap::<Digest, u32>::new(),
            expr_ids: HashMap::<Digest, u32>::new(),
            base_name_digests: HashMap::<Digest, bool>::new(),
            shared_decls: HashMap::<Digest, SharedDeclEntry>::new(),
            base_seeded: false,
            meta_emitted: false,
        }
    }

    /// Returns a copy of the current table-ID watermarks and base digests.
    pub fn anchor(&self) -> (a: PreludeAnchor)
        ensures a.next_name_id >= 1u32 && a.next_level_id >= 1u32
    {
        self.anchor.copy()
    }

    /// Whether the pinned `Init` base closure has been verified and seeded into `self`.
    pub fn is_base_seeded(&self) -> (seeded: bool)
        ensures true
    {
        self.base_seeded
    }

    /// Looks up a previously emitted/base `ie` expression ID by canonical wire digest.
    pub fn lookup_expr(&self, expr_digest: &Digest) -> Option<u32> {
        match self.expr_ids.get(expr_digest) {
            Option::Some(id) => Option::Some(*id),
            Option::None => Option::None,
        }
    }

    /// Records a newly emitted `ie` expression ID for global structural deduplication.
    pub fn record_expr(&mut self, expr_digest: Digest, id: u32) with Alloc {
        let _ = self.expr_ids.insert(expr_digest, id);
    }

    /// Whether the `meta` header line has already been written for this checker process.
    pub fn is_meta_emitted(&self) -> (emitted: bool)
        ensures true
    {
        self.meta_emitted
    }

    /// Clones a seeded `ProcessPrelude` so individual incremental items can export self-contained
    /// base-relative NDJSON suffixes without re-parsing `init_closure.ndjson`.
    pub fn clone_seeded(&self) -> (c: ProcessPrelude) with Alloc {
        ProcessPrelude {
            meta: ExportMeta {
                format_version: self.meta.format_version.clone(),
                exporter_name: self.meta.exporter_name.clone(),
                exporter_version: self.meta.exporter_version.clone(),
                lean_version: self.meta.lean_version.clone(),
                lean_githash: self.meta.lean_githash.clone(),
            },
            anchor: self.anchor.copy(),
            name_ids: self.name_ids.clone(),
            level_ids: self.level_ids.clone(),
            expr_ids: self.expr_ids.clone(),
            base_name_digests: self.base_name_digests.clone(),
            shared_decls: self.shared_decls.clone(),
            base_seeded: self.base_seeded,
            meta_emitted: self.meta_emitted,
        }
    }

    /// Verifies `base_ndjson` against `base_spec` (`SHA-256` and record count) and seeds the
    /// shared `in`/`il`/`ie` watermarks and locked base-name table without repeating the base.
    pub fn seed_pinned_base(
        &mut self,
        base_ndjson: &[u8],
        base_spec: &PinnedBaseSpec,
    ) -> (r: Result<PreludeAnchor, PreludeErr>) with Alloc
        requires base_spec.ndjson_records_count >= 2u64
            && base_spec.decl_records_count > 0u64
            && digest256_is_nonzero(&base_spec.ndjson_sha256)
        ensures match r {
            Result::Ok(a) => self.is_base_seeded()
                && digest256_eq(&a.base_sha256, &base_spec.ndjson_sha256)
                && a.base_decl_count == base_spec.decl_records_count,
            Result::Err(_) => true,
        }
    {
        if self.base_seeded {
            return Result::Err(PreludeErr::BaseAlreadySeeded);
        }
        let actual_sha = sha256_bytes(base_ndjson);
        if !digest256_eq(&actual_sha, &base_spec.ndjson_sha256) {
            return Result::Err(PreludeErr::BaseHashMismatch {
                expected: Digest256 {
                    w0: base_spec.ndjson_sha256.w0,
                    w1: base_spec.ndjson_sha256.w1,
                    w2: base_spec.ndjson_sha256.w2,
                    w3: base_spec.ndjson_sha256.w3,
                },
                actual: actual_sha,
            });
        }
        let base_blake3 = blake3_hash(base_ndjson);

        let mut id_to_name = Vec::<Digest>::new();
        id_to_name.push(hash_anon_name_digest());
        let mut id_to_level = Vec::<Digest>::new();
        id_to_level.push(hash_level_zero_digest());

        let mut parsed_names = Vec::<(Digest, u32)>::new();
        let mut parsed_levels = Vec::<(Digest, u32)>::new();
        let mut parsed_exprs = Vec::<(Digest, u32)>::new();
        let mut base_decl_entries = Vec::<(u32, u64)>::new();

        let mut next_name_id: u64 = self.anchor.next_name_id as u64;
        let mut next_level_id: u64 = self.anchor.next_level_id as u64;
        let mut next_expr_id: u64 = self.anchor.next_expr_id as u64;
        let mut records: u64 = 0u64;
        let mut meta_seen = false;

        let mut pos: usize = 0usize;
        while pos < base_ndjson.len()
            invariant pos <= base_ndjson.len()
            decreases base_ndjson.len() - pos
        {
            let line_lo = pos;
            while pos < base_ndjson.len() && base_ndjson[pos] != b'\n'
                invariant line_lo <= pos && pos <= base_ndjson.len()
                decreases base_ndjson.len() - pos
            {
                pos += 1usize;
            }
            let mut line_hi = pos;
            if pos < base_ndjson.len() && base_ndjson[pos] == b'\n' {
                pos += 1usize;
            }
            if line_hi > line_lo && base_ndjson[line_hi - 1usize] == b'\r' {
                line_hi -= 1usize;
            }
            if line_hi == line_lo {
                continue;
            }
            records = records.saturating_add(1u64);

            let mut cur = BaseCur { hi: line_hi, pos: line_lo, ok: true };
            base_expect(base_ndjson, &mut cur, b'{');
            let mut top_first = true;
            let (k0_lo, k0_hi) = base_next_key(base_ndjson, &mut cur, &mut top_first);
            if !cur.ok || k0_lo > k0_hi || k0_hi > base_ndjson.len() {
                continue;
            }
            let k0 = &base_ndjson[k0_lo..k0_hi];

            if bytes_eq(k0, b"meta") {
                meta_seen = true;
            } else if bytes_eq(k0, b"axiom")
                || bytes_eq(k0, b"def")
                || bytes_eq(k0, b"thm")
                || bytes_eq(k0, b"opaque")
                || bytes_eq(k0, b"quot")
            {
                if let Option::Some(nid) = base_extract_decl_name_id(base_ndjson, &mut cur) {
                    base_decl_entries.push((nid, records));
                }
            } else if bytes_eq(k0, b"inductive") {
                let mut ind_names = Vec::<u32>::new();
                base_extract_inductive_names(base_ndjson, &mut cur, &mut ind_names);
                for j in 0usize..ind_names.len() {
                    base_decl_entries.push((ind_names[j], records));
                }
            } else {
                let tag_first = bytes_eq(k0, b"in") || bytes_eq(k0, b"il") || bytes_eq(k0, b"ie");
                let (tk_lo, tk_hi, vk_lo, vk_hi, got_id, val_lo, val_hi): (usize, usize, usize, usize, u64, usize, usize) = if tag_first {
                    let id_v = base_read_u64(base_ndjson, &mut cur);
                    let (v_lo, v_hi) = base_next_key(base_ndjson, &mut cur, &mut top_first);
                    let p_lo = cur.pos;
                    base_skip_val(base_ndjson, &mut cur, 16usize);
                    (k0_lo, k0_hi, v_lo, v_hi, id_v, p_lo, cur.pos)
                } else {
                    let p_lo = cur.pos;
                    base_skip_val(base_ndjson, &mut cur, 16usize);
                    let p_hi = cur.pos;
                    let (t_lo, t_hi) = base_next_key(base_ndjson, &mut cur, &mut top_first);
                    let id_v = base_read_u64(base_ndjson, &mut cur);
                    (t_lo, t_hi, k0_lo, k0_hi, id_v, p_lo, p_hi)
                };
                if !cur.ok
                    || tk_lo > tk_hi
                    || tk_hi > base_ndjson.len()
                    || vk_lo > vk_hi
                    || vk_hi > base_ndjson.len()
                    || val_lo > val_hi
                    || val_hi > base_ndjson.len()
                {
                    continue;
                }
                let tk = &base_ndjson[tk_lo..tk_hi];
                let vtag = &base_ndjson[vk_lo..vk_hi];

                if bytes_eq(tk, b"in") {
                    if got_id > MAX_BVAR_INDEX {
                        return Result::Err(PreludeErr::TableIndexOverflow {
                            table_kind: TABLE_KIND_NAME,
                            next_id: got_id,
                        });
                    }
                    let id_u32 = u32::narrow(got_id);
                    if got_id + 1u64 > next_name_id {
                        next_name_id = got_id + 1u64;
                    }
                    let mut vc = BaseCur { hi: val_hi, pos: val_lo, ok: true };
                    base_expect(base_ndjson, &mut vc, b'{');
                    let mut pre_id: u64 = 0u64;
                    let mut seg_bytes = Vec::<u8>::new();
                    let mut num_v: u64 = 0u64;
                    let is_str = bytes_eq(vtag, b"str");
                    let is_num = bytes_eq(vtag, b"num");
                    let mut f_first = true;
                    while vc.ok && vc.pos < vc.hi && base_peek(base_ndjson, &mut vc) != b'}'
                        invariant vc.pos <= vc.hi
                        decreases vc.hi - vc.pos
                    {
                        let fb = vc.pos;
                        let (fk_lo, fk_hi) = base_next_key(base_ndjson, &mut vc, &mut f_first);
                        if !vc.ok || fk_lo > fk_hi || fk_hi > base_ndjson.len() {
                            break;
                        }
                        let fk = &base_ndjson[fk_lo..fk_hi];
                        if bytes_eq(fk, b"pre") {
                            pre_id = base_read_u64(base_ndjson, &mut vc);
                        } else if is_str && bytes_eq(fk, b"str") {
                            seg_bytes = base_decode_str(base_ndjson, &mut vc);
                        } else if is_num && bytes_eq(fk, b"i") {
                            num_v = base_read_u64(base_ndjson, &mut vc);
                        } else {
                            base_skip_val(base_ndjson, &mut vc, 8usize);
                        }
                        if vc.pos <= fb {
                            break;
                        }
                    }
                    let parent_dig = if pre_id <= MAX_BVAR_INDEX && (usize::narrow(pre_id) < id_to_name.len()) {
                        id_to_name[usize::narrow(pre_id)].copy()
                    } else {
                        hash_anon_name_digest()
                    };
                    let dig = if is_str {
                        hash_name_str_child(parent_dig, seg_bytes.as_slice())
                    } else {
                        hash_name_num_child(parent_dig, num_v)
                    };
                    let target_len = (id_u32 as usize) + 1usize;
                    if id_to_name.len() < target_len {
                        while id_to_name.len() < target_len
                            invariant id_to_name.len() <= target_len
                            decreases target_len - id_to_name.len()
                        {
                            id_to_name.push(hash_anon_name_digest());
                        }
                    }
                    let slot = id_u32 as usize;
                    id_to_name.update(slot, |d| { *d = dig.copy(); });
                    if id_u32 >= 1u32 {
                        parsed_names.push((dig, id_u32));
                    }
                } else if bytes_eq(tk, b"il") {
                    if got_id > MAX_BVAR_INDEX {
                        return Result::Err(PreludeErr::TableIndexOverflow {
                            table_kind: TABLE_KIND_LEVEL,
                            next_id: got_id,
                        });
                    }
                    let id_u32 = u32::narrow(got_id);
                    if got_id + 1u64 > next_level_id {
                        next_level_id = got_id + 1u64;
                    }
                    let mut vc = BaseCur { hi: val_hi, pos: val_lo, ok: true };
                    let lvl_dig = if bytes_eq(vtag, b"succ") {
                        let u_raw = base_read_u64(base_ndjson, &mut vc);
                        let ud = if u_raw <= MAX_BVAR_INDEX && (usize::narrow(u_raw) < id_to_level.len()) {
                            id_to_level[usize::narrow(u_raw)].copy()
                        } else {
                            hash_level_zero_digest()
                        };
                        hash_level_succ_digest(ud)
                    } else if bytes_eq(vtag, b"param") {
                        let n_raw = base_read_u64(base_ndjson, &mut vc);
                        let nd = if n_raw <= MAX_BVAR_INDEX && (usize::narrow(n_raw) < id_to_name.len()) {
                            id_to_name[usize::narrow(n_raw)].copy()
                        } else {
                            hash_anon_name_digest()
                        };
                        hash_level_param_digest(nd)
                    } else if bytes_eq(vtag, b"max") || bytes_eq(vtag, b"imax") {
                        base_expect(base_ndjson, &mut vc, b'[');
                        let u_raw = base_read_u64(base_ndjson, &mut vc);
                        base_expect(base_ndjson, &mut vc, b',');
                        let v_raw = base_read_u64(base_ndjson, &mut vc);
                        let ud = if u_raw <= MAX_BVAR_INDEX && (usize::narrow(u_raw) < id_to_level.len()) {
                            id_to_level[usize::narrow(u_raw)].copy()
                        } else {
                            hash_level_zero_digest()
                        };
                        let vd = if v_raw <= MAX_BVAR_INDEX && (usize::narrow(v_raw) < id_to_level.len()) {
                            id_to_level[usize::narrow(v_raw)].copy()
                        } else {
                            hash_level_zero_digest()
                        };
                        if bytes_eq(vtag, b"max") {
                            hash_level_max_digest(ud, vd)
                        } else {
                            hash_level_imax_digest(ud, vd)
                        }
                    } else {
                        hash_level_zero_digest()
                    };
                    let target_len = (id_u32 as usize) + 1usize;
                    if id_to_level.len() < target_len {
                        while id_to_level.len() < target_len
                            invariant id_to_level.len() <= target_len
                            decreases target_len - id_to_level.len()
                        {
                            id_to_level.push(hash_level_zero_digest());
                        }
                    }
                    let slot = id_u32 as usize;
                    id_to_level.update(slot, |d| { *d = lvl_dig.copy(); });
                    if id_u32 >= 1u32 {
                        parsed_levels.push((lvl_dig, id_u32));
                    }
                } else if bytes_eq(tk, b"ie") {
                    if got_id > MAX_BVAR_INDEX {
                        return Result::Err(PreludeErr::TableIndexOverflow {
                            table_kind: TABLE_KIND_EXPR,
                            next_id: got_id,
                        });
                    }
                    let id_u32 = u32::narrow(got_id);
                    if got_id + 1u64 > next_expr_id {
                        next_expr_id = got_id + 1u64;
                    }
                    let mut vc = BaseCur { hi: val_hi, pos: val_lo, ok: true };
                    let mut edig_opt: Option<Digest> = Option::None;
                    if bytes_eq(vtag, b"bvar") {
                        let idx = base_read_u64(base_ndjson, &mut vc);
                        edig_opt = Option::Some(hash_wire_bvar(idx));
                    } else if bytes_eq(vtag, b"sort") {
                        let lvl = base_read_u64(base_ndjson, &mut vc);
                        edig_opt = Option::Some(hash_wire_sort(u32::truncate(lvl)));
                    } else if bytes_eq(vtag, b"natVal") {
                        let bs = base_decode_str(base_ndjson, &mut vc);
                        edig_opt = Option::Some(hash_wire_nat_val(bs.as_slice()));
                    } else if bytes_eq(vtag, b"strVal") {
                        let bs = base_decode_str(base_ndjson, &mut vc);
                        edig_opt = Option::Some(hash_wire_str_val(bs.as_slice()));
                    } else if bytes_eq(vtag, b"const") {
                        base_expect(base_ndjson, &mut vc, b'{');
                        let mut nm_id: u32 = 0u32;
                        let mut us = Vec::<u32>::new();
                        let mut ff = true;
                        while vc.ok && vc.pos < vc.hi && base_peek(base_ndjson, &mut vc) != b'}'
                            invariant vc.pos <= vc.hi
                            decreases vc.hi - vc.pos
                        {
                            let fb = vc.pos;
                            let (fk_lo, fk_hi) = base_next_key(base_ndjson, &mut vc, &mut ff);
                            if !vc.ok || fk_lo > fk_hi || fk_hi > base_ndjson.len() { break; }
                            let fk = &base_ndjson[fk_lo..fk_hi];
                            if bytes_eq(fk, b"name") {
                                nm_id = u32::truncate(base_read_u64(base_ndjson, &mut vc));
                            } else if bytes_eq(fk, b"us") {
                                base_expect(base_ndjson, &mut vc, b'[');
                                let mut uf = true;
                                while vc.ok && vc.pos < vc.hi && base_peek(base_ndjson, &mut vc) != b']'
                                    invariant vc.pos <= vc.hi
                                    decreases vc.hi - vc.pos
                                {
                                    let ub = vc.pos;
                                    if !uf { base_expect(base_ndjson, &mut vc, b','); }
                                    uf = false;
                                    us.push(u32::truncate(base_read_u64(base_ndjson, &mut vc)));
                                    if vc.pos <= ub { break; }
                                }
                                base_expect(base_ndjson, &mut vc, b']');
                            } else {
                                base_skip_val(base_ndjson, &mut vc, 8usize);
                            }
                            if vc.pos <= fb { break; }
                        }
                        edig_opt = Option::Some(hash_wire_const(nm_id, us.as_slice()));
                    } else if bytes_eq(vtag, b"app") {
                        base_expect(base_ndjson, &mut vc, b'{');
                        let mut fn_id: u32 = 0u32;
                        let mut arg_id: u32 = 0u32;
                        let mut ff = true;
                        while vc.ok && vc.pos < vc.hi && base_peek(base_ndjson, &mut vc) != b'}'
                            invariant vc.pos <= vc.hi
                            decreases vc.hi - vc.pos
                        {
                            let fb = vc.pos;
                            let (fk_lo, fk_hi) = base_next_key(base_ndjson, &mut vc, &mut ff);
                            if !vc.ok || fk_lo > fk_hi || fk_hi > base_ndjson.len() { break; }
                            let fk = &base_ndjson[fk_lo..fk_hi];
                            if bytes_eq(fk, b"fn") {
                                fn_id = u32::truncate(base_read_u64(base_ndjson, &mut vc));
                            } else if bytes_eq(fk, b"arg") {
                                arg_id = u32::truncate(base_read_u64(base_ndjson, &mut vc));
                            } else {
                                base_skip_val(base_ndjson, &mut vc, 8usize);
                            }
                            if vc.pos <= fb { break; }
                        }
                        edig_opt = Option::Some(hash_wire_app(fn_id, arg_id));
                    } else if bytes_eq(vtag, b"lam") || bytes_eq(vtag, b"forallE") {
                        let is_fa = bytes_eq(vtag, b"forallE");
                        base_expect(base_ndjson, &mut vc, b'{');
                        let mut ty_id: u32 = 0u32;
                        let mut body_id: u32 = 0u32;
                        let mut bi_tag: u8 = 0u8;
                        let mut ff = true;
                        while vc.ok && vc.pos < vc.hi && base_peek(base_ndjson, &mut vc) != b'}'
                            invariant vc.pos <= vc.hi
                            decreases vc.hi - vc.pos
                        {
                            let fb = vc.pos;
                            let (fk_lo, fk_hi) = base_next_key(base_ndjson, &mut vc, &mut ff);
                            if !vc.ok || fk_lo > fk_hi || fk_hi > base_ndjson.len() { break; }
                            let fk = &base_ndjson[fk_lo..fk_hi];
                            if bytes_eq(fk, b"type") {
                                ty_id = u32::truncate(base_read_u64(base_ndjson, &mut vc));
                            } else if bytes_eq(fk, b"body") {
                                body_id = u32::truncate(base_read_u64(base_ndjson, &mut vc));
                            } else if bytes_eq(fk, b"binderInfo") {
                                let bs = base_decode_str(base_ndjson, &mut vc);
                                bi_tag = if bytes_eq(bs.as_slice(), b"implicit") { 1u8 }
                                    else if bytes_eq(bs.as_slice(), b"strictImplicit") { 2u8 }
                                    else if bytes_eq(bs.as_slice(), b"instImplicit") { 3u8 }
                                    else { 0u8 };
                            } else {
                                base_skip_val(base_ndjson, &mut vc, 8usize);
                            }
                            if vc.pos <= fb { break; }
                        }
                        edig_opt = Option::Some(hash_wire_binder(is_fa, bi_tag, ty_id, body_id));
                    } else if bytes_eq(vtag, b"letE") {
                        base_expect(base_ndjson, &mut vc, b'{');
                        let mut ty_id: u32 = 0u32;
                        let mut val_id: u32 = 0u32;
                        let mut body_id: u32 = 0u32;
                        let mut nondep = false;
                        let mut ff = true;
                        while vc.ok && vc.pos < vc.hi && base_peek(base_ndjson, &mut vc) != b'}'
                            invariant vc.pos <= vc.hi
                            decreases vc.hi - vc.pos
                        {
                            let fb = vc.pos;
                            let (fk_lo, fk_hi) = base_next_key(base_ndjson, &mut vc, &mut ff);
                            if !vc.ok || fk_lo > fk_hi || fk_hi > base_ndjson.len() { break; }
                            let fk = &base_ndjson[fk_lo..fk_hi];
                            if bytes_eq(fk, b"type") {
                                ty_id = u32::truncate(base_read_u64(base_ndjson, &mut vc));
                            } else if bytes_eq(fk, b"value") {
                                val_id = u32::truncate(base_read_u64(base_ndjson, &mut vc));
                            } else if bytes_eq(fk, b"body") {
                                body_id = u32::truncate(base_read_u64(base_ndjson, &mut vc));
                            } else if bytes_eq(fk, b"nondep") {
                                nondep = base_peek(base_ndjson, &mut vc) == b't';
                                base_skip_val(base_ndjson, &mut vc, 4usize);
                            } else {
                                base_skip_val(base_ndjson, &mut vc, 8usize);
                            }
                            if vc.pos <= fb { break; }
                        }
                        edig_opt = Option::Some(hash_wire_let(nondep, ty_id, val_id, body_id));
                    } else if bytes_eq(vtag, b"proj") {
                        base_expect(base_ndjson, &mut vc, b'{');
                        let mut tn_id: u32 = 0u32;
                        let mut pidx: u64 = 0u64;
                        let mut se_id: u32 = 0u32;
                        let mut ff = true;
                        while vc.ok && vc.pos < vc.hi && base_peek(base_ndjson, &mut vc) != b'}'
                            invariant vc.pos <= vc.hi
                            decreases vc.hi - vc.pos
                        {
                            let fb = vc.pos;
                            let (fk_lo, fk_hi) = base_next_key(base_ndjson, &mut vc, &mut ff);
                            if !vc.ok || fk_lo > fk_hi || fk_hi > base_ndjson.len() { break; }
                            let fk = &base_ndjson[fk_lo..fk_hi];
                            if bytes_eq(fk, b"typeName") {
                                tn_id = u32::truncate(base_read_u64(base_ndjson, &mut vc));
                            } else if bytes_eq(fk, b"idx") {
                                pidx = base_read_u64(base_ndjson, &mut vc);
                            } else if bytes_eq(fk, b"struct") {
                                se_id = u32::truncate(base_read_u64(base_ndjson, &mut vc));
                            } else {
                                base_skip_val(base_ndjson, &mut vc, 8usize);
                            }
                            if vc.pos <= fb { break; }
                        }
                        edig_opt = Option::Some(hash_wire_proj(tn_id, pidx, se_id));
                    }
                    if let Option::Some(edig) = edig_opt {
                        parsed_exprs.push((edig, id_u32));
                    }
                }
            }
        }

        if records != base_spec.ndjson_records_count {
            return Result::Err(PreludeErr::BaseRecordCountMismatch {
                expected: base_spec.ndjson_records_count,
                actual: records,
            });
        }
        if next_name_id > MAX_BVAR_INDEX + 1u64 {
            return Result::Err(PreludeErr::TableIndexOverflow {
                table_kind: TABLE_KIND_NAME,
                next_id: next_name_id,
            });
        }
        if next_level_id > MAX_BVAR_INDEX + 1u64 {
            return Result::Err(PreludeErr::TableIndexOverflow {
                table_kind: TABLE_KIND_LEVEL,
                next_id: next_level_id,
            });
        }
        if next_expr_id > MAX_BVAR_INDEX + 1u64 {
            return Result::Err(PreludeErr::TableIndexOverflow {
                table_kind: TABLE_KIND_EXPR,
                next_id: next_expr_id,
            });
        }

        for i in 0usize..parsed_names.len() {
            let (dig, nid) = (parsed_names[i].0.copy(), parsed_names[i].1);
            let _ = self.name_ids.insert(dig, nid);
        }
        for i in 0usize..parsed_levels.len() {
            let (dig, lid) = (parsed_levels[i].0.copy(), parsed_levels[i].1);
            let _ = self.level_ids.insert(dig, lid);
        }
        for i in 0usize..parsed_exprs.len() {
            let (dig, eid) = (parsed_exprs[i].0.copy(), parsed_exprs[i].1);
            let _ = self.expr_ids.insert(dig, eid);
        }
        for i in 0usize..base_decl_entries.len() {
            let (nid, rec_line) = base_decl_entries[i];
            if (nid as usize) < id_to_name.len() {
                let name_dig = id_to_name[nid as usize].copy();
                let _ = self.base_name_digests.insert(name_dig.copy(), true);
                let _ = self.shared_decls.insert(
                    name_dig.copy(),
                    SharedDeclEntry {
                        decl_digest: name_dig.copy(),
                        name_digest: name_dig,
                        name_id: nid,
                        kind: SharedDeclKind::BaseInit,
                        emitted_at_record: rec_line,
                    },
                );
            }
        }

        self.anchor = PreludeAnchor {
            next_name_id: u32::narrow(next_name_id),
            next_level_id: u32::narrow(next_level_id),
            next_expr_id: u32::narrow(next_expr_id),
            prelude_records: records,
            base_decl_count: base_spec.decl_records_count,
            base_sha256: Digest256 {
                w0: base_spec.ndjson_sha256.w0,
                w1: base_spec.ndjson_sha256.w1,
                w2: base_spec.ndjson_sha256.w2,
                w3: base_spec.ndjson_sha256.w3,
            },
            base_blake3,
        };
        self.base_seeded = true;
        if meta_seen {
            self.meta_emitted = true;
        }
        Result::Ok(self.anchor.copy())
    }

    /// Updates `self`'s `next_expr_id` watermark monotonically after emitting `ie` records.
    pub fn advance_expr_watermark(&mut self, next_expr_id: u32)
        requires (next_expr_id as u64) <= MAX_BVAR_INDEX + 1u64
            && next_expr_id >= self.anchor().next_expr_id
        ensures self.anchor().next_expr_id == next_expr_id
    {
        self.anchor.next_expr_id = next_expr_id;
    }

    /// Emits the `meta` header strictly once at the beginning of a checker stream, returning `1`
    /// when written or `0` if already emitted for this checker process.
    pub fn emit_meta_once(&mut self, w: &mut JsonWriter) -> (r: Result<u64, PreludeErr>) with Alloc
        ensures match r {
            Result::Ok(n) => self.is_meta_emitted() && (n == 0u64 || n == 1u64),
            Result::Err(_) => true,
        }
    {
        if self.meta_emitted {
            return Result::Ok(0u64);
        }
        self.meta.write_meta_line(w);
        self.meta_emitted = true;
        self.anchor.prelude_records = self.anchor.prelude_records.saturating_add(1u64);
        Result::Ok(1u64)
    }

    /// Looks up an already-assigned `in` ID for structured name digest `name_digest`.
    pub fn lookup_name(&self, name_digest: &Digest) -> (id: Option<u32>)
        ensures true
    {
        match self.name_ids.get(name_digest) {
            Option::Some(v) => Option::Some(*v),
            Option::None => Option::None,
        }
    }

    /// Allocates and registers the next dense monotonic `in` ID for `name_digest`, rejecting IDs
    /// above `MAX_BVAR_INDEX` (`2^32 - 2`).
    pub fn alloc_name_id(&mut self, name_digest: Digest) -> (r: Result<u32, PreludeErr>) with Alloc
        ensures match r {
            Result::Ok(id) => id >= 1u32 && (id as u64) <= MAX_BVAR_INDEX,
            Result::Err(_) => true,
        }
    {
        if let Option::Some(existing) = self.name_ids.get(&name_digest) {
            return Result::Ok(*existing);
        }
        let next = self.anchor.next_name_id as u64;
        if next > MAX_BVAR_INDEX {
            return Result::Err(PreludeErr::TableIndexOverflow {
                table_kind: TABLE_KIND_NAME,
                next_id: next,
            });
        }
        let id = self.anchor.next_name_id;
        self.anchor.next_name_id = id + 1u32;
        let _ = self.name_ids.insert(name_digest, id);
        Result::Ok(id)
    }

    /// Looks up an already-assigned `il` ID for universe-level digest `level_digest`.
    pub fn lookup_level(&self, level_digest: &Digest) -> (id: Option<u32>)
        ensures true
    {
        match self.level_ids.get(level_digest) {
            Option::Some(v) => Option::Some(*v),
            Option::None => Option::None,
        }
    }

    /// Allocates and registers the next dense monotonic `il` ID for `level_digest`.
    pub fn alloc_level_id(&mut self, level_digest: Digest) -> (r: Result<u32, PreludeErr>) with Alloc
        ensures match r {
            Result::Ok(id) => id >= 1u32 && (id as u64) <= MAX_BVAR_INDEX,
            Result::Err(_) => true,
        }
    {
        if let Option::Some(existing) = self.level_ids.get(&level_digest) {
            return Result::Ok(*existing);
        }
        let next = self.anchor.next_level_id as u64;
        if next > MAX_BVAR_INDEX {
            return Result::Err(PreludeErr::TableIndexOverflow {
                table_kind: TABLE_KIND_LEVEL,
                next_id: next,
            });
        }
        let id = self.anchor.next_level_id;
        self.anchor.next_level_id = id + 1u32;
        let _ = self.level_ids.insert(level_digest, id);
        Result::Ok(id)
    }

    /// Whether `name_digest` is locked as a pinned `Init` base declaration (refusing redeclaration).
    pub fn is_locked_base_name(&self, name_digest: &Digest) -> (locked: bool)
        ensures true
    {
        match self.base_name_digests.get(name_digest) {
            Option::Some(b) => *b,
            Option::None => false,
        }
    }

    /// Looks up a previously emitted shared mono Core, MIR, or library declaration by key digest.
    pub fn lookup_shared_decl(&self, decl_digest: &Digest) -> (entry: Option<SharedDeclEntry>)
        ensures true
    {
        match self.shared_decls.get(decl_digest) {
            Option::Some(e) => Option::Some(e.copy()),
            Option::None => Option::None,
        }
    }

    /// Records a newly emitted shared declaration (returning `Ok(true)` if newly added, `Ok(false)`
    /// if already present for reuse, or `Err(BaseNameCollision)` if it collides with a base name).
    pub fn register_shared_decl(&mut self, entry: SharedDeclEntry) -> (r: Result<bool, PreludeErr>) with Alloc
        ensures match r {
            Result::Ok(_) | Result::Err(_) => true,
        }
    {
        if entry.kind != SharedDeclKind::BaseInit && self.is_locked_base_name(&entry.name_digest) {
            return Result::Err(PreludeErr::BaseNameCollision {
                name_digest: entry.name_digest.copy(),
            });
        }
        if self.shared_decls.contains_key(&entry.decl_digest) {
            return Result::Ok(false);
        }
        if entry.kind == SharedDeclKind::BaseInit {
            let _ = self.base_name_digests.insert(entry.name_digest.copy(), true);
        }
        let key = entry.decl_digest.copy();
        let _ = self.shared_decls.insert(key, entry);
        Result::Ok(true)
    }
}

// ---- Ghost specifications & laws --------------------------------------------------------------------

/// Ghost predicate characterizing valid post-prelude ID watermarks (`0` reserved for anon/zero).
pub open(pub) ghost fn prelude_ids_valid(a: PreludeAnchor) -> bool {
    a.next_name_id >= 1u32
        && a.next_level_id >= 1u32
        && (a.next_name_id as u64) <= MAX_BVAR_INDEX + 1u64
        && (a.next_level_id as u64) <= MAX_BVAR_INDEX + 1u64
}

/// Ghost predicate matching the strict two-axiom structured-name allowlist over component sequences.
pub open(pub) ghost fn seq_is_allowed_axiom(segs: Seq<Seq<u8>>) -> bool {
    (segs.len() == 1 && segs[0] == "propext".view())
        || (segs.len() == 2 && segs[0] == "Quot".view() && segs[1] == "sound".view())
}

/// Single-component escaped `«Quot.sound»` (`["Quot.sound"]`) is rejected by structured-name policy.
#[simp]
pub law escaped_quotsound_rejected()
    ensures !seq_is_allowed_axiom(Seq::from(["Quot.sound".view()]))
    by crush([seq_is_allowed_axiom]);

/// Two-component `["Quot", "sound"]` and one-component `["propext"]` are accepted.
#[simp]
pub law strict_two_axioms_accepted()
    ensures seq_is_allowed_axiom(Seq::from(["propext".view()]))
        && seq_is_allowed_axiom(Seq::from(["Quot".view(), "sound".view()]))
    by crush([seq_is_allowed_axiom]);

/// Reserved IDs `NAME_ID_ANON` and `LEVEL_ID_ZERO` are both `0` and strictly below initial watermarks.
#[simp]
pub law reserved_zero_ids_below_anchor(a: PreludeAnchor)
    requires prelude_ids_valid(a)
    ensures NAME_ID_ANON < a.next_name_id && LEVEL_ID_ZERO < a.next_level_id
    by crush([prelude_ids_valid]);
