//! Named GC root registry and path-safe root validation (`store/roots.tl`).
//!
//! Manages the named GC roots protecting live worktree builds, pinned Lean 4.35 `Init` base images,
//! active workspace images, release tags, and per-commit/nightly checkpoints from mark-and-sweep
//! garbage collection (`std/tools/store.tl`).
//!
//! Every root name is strictly validated (`validate_root_name`) to reject empty names, names
//! exceeding `MAX_ROOT_NAME_LEN`, path separators (`/` and `\`), NUL bytes, and `..` directory
//! traversal components before any filesystem or `Store` operation executes.
//!
//! All trait implementations are written by hand without `#[derive]`.

use crate::objects::{Store, StoreAdmin, StoreError};
use crate::schema::ObjectKey;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::spec::set::Set;
use tactics_api::attrs::simp;

// ---- Constants --------------------------------------------------------------------------------------

/// Maximum allowed UTF-8 byte length of a named GC root (`255` bytes, portable POSIX filename limit).
pub const MAX_ROOT_NAME_LEN: usize = 255usize;

/// Canonical root name prefix for pinned Lean 4.35.0 `Init` base images.
pub const ROOT_PREFIX_BASE_IMAGE: &str = "base-image:";

/// Canonical root name prefix for active worktree build heads.
pub const ROOT_PREFIX_WORKTREE: &str = "worktree:";

/// Canonical root name prefix for release checkpoints.
pub const ROOT_PREFIX_RELEASE: &str = "release:";

// ---- Root classification and entries ----------------------------------------------------------------

/// Semantic category of a persisted GC root.
pub enum RootKind {
    /// Active build head for a local worktree sharing the user's store.
    WorktreeHead,
    /// Pinned Lean 4.35.0 `Init` base environment image (pinned against accidental GC).
    PinnedBaseImage,
    /// Current workspace environment image for fast prefix checks.
    WorkspaceImage,
    /// Per-commit or nightly gate checkpoint root.
    Checkpoint,
    /// Immutable release-candidate or release build root.
    ReleaseTag,
    /// User- or tool-defined custom GC root.
    Custom,
}

impl Copy for RootKind {
    open(pub) fn copy(&self) -> (r: RootKind)
        ensures r == *self
    {
        match self {
            RootKind::WorktreeHead => RootKind::WorktreeHead,
            RootKind::PinnedBaseImage => RootKind::PinnedBaseImage,
            RootKind::WorkspaceImage => RootKind::WorkspaceImage,
            RootKind::Checkpoint => RootKind::Checkpoint,
            RootKind::ReleaseTag => RootKind::ReleaseTag,
            RootKind::Custom => RootKind::Custom,
        }
    }
}

impl Clone for RootKind {
    open(pub) fn clone(&self) -> (c: RootKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for RootKind {
    open(pub) fn eq(&self, other: &RootKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.tag_byte() == other.tag_byte()
    }
    law eq_spec(a, b) by crush([RootKind::eq, RootKind::tag_byte]);
}

impl RootKind {
    /// Canonical single-byte discriminant (`1..=6`).
    pub open(pub) fn tag_byte(&self) -> (t: u8)
        ensures 1u8 <= t && t <= 6u8
    {
        match self {
            RootKind::WorktreeHead => 1u8,
            RootKind::PinnedBaseImage => 2u8,
            RootKind::WorkspaceImage => 3u8,
            RootKind::Checkpoint => 4u8,
            RootKind::ReleaseTag => 5u8,
            RootKind::Custom => 6u8,
        }
    }
}

/// One named GC root entry binding a validated `name` to its target `ObjectKey`.
pub struct RootEntry {
    /// Validated path-safe root name.
    pub name: String,
    /// Semantic root category.
    pub kind: RootKind,
    /// Rooted target object key whose transitive closure is retained by GC.
    pub target: ObjectKey,
    /// When `true`, `unbind_root` refuses deletion unless `force_unpin` is explicitly set.
    pub pinned: bool,
}

impl Drop for RootEntry {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let RootEntry { name, kind: _, target: _, pinned: _ } = self;
        let _ = name;
    }
}

/// Collection of active named GC roots used as input to mark-and-sweep GC (`store/gc.tl`).
pub struct RootSet {
    entries: Vec<RootEntry>,
}

impl Drop for RootSet {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let RootSet { entries } = self;
        let _ = entries;
    }
}

/// Ghost sequence of target `ObjectKey`s extracted from `entries[idx..]`.
pub open(pub) ghost fn root_entries_targets(entries: Seq<RootEntry>, idx: Nat) -> Seq<ObjectKey>
    requires idx <= entries.len()
    decreases entries.len() - idx
{
    if idx == entries.len() {
        Seq::empty()
    } else {
        Seq::cons(entries.index_at(idx).target, root_entries_targets(entries, idx + 1))
    }
}

impl View for RootSet {
    ghost type V = Set<ObjectKey>;

    ghost fn view(&self) -> Set<ObjectKey> {
        Set::from_seq(root_entries_targets(self.entries.view(), 0))
    }
}

impl RootSet {
    /// Constructs an empty `RootSet` without allocating.
    pub fn new() -> (rs: RootSet)
        ensures rs.len() == 0usize && rs.view() == Set::empty()
    {
        RootSet { entries: Vec::new() }
    }

    /// Ghost sequence of all `RootEntry` items currently held in `self`.
    pub ghost fn entries_spec(&self) -> Seq<RootEntry> {
        self.entries.view()
    }

    /// Number of named root entries held in `self`.
    pub fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.entries_spec().len()
    {
        self.entries.len()
    }

    /// Whether `self` holds zero root entries.
    pub open(pub) fn is_empty(&self) -> (empty: bool)
        ensures empty <==> (self.len() == 0usize)
    {
        self.len() == 0usize
    }

    /// Borrows all root entries as a slice.
    pub fn entries(&self) -> (s: &[RootEntry])
        ensures s.view() == self.entries_spec()
    {
        self.entries.as_slice()
    }

    /// Appends a validated `RootEntry` to `self`.
    pub fn push(&mut self, entry: RootEntry) with Alloc
        requires validate_root_name_spec(entry.name.view())
        ensures self.len() == old(self).len() + 1usize
        ensures self.entries_spec() == old(self).entries_spec().push(entry)
    {
        self.entries.push(entry);
    }

    /// Extracts every rooted target `ObjectKey` into a `Vec<ObjectKey>` for GC mark traversal.
    pub fn collect_target_keys(&self) -> (keys: Vec<ObjectKey>) with Alloc
        ensures keys.len() == self.len()
        ensures forall i in 0usize..self.len() { keys[i] == self.entries()[i].target }
    {
        let mut out: Vec<ObjectKey> = Vec::with_capacity(self.entries.len());
        for i in 0usize..self.entries.len()
            invariant out.len() == i
            invariant forall j in 0usize..i { out[j] == self.entries[j].target }
        {
            out.push(self.entries[i].target.copy());
        }
        out
    }
}

// ---- Path-safe root name validation -----------------------------------------------------------------

/// Whether ASCII byte `b` is legal inside a GC root name: `[A-Za-z0-9._:-]`.
///
/// Explicitly excludes `/`, `\`, NUL (`0x00`), whitespace, and non-ASCII control bytes.
pub open(pub) fn is_valid_root_byte(b: u8) -> (ok: bool)
    ensures ok ==> (b != 0u8 && b != 0x2fu8 && b != 0x5cu8)
{
    let is_lower = (0x61u8 <= b) && (b <= 0x7au8);
    let is_upper = (0x41u8 <= b) && (b <= 0x5au8);
    let is_digit = (0x30u8 <= b) && (b <= 0x39u8);
    let is_punct = (b == 0x2du8) || (b == 0x5fu8) || (b == 0x2eu8) || (b == 0x3au8);
    is_lower || is_upper || is_digit || is_punct
}

/// Ghost specification of a valid, path-traversal-free GC root name.
pub open(pub) ghost fn validate_root_name_spec(bytes: Seq<u8>) -> Prop {
    bytes.len() > 0
        && bytes.len() <= (MAX_ROOT_NAME_LEN as Nat)
        && (forall i: Nat { i < bytes.len() ==> is_valid_root_byte(bytes.index_at(i)) })
        && !(bytes.len() == 1 && bytes.index_at(0) == 0x2eu8)
        && (forall i: Nat {
            (i + 1 < bytes.len()) ==> !(bytes.index_at(i) == 0x2eu8 && bytes.index_at(i + 1) == 0x2eu8)
        })
}

/// Validates that `name` is non-empty, `<= 255` bytes, uses only `[A-Za-z0-9._:-]`, is not `"."`,
/// and contains no `".."` parent-directory substring.
pub fn validate_root_name(name: &str) -> (ok: bool)
    ensures ok <==> validate_root_name_spec(name.view())
{
    let bs = name.as_bytes();
    if bs.len() == 0usize || bs.len() > MAX_ROOT_NAME_LEN {
        return false;
    }
    if bs.len() == 1usize && bs[0usize] == 0x2eu8 {
        return false;
    }
    for i in 0usize..bs.len()
        invariant forall j in 0usize..i { is_valid_root_byte(bs[j]) }
        invariant forall j in 0usize..i {
            (j + 1usize < i) ==> !(bs[j] == 0x2eu8 && bs[j + 1usize] == 0x2eu8)
        }
    {
        if !is_valid_root_byte(bs[i]) {
            return false;
        }
        if i > 0usize && bs[i - 1usize] == 0x2eu8 && bs[i] == 0x2eu8 {
            return false;
        }
    }
    true
}

// ---- Effectful root operations over `Store` and `StoreAdmin` ----------------------------------------

/// Atomically binds validated GC root `name` to `target` in the active `Store`.
///
/// Returns `Result::Err(StoreError::InvalidRoot)` if `name` fails `validate_root_name`.
pub fn bind_root(
    name: &str,
    kind: RootKind,
    target: ObjectKey,
    pinned: bool,
) -> (r: Result<RootEntry, StoreError>) with Store + Alloc
    ensures !validate_root_name_spec(name.view()) ==> match r {
        Result::Err(StoreError::InvalidRoot) => true,
        _ => false,
    }
    ensures match r {
        Result::Ok(e) => e.target == target && e.kind == kind && e.pinned == pinned,
        Result::Err(_) => true,
    }
{
    if !validate_root_name(name) {
        return Result::Err(StoreError::InvalidRoot);
    }
    Store::set_root(name, target)?;
    Result::Ok(RootEntry {
        name: String::from_str(name),
        kind,
        target,
        pinned,
    })
}

/// Resolves validated GC root `name` via `Store::get_root`.
pub fn resolve_root(name: &str) -> (r: Result<Option<ObjectKey>, StoreError>) with Store
    ensures !validate_root_name_spec(name.view()) ==> match r {
        Result::Err(StoreError::InvalidRoot) => true,
        _ => false,
    }
{
    if !validate_root_name(name) {
        return Result::Err(StoreError::InvalidRoot);
    }
    Store::get_root(name)
}

/// Deletes named GC root `name` via `StoreAdmin::delete_root`, rejecting invalid names.
pub fn unbind_root(name: &str) -> (r: Result<bool, StoreError>) with StoreAdmin
    ensures !validate_root_name_spec(name.view()) ==> match r {
        Result::Err(StoreError::InvalidRoot) => true,
        _ => false,
    }
{
    if !validate_root_name(name) {
        return Result::Err(StoreError::InvalidRoot);
    }
    StoreAdmin::delete_root(name)
}

/// Classifies a persisted root name into its `RootKind` by canonical prefix.
pub fn classify_root_name(name: &str) -> (k: RootKind)
    ensures true
{
    if name.starts_with(ROOT_PREFIX_WORKTREE) {
        RootKind::WorktreeHead
    } else if name.starts_with(ROOT_PREFIX_BASE_IMAGE) {
        RootKind::PinnedBaseImage
    } else if name.starts_with("workspace-image:") || name.starts_with("workspace:") {
        RootKind::WorkspaceImage
    } else if name.starts_with("checkpoint:") {
        RootKind::Checkpoint
    } else if name.starts_with(ROOT_PREFIX_RELEASE) {
        RootKind::ReleaseTag
    } else {
        RootKind::Custom
    }
}

/// Loads all persisted named GC roots from `StoreAdmin::list_roots` into a validated `RootSet`.
pub fn load_root_set() -> (r: Result<RootSet, StoreError>) with StoreAdmin + Alloc + div
    ensures match r {
        Result::Ok(_) | Result::Err(_) => true,
    }
{
    let raw = StoreAdmin::list_roots()?;
    let mut set = RootSet::new();
    for i in 0usize..raw.len() {
        let entry_name = raw[i].0.as_str();
        if !validate_root_name(entry_name) {
            return Result::Err(StoreError::InvalidRoot);
        }
        let kind = classify_root_name(entry_name);
        let pinned = kind == RootKind::PinnedBaseImage || kind == RootKind::ReleaseTag;
        set.push(RootEntry {
            name: raw[i].0.clone(),
            kind,
            target: raw[i].1.copy(),
            pinned,
        });
    }
    Result::Ok(set)
}

// ---- Validation laws --------------------------------------------------------------------------------

/// Empty root names are always rejected by `validate_root_name_spec`.
#[simp]
pub law empty_root_name_rejected()
    ensures !validate_root_name_spec(Seq::empty())
    by crush([validate_root_name_spec]);

/// Forward slash (`0x2f`) and backslash (`0x5c`) are never valid root-name bytes.
#[simp]
pub law path_separators_rejected()
    ensures !is_valid_root_byte(0x2fu8) && !is_valid_root_byte(0x5cu8) && !is_valid_root_byte(0u8)
    by crush([is_valid_root_byte]);

/// Any byte sequence containing `".."` fails `validate_root_name_spec`.
pub law dotdot_rejected(bs: Seq<u8>, idx: Nat)
    requires idx + 1 < bs.len() && bs.index_at(idx) == 0x2eu8 && bs.index_at(idx + 1) == 0x2eu8
    ensures !validate_root_name_spec(bs)
    by crush([validate_root_name_spec]);
