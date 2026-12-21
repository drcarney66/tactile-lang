//! Canonical content-addressed digests, opaque trusted witnesses, error/diagnostic records,
//! obligation labels, and tactic parameter kinds (`door/types.tl`).
//!
//! Single home of the L5 `door` value types:
//! - Re-exports `std::tools::blake3::Digest` (shared identically across `term`, `kernel`, `store`,
//!   and `door`) and `tcb::spec::obj::reloc::SymId`.
//! - Content-digest newtypes (`DeclHash`, `FunHash`, `WitnessHash`, `ObjHash`, `ImageHash`),
//!   exec `FunId` (mirroring `pcb::dialect::FunId`), and `CertKey`.
//! - Positional-ordinal-free `ObKind` and `ObLabel` (`<scope>.<kind>[(<anchor>)]`, zero `#k`).
//! - Structured diagnostic record `DoorDiag` (aliased as `Diagnostic`), cleanly disambiguated
//!   from user `effect Diag`.
//! - `KErr` / `KErrKind`, `DeclView`, `TacFail` / `TacFailureRecord`, `CertLoc` / `CertErr`.
//! - Opaque trusted handles `Thm`, `Cert`, and `ProgCert` (private fields; constructed only by
//!   `door/door.tl` via `pub(crate)` constructors).
//! - Three of `door`'s six `#[lang]` tactic keys: `#[lang("hint")] Hint`, `#[lang("term")] Term`,
//!   and `#[lang("tac")] Tac` (`goal`, `tac_result`, and `prover` live in `door/api.tl`).

use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use pcb::dialect::FunId as GhostFunId;
use pcb::top::ObKind as GhostObKind;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::fmt::{Debug, Display, FmtError, Write, dec};
use std::hash::{Hash, Hasher};
use std::tools::blake3::Hasher as Blake3Hasher;
use tactics_api::attrs::simp;
use term::arena::{FVarId, TermId};
use term::env::{ConstKind, ConstVisibility, strict_axiom_footprint_spec};
use term::merkle::hash_name;
use term::names::{Name, NameComponent, NamePartSpec, is_allowed_axiom_spec};

pub use std::tools::blake3::Digest;
pub use tcb::spec::obj::reloc::SymId;

// ---- Domain-Separation Tags for Canonical Door Hashing ----------------------------------------------

/// Domain-separation tag for canonical `CertKey` BLAKE3 digests.
pub const TAG_CERT_KEY: u8 = 0x60u8;

/// Domain-separation tag for canonical elaborated `Tac` call digests (failure cache key).
pub const TAG_TAC_CALL: u8 = 0x61u8;

/// Domain-separation tag for canonical `ObLabel` BLAKE3 digests.
pub const TAG_OB_LABEL: u8 = 0x62u8;

// ---- Exec `FunId` Mirror ----------------------------------------------------------------------------

/// Stable 64-bit function symbol digest hashing `(crate, item path, instance arguments)`.
///
/// Executable mirror of `pcb::dialect::FunId(u64)` carried in `CertKey`, `door::goal_for_obligation`,
/// and `ir` arenas.
pub struct FunId(pub u64);

impl FunId {
    /// Constructs a `FunId` from raw 64-bit symbol digest `raw`.
    pub open(pub) fn from_raw(raw: u64) -> (id: FunId)
        ensures id.raw() == raw
    {
        FunId(raw)
    }

    /// Extracts the underlying 64-bit symbol digest.
    pub open(pub) fn raw(self) -> (w: u64)
        ensures w == self.0
    {
        self.0
    }

    /// Lifts `self` to its ghost `pcb::dialect::FunId` counterpart.
    pub open(pub) ghost fn to_ghost(self) -> (g: GhostFunId)
        ensures g.0 == self.0
    {
        GhostFunId(self.0)
    }
}

impl View for FunId {
    ghost type V = GhostFunId;

    open(pub) ghost fn view(&self) -> GhostFunId {
        GhostFunId(self.0)
    }
}

impl Copy for FunId {
    open(pub) fn copy(&self) -> (r: FunId)
        ensures r == *self
    {
        FunId(self.0)
    }
}

impl Clone for FunId {
    open(pub) fn clone(&self) -> (c: FunId)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for FunId {
    open(pub) fn eq(&self, other: &FunId) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([FunId::eq]);
}

impl Ord for FunId {
    open(pub) fn cmp(&self, other: &FunId) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        self.0.cmp(&other.0)
    }
    law cmp_eq(a, b) by crush([FunId::cmp]);
    law cmp_antisym(a, b) by crush([FunId::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([FunId::cmp]);
}

impl Hash for FunId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_u64(self.0)
    }
}

impl Display for FunId {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        "fn#".view() ++ dec(self.0 as Nat)
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("fn#")?;
        Display::fmt(&self.0, f)
    }
}

impl Debug for FunId {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> {
        "FunId(".view() ++ dec(self.0 as Nat) ++ ")".view()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("FunId(")?;
        Display::fmt(&self.0, f)?;
        f.write_char(')')
    }
}

// ---- Content-Digest Newtypes ------------------------------------------------------------------------

/// Content digest of an exported kernel declaration (`term::merkle::decl_key`).
pub struct DeclHash(pub Digest);

impl DeclHash {
    /// All-zero sentinel `DeclHash`.
    pub const ZERO: DeclHash = DeclHash(Digest::ZERO);

    /// Wraps a raw BLAKE3 `Digest` as a `DeclHash`.
    pub open(pub) fn from_digest(d: Digest) -> (h: DeclHash)
        ensures h.0 == d
    {
        DeclHash(d)
    }

    /// Returns the underlying `Digest` by value.
    pub open(pub) fn digest(&self) -> (d: Digest)
        ensures d == self.0
    {
        self.0.copy()
    }

    /// Borrows the underlying `Digest`.
    pub open(pub) fn as_digest(&self) -> (d: &Digest)
        ensures *d == self.0
    {
        &self.0
    }

    /// Whether `self` is the all-zero sentinel digest.
    pub fn is_zero(&self) -> (z: bool)
        ensures z <==> (*self == DeclHash::ZERO)
    {
        self.0.is_zero()
    }
}

impl Copy for DeclHash {
    open(pub) fn copy(&self) -> (r: DeclHash)
        ensures r == *self
    {
        DeclHash(self.0.copy())
    }
}

impl Clone for DeclHash {
    open(pub) fn clone(&self) -> (c: DeclHash)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for DeclHash {
    open(pub) fn eq(&self, other: &DeclHash) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.0.eq(&other.0)
    }
    law eq_spec(a, b) by crush([DeclHash::eq, Digest::eq_spec]);
}

impl Ord for DeclHash {
    open(pub) fn cmp(&self, other: &DeclHash) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        self.0.cmp(&other.0)
    }
    law cmp_eq(a, b) by crush([DeclHash::cmp, Digest::cmp_eq]);
    law cmp_antisym(a, b) by crush([DeclHash::cmp, Digest::cmp_antisym, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([DeclHash::cmp, Digest::cmp_trans]);
}

impl Hash for DeclHash {
    fn hash<H: Hasher>(&self, state: H) -> H {
        self.0.hash(state)
    }
}

impl Default for DeclHash {
    open(pub) fn default() -> (h: DeclHash)
        ensures h == DeclHash::ZERO
    {
        DeclHash::ZERO
    }
}

impl Display for DeclHash {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        self.0.display_text()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        Display::fmt(&self.0, f)
    }
}

impl Debug for DeclHash {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> {
        "DeclHash(".view() ++ self.0.display_text() ++ ")".view()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("DeclHash(")?;
        Display::fmt(&self.0, f)?;
        f.write_char(')')
    }
}

/// Content digest of one function arena in one dialect (`ir::FunArena<D>`).
pub struct FunHash(pub Digest);

impl FunHash {
    /// All-zero sentinel `FunHash`.
    pub const ZERO: FunHash = FunHash(Digest::ZERO);

    /// Wraps a raw BLAKE3 `Digest` as a `FunHash`.
    pub open(pub) fn from_digest(d: Digest) -> (h: FunHash)
        ensures h.0 == d
    {
        FunHash(d)
    }

    /// Returns the underlying `Digest` by value.
    pub open(pub) fn digest(&self) -> (d: Digest)
        ensures d == self.0
    {
        self.0.copy()
    }

    /// Borrows the underlying `Digest`.
    pub open(pub) fn as_digest(&self) -> (d: &Digest)
        ensures *d == self.0
    {
        &self.0
    }

    /// Whether `self` is the all-zero sentinel digest.
    pub fn is_zero(&self) -> (z: bool)
        ensures z <==> (*self == FunHash::ZERO)
    {
        self.0.is_zero()
    }
}

impl Copy for FunHash {
    open(pub) fn copy(&self) -> (r: FunHash)
        ensures r == *self
    {
        FunHash(self.0.copy())
    }
}

impl Clone for FunHash {
    open(pub) fn clone(&self) -> (c: FunHash)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for FunHash {
    open(pub) fn eq(&self, other: &FunHash) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.0.eq(&other.0)
    }
    law eq_spec(a, b) by crush([FunHash::eq, Digest::eq_spec]);
}

impl Ord for FunHash {
    open(pub) fn cmp(&self, other: &FunHash) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        self.0.cmp(&other.0)
    }
    law cmp_eq(a, b) by crush([FunHash::cmp, Digest::cmp_eq]);
    law cmp_antisym(a, b) by crush([FunHash::cmp, Digest::cmp_antisym, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([FunHash::cmp, Digest::cmp_trans]);
}

impl Hash for FunHash {
    fn hash<H: Hasher>(&self, state: H) -> H {
        self.0.hash(state)
    }
}

impl Default for FunHash {
    open(pub) fn default() -> (h: FunHash)
        ensures h == FunHash::ZERO
    {
        FunHash::ZERO
    }
}

impl Display for FunHash {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        self.0.display_text()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        Display::fmt(&self.0, f)
    }
}

impl Debug for FunHash {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> {
        "FunHash(".view() ++ self.0.display_text() ++ ")".view()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("FunHash(")?;
        Display::fmt(&self.0, f)?;
        f.write_char(')')
    }
}

/// Content digest of one checker witness for one function.
pub struct WitnessHash(pub Digest);

impl WitnessHash {
    /// All-zero sentinel `WitnessHash`.
    pub const ZERO: WitnessHash = WitnessHash(Digest::ZERO);

    /// Wraps a raw BLAKE3 `Digest` as a `WitnessHash`.
    pub open(pub) fn from_digest(d: Digest) -> (h: WitnessHash)
        ensures h.0 == d
    {
        WitnessHash(d)
    }

    /// Returns the underlying `Digest` by value.
    pub open(pub) fn digest(&self) -> (d: Digest)
        ensures d == self.0
    {
        self.0.copy()
    }

    /// Borrows the underlying `Digest`.
    pub open(pub) fn as_digest(&self) -> (d: &Digest)
        ensures *d == self.0
    {
        &self.0
    }

    /// Whether `self` is the all-zero sentinel digest.
    pub fn is_zero(&self) -> (z: bool)
        ensures z <==> (*self == WitnessHash::ZERO)
    {
        self.0.is_zero()
    }
}

impl Copy for WitnessHash {
    open(pub) fn copy(&self) -> (r: WitnessHash)
        ensures r == *self
    {
        WitnessHash(self.0.copy())
    }
}

impl Clone for WitnessHash {
    open(pub) fn clone(&self) -> (c: WitnessHash)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for WitnessHash {
    open(pub) fn eq(&self, other: &WitnessHash) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.0.eq(&other.0)
    }
    law eq_spec(a, b) by crush([WitnessHash::eq, Digest::eq_spec]);
}

impl Ord for WitnessHash {
    open(pub) fn cmp(&self, other: &WitnessHash) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        self.0.cmp(&other.0)
    }
    law cmp_eq(a, b) by crush([WitnessHash::cmp, Digest::cmp_eq]);
    law cmp_antisym(a, b) by crush([WitnessHash::cmp, Digest::cmp_antisym, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([WitnessHash::cmp, Digest::cmp_trans]);
}

impl Hash for WitnessHash {
    fn hash<H: Hasher>(&self, state: H) -> H {
        self.0.hash(state)
    }
}

impl Default for WitnessHash {
    open(pub) fn default() -> (h: WitnessHash)
        ensures h == WitnessHash::ZERO
    {
        WitnessHash::ZERO
    }
}

impl Display for WitnessHash {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        self.0.display_text()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        Display::fmt(&self.0, f)
    }
}

impl Debug for WitnessHash {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> {
        "WitnessHash(".view() ++ self.0.display_text() ++ ")".view()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("WitnessHash(")?;
        Display::fmt(&self.0, f)?;
        f.write_char(')')
    }
}

/// Content digest of a relocatable object file in the store.
pub struct ObjHash(pub Digest);

impl ObjHash {
    /// All-zero sentinel `ObjHash`.
    pub const ZERO: ObjHash = ObjHash(Digest::ZERO);

    /// Wraps a raw BLAKE3 `Digest` as an `ObjHash`.
    pub open(pub) fn from_digest(d: Digest) -> (h: ObjHash)
        ensures h.0 == d
    {
        ObjHash(d)
    }

    /// Returns the underlying `Digest` by value.
    pub open(pub) fn digest(&self) -> (d: Digest)
        ensures d == self.0
    {
        self.0.copy()
    }

    /// Borrows the underlying `Digest`.
    pub open(pub) fn as_digest(&self) -> (d: &Digest)
        ensures *d == self.0
    {
        &self.0
    }

    /// Whether `self` is the all-zero sentinel digest.
    pub fn is_zero(&self) -> (z: bool)
        ensures z <==> (*self == ObjHash::ZERO)
    {
        self.0.is_zero()
    }
}

impl Copy for ObjHash {
    open(pub) fn copy(&self) -> (r: ObjHash)
        ensures r == *self
    {
        ObjHash(self.0.copy())
    }
}

impl Clone for ObjHash {
    open(pub) fn clone(&self) -> (c: ObjHash)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for ObjHash {
    open(pub) fn eq(&self, other: &ObjHash) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.0.eq(&other.0)
    }
    law eq_spec(a, b) by crush([ObjHash::eq, Digest::eq_spec]);
}

impl Ord for ObjHash {
    open(pub) fn cmp(&self, other: &ObjHash) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        self.0.cmp(&other.0)
    }
    law cmp_eq(a, b) by crush([ObjHash::cmp, Digest::cmp_eq]);
    law cmp_antisym(a, b) by crush([ObjHash::cmp, Digest::cmp_antisym, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([ObjHash::cmp, Digest::cmp_trans]);
}

impl Hash for ObjHash {
    fn hash<H: Hasher>(&self, state: H) -> H {
        self.0.hash(state)
    }
}

impl Default for ObjHash {
    open(pub) fn default() -> (h: ObjHash)
        ensures h == ObjHash::ZERO
    {
        ObjHash::ZERO
    }
}

impl Display for ObjHash {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        self.0.display_text()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        Display::fmt(&self.0, f)
    }
}

impl Debug for ObjHash {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> {
        "ObjHash(".view() ++ self.0.display_text() ++ ")".view()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("ObjHash(")?;
        Display::fmt(&self.0, f)?;
        f.write_char(')')
    }
}

/// Content digest of a linked executable or shared-library image.
pub struct ImageHash(pub Digest);

impl ImageHash {
    /// All-zero sentinel `ImageHash`.
    pub const ZERO: ImageHash = ImageHash(Digest::ZERO);

    /// Wraps a raw BLAKE3 `Digest` as an `ImageHash`.
    pub open(pub) fn from_digest(d: Digest) -> (h: ImageHash)
        ensures h.0 == d
    {
        ImageHash(d)
    }

    /// Returns the underlying `Digest` by value.
    pub open(pub) fn digest(&self) -> (d: Digest)
        ensures d == self.0
    {
        self.0.copy()
    }

    /// Borrows the underlying `Digest`.
    pub open(pub) fn as_digest(&self) -> (d: &Digest)
        ensures *d == self.0
    {
        &self.0
    }

    /// Whether `self` is the all-zero sentinel digest.
    pub fn is_zero(&self) -> (z: bool)
        ensures z <==> (*self == ImageHash::ZERO)
    {
        self.0.is_zero()
    }
}

impl Copy for ImageHash {
    open(pub) fn copy(&self) -> (r: ImageHash)
        ensures r == *self
    {
        ImageHash(self.0.copy())
    }
}

impl Clone for ImageHash {
    open(pub) fn clone(&self) -> (c: ImageHash)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for ImageHash {
    open(pub) fn eq(&self, other: &ImageHash) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.0.eq(&other.0)
    }
    law eq_spec(a, b) by crush([ImageHash::eq, Digest::eq_spec]);
}

impl Ord for ImageHash {
    open(pub) fn cmp(&self, other: &ImageHash) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        self.0.cmp(&other.0)
    }
    law cmp_eq(a, b) by crush([ImageHash::cmp, Digest::cmp_eq]);
    law cmp_antisym(a, b) by crush([ImageHash::cmp, Digest::cmp_antisym, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([ImageHash::cmp, Digest::cmp_trans]);
}

impl Hash for ImageHash {
    fn hash<H: Hasher>(&self, state: H) -> H {
        self.0.hash(state)
    }
}

impl Default for ImageHash {
    open(pub) fn default() -> (h: ImageHash)
        ensures h == ImageHash::ZERO
    {
        ImageHash::ZERO
    }
}

impl Display for ImageHash {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        self.0.display_text()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        Display::fmt(&self.0, f)
    }
}

impl Debug for ImageHash {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> {
        "ImageHash(".view() ++ self.0.display_text() ++ ")".view()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("ImageHash(")?;
        Display::fmt(&self.0, f)?;
        f.write_char(')')
    }
}

// ---- `CertKey` --------------------------------------------------------------------------------------

/// Per-function certificate cache and statement key.
///
/// Captures strictly the six inputs that determine a function's per-checker refinement certificate:
/// source function hash `fa`, target function hash `fb`, witness hash `w`, callee machine-interface
/// hashes `callees` (sorted by `FunId`), cited rewrite rule declaration hashes `rules`, and the
/// checker's `sound_fun` declaration key `checker`. Editing any unrelated function or adding an
/// unrelated rule changes no field of `CertKey`.
pub struct CertKey {
    /// Content digest of the source dialect function arena.
    pub fa: FunHash,
    /// Content digest of the target dialect function arena.
    pub fb: FunHash,
    /// Content digest of the checker's witness for `(fa, fb)`.
    pub w: WitnessHash,
    /// Sorted `(callee_fun_id, machine_interface_digest)` entries for callees referenced by `fa`.
    pub callees: Vec<(FunId, Digest)>,
    /// Declaration keys of rewrite rules cited by witness `w`, in deterministic canonical order.
    pub rules: Vec<DeclHash>,
    /// Declaration key of the `Checker<A, B>` implementation (and its `sound_fun` law).
    pub checker: DeclHash,
}

/// Ghost predicate asserting that `callees` is strictly sorted by `FunId` (unique callee entries).
pub open(pub) ghost fn cert_callees_sorted(callees: Seq<(FunId, Digest)>) -> Prop {
    forall i: Nat, j: Nat {
        (i < j && j < callees.len()) ==> callees.index_at(i).0.0 < callees.index_at(j).0.0
    }
}

impl Drop for CertKey {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CertKey { fa: _, fb: _, w: _, callees, rules, checker: _ } = self;
        let _ = (callees, rules);
    }
}

impl Clone for CertKey {
    effect E = Alloc;

    fn clone(&self) -> (c: CertKey) with Alloc
        ensures c.fa == self.fa
            && c.fb == self.fb
            && c.w == self.w
            && c.callees.view() == self.callees.view()
            && c.rules.view() == self.rules.view()
            && c.checker == self.checker
    {
        let mut callees: Vec<(FunId, Digest)> = Vec::new();
        for i in 0usize..self.callees.len()
            invariant callees.len() == i
            invariant callees.view() == self.callees.view().subrange(0, i as Nat)
        {
            let entry = &self.callees[i];
            callees.push((entry.0.copy(), entry.1.copy()));
        }
        let mut rules: Vec<DeclHash> = Vec::new();
        for i in 0usize..self.rules.len()
            invariant rules.len() == i
            invariant rules.view() == self.rules.view().subrange(0, i as Nat)
        {
            rules.push(self.rules[i].copy());
        }
        CertKey {
            fa: self.fa.copy(),
            fb: self.fb.copy(),
            w: self.w.copy(),
            callees,
            rules,
            checker: self.checker.copy(),
        }
    }
}

impl Eq for CertKey {
    fn eq(&self, other: &CertKey) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        if !self.fa.eq(&other.fa)
            || !self.fb.eq(&other.fb)
            || !self.w.eq(&other.w)
            || !self.checker.eq(&other.checker)
            || self.callees.len() != other.callees.len()
            || self.rules.len() != other.rules.len()
        {
            return false;
        }
        for i in 0usize..self.callees.len()
            invariant forall j in 0usize..i { self.callees[j] == other.callees[j] }
        {
            let a = &self.callees[i];
            let c = &other.callees[i];
            if !a.0.eq(&c.0) || !a.1.eq(&c.1) {
                return false;
            }
        }
        for i in 0usize..self.rules.len()
            invariant forall j in 0usize..i { self.rules[j] == other.rules[j] }
        {
            if !self.rules[i].eq(&other.rules[i]) {
                return false;
            }
        }
        true
    }
    law eq_spec(a, b) by crush([CertKey::eq::ensures(&a, &b)]);
}

impl CertKey {
    /// Constructs a `CertKey` from its six canonical content-addressed inputs.
    pub fn new(
        fa: FunHash,
        fb: FunHash,
        w: WitnessHash,
        callees: Vec<(FunId, Digest)>,
        rules: Vec<DeclHash>,
        checker: DeclHash,
    ) -> (k: CertKey)
        requires cert_callees_sorted(callees.view())
        ensures k.fa == fa
            && k.fb == fb
            && k.w == w
            && k.callees.view() == callees.view()
            && k.rules.view() == rules.view()
            && k.checker == checker
            && cert_callees_sorted(k.callees.view())
    {
        CertKey { fa, fb, w, callees, rules, checker }
    }

    /// Computes the canonical domain-separated BLAKE3 digest of `self` (used as the store key for
    /// `ObjectKind::Certificate`).
    pub fn canonical_digest(&self) -> (d: Digest)
        ensures true
    {
        let mut h = Blake3Hasher::new();
        let tag: [u8; 1] = [TAG_CERT_KEY];
        h.update(tag.as_slice());
        h.update(self.fa.as_digest().as_bytes().as_slice());
        h.update(self.fb.as_digest().as_bytes().as_slice());
        h.update(self.w.as_digest().as_bytes().as_slice());
        h.update_u64_le(self.callees.len() as u64);
        for i in 0usize..self.callees.len() {
            let entry = &self.callees[i];
            h.update_u64_le(entry.0.raw());
            h.update(entry.1.as_bytes().as_slice());
        }
        h.update_u64_le(self.rules.len() as u64);
        for i in 0usize..self.rules.len() {
            h.update(self.rules[i].as_digest().as_bytes().as_slice());
        }
        h.update(self.checker.as_digest().as_bytes().as_slice());
        h.finalize()
    }

    /// Checks whether `self.callees` is strictly sorted by `FunId` with no duplicate callee entries.
    pub fn has_sorted_callees(&self) -> (ok: bool)
        ensures ok <==> cert_callees_sorted(self.callees.view())
    {
        if self.callees.len() <= 1usize {
            return true;
        }
        for i in 1usize..self.callees.len()
            invariant forall a: Nat, b: Nat {
                (a < b && b < (i as Nat))
                    ==> self.callees.view().index_at(a).0.0 < self.callees.view().index_at(b).0.0
            }
        {
            if self.callees[i - 1usize].0.raw() >= self.callees[i].0.raw() {
                return false;
            }
        }
        true
    }
}

// ---- `ObKind` & `ObLabel` ---------------------------------------------------------------------------

/// Closed enumeration of Tactile proof obligation kinds.
///
/// Mirrors `pcb::top::ObKind` 1-to-1; `is_post()` partitions `ObsPost` (`Ensures`, `Exits`, `OkIf`)
/// from `ObsSafe` (all safety and structural obligations).
pub enum ObKind {
    /// Checked arithmetic overflow/underflow obligation.
    Overflow,
    /// Checked division/remainder non-zero divisor obligation.
    DivZero,
    /// Checked bit-shift count range obligation.
    ShiftRange,
    /// Checked slice/array index bounds obligation.
    Bounds,
    /// Checked integer narrowing range obligation.
    Narrow,
    /// Non-negativity obligation for `Int -> Nat` conversion.
    NatNonNeg,
    /// Call-site `requires` precondition obligation.
    Requires,
    /// Function return `ensures` postcondition obligation.
    Ensures,
    /// Control-abort `exits` obligation.
    Exits,
    /// `ok_if` success condition obligation.
    OkIf,
    /// Loop or handler `invariant` entry/preservation obligation.
    Invariant,
    /// Loop or recursion `decreases` termination measure obligation.
    Decreases,
    /// Explicit `assert` obligation.
    Assert,
    /// `unreachable()` dead-branch obligation.
    Unreachable,
    /// Specification well-formedness obligation.
    SpecWf,
    /// Comptime literal evaluation obligation.
    ComptimeLit,
    /// Struct `invariant` packing obligation at module boundaries.
    StructInv,
}

impl ObKind {
    /// Canonical single-byte discriminant (`0..=16`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 16u8
    {
        match self {
            ObKind::Overflow => 0u8,
            ObKind::DivZero => 1u8,
            ObKind::ShiftRange => 2u8,
            ObKind::Bounds => 3u8,
            ObKind::Narrow => 4u8,
            ObKind::NatNonNeg => 5u8,
            ObKind::Requires => 6u8,
            ObKind::Ensures => 7u8,
            ObKind::Exits => 8u8,
            ObKind::OkIf => 9u8,
            ObKind::Invariant => 10u8,
            ObKind::Decreases => 11u8,
            ObKind::Assert => 12u8,
            ObKind::Unreachable => 13u8,
            ObKind::SpecWf => 14u8,
            ObKind::ComptimeLit => 15u8,
            ObKind::StructInv => 16u8,
        }
    }

    /// Whether this obligation kind belongs to `ObsPost` (`Ensures`, `Exits`, `OkIf`) rather than
    /// `ObsSafe`.
    pub open(pub) fn is_post(self) -> (post: bool)
        ensures post <==> (self == ObKind::Ensures || self == ObKind::Exits || self == ObKind::OkIf)
    {
        match self {
            ObKind::Ensures | ObKind::Exits | ObKind::OkIf => true,
            _ => false,
        }
    }

    /// Canonical lowercase printed segment used in `<scope>.<kind>[(<anchor>)]`.
    pub open(pub) fn as_str(self) -> (s: &'static str)
        ensures !s.is_empty()
    {
        match self {
            ObKind::Overflow => "overflow",
            ObKind::DivZero => "div_zero",
            ObKind::ShiftRange => "shift_range",
            ObKind::Bounds => "bounds",
            ObKind::Narrow => "narrow",
            ObKind::NatNonNeg => "nat_nonneg",
            ObKind::Requires => "requires",
            ObKind::Ensures => "ensures",
            ObKind::Exits => "exits",
            ObKind::OkIf => "ok_if",
            ObKind::Invariant => "invariant",
            ObKind::Decreases => "decreases",
            ObKind::Assert => "assert",
            ObKind::Unreachable => "unreachable",
            ObKind::SpecWf => "spec_wf",
            ObKind::ComptimeLit => "comptime_lit",
            ObKind::StructInv => "invariant",
        }
    }

    /// Lifts `self` to its ghost `pcb::top::ObKind` counterpart.
    pub open(pub) ghost fn to_ghost(self) -> GhostObKind {
        match self {
            ObKind::Overflow => GhostObKind::Overflow,
            ObKind::DivZero => GhostObKind::DivZero,
            ObKind::ShiftRange => GhostObKind::ShiftRange,
            ObKind::Bounds => GhostObKind::Bounds,
            ObKind::Narrow => GhostObKind::Narrow,
            ObKind::NatNonNeg => GhostObKind::NatNonNeg,
            ObKind::Requires => GhostObKind::Requires,
            ObKind::Ensures => GhostObKind::Ensures,
            ObKind::Exits => GhostObKind::Exits,
            ObKind::OkIf => GhostObKind::OkIf,
            ObKind::Invariant => GhostObKind::Invariant,
            ObKind::Decreases => GhostObKind::Decreases,
            ObKind::Assert => GhostObKind::Assert,
            ObKind::Unreachable => GhostObKind::Unreachable,
            ObKind::SpecWf => GhostObKind::SpecWf,
            ObKind::ComptimeLit => GhostObKind::ComptimeLit,
            ObKind::StructInv => GhostObKind::StructInv,
        }
    }
}

impl View for ObKind {
    ghost type V = GhostObKind;

    open(pub) ghost fn view(&self) -> GhostObKind {
        self.copy().to_ghost()
    }
}

impl Copy for ObKind {
    open(pub) fn copy(&self) -> (r: ObKind)
        ensures r == *self
    {
        match self {
            ObKind::Overflow => ObKind::Overflow,
            ObKind::DivZero => ObKind::DivZero,
            ObKind::ShiftRange => ObKind::ShiftRange,
            ObKind::Bounds => ObKind::Bounds,
            ObKind::Narrow => ObKind::Narrow,
            ObKind::NatNonNeg => ObKind::NatNonNeg,
            ObKind::Requires => ObKind::Requires,
            ObKind::Ensures => ObKind::Ensures,
            ObKind::Exits => ObKind::Exits,
            ObKind::OkIf => ObKind::OkIf,
            ObKind::Invariant => ObKind::Invariant,
            ObKind::Decreases => ObKind::Decreases,
            ObKind::Assert => ObKind::Assert,
            ObKind::Unreachable => ObKind::Unreachable,
            ObKind::SpecWf => ObKind::SpecWf,
            ObKind::ComptimeLit => ObKind::ComptimeLit,
            ObKind::StructInv => ObKind::StructInv,
        }
    }
}

impl Clone for ObKind {
    open(pub) fn clone(&self) -> (c: ObKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for ObKind {
    open(pub) fn eq(&self, other: &ObKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([ObKind::eq, ObKind::tag]);
}

impl Ord for ObKind {
    open(pub) fn cmp(&self, other: &ObKind) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        self.copy().tag().cmp(&other.copy().tag())
    }
    law cmp_eq(a, b) by crush([ObKind::cmp, ObKind::tag]);
    law cmp_antisym(a, b) by crush([ObKind::cmp, ObKind::tag, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([ObKind::cmp, ObKind::tag]);
}

impl Hash for ObKind {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_u8(self.copy().tag())
    }
}

impl Display for ObKind {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        self.copy().as_str().view()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str(self.copy().as_str())
    }
}

impl Debug for ObKind {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> {
        self.copy().as_str().view()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str(self.copy().as_str())
    }
}

/// Ghost predicate asserting that a byte sequence carries no positional `#k` ordinal suffix.
pub open(pub) ghost fn has_no_hash_ordinal(bytes: Seq<u8>) -> Prop {
    forall i: Nat {
        (i + 1 < bytes.len() && bytes.index_at(i) == b'#')
            ==> !(b'0' <= bytes.index_at(i + 1) && bytes.index_at(i + 1) <= b'9')
    }
}

/// Positional-ordinal-free proof obligation label printed `<scope>.<kind>[(<anchor>)]`
/// (e.g. `find::'search.bounds(xs[mid])`).
///
/// Zero `#k` positional ordinals appear anywhere in an `ObLabel` or its formatted representation;
/// multiple unlabelled sites in the same scope are distinguished by source span or an explicit
/// clause label (`clause_name`).
pub struct ObLabel {
    /// Enclosing module, item, and loop-label scope segments (`find`, `'search`, ..).
    pub scope: Vec<Name>,
    /// Semantic obligation kind (`bounds`, `overflow`, `requires`, `ensures`, ..).
    pub kind: ObKind,
    /// Optional explicit clause label (`requires name:`, `invariant name:`, `ensures name:`).
    pub clause_name: Option<Name>,
    /// Source-anchor expression text (empty when the kind/clause alone identifies the site).
    pub anchor: String,
}

impl Drop for ObLabel {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ObLabel { scope, kind: _, clause_name, anchor } = self;
        let _ = (scope, clause_name, anchor);
    }
}

impl Clone for ObLabel {
    effect E = Alloc;

    fn clone(&self) -> (c: ObLabel) with Alloc
        ensures c.kind == self.kind && c.anchor.view() == self.anchor.view()
    {
        let mut scope: Vec<Name> = Vec::new();
        for i in 0usize..self.scope.len()
            invariant scope.len() == i
        {
            scope.push(self.scope[i].clone());
        }
        let clause_name = match &self.clause_name {
            Option::Some(cn) => Option::Some(cn.clone()),
            Option::None => Option::None,
        };
        ObLabel {
            scope,
            kind: self.kind.copy(),
            clause_name,
            anchor: self.anchor.clone(),
        }
    }
}

impl Eq for ObLabel {
    fn eq(&self, other: &ObLabel) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        if !self.kind.eq(&other.kind)
            || !self.anchor.eq(&other.anchor)
            || self.scope.len() != other.scope.len()
        {
            return false;
        }
        let clause_eq = match (&self.clause_name, &other.clause_name) {
            (Option::Some(a), Option::Some(c)) => a.eq(c),
            (Option::None, Option::None) => true,
            _ => false,
        };
        if !clause_eq {
            return false;
        }
        for i in 0usize..self.scope.len()
            invariant forall j in 0usize..i { self.scope[j].view() == other.scope[j].view() }
        {
            if !self.scope[i].eq(&other.scope[i]) {
                return false;
            }
        }
        true
    }
    law eq_spec(a, b) by crush([ObLabel::eq::ensures(&a, &b)]);
}

/// Ghost byte rendering of one structured `NamePartSpec` inside an `ObLabel` scope/clause name.
pub open(pub) ghost fn ob_name_part_text_spec(part: NamePartSpec) -> Seq<u8> {
    match part {
        NamePartSpec::Str(bs) => bs,
        NamePartSpec::Num(n) => dec(n as Nat),
    }
}

/// Ghost byte rendering of a structured `Name` component sequence separated by `"::"`.
pub open(pub) ghost fn ob_name_parts_text_spec(parts: Seq<NamePartSpec>, idx: Nat) -> Seq<u8>
    requires idx <= parts.len()
    decreases parts.len() - idx
{
    if idx == parts.len() {
        Seq::empty()
    } else if idx + 1 == parts.len() {
        ob_name_part_text_spec(parts.index_at(idx))
    } else {
        ob_name_part_text_spec(parts.index_at(idx))
            ++ "::".view()
            ++ ob_name_parts_text_spec(parts, idx + 1)
    }
}

/// Ghost byte rendering of `ObLabel.scope` segments separated by `"::"`.
pub open(pub) ghost fn ob_scope_text_spec(scope: Seq<Name>, idx: Nat) -> Seq<u8>
    requires idx <= scope.len()
    decreases scope.len() - idx
{
    if idx == scope.len() {
        Seq::empty()
    } else if idx + 1 == scope.len() {
        ob_name_parts_text_spec(scope.index_at(idx).view(), 0)
    } else {
        ob_name_parts_text_spec(scope.index_at(idx).view(), 0)
            ++ "::".view()
            ++ ob_scope_text_spec(scope, idx + 1)
    }
}

/// Canonical ghost specification of `ObLabel` text formatting:
/// `<scope>.<kind>[.<clause_name>][(<anchor>)]` with zero `#k` positional ordinals.
pub open(pub) ghost fn ob_label_text_spec(lbl: &ObLabel) -> Seq<u8> {
    let scope_prefix = if lbl.scope.view().len() == 0 {
        Seq::empty()
    } else {
        ob_scope_text_spec(lbl.scope.view(), 0) ++ ".".view()
    };
    let kind_part = lbl.kind.copy().as_str().view();
    let clause_part = match &lbl.clause_name {
        Option::Some(cn) => ".".view() ++ ob_name_parts_text_spec(cn.view(), 0),
        Option::None => Seq::empty(),
    };
    let anchor_part = if lbl.anchor.view().len() == 0 {
        Seq::empty()
    } else {
        "(".view() ++ lbl.anchor.view() ++ ")".view()
    };
    scope_prefix ++ kind_part ++ clause_part ++ anchor_part
}

impl ObLabel {
    /// Constructs an `ObLabel` from `(scope, kind, anchor)` with no explicit clause label.
    pub fn new(scope: Vec<Name>, kind: ObKind, anchor: String) -> (lbl: ObLabel)
        ensures lbl.kind == kind && lbl.clause_name.is_none() && lbl.anchor.view() == anchor.view()
    {
        ObLabel {
            scope,
            kind,
            clause_name: Option::None,
            anchor,
        }
    }

    /// Constructs an `ObLabel` carrying an explicit user clause label `clause_name`.
    pub fn with_clause(
        scope: Vec<Name>,
        kind: ObKind,
        clause_name: Name,
        anchor: String,
    ) -> (lbl: ObLabel)
        ensures lbl.kind == kind && lbl.clause_name.is_some() && lbl.anchor.view() == anchor.view()
    {
        ObLabel {
            scope,
            kind,
            clause_name: Option::Some(clause_name),
            anchor,
        }
    }

    /// Whether this obligation belongs to `ObsPost` (`Ensures`, `Exits`, `OkIf`).
    pub open(pub) fn is_post(&self) -> (post: bool)
        ensures post == self.kind.copy().is_post()
    {
        self.kind.copy().is_post()
    }

    /// Canonical BLAKE3 digest of this obligation label (`TAG_OB_LABEL`).
    pub fn canonical_digest(&self) -> (d: Digest)
        ensures true
    {
        let mut h = Blake3Hasher::new();
        let tag: [u8; 1] = [TAG_OB_LABEL];
        h.update(tag.as_slice());
        h.update_u64_le(self.scope.len() as u64);
        for i in 0usize..self.scope.len() {
            let seg_d = hash_name(&self.scope[i]);
            h.update(seg_d.as_bytes().as_slice());
        }
        let kind_tag: [u8; 1] = [self.kind.copy().tag()];
        h.update(kind_tag.as_slice());
        match &self.clause_name {
            Option::Some(cn) => {
                let present: [u8; 1] = [1u8];
                h.update(present.as_slice());
                let cn_d = hash_name(cn);
                h.update(cn_d.as_bytes().as_slice());
            }
            Option::None => {
                let absent: [u8; 1] = [0u8];
                h.update(absent.as_slice());
            }
        }
        let anchor_bytes = self.anchor.as_bytes();
        h.update_u64_le(anchor_bytes.len() as u64);
        h.update(anchor_bytes);
        h.finalize()
    }

    /// Formats `self` as `<scope>.<kind>[.<clause_name>][(<anchor>)]` (zero `#k` positional ordinals).
    pub fn format_label<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E
        ensures match r {
            Result::Ok(()) => f.written() == old(f).written() ++ ob_label_text_spec(self),
            Result::Err(_) => true,
        }
    {
        if !self.scope.is_empty() {
            for i in 0usize..self.scope.len() {
                if i > 0usize {
                    f.write_str("::")?;
                }
                format_structured_name_parts(&self.scope[i], f)?;
            }
            f.write_char('.')?;
        }
        f.write_str(self.kind.copy().as_str())?;
        if let Option::Some(cn) = &self.clause_name {
            f.write_char('.')?;
            format_structured_name_parts(cn, f)?;
        }
        if !self.anchor.is_empty() {
            f.write_char('(')?;
            f.write_str(self.anchor.as_str())?;
            f.write_char(')')?;
        }
        Result::Ok(())
    }
}

/// Formats one structured `Name`'s components separated by `"::"` into `f`, matching
/// `ob_name_parts_text_spec(name.view(), 0)`.
fn format_structured_name_parts<W: Write>(name: &Name, f: &mut W) -> (r: Result<(), FmtError>) with W::E
    ensures match r {
        Result::Ok(()) => f.written() == old(f).written() ++ ob_name_parts_text_spec(name.view(), 0),
        Result::Err(_) => true,
    }
{
    let cs = name.components();
    for i in 0usize..cs.len() {
        if i > 0usize {
            f.write_str("::")?;
        }
        match &cs[i] {
            NameComponent::Str(s) => {
                f.write_str(s.as_str())?;
            }
            NameComponent::Num(n) => {
                Display::fmt(n, f)?;
            }
        }
    }
    Result::Ok(())
}

impl Display for ObLabel {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        ob_label_text_spec(self)
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        ObLabel::format_label(self, f)
    }
}

// ---- Structured Diagnostic Record (`DoorDiag` / `Diagnostic`) ---------------------------------------

/// Severity level of a `DoorDiag`.
pub enum DiagSeverity {
    /// Fatal error blocking verification or build acceptance.
    Error,
    /// Non-fatal warning (may be promoted to error under `[lints]`).
    Warning,
    /// Informational note attached to a diagnostic.
    Note,
    /// Actionable suggestion (`help:` line).
    Help,
}

impl Copy for DiagSeverity {
    open(pub) fn copy(&self) -> (r: DiagSeverity)
        ensures r == *self
    {
        match self {
            DiagSeverity::Error => DiagSeverity::Error,
            DiagSeverity::Warning => DiagSeverity::Warning,
            DiagSeverity::Note => DiagSeverity::Note,
            DiagSeverity::Help => DiagSeverity::Help,
        }
    }
}

impl Clone for DiagSeverity {
    open(pub) fn clone(&self) -> (c: DiagSeverity)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for DiagSeverity {
    open(pub) fn eq(&self, other: &DiagSeverity) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (DiagSeverity::Error, DiagSeverity::Error)
            | (DiagSeverity::Warning, DiagSeverity::Warning)
            | (DiagSeverity::Note, DiagSeverity::Note)
            | (DiagSeverity::Help, DiagSeverity::Help) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([DiagSeverity::eq]);
}

/// Source byte span anchored to a content-addressed source unit.
pub struct SourceSpan {
    /// Content digest of the source unit containing this span.
    pub file: Digest,
    /// 1-based starting line number.
    pub line: u32,
    /// 1-based starting column number.
    pub col: u32,
    /// Byte length of the highlighted source range.
    pub len: u32,
}

impl Copy for SourceSpan {
    open(pub) fn copy(&self) -> (r: SourceSpan)
        ensures r == *self
    {
        SourceSpan {
            file: self.file.copy(),
            line: self.line,
            col: self.col,
            len: self.len,
        }
    }
}

impl Clone for SourceSpan {
    open(pub) fn clone(&self) -> (c: SourceSpan)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for SourceSpan {
    open(pub) fn eq(&self, other: &SourceSpan) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.file.eq(&other.file)
            && self.line == other.line
            && self.col == other.col
            && self.len == other.len
    }
    law eq_spec(a, b) by crush([SourceSpan::eq, Digest::eq_spec]);
}

/// Structured diagnostic record produced by tactics, certification checks, and the door.
///
/// Named `DoorDiag` (and re-exported as `Diagnostic`) so modules importing both a diagnostic
/// record and a user-defined `effect Diag` never suffer a bare-name collision.
pub struct DoorDiag {
    /// Kebab-case diagnostic code (`"unproved"`, `"refuted"`, `"cert-walk"`, ..).
    pub code: String,
    /// Diagnostic severity (`Error`, `Warning`, `Note`, `Help`).
    pub severity: DiagSeverity,
    /// Primary human-readable diagnostic message.
    pub message: String,
    /// Optional source span where the obligation or failure arose.
    pub span: Option<SourceSpan>,
    /// Optional positional-ordinal-free obligation label (`<scope>.<kind>[(<anchor>)]`).
    pub obligation: Option<ObLabel>,
    /// Optional actionable `help:` suggestion naming missing lemmas or rule sets.
    pub help: Option<String>,
}

/// Canonical diagnostic record alias disambiguated from user `effect Diag`.
pub type Diagnostic = DoorDiag;

impl Drop for DoorDiag {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DoorDiag { code, severity: _, message, span: _, obligation, help } = self;
        let _ = (code, message, obligation, help);
    }
}

impl Clone for DoorDiag {
    effect E = Alloc;

    fn clone(&self) -> (c: DoorDiag) with Alloc
        ensures c.severity == self.severity
            && c.code.view() == self.code.view()
            && c.message.view() == self.message.view()
            && c.span == self.span
    {
        DoorDiag {
            code: self.code.clone(),
            severity: self.severity.copy(),
            message: self.message.clone(),
            span: match self.span {
                Option::Some(sp) => Option::Some(sp.copy()),
                Option::None => Option::None,
            },
            obligation: match &self.obligation {
                Option::Some(ob) => Option::Some(ob.clone()),
                Option::None => Option::None,
            },
            help: match &self.help {
                Option::Some(h) => Option::Some(h.clone()),
                Option::None => Option::None,
            },
        }
    }
}

impl Eq for DoorDiag {
    fn eq(&self, other: &DoorDiag) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        let span_eq = match (self.span, other.span) {
            (Option::Some(a), Option::Some(c)) => a.eq(&c),
            (Option::None, Option::None) => true,
            _ => false,
        };
        let ob_eq = match (&self.obligation, &other.obligation) {
            (Option::Some(a), Option::Some(c)) => a.eq(c),
            (Option::None, Option::None) => true,
            _ => false,
        };
        let help_eq = match (&self.help, &other.help) {
            (Option::Some(a), Option::Some(c)) => a.eq(c),
            (Option::None, Option::None) => true,
            _ => false,
        };
        self.severity.eq(&other.severity)
            && self.code.eq(&other.code)
            && self.message.eq(&other.message)
            && span_eq
            && ob_eq
            && help_eq
    }
    law eq_spec(a, b) by crush([DoorDiag::eq::ensures(&a, &b)]);
}

impl DoorDiag {
    /// Constructs a minimal `Error`-severity `DoorDiag` with `code` and `message`.
    pub fn error(code: String, message: String) -> (d: DoorDiag)
        ensures d.severity == DiagSeverity::Error
            && d.code.view() == code.view()
            && d.message.view() == message.view()
            && d.span.is_none()
            && d.obligation.is_none()
            && d.help.is_none()
    {
        DoorDiag {
            code,
            severity: DiagSeverity::Error,
            message,
            span: Option::None,
            obligation: Option::None,
            help: Option::None,
        }
    }
}

// ---- `KErrKind` & `KErr` ----------------------------------------------------------------------------

/// Classification of a kernel checker refusal.
pub enum KErrKind {
    /// Inferred type did not definitionally match the expected type or goal target.
    TypeMismatch,
    /// Term referenced a constant not present in the active kernel environment.
    UnknownConst,
    /// Declaration depended on an axiom outside the strict `{propext, Quot.sound}` structured policy.
    DisallowedAxiom,
    /// Unit attempted to redeclare a pinned/`Init` base constant.
    BaseNameRedeclared,
    /// Malformed export/query input (dangling ID, `bvar > 2^32 - 2`, `Nat > 4096` bits, etc.).
    MalformedInput,
    /// Checker stopped at its deterministic step budget or 64 MiB recursion stack floor.
    Budget,
    /// Unit contained an `unsafe`, `partial`, or non-base `axiom` declaration.
    UnsafeOrPartial,
    /// Checker process crashed (`SIGABRT`, signal) or reported an internal host fault.
    HostError,
}

impl KErrKind {
    /// Canonical single-byte discriminant (`0..=7`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 7u8
    {
        match self {
            KErrKind::TypeMismatch => 0u8,
            KErrKind::UnknownConst => 1u8,
            KErrKind::DisallowedAxiom => 2u8,
            KErrKind::BaseNameRedeclared => 3u8,
            KErrKind::MalformedInput => 4u8,
            KErrKind::Budget => 5u8,
            KErrKind::UnsafeOrPartial => 6u8,
            KErrKind::HostError => 7u8,
        }
    }
}

impl Copy for KErrKind {
    open(pub) fn copy(&self) -> (r: KErrKind)
        ensures r == *self
    {
        match self {
            KErrKind::TypeMismatch => KErrKind::TypeMismatch,
            KErrKind::UnknownConst => KErrKind::UnknownConst,
            KErrKind::DisallowedAxiom => KErrKind::DisallowedAxiom,
            KErrKind::BaseNameRedeclared => KErrKind::BaseNameRedeclared,
            KErrKind::MalformedInput => KErrKind::MalformedInput,
            KErrKind::Budget => KErrKind::Budget,
            KErrKind::UnsafeOrPartial => KErrKind::UnsafeOrPartial,
            KErrKind::HostError => KErrKind::HostError,
        }
    }
}

impl Clone for KErrKind {
    open(pub) fn clone(&self) -> (c: KErrKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for KErrKind {
    open(pub) fn eq(&self, other: &KErrKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([KErrKind::eq, KErrKind::tag]);
}

/// Kernel checker refusal returned by `KernelView::infer` and `Thm::check`.
pub struct KErr {
    /// Refusal category (type mismatch, unknown constant, disallowed axiom, base redeclare, ..).
    pub kind: KErrKind,
    /// Optional arena `TermId` that caused the refusal.
    pub term: Option<TermId>,
    /// Optional offending structured constant or axiom `Name`.
    pub const_name: Option<Name>,
    /// Human-readable checker explanation.
    pub detail: String,
}

impl Drop for KErr {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let KErr { kind: _, term: _, const_name, detail } = self;
        let _ = (const_name, detail);
    }
}

impl Clone for KErr {
    effect E = Alloc;

    fn clone(&self) -> (c: KErr) with Alloc
        ensures c.kind == self.kind && c.term == self.term && c.detail.view() == self.detail.view()
    {
        KErr {
            kind: self.kind.copy(),
            term: match self.term {
                Option::Some(t) => Option::Some(t.copy()),
                Option::None => Option::None,
            },
            const_name: match &self.const_name {
                Option::Some(n) => Option::Some(n.clone()),
                Option::None => Option::None,
            },
            detail: self.detail.clone(),
        }
    }
}

impl Eq for KErr {
    fn eq(&self, other: &KErr) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        let term_eq = match (self.term, other.term) {
            (Option::Some(a), Option::Some(c)) => a.eq(&c),
            (Option::None, Option::None) => true,
            _ => false,
        };
        let name_eq = match (&self.const_name, &other.const_name) {
            (Option::Some(a), Option::Some(c)) => a.eq(c),
            (Option::None, Option::None) => true,
            _ => false,
        };
        self.kind.eq(&other.kind) && term_eq && name_eq && self.detail.eq(&other.detail)
    }
    law eq_spec(a, b) by crush([KErr::eq::ensures(&a, &b)]);
}

impl KErr {
    /// Constructs a `KErr` for `kind`, optional `term`, optional `const_name`, and `detail`.
    pub fn new(
        kind: KErrKind,
        term: Option<TermId>,
        const_name: Option<Name>,
        detail: String,
    ) -> (err: KErr)
        ensures err.kind == kind && err.term == term && err.detail.view() == detail.view()
    {
        KErr { kind, term, const_name, detail }
    }

    /// Whether this kernel error indicates deterministic resource/budget exhaustion.
    pub open(pub) fn is_budget(&self) -> (b: bool)
        ensures b <==> (self.kind == KErrKind::Budget)
    {
        self.kind == KErrKind::Budget
    }
}

// ---- `DeclView` -------------------------------------------------------------------------------------

/// Declaration metadata as `KernelView::decl` exposes it to tactics.
///
/// Respects visibility opacity: `val` is `Option::None` for `ConstVisibility::Closed` constants,
/// and `axiom_footprint` records the transitive structured axiom names (`<= {propext, Quot.sound}`).
pub struct DeclView {
    /// Structured hierarchical constant name.
    pub name: Name,
    /// Canonical BLAKE3 declaration key (`term::merkle::decl_key`).
    pub decl_key: DeclHash,
    /// Lean 4 kernel constant kind (`Axiom`, `Def`, `Thm`, `Opaque`, `Quot`, `Induct`, `Ctor`, `Rec`).
    pub kind: ConstKind,
    /// Active visibility scope (`Closed`, `Open`, or `BasePinned`).
    pub visibility: ConstVisibility,
    /// Universe level parameters in canonical declaration order.
    pub level_params: Vec<Name>,
    /// Type term handle in the worker's `TermArena`.
    pub ty: TermId,
    /// Defining value handle when policy permits tactics to unfold `self`; `Option::None` when closed.
    pub val: Option<TermId>,
    /// Transitive axiom footprint by structured `Name` (subset of `{propext, Quot.sound}`).
    pub axiom_footprint: Vec<Name>,
}

impl Drop for DeclView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DeclView {
            name,
            decl_key: _,
            kind: _,
            visibility: _,
            level_params,
            ty: _,
            val: _,
            axiom_footprint,
        } = self;
        let _ = (name, level_params, axiom_footprint);
    }
}

impl Clone for DeclView {
    effect E = Alloc;

    fn clone(&self) -> (c: DeclView) with Alloc
        ensures c.decl_key == self.decl_key
            && c.kind == self.kind
            && c.visibility == self.visibility
            && c.ty == self.ty
            && c.val == self.val
    {
        let mut level_params: Vec<Name> = Vec::new();
        for i in 0usize..self.level_params.len()
            invariant level_params.len() == i
        {
            level_params.push(self.level_params[i].clone());
        }
        let mut axiom_footprint: Vec<Name> = Vec::new();
        for i in 0usize..self.axiom_footprint.len()
            invariant axiom_footprint.len() == i
        {
            axiom_footprint.push(self.axiom_footprint[i].clone());
        }
        DeclView {
            name: self.name.clone(),
            decl_key: self.decl_key.copy(),
            kind: self.kind.copy(),
            visibility: self.visibility.copy(),
            level_params,
            ty: self.ty.copy(),
            val: match self.val {
                Option::Some(v) => Option::Some(v.copy()),
                Option::None => Option::None,
            },
            axiom_footprint,
        }
    }
}

impl DeclView {
    /// Whether tactics are allowed to unfold `self` in the active visibility scope.
    pub open(pub) fn is_unfoldable(&self) -> (ok: bool)
        ensures ok <==> (self.visibility != ConstVisibility::Closed && self.val.is_some())
    {
        self.visibility != ConstVisibility::Closed && self.val.is_some()
    }

    /// Checks whether every structured axiom in `self.axiom_footprint` lies in `{propext, Quot.sound}`.
    pub fn has_strict_axioms(&self) -> (ok: bool)
        ensures ok <==> strict_axiom_footprint_spec(self.axiom_footprint.view())
    {
        for i in 0usize..self.axiom_footprint.len()
            invariant forall j in 0usize..i {
                is_allowed_axiom_spec(self.axiom_footprint.view().index_at(j as Nat).view())
            }
        {
            if !self.axiom_footprint[i].is_allowed_axiom() {
                return false;
            }
        }
        true
    }
}

// ---- `TacFail` & `TacFailureRecord` -----------------------------------------------------------------

/// Tactic failure returned in `TacResult = Result<Candidate, TacFail>`.
///
/// Unit variants `TacFail::Budget` and `TacFail::NoCertificate` plus `TacFail::Shape(&'static str)`
/// keep combinator and tactic code ergonomic, while `TacFail::Reported` carries a rich `DoorDiag`,
/// optional subgoal digest, and deterministic `steps_spent`.
pub enum TacFail {
    /// Per-branch `Steps` sub-budget or `KernelView` step limit exhausted deterministically.
    Budget,
    /// Goal or hypothesis did not match the tactic's expected shape (`tactic_and_pass.tl`).
    Shape(&'static str),
    /// Decision procedure search found no valid certificate within bounds.
    NoCertificate,
    /// Checker/advice `KernelView` rejected a query or candidate proof term.
    Kernel(KErr),
    /// Reflective checker `R::check` evaluated to `false` during pre-evaluation or close.
    ReflectCheckFailed {
        /// Declaration key of the reflective checker that returned `false`.
        checker: DeclHash,
    },
    /// Rich structured failure carrying a `DoorDiag` (disambiguated from `effect Diag`),
    /// the subgoal statement digest where search stopped, and deterministic steps spent.
    Reported {
        /// Structured diagnostic record (`DoorDiag` / `Diagnostic`).
        diag: DoorDiag,
        /// Statement digest of the subgoal where the tactic stopped, if narrower than the root goal.
        subgoal: Option<Digest>,
        /// Deterministic `Steps` ticks spent before stopping.
        steps_spent: u64,
    },
}

impl Drop for TacFail {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            TacFail::Budget | TacFail::Shape(_) | TacFail::NoCertificate | TacFail::ReflectCheckFailed { .. } => {}
            TacFail::Kernel(k) => { let _ = k; }
            TacFail::Reported { diag, subgoal: _, steps_spent: _ } => { let _ = diag; }
        }
    }
}

impl Clone for TacFail {
    effect E = Alloc;

    fn clone(&self) -> (c: TacFail) with Alloc
        ensures c.is_budget() == self.is_budget()
    {
        match self {
            TacFail::Budget => TacFail::Budget,
            TacFail::Shape(msg) => TacFail::Shape(*msg),
            TacFail::NoCertificate => TacFail::NoCertificate,
            TacFail::Kernel(k) => TacFail::Kernel(k.clone()),
            TacFail::ReflectCheckFailed { checker } => TacFail::ReflectCheckFailed {
                checker: checker.copy(),
            },
            TacFail::Reported { diag, subgoal, steps_spent } => TacFail::Reported {
                diag: diag.clone(),
                subgoal: match subgoal {
                    Option::Some(d) => Option::Some(d.copy()),
                    Option::None => Option::None,
                },
                steps_spent: *steps_spent,
            },
        }
    }
}

impl TacFail {
    /// Whether `self` represents deterministic step-budget exhaustion (`TacFail::Budget` or
    /// `TacFail::Kernel(KErr { kind: KErrKind::Budget, .. })`).
    pub open(pub) fn is_budget(&self) -> (b: bool)
        ensures match self {
            TacFail::Budget => b,
            TacFail::Kernel(k) => b == k.is_budget(),
            _ => !b,
        }
    {
        match self {
            TacFail::Budget => true,
            TacFail::Kernel(k) => k.is_budget(),
            _ => false,
        }
    }

    /// Whether this failure is deterministic and eligible for the failure cache keyed by
    /// `(stmt, tactic_hash, budget)` (host errors and wall-clock kills are not).
    pub open(pub) fn is_cacheable(&self) -> (ok: bool)
        ensures match self {
            TacFail::Kernel(k) => ok == (k.kind != KErrKind::HostError),
            _ => ok,
        }
    {
        match self {
            TacFail::Kernel(k) => k.kind != KErrKind::HostError,
            _ => true,
        }
    }

    /// Extracts the recorded subgoal statement digest if `self` is `TacFail::Reported`.
    pub fn subgoal(&self) -> (sg: Option<Digest>)
        ensures match self {
            TacFail::Reported { subgoal, .. } => sg == *subgoal,
            _ => sg.is_none(),
        }
    {
        match self {
            TacFail::Reported { subgoal, .. } => match subgoal {
                Option::Some(d) => Option::Some(d.copy()),
                Option::None => Option::None,
            },
            _ => Option::None,
        }
    }

    /// Extracts the recorded steps spent if `self` is `TacFail::Reported`, else `Option::None`.
    pub fn steps_spent(&self) -> (n: Option<u64>)
        ensures match self {
            TacFail::Reported { steps_spent, .. } => n == Option::Some(*steps_spent),
            _ => n.is_none(),
        }
    {
        match self {
            TacFail::Reported { steps_spent, .. } => Option::Some(*steps_spent),
            _ => Option::None,
        }
    }
}

/// Complete failure envelope recorded by the worker host and cached in `store/failures.tl` under
/// `(stmt, tactic_hash, budget)`.
pub struct TacFailureRecord {
    /// Underlying tactic failure reason.
    pub fail: TacFail,
    /// Statement digest of the subgoal where search stopped.
    pub subgoal: Digest,
    /// Deterministic `Steps` ticks spent before stopping.
    pub steps_spent: u64,
    /// Optional rendered `DoorDiag` for editor/CLI reporting.
    pub diag: Option<DoorDiag>,
}

impl Drop for TacFailureRecord {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let TacFailureRecord { fail, subgoal: _, steps_spent: _, diag } = self;
        let _ = (fail, diag);
    }
}

// ---- `CertLoc` & `CertErr` --------------------------------------------------------------------------

/// Executable walk-entry / fact location where a certificate check stopped.
pub struct CertLoc {
    /// Target block index inside `Fun.blocks`.
    pub blk: u32,
    /// Instruction offset within `blk`.
    pub at: u32,
    /// Source symbolic DAG node index (`pcb::sim::witness::Loc.src_node`), if applicable.
    pub src_node: u32,
}

impl Copy for CertLoc {
    open(pub) fn copy(&self) -> (r: CertLoc)
        ensures r == *self
    {
        CertLoc {
            blk: self.blk,
            at: self.at,
            src_node: self.src_node,
        }
    }
}

impl Clone for CertLoc {
    open(pub) fn clone(&self) -> (c: CertLoc)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for CertLoc {
    open(pub) fn eq(&self, other: &CertLoc) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.blk == other.blk && self.at == other.at && self.src_node == other.src_node
    }
    law eq_spec(a, b) by crush([CertLoc::eq]);
}

/// Refusal returned by `door::certify_by`, `certify_bytes`, `certify_asm`, `link`, and `transport`.
pub enum CertErr {
    /// Supervised kernel checker refused the certificate declaration or proof term.
    Kernel(KErr),
    /// Simulation, specialization, or layout checker returned `false` at walk entry `loc`.
    WalkStopped {
        /// Program point and source node where the walk stopped.
        loc: CertLoc,
        /// Structured diagnostic detailing the mismatch.
        diag: DoorDiag,
    },
    /// Witness cited a `NoTrap`/`FactUse` safety fact with no matching `Thm` in `facts`.
    MissingFactThm {
        /// Function containing the cited safety site.
        fun: FunId,
        /// Numbered site index in `Fun.sites`.
        site: u32,
        /// Witness location referencing the fact.
        loc: CertLoc,
    },
    /// Witness cited a `#[rule]` rewrite law with no matching `Thm` in `rules`.
    MissingRuleThm {
        /// Declaration key of the missing `#[rule]` law.
        rule: DeclHash,
        /// Witness location referencing the rule.
        loc: CertLoc,
    },
    /// Checker's `sound_fun` law theorem was missing or did not match `CertKey.checker`.
    CheckerNotSound {
        /// Offending checker declaration key.
        checker: DeclHash,
    },
    /// A supplied `Thm` proved a different content-addressed statement than required.
    StatementMismatch {
        /// Expected statement digest derived by the door.
        expected: Digest,
        /// Actual `Thm::stmt()` supplied by the caller.
        found: Digest,
    },
    /// Callee machine-interface digest in `CertKey.callees` disagreed with linked certificates.
    CalleeIfaceMismatch {
        /// Conflicting callee function identifier.
        callee: FunId,
        /// Expected machine-interface digest.
        expected: Digest,
        /// Conflicting machine-interface digest.
        found: Digest,
    },
    /// `door::link` lacked per-function `Cert`s for one or more reachable functions in `ImageHash`.
    IncompleteLink {
        /// Missing reachable function identifiers.
        missing: Vec<FunId>,
    },
    /// `certify_bytes` or `certify_asm` failed decode-and-compare at `(sym, off)`.
    LayoutMismatch {
        /// Object symbol index where decode/compare failed.
        sym: SymId,
        /// Byte offset inside the symbol's code slice.
        off: u64,
        /// Structured diagnostic explaining the mismatch.
        diag: DoorDiag,
    },
    /// Structured diagnostic certification failure.
    Diagnostic(DoorDiag),
}

impl Drop for CertErr {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            CertErr::Kernel(k) => { let _ = k; }
            CertErr::WalkStopped { loc: _, diag } => { let _ = diag; }
            CertErr::MissingFactThm { .. }
            | CertErr::MissingRuleThm { .. }
            | CertErr::CheckerNotSound { .. }
            | CertErr::StatementMismatch { .. }
            | CertErr::CalleeIfaceMismatch { .. } => {}
            CertErr::IncompleteLink { missing } => { let _ = missing; }
            CertErr::LayoutMismatch { sym: _, off: _, diag } => { let _ = diag; }
            CertErr::Diagnostic(diag) => { let _ = diag; }
        }
    }
}

// ---- Opaque Trusted Handles: `Thm`, `Cert`, `ProgCert` --

/// Opaque handle to a kernel-checked theorem.
///
/// Fields are private to the `door` crate: only `Thm::check` and `door::transport` construct a
/// `Thm`, so no tactic, pass, or user crate can attach a proof to the wrong statement.
pub struct Thm {
    stmt: Digest,
    term: Digest,
}

impl Thm {
    /// Crate-private constructor invoked exclusively by `door/door.tl` after supervised kernel
    /// acceptance.
    pub(crate) fn from_checked(stmt: Digest, term: Digest) -> (t: Thm)
        ensures t.stmt_spec() == stmt && t.term_spec() == term
    {
        Thm { stmt, term }
    }

    /// Ghost projection of the checked statement digest proved by `self`.
    pub ghost fn stmt_spec(&self) -> Digest {
        self.stmt
    }

    /// Ghost projection of the kernel-checked proof term digest witnessing `self.stmt()`.
    pub ghost fn term_spec(&self) -> Digest {
        self.term
    }

    /// Content digest of the checked statement proved by `self`.
    pub fn stmt(&self) -> (d: Digest)
        ensures d == self.stmt_spec()
    {
        self.stmt.copy()
    }

    /// Content digest of the kernel-checked proof term witnessing `self.stmt()`.
    pub fn term(&self) -> (d: Digest)
        ensures d == self.term_spec()
    {
        self.term.copy()
    }
}

impl Copy for Thm {
    fn copy(&self) -> (r: Thm)
        ensures r == *self
    {
        Thm {
            stmt: self.stmt.copy(),
            term: self.term.copy(),
        }
    }
}

impl Clone for Thm {
    fn clone(&self) -> (c: Thm)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for Thm {
    open fn eq(&self, other: &Thm) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.stmt.eq(&other.stmt) && self.term.eq(&other.term)
    }
    law eq_spec(a, b) by crush([Thm::eq, Digest::eq_spec]);
}

impl Ord for Thm {
    open fn cmp(&self, other: &Thm) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        match self.stmt.cmp(&other.stmt) {
            Ordering::Equal => self.term.cmp(&other.term),
            o => o,
        }
    }
    law cmp_eq(a, b) by crush([Thm::cmp, Digest::cmp_eq]);
    law cmp_antisym(a, b) by crush([Thm::cmp, Digest::cmp_antisym, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([Thm::cmp, Digest::cmp_trans]);
}

impl Hash for Thm {
    fn hash<H: Hasher>(&self, state: H) -> H {
        let h = self.stmt.hash(state);
        self.term.hash(h)
    }
}

impl Display for Thm {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        "Thm(".view() ++ self.stmt_spec().display_text() ++ ")".view()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("Thm(")?;
        Display::fmt(&self.stmt, f)?;
        f.write_char(')')
    }
}

/// Opaque handle to a kernel-checked per-function refinement, bytes, or `asm fn` certificate.
///
/// Constructed exclusively by `door::certify_by`, `door::certify_bytes`, and `door::certify_asm`.
pub struct Cert {
    key: CertKey,
    thm: Thm,
    receipt_digest: Digest,
}

impl Drop for Cert {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let Cert { key, thm: _, receipt_digest: _ } = self;
        let _ = key;
    }
}

impl Clone for Cert {
    effect E = Alloc;

    fn clone(&self) -> (c: Cert) with Alloc
        ensures c.thm() == self.thm() && c.receipt_digest() == self.receipt_digest()
    {
        Cert {
            key: self.key.clone(),
            thm: self.thm.copy(),
            receipt_digest: self.receipt_digest.copy(),
        }
    }
}

impl Eq for Cert {
    open fn eq(&self, other: &Cert) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.key.eq(&other.key)
            && self.thm.eq(&other.thm)
            && self.receipt_digest.eq(&other.receipt_digest)
    }
    law eq_spec(a, b) by crush([Cert::eq, CertKey::eq_spec, Thm::eq_spec, Digest::eq_spec]);
}

impl Cert {
    /// Crate-private constructor invoked exclusively by `door/door.tl`.
    pub(crate) fn from_checked(key: CertKey, thm: Thm, receipt_digest: Digest) -> (c: Cert)
        ensures c.thm_spec() == thm && c.receipt_digest_spec() == receipt_digest
    {
        Cert { key, thm, receipt_digest }
    }

    /// Ghost projection of the canonical `CertKey` identifying this certificate.
    pub ghost fn key_spec(&self) -> CertKey {
        self.key
    }

    /// Ghost projection of the checked refinement theorem backing this certificate.
    pub ghost fn thm_spec(&self) -> Thm {
        self.thm
    }

    /// Ghost projection of the supervised checker receipt digest for `self`.
    pub ghost fn receipt_digest_spec(&self) -> Digest {
        self.receipt_digest
    }

    /// Borrows the canonical `CertKey` identifying this certificate.
    pub fn key(&self) -> (k: &CertKey)
        ensures *k == self.key_spec()
    {
        &self.key
    }

    /// Returns the checked refinement theorem backing this certificate.
    pub fn thm(&self) -> (t: Thm)
        ensures t == self.thm_spec()
    {
        self.thm.copy()
    }

    /// Content digest of the certified refinement statement (`self.thm().stmt()`).
    pub open(pub) fn stmt(&self) -> (d: Digest)
        ensures d == self.thm().stmt()
    {
        self.thm().stmt()
    }

    /// Content digest of the supervised checker verification receipt (`kernel/receipts.tl`).
    pub fn receipt_digest(&self) -> (d: Digest)
        ensures d == self.receipt_digest_spec()
    {
        self.receipt_digest.copy()
    }
}

/// Opaque handle to a kernel-checked linked program certificate.
///
/// Constructed exclusively by `door::link`, binding `ImageHash` to every contributing `CertKey`
/// and the composed whole-program refinement theorem.
pub struct ProgCert {
    image: ImageHash,
    cert_keys: Vec<CertKey>,
    thm: Thm,
    receipt_digest: Digest,
}

impl Drop for ProgCert {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ProgCert { image: _, cert_keys, thm: _, receipt_digest: _ } = self;
        let _ = cert_keys;
    }
}

impl Clone for ProgCert {
    effect E = Alloc;

    fn clone(&self) -> (c: ProgCert) with Alloc
        ensures c.image() == self.image()
            && c.thm() == self.thm()
            && c.receipt_digest() == self.receipt_digest()
            && c.cert_keys().len() == self.cert_keys().len()
    {
        let mut cert_keys: Vec<CertKey> = Vec::new();
        for i in 0usize..self.cert_keys.len()
            invariant cert_keys.len() == i
        {
            cert_keys.push(self.cert_keys[i].clone());
        }
        ProgCert {
            image: self.image.copy(),
            cert_keys,
            thm: self.thm.copy(),
            receipt_digest: self.receipt_digest.copy(),
        }
    }
}

impl ProgCert {
    /// Crate-private constructor invoked exclusively by `door::link`.
    pub(crate) fn from_checked(
        image: ImageHash,
        cert_keys: Vec<CertKey>,
        thm: Thm,
        receipt_digest: Digest,
    ) -> (p: ProgCert)
        ensures p.image_spec() == image
            && p.thm_spec() == thm
            && p.receipt_digest_spec() == receipt_digest
            && p.cert_keys_spec() == cert_keys.view()
    {
        ProgCert {
            image,
            cert_keys,
            thm,
            receipt_digest,
        }
    }

    /// Ghost projection of the linked image hash certified by `self`.
    pub ghost fn image_spec(&self) -> ImageHash {
        self.image
    }

    /// Ghost projection of the contributing per-function `CertKey` sequence.
    pub ghost fn cert_keys_spec(&self) -> Seq<CertKey> {
        self.cert_keys.view()
    }

    /// Ghost projection of the whole-program refinement theorem backing `self`.
    pub ghost fn thm_spec(&self) -> Thm {
        self.thm
    }

    /// Ghost projection of the supervised checker receipt digest for `self`.
    pub ghost fn receipt_digest_spec(&self) -> Digest {
        self.receipt_digest
    }

    /// Content digest of the linked executable or library image certified by `self`.
    pub fn image(&self) -> (img: ImageHash)
        ensures img == self.image_spec()
    {
        self.image.copy()
    }

    /// Borrows the slice of per-function `CertKey`s composed into this program certificate.
    pub fn cert_keys(&self) -> (ks: &[CertKey])
        ensures ks.view() == self.cert_keys_spec()
    {
        self.cert_keys.as_slice()
    }

    /// Returns the checked whole-program refinement theorem backing `self`.
    pub fn thm(&self) -> (t: Thm)
        ensures t == self.thm_spec()
    {
        self.thm.copy()
    }

    /// Content digest of the certified whole-program statement (`self.thm().stmt()`).
    pub open(pub) fn stmt(&self) -> (d: Digest)
        ensures d == self.thm().stmt()
    {
        self.thm().stmt()
    }

    /// Content digest of the supervised checker receipt for `self`.
    pub fn receipt_digest(&self) -> (d: Digest)
        ensures d == self.receipt_digest_spec()
    {
        self.receipt_digest.copy()
    }
}

// ---- `#[lang]` Tactic Parameter Kinds: `Hint`, `Term`, `Tac` ---

/// Classification of an elaborated `Hint` passed to a tactic at a `by` site.
pub enum HintKind {
    /// A `law` path (`G::assoc`), keyed by its declaration hash.
    Law(DeclHash),
    /// An applied law expression (`G::inv_l(a)`) already elaborated to a proof term.
    Applied(TermId),
    /// A local hypothesis or clause label (`h`, `ok`, `bounds`) bound to a `LocalCtx` free variable.
    Hyp(FVarId),
    /// An `open` function path (`Self::eq`) contributing its defining equation lemmas.
    FnEqs(DeclHash),
    /// An explicit `f::body` unfolding hint marking a body-dependent `law` unit.
    FnBody(DeclHash),
    /// A named `ensures` field projection (`f::ensures(x).len`).
    FieldProj {
        /// Base proof term of the named postcondition.
        base: TermId,
        /// Projected field/clause name.
        field: Name,
    },
}

impl Drop for HintKind {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            HintKind::FieldProj { base: _, field } => { let _ = field; }
            _ => {}
        }
    }
}

impl Clone for HintKind {
    effect E = Alloc;

    fn clone(&self) -> (c: HintKind) with Alloc
        ensures c.is_body_dependent() == self.is_body_dependent()
    {
        match self {
            HintKind::Law(h) => HintKind::Law(h.copy()),
            HintKind::Applied(t) => HintKind::Applied(t.copy()),
            HintKind::Hyp(fv) => HintKind::Hyp(fv.copy()),
            HintKind::FnEqs(h) => HintKind::FnEqs(h.copy()),
            HintKind::FnBody(h) => HintKind::FnBody(h.copy()),
            HintKind::FieldProj { base, field } => HintKind::FieldProj {
                base: base.copy(),
                field: field.clone(),
            },
        }
    }
}

impl HintKind {
    /// Whether this hint explicitly requests unfolding a closed callee body (`f::body`).
    pub open(pub) fn is_body_dependent(&self) -> (b: bool)
        ensures match self {
            HintKind::FnBody(_) => b,
            _ => !b,
        }
    {
        match self {
            HintKind::FnBody(_) => true,
            _ => false,
        }
    }
}

/// Elaborated proof hint parameter kind for `#[tactic] fn` (`#[lang("hint")]`).
///
/// The elaborator fills `Hint` parameters (and `&[Hint]`, `Vec<Hint>`, `Option<Hint>`, tuples)
/// directly from `by` site arguments without string-matching names.
#[lang("hint")]
pub struct Hint {
    kind: HintKind,
    proof_term: TermId,
    ty: TermId,
}

impl Drop for Hint {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let Hint { kind, proof_term: _, ty: _ } = self;
        let _ = kind;
    }
}

impl Clone for Hint {
    effect E = Alloc;

    fn clone(&self) -> (c: Hint) with Alloc
        ensures c.proof_term() == self.proof_term()
            && c.ty() == self.ty()
            && c.is_body_dependent() == self.is_body_dependent()
    {
        Hint {
            kind: self.kind.clone(),
            proof_term: self.proof_term.copy(),
            ty: self.ty.copy(),
        }
    }
}

impl Hint {
    /// Constructs an elaborated `Hint` pairing `kind`, kernel proof term `proof_term`, and type `ty`.
    pub fn new(kind: HintKind, proof_term: TermId, ty: TermId) -> (h: Hint)
        ensures h.proof_term_spec() == proof_term && h.ty_spec() == ty
    {
        Hint { kind, proof_term, ty }
    }

    /// Ghost projection of the syntactic provenance `HintKind` of this hint.
    pub ghost fn kind_spec(&self) -> HintKind {
        self.kind
    }

    /// Ghost projection of the kernel proof term handle in the goal's `TermArena`.
    pub ghost fn proof_term_spec(&self) -> TermId {
        self.proof_term
    }

    /// Ghost projection of the proposition / type term handle proved by `self.proof_term()`.
    pub ghost fn ty_spec(&self) -> TermId {
        self.ty
    }

    /// Borrows the syntactic provenance `HintKind` of this hint.
    pub fn kind(&self) -> (k: &HintKind)
        ensures *k == self.kind_spec()
    {
        &self.kind
    }

    /// Kernel proof term handle in the goal's `TermArena`.
    pub fn proof_term(&self) -> (t: TermId)
        ensures t == self.proof_term_spec()
    {
        self.proof_term.copy()
    }

    /// Proposition / type term handle proved by `self.proof_term()`.
    pub fn ty(&self) -> (t: TermId)
        ensures t == self.ty_spec()
    {
        self.ty.copy()
    }

    /// Whether this hint is an explicit `f::body` body-dependent unfolding hint.
    pub open(pub) fn is_body_dependent(&self) -> (b: bool)
        ensures b == self.kind().is_body_dependent()
    {
        self.kind().is_body_dependent()
    }
}

/// Elaborated kernel term parameter kind for `#[tactic] fn` (`#[lang("term")]`).
///
/// Elaborated from a specification expression in the goal's `LocalCtx` (for example `cases(e)` or
/// `induction(x, P)`).
#[lang("term")]
pub struct Term {
    id: TermId,
    ty: TermId,
}

impl Term {
    /// Constructs an elaborated `Term` handle pairing arena term `id` with its inferred type `ty`.
    pub fn new(id: TermId, ty: TermId) -> (t: Term)
        ensures t.id_spec() == id && t.ty_spec() == ty
    {
        Term { id, ty }
    }

    /// Ghost projection of the underlying `TermId`.
    pub ghost fn id_spec(self) -> TermId {
        self.id
    }

    /// Ghost projection of the inferred kernel type `TermId`.
    pub ghost fn ty_spec(self) -> TermId {
        self.ty
    }

    /// Underlying `TermId` in the worker's hash-consed `TermArena`.
    pub fn id(self) -> (id: TermId)
        ensures id == self.id_spec()
    {
        self.id.copy()
    }

    /// Inferred kernel type `TermId` of `self.id()` in the goal's `LocalCtx`.
    pub fn ty(self) -> (ty: TermId)
        ensures ty == self.ty_spec()
    {
        self.ty.copy()
    }
}

impl Copy for Term {
    fn copy(&self) -> (r: Term)
        ensures r == *self
    {
        Term {
            id: self.id.copy(),
            ty: self.ty.copy(),
        }
    }
}

impl Clone for Term {
    fn clone(&self) -> (c: Term)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for Term {
    open fn eq(&self, other: &Term) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.id.eq(&other.id) && self.ty.eq(&other.ty)
    }
    law eq_spec(a, b) by crush([Term::eq, TermId::eq_spec]);
}

/// Elaborated tactic-call value for combinators (`#[lang("tac")]`).
///
/// Represents a tactic's `DeclHash` together with its canonically encoded elaborated arguments and
/// optional per-branch `Steps` sub-budget cap. Combinators (`first`, `then`,
/// `repeat`, `all_goals`) invoke `t.run(g)` (implemented in `door/api.tl`) which dispatches via
/// `Tactics::run` into the worker driver's generated static `match`.
#[lang("tac")]
pub struct Tac {
    tactic_hash: DeclHash,
    args_digest: Digest,
    payload: Vec<u8>,
    step_sub_budget: Option<u64>,
}

impl Drop for Tac {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let Tac { tactic_hash: _, args_digest: _, payload, step_sub_budget: _ } = self;
        let _ = payload;
    }
}

impl Clone for Tac {
    effect E = Alloc;

    fn clone(&self) -> (c: Tac) with Alloc
        ensures c.tactic_hash() == self.tactic_hash()
            && c.args_digest() == self.args_digest()
            && c.step_sub_budget() == self.step_sub_budget()
    {
        Tac {
            tactic_hash: self.tactic_hash.copy(),
            args_digest: self.args_digest.copy(),
            payload: self.payload.clone(),
            step_sub_budget: self.step_sub_budget,
        }
    }
}

impl Eq for Tac {
    fn eq(&self, other: &Tac) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        let cap_eq = match (self.step_sub_budget, other.step_sub_budget) {
            (Option::Some(a), Option::Some(c)) => a == c,
            (Option::None, Option::None) => true,
            _ => false,
        };
        self.tactic_hash.eq(&other.tactic_hash)
            && self.args_digest.eq(&other.args_digest)
            && self.payload.eq(&other.payload)
            && cap_eq
    }
    law eq_spec(a, b) by crush([Tac::eq::ensures(&a, &b)]);
}

impl Tac {
    /// Constructs an elaborated `Tac` call descriptor from target `tactic_hash`, canonical argument
    /// digest `args_digest`, serialized argument `payload`, and optional per-branch `step_sub_budget`.
    pub fn new(
        tactic_hash: DeclHash,
        args_digest: Digest,
        payload: Vec<u8>,
        step_sub_budget: Option<u64>,
    ) -> (t: Tac)
        ensures t.tactic_hash_spec() == tactic_hash
            && t.args_digest_spec() == args_digest
            && t.payload_spec() == payload.view()
            && t.step_sub_budget_spec() == step_sub_budget
    {
        Tac {
            tactic_hash,
            args_digest,
            payload,
            step_sub_budget,
        }
    }

    /// Ghost projection of the target `#[tactic] fn`'s declaration hash.
    pub ghost fn tactic_hash_spec(&self) -> DeclHash {
        self.tactic_hash
    }

    /// Ghost projection of the canonical elaborated argument digest.
    pub ghost fn args_digest_spec(&self) -> Digest {
        self.args_digest
    }

    /// Ghost projection of the canonical serialized argument payload bytes.
    pub ghost fn payload_spec(&self) -> Seq<u8> {
        self.payload.view()
    }

    /// Ghost projection of the optional explicit per-branch `Steps` sub-budget cap.
    pub ghost fn step_sub_budget_spec(&self) -> Option<u64> {
        self.step_sub_budget
    }

    /// Declaration hash of the target `#[tactic] fn`.
    pub fn tactic_hash(&self) -> (h: DeclHash)
        ensures h == self.tactic_hash_spec()
    {
        self.tactic_hash.copy()
    }

    /// Canonical BLAKE3 digest of the elaborated argument list.
    pub fn args_digest(&self) -> (d: Digest)
        ensures d == self.args_digest_spec()
    {
        self.args_digest.copy()
    }

    /// Borrows the canonical serialized argument payload consumed by the worker dispatch handler.
    pub fn payload(&self) -> (bs: &[u8])
        ensures bs.view() == self.payload_spec()
    {
        self.payload.as_slice()
    }

    /// Optional explicit per-branch `Steps` sub-budget cap for `Tactics::run`.
    pub fn step_sub_budget(&self) -> (cap: Option<u64>)
        ensures cap == self.step_sub_budget_spec()
    {
        self.step_sub_budget
    }

    /// Returns a cloned `Tac` descriptor scoped to a tighter per-branch `Steps` sub-budget `cap`.
    pub fn with_sub_budget(&self, cap: u64) -> (t: Tac) with Alloc
        requires cap > 0u64
        ensures t.tactic_hash() == self.tactic_hash()
            && t.args_digest() == self.args_digest()
            && t.step_sub_budget() == Option::Some(cap)
    {
        let mut copy = self.clone();
        copy.step_sub_budget = Option::Some(cap);
        copy
    }

    /// Canonical BLAKE3 digest combining `tactic_hash` and `args_digest` (`TAG_TAC_CALL`), used
    /// in the deterministic failure cache key `(stmt, call_digest, budget)`.
    pub fn call_digest(&self) -> (d: Digest)
        ensures true
    {
        let mut h = Blake3Hasher::new();
        let tag: [u8; 1] = [TAG_TAC_CALL];
        h.update(tag.as_slice());
        h.update(self.tactic_hash.as_digest().as_bytes().as_slice());
        h.update(self.args_digest.as_bytes().as_slice());
        h.finalize()
    }
}

// ---- Structural & Soundness Laws on Door Types ------------------------------------------------------

/// Every `ObKind` string segment is non-empty and free of `#k` positional ordinals.
#[simp]
pub law ob_kind_str_no_ordinals(k: ObKind)
    ensures has_no_hash_ordinal(k.as_str().view())
    by crush([ObKind::as_str, has_no_hash_ordinal]);

/// `ObKind::is_post` identifies strictly `Ensures`, `Exits`, and `OkIf`.
#[simp]
pub law ob_kind_post_partition(k: ObKind)
    ensures k.is_post() <==> (k == ObKind::Ensures || k == ObKind::Exits || k == ObKind::OkIf)
    by crush([ObKind::is_post]);

/// A `Closed` declaration view is never unfoldable by tactics.
#[simp]
pub law closed_decl_view_not_unfoldable(d: &DeclView)
    requires d.visibility == ConstVisibility::Closed
    ensures !d.is_unfoldable()
    by crush([DeclView::is_unfoldable]);

/// `TacFail::Budget` is always recognized as a deterministic, cacheable budget failure.
#[simp]
pub law tac_fail_budget_is_deterministic()
    ensures TacFail::Budget.is_budget() && TacFail::Budget.is_cacheable()
    by crush([TacFail::is_budget, TacFail::is_cacheable]);

/// `Cert::stmt()` always equals `Cert::thm().stmt()`.
#[simp]
pub law cert_stmt_matches_thm(c: &Cert)
    ensures c.stmt() == c.thm().stmt()
    by crush([Cert::stmt]);

/// `ProgCert::stmt()` always equals `ProgCert::thm().stmt()`.
#[simp]
pub law prog_cert_stmt_matches_thm(p: &ProgCert)
    ensures p.stmt() == p.thm().stmt()
    by crush([ProgCert::stmt]);
