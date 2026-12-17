//! Shared goal and hypothesis atom reifier into `Radix` atom tables (`tactics/reify.tl`).
//!
//! Provides deterministic, step-budgeted reification shared across the reflective decision
//! procedures (`lia`, `cc`, `bv`, `ring`) and structural automation (`split`, `cases`, `crush`)
//! wholly outside the TCB via `door`'s API:
//! - Deduplicates opaque subterms into a dense `AtomTable` (`0..atoms.len()`) and converts it to
//!   an `ir::dialect::Radix` table under the kernel data rules.
//! - Normalizes fixed-width machine-word comparisons (`< <= > >= ==` on `u8..u64`, `usize`,
//!   `i8..i64`, `isize`) into `Int` linear arithmetic while recording `WordBoundFact` entries
//!   (`M::MIN <= x && x <= M::MAX` via `std::spec::arith::IntBounds::bounds_valid`)
//! so `lia` and `crush` close mixed machine-word/`Int` goals without hiding bit-vector
//!   structure from `bv`.
//! - Reifies uninterpreted function symbols (`OpSymTable`) for `CcProblem`, fixed-width word
//!   expressions for `BvProblem`, and commutative-(semi)ring polynomials with additive `pow`
//!   exponents for `RingProblem`.

use crate::reflect::bv_check::{BvNode, BvProblem};
use crate::reflect::cc_check::{CcEq, CcNode, CcProblem};
use crate::reflect::lia_check::{LiaNode, LiaProblem};
use crate::reflect::ring_check::{ExpNode, RingDomain, RingEq, RingNode, RingProblem};
use door::{FVarId, Goal, Hint, KernelView, Name, Prover, TacFail, TermId};
use ir::dialect::{Radix, W};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Int, Nat};
use lang::int::{i8, i16, i32, i64, isize, u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::{Steps, Trace};
use tactics_api::attrs::simp;
use term::merkle::hash_name;

// ---- Reification Bounds & Deterministic Trace Tags --------------------------------------------------

/// Maximum DAG nodes emitted by one reification pass before returning `TacFail::Budget`.
pub const MAX_REIFY_NODES: usize = 65_536usize;

/// Maximum distinct opaque atoms interned in one `AtomTable`.
pub const MAX_REIFY_ATOMS: usize = 4_096usize;

/// Maximum local hypotheses scanned during one reification pass.
pub const MAX_REIFY_HYPS: usize = 4_096usize;

/// Maximum recursive expression nesting height accepted by the term reifier.
pub const MAX_REIFY_NESTING: u32 = 512u32;

/// Deterministic `Trace::emit` tag for reification events.
pub const TRACE_REIFY_TAG: u32 = 0x5245_4946u32;

// ---- Machine-Word Classification --------------------------------------------------------------------

/// Classification of the ten fixed-width machine integer types normalized during `lia` reification
/// (`std/spec/arith.tl::IntBounds`).
pub enum WordKind {
    /// Unsigned 8-bit integer (`0..=255`).
    U8,
    /// Unsigned 16-bit integer (`0..=65535`).
    U16,
    /// Unsigned 32-bit integer (`0..=4294967295`).
    U32,
    /// Unsigned 64-bit integer (`0..=u64::MAX`).
    U64,
    /// Pointer-sized unsigned integer (`64`-bit on supported targets).
    Usize,
    /// Signed 8-bit two's-complement integer (`-128..=127`).
    I8,
    /// Signed 16-bit two's-complement integer (`-32768..=32767`).
    I16,
    /// Signed 32-bit two's-complement integer (`i32::MIN..=i32::MAX`).
    I32,
    /// Signed 64-bit two's-complement integer (`i64::MIN..=i64::MAX`).
    I64,
    /// Pointer-sized signed integer (`64`-bit on supported targets).
    Isize,
}

impl WordKind {
    /// Canonical single-byte discriminant (`0..=9`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 9u8
    {
        match self {
            WordKind::U8 => 0u8,
            WordKind::U16 => 1u8,
            WordKind::U32 => 2u8,
            WordKind::U64 => 3u8,
            WordKind::Usize => 4u8,
            WordKind::I8 => 5u8,
            WordKind::I16 => 6u8,
            WordKind::I32 => 7u8,
            WordKind::I64 => 8u8,
            WordKind::Isize => 9u8,
        }
    }

    /// Corresponding fixed bit width `W` (`W8`, `W16`, `W32`, or `W64`).
    pub open(pub) fn bit_width(self) -> (w: W)
        ensures true
    {
        match self {
            WordKind::U8 | WordKind::I8 => W::W8,
            WordKind::U16 | WordKind::I16 => W::W16,
            WordKind::U32 | WordKind::I32 => W::W32,
            WordKind::U64 | WordKind::Usize | WordKind::I64 | WordKind::Isize => W::W64,
        }
    }

    /// Whether `self` is a signed two's-complement machine integer type.
    pub open(pub) fn is_signed(self) -> (signed: bool)
        ensures true
    {
        match self {
            WordKind::U8 | WordKind::U16 | WordKind::U32 | WordKind::U64 | WordKind::Usize => false,
            WordKind::I8 | WordKind::I16 | WordKind::I32 | WordKind::I64 | WordKind::Isize => true,
        }
    }

    /// Exact mathematical lower bound of `self` (`std::spec::arith::IntBounds::min_int`).
    pub open(pub) ghost fn min_int(self) -> Int {
        match self {
            WordKind::U8 | WordKind::U16 | WordKind::U32 | WordKind::U64 | WordKind::Usize => 0,
            WordKind::I8 => i8::MIN as Int,
            WordKind::I16 => i16::MIN as Int,
            WordKind::I32 => i32::MIN as Int,
            WordKind::I64 => i64::MIN as Int,
            WordKind::Isize => isize::MIN as Int,
        }
    }

    /// Exact mathematical upper bound of `self` (`std::spec::arith::IntBounds::max_int`).
    pub open(pub) ghost fn max_int(self) -> Int {
        match self {
            WordKind::U8 => u8::MAX as Int,
            WordKind::U16 => u16::MAX as Int,
            WordKind::U32 => u32::MAX as Int,
            WordKind::U64 => u64::MAX as Int,
            WordKind::Usize => usize::MAX as Int,
            WordKind::I8 => i8::MAX as Int,
            WordKind::I16 => i16::MAX as Int,
            WordKind::I32 => i32::MAX as Int,
            WordKind::I64 => i64::MAX as Int,
            WordKind::Isize => isize::MAX as Int,
        }
    }

    /// Inclusive lower bound as `i64` (every machine word lower bound fits in `i64`).
    pub open(pub) fn min_i64(self) -> (lo: i64)
        ensures (lo as Int) == self.min_int()
    {
        match self {
            WordKind::U8 | WordKind::U16 | WordKind::U32 | WordKind::U64 | WordKind::Usize => 0i64,
            WordKind::I8 => i8::MIN as i64,
            WordKind::I16 => i16::MIN as i64,
            WordKind::I32 => i32::MIN as i64,
            WordKind::I64 => i64::MIN,
            WordKind::Isize => isize::MIN as i64,
        }
    }

    /// Inclusive upper bound as `Option<i64>` (`Option::None` for `u64`/`usize`, whose `MAX` exceeds
    /// `i64::MAX` and is represented via a pair of scaled `LiaNode` terms or an opaque upper bound).
    pub open(pub) fn max_i64(self) -> (hi: Option<i64>)
        ensures match hi {
            Option::Some(v) => (v as Int) == self.max_int(),
            Option::None => self == WordKind::U64 || self == WordKind::Usize,
        }
    {
        match self {
            WordKind::U8 => Option::Some(u8::MAX as i64),
            WordKind::U16 => Option::Some(u16::MAX as i64),
            WordKind::U32 => Option::Some(u32::MAX as i64),
            WordKind::U64 | WordKind::Usize => Option::None,
            WordKind::I8 => Option::Some(i8::MAX as i64),
            WordKind::I16 => Option::Some(i16::MAX as i64),
            WordKind::I32 => Option::Some(i32::MAX as i64),
            WordKind::I64 => Option::Some(i64::MAX),
            WordKind::Isize => Option::Some(isize::MAX as i64),
        }
    }
}

impl Copy for WordKind {
    open(pub) fn copy(&self) -> (r: WordKind)
        ensures r == *self
    {
        match self {
            WordKind::U8 => WordKind::U8,
            WordKind::U16 => WordKind::U16,
            WordKind::U32 => WordKind::U32,
            WordKind::U64 => WordKind::U64,
            WordKind::Usize => WordKind::Usize,
            WordKind::I8 => WordKind::I8,
            WordKind::I16 => WordKind::I16,
            WordKind::I32 => WordKind::I32,
            WordKind::I64 => WordKind::I64,
            WordKind::Isize => WordKind::Isize,
        }
    }
}

impl Clone for WordKind {
    open(pub) fn clone(&self) -> (c: WordKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for WordKind {
    open(pub) fn eq(&self, other: &WordKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([WordKind::eq, WordKind::tag]);
}

/// Machine-word range fact attached to a reified `Int` atom (`M::MIN <= atom && atom <= M::MAX`)
/// so `lia` can inject `std::spec::arith::IntBounds::bounds_valid` proofs during reflection.
pub struct WordBoundFact {
    /// Atom index inside `AtomTable` (`0 <= atom_idx < atoms.len()`).
    pub atom_idx: u32,
    /// Original kernel term of machine integer type `kind`.
    pub term: TermId,
    /// Fixed-width integer type providing the lower and upper bounds.
    pub kind: WordKind,
}

impl Copy for WordBoundFact {
    open(pub) fn copy(&self) -> (r: WordBoundFact)
        ensures r == *self
    {
        WordBoundFact {
            atom_idx: self.atom_idx,
            term: self.term.copy(),
            kind: self.kind.copy(),
        }
    }
}

impl Clone for WordBoundFact {
    open(pub) fn clone(&self) -> (c: WordBoundFact)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for WordBoundFact {
    open(pub) fn eq(&self, other: &WordBoundFact) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.atom_idx == other.atom_idx
            && self.term.eq(&other.term)
            && self.kind.eq(&other.kind)
    }
    law eq_spec(a, b) by crush([WordBoundFact::eq, TermId::eq_spec, WordKind::eq_spec]);
}

// ---- Shared Opaque Atom & Uninterpreted-Symbol Tables -----------------------------------------------

/// Deterministic deduplicating table mapping opaque kernel `TermId`s to dense `u32` atom IDs
/// (`0 .. atoms.len()`), convertible to a `Radix<TermId>` literal table under the kernel data rules.
pub struct AtomTable {
    atoms: Vec<TermId>,
    index: HashMap<TermId, u32>,
    word_bounds: Vec<WordBoundFact>,
}

impl Drop for AtomTable {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let AtomTable { atoms, index, word_bounds } = self;
        let _ = (atoms, index, word_bounds);
    }
}

impl View for AtomTable {
    ghost type V = Seq<TermId>;

    ghost fn view(&self) -> Seq<TermId> {
        self.atoms.view()
    }
}

impl AtomTable {
    /// Creates an empty `AtomTable` without allocating.
    pub fn new() -> (t: AtomTable)
        ensures t.len() == 0usize && t.is_empty() && t.word_bounds().len() == 0usize
    {
        AtomTable {
            atoms: Vec::new(),
            index: HashMap::new(),
            word_bounds: Vec::new(),
        }
    }

    /// Number of distinct opaque atoms interned so far.
    pub fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.view().len()
    {
        self.atoms.len()
    }

    /// Whether `self` currently contains zero interned atoms.
    pub open(pub) fn is_empty(&self) -> (empty: bool)
        ensures empty <==> (self.len() == 0usize)
    {
        self.len() == 0usize
    }

    /// Looks up the dense `u32` atom ID of `term` if already interned.
    pub fn get(&self, term: TermId) -> (id: Option<u32>)
        ensures match id {
            Option::Some(idx) => (idx as usize) < self.len(),
            Option::None => true,
        }
    {
        match self.index.get(&term) {
            Option::Some(idx) => Option::Some(*idx),
            Option::None => Option::None,
        }
    }

    /// Interns opaque subterm `term` in deterministic encounter order, charging `Steps::tick(1)`
    /// and enforcing `MAX_REIFY_ATOMS`.
    pub fn intern(&mut self, term: TermId) -> (r: Result<u32, TacFail>) with Steps + Alloc
        ensures match r {
            Result::Ok(idx) => (idx as usize) < self.len() && self.len() <= MAX_REIFY_ATOMS,
            Result::Err(_) => self.len() == old(self).len(),
        }
    {
        Steps::tick(1u64);
        match self.index.get(&term) {
            Option::Some(existing) => Result::Ok(*existing),
            Option::None => {
                if self.atoms.len() >= MAX_REIFY_ATOMS {
                    return Result::Err(TacFail::Budget);
                }
                let next_idx = u32::narrow(self.atoms.len());
                self.atoms.push(term.copy());
                let _ = self.index.insert(term, next_idx);
                Result::Ok(next_idx)
            }
        }
    }

    /// Interns a machine-word term `term` of type `kind`, recording its `WordBoundFact`
    /// (`M::MIN <= x && x <= M::MAX`) on first encounter.
    pub fn intern_word(
        &mut self,
        term: TermId,
        kind: WordKind,
    ) -> (r: Result<u32, TacFail>) with Steps + Alloc
        ensures match r {
            Result::Ok(idx) => (idx as usize) < self.len() && self.len() <= MAX_REIFY_ATOMS,
            Result::Err(_) => self.len() == old(self).len(),
        }
    {
        let already = self.index.contains_key(&term);
        let idx = self.intern(term.copy())?;
        if !already {
            self.word_bounds.push(WordBoundFact {
                atom_idx: idx,
                term,
                kind,
            });
        }
        Result::Ok(idx)
    }

    /// Borrows all interned opaque atom `TermId`s in dense index order.
    pub fn as_slice(&self) -> (s: &[TermId])
        ensures s.view() == self.view()
    {
        self.atoms.as_slice()
    }

    /// Borrows all recorded machine-word bound facts for atoms in `self`.
    pub fn word_bounds(&self) -> (bs: &[WordBoundFact])
        ensures true
    {
        self.word_bounds.as_slice()
    }

    /// Consumes `self` and packs its opaque atoms into a dense `ir::dialect::Radix<TermId>` table.
    pub fn into_radix(self) -> (r: Radix<TermId>) with Alloc
        ensures r.view() == self.view()
    {
        let AtomTable { atoms, index, word_bounds } = self;
        let _ = (index, word_bounds);
        Radix::from_vec(atoms)
    }

    /// Consumes `self` and returns `(atoms_vec, word_bounds_vec)` for `door::reflect::close`.
    pub fn into_parts(self) -> (parts: (Vec<TermId>, Vec<WordBoundFact>)) with Alloc
        ensures parts.0.view() == self.view()
    {
        let AtomTable { atoms, index, word_bounds } = self;
        let _ = index;
        (atoms, word_bounds)
    }
}

/// Deterministic interning table mapping uninterpreted function head `TermId`s to compact `u32`
/// operator indices for `CcProblem` (`ops1`, `ops2`, `ops3`).
pub struct OpSymTable {
    syms: Vec<TermId>,
    index: HashMap<TermId, u32>,
}

impl Drop for OpSymTable {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let OpSymTable { syms, index } = self;
        let _ = (syms, index);
    }
}

impl View for OpSymTable {
    ghost type V = Seq<TermId>;

    ghost fn view(&self) -> Seq<TermId> {
        self.syms.view()
    }
}

impl OpSymTable {
    /// Creates an empty `OpSymTable` without allocating.
    pub fn new() -> (t: OpSymTable)
        ensures t.len() == 0usize
    {
        OpSymTable {
            syms: Vec::new(),
            index: HashMap::new(),
        }
    }

    /// Number of distinct uninterpreted function symbols interned in `self`.
    pub fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.view().len()
    {
        self.syms.len()
    }

    /// Interns function head `head` in deterministic encounter order, charging `Steps::tick(1)`.
    pub fn intern(&mut self, head: TermId) -> (r: Result<u32, TacFail>) with Steps + Alloc
        ensures match r {
            Result::Ok(idx) => (idx as usize) < self.len() && self.len() <= MAX_REIFY_ATOMS,
            Result::Err(_) => self.len() == old(self).len(),
        }
    {
        Steps::tick(1u64);
        match self.index.get(&head) {
            Option::Some(existing) => Result::Ok(*existing),
            Option::None => {
                if self.syms.len() >= MAX_REIFY_ATOMS {
                    return Result::Err(TacFail::Budget);
                }
                let next_idx = u32::narrow(self.syms.len());
                self.syms.push(head.copy());
                let _ = self.index.insert(head, next_idx);
                Result::Ok(next_idx)
            }
        }
    }

    /// Consumes `self` and returns the ordered `Vec<TermId>` of interned operator heads.
    pub fn into_vec(self) -> (v: Vec<TermId>) with Alloc
        ensures v.len() == self.len()
    {
        let OpSymTable { syms, index } = self;
        let _ = index;
        syms
    }
}

// ---- Reified Problem Bundles for Reflective Decision Procedures -------------------------------------

/// Complete reified linear integer arithmetic problem produced by `reify_lia`.
///
/// Bundles `prob: LiaProblem` (ready for `reflect::close::<Lia>`) together with the opaque `Int`
/// atom terms, used local hypothesis `FVarId`s, injected machine-word bound facts, and the
/// hypothesis node indices corresponding to each extracted row.
pub struct ReifiedLia {
    /// Reified topological DAG problem consumed by `tactics::reflect::lia_check::Lia`.
    pub prob: LiaProblem,
    /// Opaque `Int` atom kernel terms indexed by `LiaNode::Atom(a)`.
    pub atoms: Vec<TermId>,
    /// Local hypothesis `FVarId`s whose propositions were reified into `prob.hyps`.
    pub hyps: Vec<FVarId>,
    /// machine-word range bounds (`M::MIN <= x && x <= M::MAX`) injected for word-typed atoms.
    pub word_bounds: Vec<WordBoundFact>,
    /// Topological node indices of each top-level hypothesis conjunct in DFS order.
    pub hyp_node_ids: Vec<u32>,
}

impl Drop for ReifiedLia {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ReifiedLia { prob, atoms, hyps, word_bounds, hyp_node_ids } = self;
        let _ = (prob, atoms, hyps, word_bounds, hyp_node_ids);
    }
}

/// Complete reified congruence-closure problem produced by `reify_cc`.
pub struct ReifiedCc {
    /// Reified term DAG and equality hypotheses consumed by `tactics::reflect::cc_check::Cc`.
    pub prob: CcProblem,
    /// Opaque carrier atom kernel terms indexed by `CcNode::Atom(a)`.
    pub atoms: Vec<TermId>,
    /// Unary uninterpreted function heads indexed by `CcNode::App1(fn_id, _)`.
    pub ops1: Vec<TermId>,
    /// Binary uninterpreted function heads indexed by `CcNode::App2(fn_id, _, _)`.
    pub ops2: Vec<TermId>,
    /// Ternary uninterpreted function heads indexed by `CcNode::App3(fn_id, _, _, _)`.
    pub ops3: Vec<TermId>,
    /// Local hypothesis `FVarId`s backing `prob.hyps`.
    pub hyps: Vec<FVarId>,
}

impl Drop for ReifiedCc {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ReifiedCc { prob, atoms, ops1, ops2, ops3, hyps } = self;
        let _ = (prob, atoms, ops1, ops2, ops3, hyps);
    }
}

/// Complete reified fixed-width bit-vector problem produced by `reify_bv`.
pub struct ReifiedBv {
    /// Reified bit-vector DAG problem consumed by `tactics::reflect::bv_check::Bv`.
    pub prob: BvProblem,
    /// Opaque bit-vector atom kernel terms indexed by `BvNode::Atom(a, _)`.
    pub atoms: Vec<TermId>,
    /// Declared width `W` of each atom in `atoms` (`atom_widths.len() == atoms.len()`).
    pub atom_widths: Vec<W>,
    /// Local hypothesis `FVarId`s backing `prob.hyps`.
    pub hyps: Vec<FVarId>,
}

impl Drop for ReifiedBv {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ReifiedBv { prob, atoms, atom_widths, hyps } = self;
        let _ = (prob, atoms, atom_widths, hyps);
    }
}

/// Complete reified commutative-(semi)ring identity problem produced by `reify_ring`.
pub struct ReifiedRing {
    /// Reified polynomial DAG problem consumed by `tactics::reflect::ring_check::Ring`.
    pub prob: RingProblem,
    /// Opaque carrier (`Nat` or `Int`) atoms indexed by `RingNode::Atom(a)`.
    pub atoms: Vec<TermId>,
    /// Opaque additive `Nat` exponent atoms indexed by `ExpNode::Var(v)`.
    pub exp_atoms: Vec<TermId>,
    /// Local hypothesis `FVarId`s backing `prob.hyps`.
    pub hyps: Vec<FVarId>,
}

impl Drop for ReifiedRing {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ReifiedRing { prob, atoms, exp_atoms, hyps } = self;
        let _ = (prob, atoms, exp_atoms, hyps);
    }
}

// ---- Internal Kernel-Constant Lookup & Node-Push Helpers --------------------------------------------

/// Looks up the defining `TermId` of a 1-component Lean 4 kernel primitive constant (`UInt64`,
/// `Bool`, `Nat`, `Int`, ..) through `KernelView::decl` using its structured `Name` Merkle digest.
fn lookup_prim_const_val(seg: &str) -> (r: Option<TermId>) with Prover
    ensures true
{
    Steps::tick(1u64);
    let d = hash_name(&Name::str1(seg));
    match KernelView::decl(d) {
        Option::Some(dv) => dv.val,
        Option::None => Option::None,
    }
}

/// Looks up the defining `TermId` of a 2-component Lean 4 kernel constant (`Bool.true`, `Bool.false`,
/// `Eq.refl`, ..) through `KernelView::decl` using its structured `Name` Merkle digest.
fn lookup_prim_const_val2(a: &str, b: &str) -> (r: Option<TermId>) with Prover
    ensures true
{
    Steps::tick(1u64);
    let d = hash_name(&Name::str2(a, b));
    match KernelView::decl(d) {
        Option::Some(dv) => dv.val,
        Option::None => Option::None,
    }
}

/// Checks whether WHNF-normalized type `norm_ty` matches a 1-component kernel primitive constant.
fn matches_prim_type(norm_ty: TermId, seg: &str) -> (matched: bool) with Prover
    ensures true
{
    match lookup_prim_const_val(seg) {
        Option::Some(v) => KernelView::is_def_eq(norm_ty, v),
        Option::None => false,
    }
}

/// Appends one `LiaNode` to `nodes`, enforcing `MAX_REIFY_NODES`.
fn push_lia_node(nodes: &mut Vec<LiaNode>, node: LiaNode) -> (r: Result<u32, TacFail>)
    with Steps + Alloc
    ensures match r {
        Result::Ok(idx) => (idx as usize) < nodes.len() && nodes.len() <= MAX_REIFY_NODES,
        Result::Err(_) => nodes.len() == old(nodes).len(),
    }
{
    Steps::tick(1u64);
    if nodes.len() >= MAX_REIFY_NODES {
        return Result::Err(TacFail::Budget);
    }
    let idx = u32::narrow(nodes.len());
    nodes.push(node);
    Result::Ok(idx)
}

/// Appends one `CcNode` to `nodes`, enforcing `MAX_REIFY_NODES`.
fn push_cc_node(nodes: &mut Vec<CcNode>, node: CcNode) -> (r: Result<u32, TacFail>)
    with Steps + Alloc
    ensures match r {
        Result::Ok(idx) => (idx as usize) < nodes.len() && nodes.len() <= MAX_REIFY_NODES,
        Result::Err(_) => nodes.len() == old(nodes).len(),
    }
{
    Steps::tick(1u64);
    if nodes.len() >= MAX_REIFY_NODES {
        return Result::Err(TacFail::Budget);
    }
    let idx = u32::narrow(nodes.len());
    nodes.push(node);
    Result::Ok(idx)
}

/// Appends one `BvNode` to `nodes`, enforcing `MAX_REIFY_NODES`.
fn push_bv_node(nodes: &mut Vec<BvNode>, node: BvNode) -> (r: Result<u32, TacFail>)
    with Steps + Alloc
    ensures match r {
        Result::Ok(idx) => (idx as usize) < nodes.len() && nodes.len() <= MAX_REIFY_NODES,
        Result::Err(_) => nodes.len() == old(nodes).len(),
    }
{
    Steps::tick(1u64);
    if nodes.len() >= MAX_REIFY_NODES {
        return Result::Err(TacFail::Budget);
    }
    let idx = u32::narrow(nodes.len());
    nodes.push(node);
    Result::Ok(idx)
}

/// Appends one `RingNode` to `nodes`, enforcing `MAX_REIFY_NODES`.
fn push_ring_node(nodes: &mut Vec<RingNode>, node: RingNode) -> (r: Result<u32, TacFail>)
    with Steps + Alloc
    ensures match r {
        Result::Ok(idx) => (idx as usize) < nodes.len() && nodes.len() <= MAX_REIFY_NODES,
        Result::Err(_) => nodes.len() == old(nodes).len(),
    }
{
    Steps::tick(1u64);
    if nodes.len() >= MAX_REIFY_NODES {
        return Result::Err(TacFail::Budget);
    }
    let idx = u32::narrow(nodes.len());
    nodes.push(node);
    Result::Ok(idx)
}

/// Interns a fixed-width bit-vector atom while keeping `atom_widths.len() == atom_table.len()`.
fn intern_bv_atom(
    atom_table: &mut AtomTable,
    atom_widths: &mut Vec<W>,
    term: TermId,
    width: W,
) -> (r: Result<u32, TacFail>) with Steps + Alloc
    requires atom_widths.len() == atom_table.len()
    ensures atom_widths.len() == atom_table.len()
    ensures match r {
        Result::Ok(idx) => (idx as usize) < atom_table.len() && atom_table.len() <= MAX_REIFY_ATOMS,
        Result::Err(_) => atom_table.len() == old(atom_table).len(),
    }
{
    match atom_table.get(term.copy()) {
        Option::Some(existing) => Result::Ok(existing),
        Option::None => {
            let idx = atom_table.intern(term)?;
            atom_widths.push(width);
            Result::Ok(idx)
        }
    }
}

// ---- Public Reification Entry Points (`with Prover`) ------------------------------------------------

/// Classifies a kernel type `ty` (after `KernelView::whnf`) as one of the ten fixed-width machine
/// integer types (`WordKind`), returning `Option::None` for non-word types.
pub fn classify_word_type(ty: TermId) -> (r: Result<Option<WordKind>, TacFail>) with Prover
    ensures true
{
    Steps::tick(1u64);
    let norm = KernelView::whnf(ty);
    if matches_prim_type(norm.copy(), "UInt8") {
        return Result::Ok(Option::Some(WordKind::U8));
    }
    if matches_prim_type(norm.copy(), "UInt16") {
        return Result::Ok(Option::Some(WordKind::U16));
    }
    if matches_prim_type(norm.copy(), "UInt32") {
        return Result::Ok(Option::Some(WordKind::U32));
    }
    if matches_prim_type(norm.copy(), "UInt64") {
        return Result::Ok(Option::Some(WordKind::U64));
    }
    if matches_prim_type(norm.copy(), "USize") {
        return Result::Ok(Option::Some(WordKind::Usize));
    }
    if matches_prim_type(norm.copy(), "Int8") {
        return Result::Ok(Option::Some(WordKind::I8));
    }
    if matches_prim_type(norm.copy(), "Int16") {
        return Result::Ok(Option::Some(WordKind::I16));
    }
    if matches_prim_type(norm.copy(), "Int32") {
        return Result::Ok(Option::Some(WordKind::I32));
    }
    if matches_prim_type(norm.copy(), "Int64") {
        return Result::Ok(Option::Some(WordKind::I64));
    }
    if matches_prim_type(norm, "ISize") {
        return Result::Ok(Option::Some(WordKind::Isize));
    }
    Result::Ok(Option::None)
}

/// Decomposes `g.target()` (after `KernelView::whnf`) as a kernel equality `lhs == rhs` of type
/// `ty`, returning `Option::Some((ty, lhs, rhs))` or `Option::None` if the goal is not an equality.
pub fn decompose_goal_eq(
    g: &Goal,
) -> (r: Result<Option<(TermId, TermId, TermId)>, TacFail>) with Prover
    ensures true
{
    Steps::tick(1u64);
    let norm = KernelView::whnf(g.target());
    match KernelView::infer(norm.copy()) {
        Result::Err(kerr) => {
            if kerr.is_budget() {
                return Result::Err(TacFail::Budget);
            }
            return Result::Err(TacFail::Kernel(kerr));
        }
        Result::Ok(target_ty) => {
            if matches_prim_type(norm.copy(), "True") || matches_prim_type(norm.copy(), "False") {
                return Result::Ok(Option::None);
            }
            // Closed boolean expressions that evaluate to `Bool.true` / `Bool.false` expose their
            // canonical equality against `Bool.true` when `Bool.true` is available in `KernelView`.
            if let Option::Some(eval_res) = KernelView::eval_bool(norm.copy()) {
                if let Option::Some(true_term) = lookup_prim_const_val2("Bool", "true") {
                    if eval_res && KernelView::is_def_eq(norm.copy(), true_term.copy()) {
                        return Result::Ok(Option::Some((target_ty, norm, true_term)));
                    }
                }
            }
            // Check local `let`-bindings witnessing an equality directly for `norm`.
            let hyps = g.hyps();
            let scan_limit = if hyps.len() < MAX_REIFY_HYPS { hyps.len() } else { MAX_REIFY_HYPS };
            let mut i: usize = 0usize;
            while i < scan_limit
                invariant i <= scan_limit
                decreases scan_limit - i
            {
                Steps::tick(1u64);
                let decl = &hyps[i];
                if let Option::Some(val) = decl.val {
                    if KernelView::is_def_eq(decl.ty.copy(), norm.copy()) {
                        let lhs = TermId::from_raw(decl.fvar.index());
                        return Result::Ok(Option::Some((target_ty, lhs, KernelView::whnf(val))));
                    }
                }
                i += 1usize;
            }
            Result::Ok(Option::None)
        }
    }
}

/// Collects up to `max_atoms` decidable `bool` atom terms occurring in `g.target()` (for example
/// `if cond { .. } else { .. }` conditions and boolean connectives) in deterministic pre-order,
/// shared by `split` and `crush`.
pub fn collect_bool_atoms(
    g: &Goal,
    max_atoms: usize,
) -> (r: Result<Vec<TermId>, TacFail>) with Prover
    ensures match r {
        Result::Ok(xs) => xs.len() <= max_atoms,
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    if max_atoms == 0usize {
        return Result::Ok(Vec::new());
    }
    let target = KernelView::whnf(g.target());
    let bool_ty_opt = lookup_prim_const_val("Bool");
    let mut seen = AtomTable::new();
    let mut out: Vec<TermId> = Vec::new();

    // Check unreduced `Bool`-typed local bindings and hypotheses in deterministic order.
    let hyps = g.hyps();
    let scan_limit = if hyps.len() < MAX_REIFY_HYPS { hyps.len() } else { MAX_REIFY_HYPS };
    let mut i: usize = 0usize;
    while i < scan_limit && out.len() < max_atoms
        invariant i <= scan_limit
        invariant out.len() <= max_atoms
        decreases scan_limit - i
    {
        Steps::tick(1u64);
        let decl = &hyps[i];
        let norm_decl_ty = KernelView::whnf(decl.ty.copy());
        let is_bool_decl = match bool_ty_opt {
            Option::Some(bt) => KernelView::is_def_eq(norm_decl_ty, bt),
            Option::None => false,
        };
        if is_bool_decl {
            let cand_term = match decl.val {
                Option::Some(v) => KernelView::whnf(v),
                Option::None => TermId::from_raw(decl.fvar.index()),
            };
            if KernelView::eval_bool(cand_term.copy()).is_none()
                && seen.get(cand_term.copy()).is_none()
            {
                let _ = seen.intern(cand_term.copy())?;
                out.push(cand_term);
            }
        }
        i += 1usize;
    }

    // Also include `target` itself if it is an unreduced `Bool` atom and capacity permits.
    if out.len() < max_atoms && KernelView::eval_bool(target.copy()).is_none() {
        let target_is_bool = match (KernelView::infer(target.copy()), bool_ty_opt) {
            (Result::Ok(t_ty), Option::Some(bt)) => {
                KernelView::is_def_eq(KernelView::whnf(t_ty), bt)
            }
            _ => false,
        };
        if target_is_bool && seen.get(target.copy()).is_none() {
            let _ = seen.intern(target.copy())?;
            out.push(target);
        }
    }

    Result::Ok(out)
}

/// Reifies `g` (and any linear hypotheses from `g.hyps()` and `hints`) into a `ReifiedLia` problem
/// for `tactics::lia` and `tactics::farkas`.
///
/// Machine-word comparisons (`< <= > >= ==` on `u8..u64`, `usize`, `i8..i64`, `isize`) are
/// normalized to `Int` inequalities via `std::spec::arith` bridge laws and every machine-word
/// atom receives its `WordBoundFact` (`M::MIN <= x && x <= M::MAX`) in `word_bounds`.
pub fn reify_lia(g: &Goal, hints: &[Hint]) -> (r: Result<ReifiedLia, TacFail>) with Prover
    ensures match r {
        Result::Ok(res) => res.atoms.len() <= MAX_REIFY_ATOMS
            && (res.prob.atoms as usize) == res.atoms.len(),
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    Trace::emit(TRACE_REIFY_TAG, 1u64);
    let mut atom_table = AtomTable::new();
    let mut nodes: Vec<LiaNode> = Vec::new();
    let tt_node = push_lia_node(&mut nodes, LiaNode::Tt)?;
    let mut hyps_root: u32 = tt_node;
    let mut used_hyps: Vec<FVarId> = Vec::new();
    let mut hyp_node_ids: Vec<u32> = Vec::new();
    let mut has_contradiction: bool = false;

    let hyps = g.hyps();
    let hyp_limit = if hyps.len() < MAX_REIFY_HYPS { hyps.len() } else { MAX_REIFY_HYPS };
    let mut i: usize = 0usize;
    while i < hyp_limit
        invariant i <= hyp_limit
        invariant atom_table.len() <= MAX_REIFY_ATOMS
        decreases hyp_limit - i
    {
        Steps::tick(1u64);
        let decl = &hyps[i];
        let norm_ty = KernelView::whnf(decl.ty.copy());
        if let Option::Some(wk) = classify_word_type(norm_ty.copy())? {
            let term = TermId::from_raw(decl.fvar.index());
            let atom_idx = atom_table.intern_word(term, wk.copy())?;
            let atom_node = push_lia_node(&mut nodes, LiaNode::Atom(atom_idx))?;
            let lo_lit = push_lia_node(&mut nodes, LiaNode::Lit(wk.copy().min_i64()))?;
            let lo_le = push_lia_node(&mut nodes, LiaNode::Le(lo_lit, atom_node))?;
            hyps_root = push_lia_node(&mut nodes, LiaNode::And(hyps_root, lo_le))?;
            hyp_node_ids.push(lo_le);
            if let Option::Some(hi_val) = wk.max_i64() {
                let hi_lit = push_lia_node(&mut nodes, LiaNode::Lit(hi_val))?;
                let hi_le = push_lia_node(&mut nodes, LiaNode::Le(atom_node, hi_lit))?;
                hyps_root = push_lia_node(&mut nodes, LiaNode::And(hyps_root, hi_le))?;
                hyp_node_ids.push(hi_le);
            }
            used_hyps.push(decl.fvar.copy());
        } else if KernelView::eval_bool(norm_ty.copy()) == Option::Some(false)
            || matches_prim_type(norm_ty.copy(), "False")
        {
            let zero = push_lia_node(&mut nodes, LiaNode::Lit(0i64))?;
            let absurd = push_lia_node(&mut nodes, LiaNode::Lt(zero, zero))?;
            hyps_root = push_lia_node(&mut nodes, LiaNode::And(hyps_root, absurd))?;
            hyp_node_ids.push(absurd);
            used_hyps.push(decl.fvar.copy());
            has_contradiction = true;
        } else if matches_prim_type(norm_ty.copy(), "Nat") {
            let term = TermId::from_raw(decl.fvar.index());
            let atom_idx = atom_table.intern(term)?;
            let atom_node = push_lia_node(&mut nodes, LiaNode::Atom(atom_idx))?;
            let zero = push_lia_node(&mut nodes, LiaNode::Lit(0i64))?;
            let nonneg = push_lia_node(&mut nodes, LiaNode::Le(zero, atom_node))?;
            hyps_root = push_lia_node(&mut nodes, LiaNode::And(hyps_root, nonneg))?;
            hyp_node_ids.push(nonneg);
            used_hyps.push(decl.fvar.copy());
        }
        i += 1usize;
    }

    let mut hi: usize = 0usize;
    while hi < hints.len()
        invariant hi <= hints.len()
        invariant atom_table.len() <= MAX_REIFY_ATOMS
        decreases hints.len() - hi
    {
        Steps::tick(1u64);
        let hint_ty = KernelView::whnf(hints[hi].ty());
        if KernelView::eval_bool(hint_ty.copy()) == Option::Some(false)
            || matches_prim_type(hint_ty, "False")
        {
            let zero = push_lia_node(&mut nodes, LiaNode::Lit(0i64))?;
            let absurd = push_lia_node(&mut nodes, LiaNode::Lt(zero, zero))?;
            hyps_root = push_lia_node(&mut nodes, LiaNode::And(hyps_root, absurd))?;
            hyp_node_ids.push(absurd);
            has_contradiction = true;
        }
        hi += 1usize;
    }

    let norm_target = KernelView::whnf(g.target());
    let goal_node = match decompose_goal_eq(g)? {
        Option::Some((eq_ty, lhs, rhs)) => {
            let a_lhs = match classify_word_type(eq_ty.copy())? {
                Option::Some(wk) => atom_table.intern_word(lhs, wk)?,
                Option::None => atom_table.intern(lhs)?,
            };
            let a_rhs = match classify_word_type(eq_ty)? {
                Option::Some(wk) => atom_table.intern_word(rhs, wk)?,
                Option::None => atom_table.intern(rhs)?,
            };
            let n_lhs = push_lia_node(&mut nodes, LiaNode::Atom(a_lhs))?;
            let n_rhs = push_lia_node(&mut nodes, LiaNode::Atom(a_rhs))?;
            push_lia_node(&mut nodes, LiaNode::Eq(n_lhs, n_rhs))?
        }
        Option::None => match KernelView::eval_bool(norm_target.copy()) {
            Option::Some(true) => tt_node,
            Option::Some(false) => push_lia_node(&mut nodes, LiaNode::Not(tt_node))?,
            Option::None => {
                if matches_prim_type(norm_target, "True") {
                    tt_node
                } else if has_contradiction {
                    push_lia_node(&mut nodes, LiaNode::Not(tt_node))?
                } else {
                    return Result::Err(TacFail::Shape(
                        "reify_lia: goal is not a linear integer arithmetic relation",
                    ));
                }
            }
        },
    };

    let (atoms, word_bounds) = atom_table.into_parts();
    let atom_count = u32::narrow(atoms.len());
    let prob = LiaProblem {
        nodes: Radix::from_vec(nodes),
        hyps: hyps_root,
        goal: goal_node,
        atoms: atom_count,
    };
    Result::Ok(ReifiedLia {
        prob,
        atoms,
        hyps: used_hyps,
        word_bounds,
        hyp_node_ids,
    })
}

/// Reifies `g` (and equality hypotheses from `g.hyps()` and `hints`) into a `ReifiedCc` problem
/// for `tactics::cc`.
pub fn reify_cc(g: &Goal, hints: &[Hint]) -> (r: Result<ReifiedCc, TacFail>) with Prover
    ensures match r {
        Result::Ok(res) => res.atoms.len() <= MAX_REIFY_ATOMS,
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    Trace::emit(TRACE_REIFY_TAG, 2u64);
    let Option::Some((eq_ty, lhs, rhs)) = decompose_goal_eq(g)? else {
        return Result::Err(TacFail::Shape("reify_cc requires an equality goal `lhs == rhs`"));
    };

    let mut atom_table = AtomTable::new();
    let ops1 = OpSymTable::new();
    let ops2 = OpSymTable::new();
    let ops3 = OpSymTable::new();
    let mut nodes: Vec<CcNode> = Vec::new();
    let mut node_of_term: HashMap<TermId, u32> = HashMap::new();
    let mut hyps_eqs: Vec<CcEq> = Vec::new();
    let mut used_hyps: Vec<FVarId> = Vec::new();

    let a_lhs = atom_table.intern(lhs.copy())?;
    let goal_lhs = push_cc_node(&mut nodes, CcNode::Atom(a_lhs))?;
    let _ = node_of_term.insert(lhs.copy(), goal_lhs);

    let goal_rhs = match node_of_term.get(&rhs) {
        Option::Some(existing) => *existing,
        Option::None => {
            let a_rhs = atom_table.intern(rhs.copy())?;
            let idx = push_cc_node(&mut nodes, CcNode::Atom(a_rhs))?;
            let _ = node_of_term.insert(rhs.copy(), idx);
            idx
        }
    };

    let hyps = g.hyps();
    let hyp_limit = if hyps.len() < MAX_REIFY_HYPS { hyps.len() } else { MAX_REIFY_HYPS };
    let mut i: usize = 0usize;
    while i < hyp_limit
        invariant i <= hyp_limit
        invariant atom_table.len() <= MAX_REIFY_ATOMS
        decreases hyp_limit - i
    {
        Steps::tick(1u64);
        let decl = &hyps[i];
        if KernelView::is_def_eq(decl.ty.copy(), g.target()) {
            hyps_eqs.push(CcEq { lhs: goal_lhs, rhs: goal_rhs });
            used_hyps.push(decl.fvar.copy());
        } else if let Option::Some(val) = decl.val {
            if KernelView::is_def_eq(KernelView::whnf(decl.ty.copy()), KernelView::whnf(eq_ty.copy())) {
                let fvar_term = TermId::from_raw(decl.fvar.index());
                let n_var = match node_of_term.get(&fvar_term) {
                    Option::Some(existing) => *existing,
                    Option::None => {
                        let a_var = atom_table.intern(fvar_term.copy())?;
                        let idx = push_cc_node(&mut nodes, CcNode::Atom(a_var))?;
                        let _ = node_of_term.insert(fvar_term, idx);
                        idx
                    }
                };
                let norm_val = KernelView::whnf(val);
                let n_val = match node_of_term.get(&norm_val) {
                    Option::Some(existing) => *existing,
                    Option::None => {
                        let a_val = atom_table.intern(norm_val.copy())?;
                        let idx = push_cc_node(&mut nodes, CcNode::Atom(a_val))?;
                        let _ = node_of_term.insert(norm_val, idx);
                        idx
                    }
                };
                hyps_eqs.push(CcEq { lhs: n_var, rhs: n_val });
                used_hyps.push(decl.fvar.copy());
            }
        }
        i += 1usize;
    }

    let mut hi: usize = 0usize;
    while hi < hints.len()
        invariant hi <= hints.len()
        invariant atom_table.len() <= MAX_REIFY_ATOMS
        decreases hints.len() - hi
    {
        Steps::tick(1u64);
        if KernelView::is_def_eq(KernelView::whnf(hints[hi].ty()), KernelView::whnf(g.target())) {
            hyps_eqs.push(CcEq { lhs: goal_lhs, rhs: goal_rhs });
        }
        hi += 1usize;
    }

    if hyps_eqs.len() > (u32::MAX as usize) {
        return Result::Err(TacFail::Budget);
    }
    let hyp_count = u32::narrow(hyps_eqs.len());
    let (atoms, _word_bounds) = atom_table.into_parts();
    let prob = CcProblem {
        nodes: Radix::from_vec(nodes),
        hyps: Radix::from_vec(hyps_eqs),
        hyp_count,
        goal_lhs,
        goal_rhs,
    };
    Result::Ok(ReifiedCc {
        prob,
        atoms,
        ops1: ops1.into_vec(),
        ops2: ops2.into_vec(),
        ops3: ops3.into_vec(),
        hyps: used_hyps,
    })
}

/// Reifies `g` (and fixed-width bit-vector hypotheses from `g.hyps()` and `hints`) into a
/// `ReifiedBv` problem for `tactics::bv`.
pub fn reify_bv(g: &Goal, hints: &[Hint]) -> (r: Result<ReifiedBv, TacFail>) with Prover
    ensures match r {
        Result::Ok(res) => res.atoms.len() <= MAX_REIFY_ATOMS
            && res.atom_widths.len() == res.atoms.len(),
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    Trace::emit(TRACE_REIFY_TAG, 3u64);
    let mut atom_table = AtomTable::new();
    let mut atom_widths: Vec<W> = Vec::new();
    let mut nodes: Vec<BvNode> = Vec::new();
    let mut hyp_nodes: Vec<u32> = Vec::new();
    let mut used_hyps: Vec<FVarId> = Vec::new();

    let tt_node = push_bv_node(&mut nodes, BvNode::Tt)?;

    let hyps = g.hyps();
    let hyp_limit = if hyps.len() < MAX_REIFY_HYPS { hyps.len() } else { MAX_REIFY_HYPS };
    let mut i: usize = 0usize;
    while i < hyp_limit
        invariant i <= hyp_limit
        invariant atom_table.len() <= MAX_REIFY_ATOMS
        invariant atom_widths.len() == atom_table.len()
        decreases hyp_limit - i
    {
        Steps::tick(1u64);
        let decl = &hyps[i];
        let norm_ty = KernelView::whnf(decl.ty.copy());
        if let Option::Some(wk) = classify_word_type(norm_ty.copy())? {
            let term = TermId::from_raw(decl.fvar.index());
            let _ = intern_bv_atom(&mut atom_table, &mut atom_widths, term, wk.bit_width())?;
        } else if KernelView::eval_bool(norm_ty.copy()) == Option::Some(false)
            || matches_prim_type(norm_ty, "False")
        {
            let ff_node = push_bv_node(&mut nodes, BvNode::BoolNot(tt_node))?;
            hyp_nodes.push(ff_node);
            used_hyps.push(decl.fvar.copy());
        }
        i += 1usize;
    }

    let mut hi: usize = 0usize;
    while hi < hints.len()
        invariant hi <= hints.len()
        invariant atom_table.len() <= MAX_REIFY_ATOMS
        invariant atom_widths.len() == atom_table.len()
        decreases hints.len() - hi
    {
        Steps::tick(1u64);
        let hint_ty = KernelView::whnf(hints[hi].ty());
        if KernelView::eval_bool(hint_ty.copy()) == Option::Some(false)
            || matches_prim_type(hint_ty, "False")
        {
            let ff_node = push_bv_node(&mut nodes, BvNode::BoolNot(tt_node))?;
            hyp_nodes.push(ff_node);
        }
        hi += 1usize;
    }

    let goal_node = match decompose_goal_eq(g)? {
        Option::Some((eq_ty, lhs, rhs)) => match classify_word_type(eq_ty)? {
            Option::Some(wk) => {
                let w = wk.bit_width();
                let a_lhs = intern_bv_atom(&mut atom_table, &mut atom_widths, lhs, w.copy())?;
                let a_rhs = intern_bv_atom(&mut atom_table, &mut atom_widths, rhs, w.copy())?;
                let n_lhs = push_bv_node(&mut nodes, BvNode::Atom(a_lhs, w.copy()))?;
                let n_rhs = push_bv_node(&mut nodes, BvNode::Atom(a_rhs, w.copy()))?;
                push_bv_node(&mut nodes, BvNode::Eq(w, n_lhs, n_rhs))?
            }
            Option::None => {
                return Result::Err(TacFail::Shape(
                    "reify_bv: equality carrier is not a fixed-width machine integer",
                ));
            }
        },
        Option::None => match KernelView::eval_bool(KernelView::whnf(g.target())) {
            Option::Some(true) => tt_node,
            Option::Some(false) => push_bv_node(&mut nodes, BvNode::BoolNot(tt_node))?,
            Option::None => {
                if !hyp_nodes.is_empty() {
                    push_bv_node(&mut nodes, BvNode::BoolNot(tt_node))?
                } else {
                    return Result::Err(TacFail::Shape(
                        "reify_bv: goal is not a fixed-width bit-vector formula",
                    ));
                }
            }
        },
    };

    if hyp_nodes.len() > (u32::MAX as usize) {
        return Result::Err(TacFail::Budget);
    }
    let hyp_count = u32::narrow(hyp_nodes.len());
    let (atoms, _word_bounds) = atom_table.into_parts();
    let prob = BvProblem {
        nodes: Radix::from_vec(nodes),
        hyps: Radix::from_vec(hyp_nodes),
        hyp_count,
        goal: goal_node,
    };
    Result::Ok(ReifiedBv {
        prob,
        atoms,
        atom_widths,
        hyps: used_hyps,
    })
}

/// Reifies an equality goal `lhs == rhs` over `Nat` or `Int` (together with polynomial equality
/// hypotheses from `g.hyps()` and `hints`) into a `ReifiedRing` problem for `tactics::ring`,
/// reifying additive `Nat` exponent subexpressions into `RingProblem.exps`.
pub fn reify_ring(g: &Goal, hints: &[Hint]) -> (r: Result<ReifiedRing, TacFail>) with Prover
    ensures match r {
        Result::Ok(res) => res.atoms.len() <= MAX_REIFY_ATOMS
            && res.exp_atoms.len() <= MAX_REIFY_ATOMS,
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    Trace::emit(TRACE_REIFY_TAG, 4u64);
    let Option::Some((eq_ty, lhs, rhs)) = decompose_goal_eq(g)? else {
        return Result::Err(TacFail::Shape(
            "reify_ring requires a `Nat` or `Int` equality goal `lhs == rhs`",
        ));
    };

    let norm_ty = KernelView::whnf(eq_ty);
    let domain = if matches_prim_type(norm_ty.copy(), "Nat") {
        RingDomain::Nat
    } else if matches_prim_type(norm_ty.copy(), "Int") {
        RingDomain::Int
    } else {
        return Result::Err(TacFail::Shape(
            "reify_ring requires equality carrier type `Nat` or `Int`",
        ));
    };

    let mut atom_table = AtomTable::new();
    let mut exp_table = AtomTable::new();
    let mut nodes: Vec<RingNode> = Vec::new();
    let mut exps: Vec<ExpNode> = Vec::new();
    let mut hyps_eqs: Vec<RingEq> = Vec::new();
    let mut used_hyps: Vec<FVarId> = Vec::new();
    let mut node_of_term: HashMap<TermId, u32> = HashMap::new();

    let a_lhs = atom_table.intern(lhs.copy())?;
    let n_lhs = push_ring_node(&mut nodes, RingNode::Atom(a_lhs))?;
    let _ = node_of_term.insert(lhs.copy(), n_lhs);

    let n_rhs = match node_of_term.get(&rhs) {
        Option::Some(existing) => *existing,
        Option::None => {
            let a_rhs = atom_table.intern(rhs.copy())?;
            let idx = push_ring_node(&mut nodes, RingNode::Atom(a_rhs))?;
            let _ = node_of_term.insert(rhs.copy(), idx);
            idx
        }
    };

    let hyps = g.hyps();
    let hyp_limit = if hyps.len() < MAX_REIFY_HYPS { hyps.len() } else { MAX_REIFY_HYPS };
    let mut i: usize = 0usize;
    while i < hyp_limit
        invariant i <= hyp_limit
        invariant atom_table.len() <= MAX_REIFY_ATOMS
        invariant exp_table.len() <= MAX_REIFY_ATOMS
        decreases hyp_limit - i
    {
        Steps::tick(1u64);
        let decl = &hyps[i];
        let decl_ty = KernelView::whnf(decl.ty.copy());
        if KernelView::is_def_eq(decl_ty.copy(), KernelView::whnf(g.target())) {
            hyps_eqs.push(RingEq { lhs: n_lhs, rhs: n_rhs });
            used_hyps.push(decl.fvar.copy());
        } else if let Option::Some(val) = decl.val {
            if KernelView::is_def_eq(decl_ty.copy(), norm_ty.copy()) {
                let fvar_term = TermId::from_raw(decl.fvar.index());
                let n_var = match node_of_term.get(&fvar_term) {
                    Option::Some(existing) => *existing,
                    Option::None => {
                        let a_var = atom_table.intern(fvar_term.copy())?;
                        let idx = push_ring_node(&mut nodes, RingNode::Atom(a_var))?;
                        let _ = node_of_term.insert(fvar_term, idx);
                        idx
                    }
                };
                let norm_val = KernelView::whnf(val);
                let n_val = match node_of_term.get(&norm_val) {
                    Option::Some(existing) => *existing,
                    Option::None => {
                        let a_val = atom_table.intern(norm_val.copy())?;
                        let idx = push_ring_node(&mut nodes, RingNode::Atom(a_val))?;
                        let _ = node_of_term.insert(norm_val, idx);
                        idx
                    }
                };
                hyps_eqs.push(RingEq { lhs: n_var, rhs: n_val });
                used_hyps.push(decl.fvar.copy());
            }
        } else if matches_prim_type(decl_ty, "Nat") {
            let exp_term = TermId::from_raw(decl.fvar.index());
            if exp_table.len() < MAX_REIFY_ATOMS && exps.len() < MAX_REIFY_NODES {
                let e_idx = exp_table.intern(exp_term)?;
                exps.push(ExpNode::Var(e_idx));
            }
        }
        i += 1usize;
    }

    let mut hi: usize = 0usize;
    while hi < hints.len()
        invariant hi <= hints.len()
        invariant atom_table.len() <= MAX_REIFY_ATOMS
        invariant exp_table.len() <= MAX_REIFY_ATOMS
        decreases hints.len() - hi
    {
        Steps::tick(1u64);
        if KernelView::is_def_eq(KernelView::whnf(hints[hi].ty()), KernelView::whnf(g.target())) {
            hyps_eqs.push(RingEq { lhs: n_lhs, rhs: n_rhs });
        }
        hi += 1usize;
    }

    if hyps_eqs.len() > (u32::MAX as usize) {
        return Result::Err(TacFail::Budget);
    }
    let hyp_count = u32::narrow(hyps_eqs.len());
    let (atoms, _word_bounds) = atom_table.into_parts();
    let (exp_atoms, _exp_bounds) = exp_table.into_parts();
    let prob = RingProblem {
        domain,
        nodes: Radix::from_vec(nodes),
        exps: Radix::from_vec(exps),
        hyps: Radix::from_vec(hyps_eqs),
        hyp_count,
        lhs: n_lhs,
        rhs: n_rhs,
    };
    Result::Ok(ReifiedRing {
        prob,
        atoms,
        exp_atoms,
        hyps: used_hyps,
    })
}

// ---- Structural & Bound Laws ------------------------------------------------------------------------

/// Every machine integer `WordKind` has a valid non-empty mathematical range `min_int <= max_int`.
#[simp]
pub law word_kind_range_valid(k: WordKind)
    ensures k.min_int() <= k.max_int()
    by crush([WordKind::min_int, WordKind::max_int]);

/// Unsigned `WordKind`s always have lower bound `0`.
#[simp]
pub law word_kind_unsigned_min_zero(k: WordKind)
    requires !k.is_signed()
    ensures k.min_int() == 0
    by crush([WordKind::is_signed, WordKind::min_int]);

/// A newly constructed `AtomTable` starts empty with zero atoms.
#[simp]
pub law atom_table_new_empty()
    ensures AtomTable::new().is_empty()
    by crush([AtomTable::new::ensures(), AtomTable::is_empty]);
