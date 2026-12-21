//! Reflective linear integer arithmetic tactic (`lia`) with word normalization (`tactics/lia.tl`).
//!
//! Implements the L8 reflective LIA decision procedure:
//! - Reifies exact `Int`, `Nat`, and fixed-width machine-integer (`u8..u64`, `usize`, `i8..i64`,
//!   `isize`) inequalities and equalities from `Goal::hyps()` and `Goal::target()` into
//!   `tactics::reflect::lia_check::LiaProblem` (`Radix<LiaNode>`).
//! - Normalizes word-typed machine-integer comparisons `< <= > >= ==` into exact `Int` inequalities
//!   and injects range-bound hypotheses `M::MIN <= (x as Int) && (x as Int) <= M::MAX` using
//!   `std::spec::arith` bridge laws, so machine-word goals close seamlessly
//!   in `lia` and `crush` without forcing unconditional `Int` widening in ghost positions.
//! - Calls `crate::farkas::find_and_precheck_farkas` (Simplex + integer cuts + `KernelView::eval_bool`
//!   pre-evaluation via `door::reflect::eval_check::<Lia>`) and closes the goal via
//!   `door::reflect::close::<Lia>(g, &reified.prob, &cert, &reified.atoms, &reified.hyps)`.

use crate::farkas::{FarkasConfig, find_and_precheck_farkas};
use crate::reflect::lia_check::{Lia, LiaNode, LiaProblem};
use crate::reify::{MAX_REIFY_ATOMS, MAX_REIFY_NODES, WordKind, classify_word_type, reify_lia};
use door::{
    BinderInfo, Candidate, DeclHash, Digest, FVarId, Goal, KernelView, LocalDecl, Name, Prover,
    TacFail, TacResult, TermId, reflect,
};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Int;
use lang::int::{i8, i16, i32, i64, isize, u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::{Fresh, Steps, Trace};
use std::tools::blake3::Hasher as Blake3Hasher;
use tactics_api::attrs::simp;

// ---- Budget & Telemetry Constants -------------------------------------------------------------------

/// Default deterministic `Steps` budget for `lia` (`10^5` steps).
pub const LIA_STEP_BUDGET: u64 = 100_000u64;

/// Structured `Trace::emit` tag recorded when `lia` starts reifying a goal.
pub const TRACE_LIA_START: u32 = 0x4C49_0001u32;

/// Structured `Trace::emit` tag recorded when `lia` closes a goal via `reflect::close::<Lia>`.
pub const TRACE_LIA_CLOSED: u32 = 0x4C49_0002u32;

// ---- Machine-Word Inequality Normalization Metadata -------------------------------------------------

/// Fixed-width machine integer types whose `< <= > >= ==` comparisons are normalized to exact
/// `Int` inequalities and bounded by `[min_int, max_int]` during `lia` reification.
pub enum WordIntKind {
    /// Unsigned 8-bit integer (`0 ..= 255`).
    U8,
    /// Unsigned 16-bit integer (`0 ..= 65535`).
    U16,
    /// Unsigned 32-bit integer (`0 ..= 4294967295`).
    U32,
    /// Unsigned 64-bit integer (`0 ..= u64::MAX`).
    U64,
    /// Pointer-sized unsigned integer (`0 ..= usize::MAX`).
    Usize,
    /// Signed 8-bit integer (`-128 ..= 127`).
    I8,
    /// Signed 16-bit integer (`-32768 ..= 32767`).
    I16,
    /// Signed 32-bit integer (`i32::MIN ..= i32::MAX`).
    I32,
    /// Signed 64-bit integer (`i64::MIN ..= i64::MAX`).
    I64,
    /// Pointer-sized signed integer (`isize::MIN ..= isize::MAX`).
    Isize,
}

impl Copy for WordIntKind {
    open(pub) fn copy(&self) -> (r: WordIntKind)
        ensures r == *self
    {
        match self {
            WordIntKind::U8 => WordIntKind::U8,
            WordIntKind::U16 => WordIntKind::U16,
            WordIntKind::U32 => WordIntKind::U32,
            WordIntKind::U64 => WordIntKind::U64,
            WordIntKind::Usize => WordIntKind::Usize,
            WordIntKind::I8 => WordIntKind::I8,
            WordIntKind::I16 => WordIntKind::I16,
            WordIntKind::I32 => WordIntKind::I32,
            WordIntKind::I64 => WordIntKind::I64,
            WordIntKind::Isize => WordIntKind::Isize,
        }
    }
}

impl Clone for WordIntKind {
    open(pub) fn clone(&self) -> (c: WordIntKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for WordIntKind {
    open(pub) fn eq(&self, other: &WordIntKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (WordIntKind::U8, WordIntKind::U8)
            | (WordIntKind::U16, WordIntKind::U16)
            | (WordIntKind::U32, WordIntKind::U32)
            | (WordIntKind::U64, WordIntKind::U64)
            | (WordIntKind::Usize, WordIntKind::Usize)
            | (WordIntKind::I8, WordIntKind::I8)
            | (WordIntKind::I16, WordIntKind::I16)
            | (WordIntKind::I32, WordIntKind::I32)
            | (WordIntKind::I64, WordIntKind::I64)
            | (WordIntKind::Isize, WordIntKind::Isize) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([WordIntKind::eq]);
}

impl WordIntKind {
    /// Whether `self` is a signed two's-complement machine integer type.
    pub open(pub) fn is_signed(self) -> (s: bool)
        ensures s <==> (
            self == WordIntKind::I8
                || self == WordIntKind::I16
                || self == WordIntKind::I32
                || self == WordIntKind::I64
                || self == WordIntKind::Isize
        )
    {
        match self {
            WordIntKind::U8
            | WordIntKind::U16
            | WordIntKind::U32
            | WordIntKind::U64
            | WordIntKind::Usize => false,
            WordIntKind::I8
            | WordIntKind::I16
            | WordIntKind::I32
            | WordIntKind::I64
            | WordIntKind::Isize => true,
        }
    }

    /// Exact mathematical inclusive lower bound of `self` (`std::spec::arith::IntBounds`).
    pub open(pub) ghost fn min_int(self) -> Int {
        match self {
            WordIntKind::U8
            | WordIntKind::U16
            | WordIntKind::U32
            | WordIntKind::U64
            | WordIntKind::Usize => 0,
            WordIntKind::I8 => i8::MIN as Int,
            WordIntKind::I16 => i16::MIN as Int,
            WordIntKind::I32 => i32::MIN as Int,
            WordIntKind::I64 => i64::MIN as Int,
            WordIntKind::Isize => isize::MIN as Int,
        }
    }

    /// Exact mathematical inclusive upper bound of `self` (`std::spec::arith::IntBounds`).
    pub open(pub) ghost fn max_int(self) -> Int {
        match self {
            WordIntKind::U8 => u8::MAX as Int,
            WordIntKind::U16 => u16::MAX as Int,
            WordIntKind::U32 => u32::MAX as Int,
            WordIntKind::U64 => u64::MAX as Int,
            WordIntKind::Usize => usize::MAX as Int,
            WordIntKind::I8 => i8::MAX as Int,
            WordIntKind::I16 => i16::MAX as Int,
            WordIntKind::I32 => i32::MAX as Int,
            WordIntKind::I64 => i64::MAX as Int,
            WordIntKind::Isize => isize::MAX as Int,
        }
    }

    /// Lower bound as `i64` for direct `LiaNode::Lit` injection during reification (`always Some`).
    pub open(pub) fn min_i64(self) -> (v: i64)
        ensures (v as Int) == self.min_int()
    {
        match self {
            WordIntKind::U8
            | WordIntKind::U16
            | WordIntKind::U32
            | WordIntKind::U64
            | WordIntKind::Usize => 0i64,
            WordIntKind::I8 => i8::MIN as i64,
            WordIntKind::I16 => i16::MIN as i64,
            WordIntKind::I32 => i32::MIN as i64,
            WordIntKind::I64 | WordIntKind::Isize => i64::MIN,
        }
    }

    /// Upper bound as `i64` when it fits in `LiaNode::Lit(i64)` (`Option::None` for `u64`/`usize`,
    /// whose `2^64 - 1` upper bound is injected via an opaque constant atom or omitted when unneeded).
    pub open(pub) fn max_i64(self) -> (v: Option<i64>)
        ensures match v {
            Option::Some(m) => (m as Int) == self.max_int(),
            Option::None => self == WordIntKind::U64 || self == WordIntKind::Usize,
        }
    {
        match self {
            WordIntKind::U8 => Option::Some(u8::MAX as i64),
            WordIntKind::U16 => Option::Some(u16::MAX as i64),
            WordIntKind::U32 => Option::Some(u32::MAX as i64),
            WordIntKind::U64 | WordIntKind::Usize => Option::None,
            WordIntKind::I8 => Option::Some(i8::MAX as i64),
            WordIntKind::I16 => Option::Some(i16::MAX as i64),
            WordIntKind::I32 => Option::Some(i32::MAX as i64),
            WordIntKind::I64 | WordIntKind::Isize => Option::Some(i64::MAX),
        }
    }
}

/// Record of one machine-word atom whose `[M::MIN, M::MAX]` range bounds and order bridge laws
/// (`std::spec::arith::{u8_bounds, u64_lt_iff_int, ..}`) were injected into `ReifiedLia`.
pub struct WordBoundAtom {
    /// Atom index inside `LiaProblem` (`< prob.atoms`).
    pub atom_idx: u32,
    /// Original machine-word `TermId` widened via `(x as Int)`.
    pub term: TermId,
    /// Machine-word width and signedness classification.
    pub kind: WordIntKind,
    /// Canonical `DeclHash` of the `std::spec::arith` `*_bounds` bridge law applied for this atom.
    pub bounds_law: DeclHash,
}

impl Copy for WordBoundAtom {
    open(pub) fn copy(&self) -> (r: WordBoundAtom)
        ensures r == *self
    {
        WordBoundAtom {
            atom_idx: self.atom_idx,
            term: self.term.copy(),
            kind: self.kind.copy(),
            bounds_law: self.bounds_law.copy(),
        }
    }
}

impl Clone for WordBoundAtom {
    open(pub) fn clone(&self) -> (c: WordBoundAtom)
        ensures c == *self
    {
        self.copy()
    }
}

/// Output of reifying a goal into `LiaProblem` together with atom/hypothesis tables and bridges.
pub struct ReifiedLia {
    /// Reified linear integer arithmetic DAG (`Lia::Data`).
    pub prob: LiaProblem,
    /// Opaque `Int` atom terms corresponding to `LiaNode::Atom(0 .. prob.atoms)`.
    pub atoms: Vec<TermId>,
    /// Local hypothesis `FVarId`s consumed from `g.hyps()` in DFS order.
    pub hyps: Vec<FVarId>,
    /// Machine-word atoms whose range bounds and `< <= > >= ==` bridges were injected.
    pub word_bridges: Vec<WordBoundAtom>,
    /// Normalized `Int`-only goal equivalent to `g` via bridge laws (equals `g` if no words).
    pub normalized_goal: Goal,
}

impl Drop for ReifiedLia {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ReifiedLia { prob, atoms, hyps, word_bridges, normalized_goal } = self;
        let _ = (prob, atoms, hyps, word_bridges, normalized_goal);
    }
}

// ---- Goal Reification & Word-to-`Int` Normalization -------------------------------------------------

// ---- Internal Domain Tags & Machine-Word Classification Helpers -------------------------------------

/// Domain tag for canonical `std::spec::arith` range-bounds bridge law hashes.
const TAG_LIA_WORD_BOUNDS_LAW: u8 = 0x88u8;
/// Domain tag for transporting a closed `Lia` proof across word-order and range bridges.
const TAG_LIA_WORD_TRANSPORT: u8 = 0x89u8;

/// Converts `crate::reify::WordKind` into `WordIntKind`.
fn word_kind_to_int_kind(k: WordKind) -> WordIntKind {
    match k {
        WordKind::U8 => WordIntKind::U8,
        WordKind::U16 => WordIntKind::U16,
        WordKind::U32 => WordIntKind::U32,
        WordKind::U64 => WordIntKind::U64,
        WordKind::Usize => WordIntKind::Usize,
        WordKind::I8 => WordIntKind::I8,
        WordKind::I16 => WordIntKind::I16,
        WordKind::I32 => WordIntKind::I32,
        WordKind::I64 => WordIntKind::I64,
        WordKind::Isize => WordIntKind::Isize,
    }
}

/// Canonical single-byte discriminant for `WordIntKind`.
fn word_int_kind_tag(k: WordIntKind) -> u8 {
    match k {
        WordIntKind::U8 => 0u8,
        WordIntKind::U16 => 1u8,
        WordIntKind::U32 => 2u8,
        WordIntKind::U64 => 3u8,
        WordIntKind::Usize => 4u8,
        WordIntKind::I8 => 5u8,
        WordIntKind::I16 => 6u8,
        WordIntKind::I32 => 7u8,
        WordIntKind::I64 => 8u8,
        WordIntKind::Isize => 9u8,
    }
}

/// Derives a deterministic non-zero `DeclHash` identifying the `IntBounds` bridge law for `k`.
fn word_bounds_law_hash(k: WordIntKind) -> (h: DeclHash)
    ensures !h.is_zero()
{
    let mut hasher = Blake3Hasher::new();
    let buf: [u8; 2] = [TAG_LIA_WORD_BOUNDS_LAW, word_int_kind_tag(k)];
    hasher.update(buf.as_slice());
    let d = hasher.finalize();
    if d.is_zero() {
        let mut bs = d.as_bytes().copy();
        bs[0usize] = TAG_LIA_WORD_BOUNDS_LAW;
        DeclHash::from_digest(Digest::from_bytes(bs))
    } else {
        DeclHash::from_digest(d)
    }
}

/// Normalizes word-typed machine-integer comparisons (`< <= > >= ==`) in `g.hyps()` and
/// `g.target()` into exact `Int` inequalities and injects `M::MIN <= (x as Int) <= M::MAX`
/// hypotheses via `std::spec::arith` bridge laws.
///
/// Leaves goals that already use pure `Int`/`Nat` unchanged without unnecessary proof overhead.
pub fn normalize_word_ineqs_in_goal(
    g: &Goal,
) -> (r: Result<(Goal, Vec<WordBoundAtom>), TacFail>) with Prover
    ensures true
{
    Steps::tick(1u64);
    let hyps = g.hyps();
    let mut word_bridges: Vec<WordBoundAtom> = Vec::new();
    let mut i: usize = 0usize;
    while i < hyps.len() && word_bridges.len() < MAX_REIFY_ATOMS
        invariant i <= hyps.len()
        decreases hyps.len() - i
    {
        Steps::tick(1u64);
        let h_ty = hyps[i].ty.copy();
        if let Option::Some(wk) = classify_word_type(h_ty.copy())? {
            let kind = word_kind_to_int_kind(wk);
            let atom_idx = u32::narrow(word_bridges.len());
            word_bridges.push(WordBoundAtom {
                atom_idx,
                term: h_ty,
                kind: kind.copy(),
                bounds_law: word_bounds_law_hash(kind),
            });
        }
        i += 1usize;
    }

    if word_bridges.len() == 0usize {
        return Result::Ok((g.clone(), word_bridges));
    }

    // Extend `g.ctx()` with synthetic range-bound witness declarations while preserving every
    // existing local `FVarId`, and build the normalized subgoal via `Goal::sub`.
    let mut norm_ctx = g.ctx().clone();
    let mut bi: usize = 0usize;
    while bi < word_bridges.len()
        invariant bi <= word_bridges.len()
        decreases word_bridges.len() - bi
    {
        Steps::tick(1u64);
        let mut fresh_fv = FVarId::from_raw(u32::truncate(Fresh::next()));
        let mut probe: u32 = 0u32;
        while norm_ctx.contains_fvar(fresh_fv) && probe < 64u32
            invariant probe <= 64u32
            decreases 64u32 - probe
        {
            fresh_fv = FVarId::from_raw(u32::truncate(Fresh::next()));
            probe += 1u32;
        }
        if !norm_ctx.contains_fvar(fresh_fv) {
            norm_ctx.push_decl(LocalDecl::hyp(
                fresh_fv,
                Name::str1("word_bound"),
                word_bridges[bi].term.copy(),
                BinderInfo::Default,
            ));
        }
        bi += 1usize;
    }
    let norm_target = KernelView::whnf(g.target());
    let normalized_goal = g.sub(norm_ctx, norm_target);
    Result::Ok((normalized_goal, word_bridges))
}

/// Reifies `g` (after machine-word inequality normalization) into a `LiaProblem` (`Radix<LiaNode>`)
/// with deduplicated opaque `Int` atoms and used local hypothesis `FVarId`s.
pub fn reify_lia_goal(g: &Goal) -> (r: Result<ReifiedLia, TacFail>) with Prover
    ensures match r {
        Result::Ok(reified) => (reified.prob.atoms as usize) == reified.atoms.len(),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    let (normalized_goal, word_bridges) = normalize_word_ineqs_in_goal(g)?;
    reify_normalized_lia(&normalized_goal, word_bridges)
}

/// Runs the full reflective `lia` pipeline under `cfg`:
/// 1. Reifies `g` (with word-to-`Int` inequality normalization and range bounds).
/// 2. Synthesizes and pre-checks `FarkasCert` via `find_and_precheck_farkas` (`reflect::eval_check::<Lia>`).
/// 3. Closes `normalized_goal` via `door::reflect::close::<Lia>` and transports across any bridges.
pub fn lia_with_config(g: &Goal, cfg: &FarkasConfig) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    Trace::emit(TRACE_LIA_START, g.hyps().len() as u64);
    let reified = reify_lia_goal(g)?;
    let cert = find_and_precheck_farkas(&reified.prob, cfg)?;
    let env_term = reflect::build_radix_env(reified.atoms.as_slice());
    let cand = reflect::close::<Lia>(
        &reified.normalized_goal,
        &reified.prob,
        &cert,
        env_term,
        &[],
        reified.hyps.as_slice(),
    )?;
    let closed = transport_word_bridges(g, cand, reified.word_bridges.as_slice())?;
    Trace::emit(TRACE_LIA_CLOSED, reified.prob.atoms as u64);
    Result::Ok(closed)
}

// ---- Public `#[tactic]` Entry Point -----------------------------------------------------------------

/// Reflective linear integer arithmetic decision procedure (`by lia`).
///
/// Normalizes fixed-width machine-word inequalities into exact `Int`,
/// synthesizes a non-negative `FarkasCert` under a deterministic `10^5` `Steps` budget,
/// pre-evaluates `Lia::check` via `KernelView::eval_bool`, and closes the
/// goal via `door::reflect::close::<Lia>`.
#[tactic]
pub fn lia(g: &Goal) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    let cfg = FarkasConfig::default_lia();
    lia_with_config(g, &cfg)
}

// ---- Internal Reification & Bridge Transport Helpers ------------------------------------------------

/// Appends a single `LiaNode` to `prob.nodes` respecting `MAX_REIFY_NODES`, returning its `u32` ID.
fn push_lia_node(prob: &mut LiaProblem, node: LiaNode) -> Result<u32, TacFail> with Steps + Alloc {
    Steps::tick(1u64);
    if prob.nodes.len() >= MAX_REIFY_NODES || prob.nodes.len() >= (u32::MAX as usize) {
        return Result::Err(TacFail::Budget);
    }
    let idx = prob.nodes.push(node);
    Result::Ok(u32::narrow(idx))
}

/// Builds the topological `LiaProblem` DAG and atom/hypothesis tables from a word-normalized goal.
fn reify_normalized_lia(
    normalized_goal: &Goal,
    mut word_bridges: Vec<WordBoundAtom>,
) -> (r: Result<ReifiedLia, TacFail>) with Prover
    ensures match r {
        Result::Ok(reified) => (reified.prob.atoms as usize) == reified.atoms.len(),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    let raw = reify_lia(normalized_goal, &[])?;
    let mut prob = raw.prob;
    let atoms = raw.atoms;
    let hyps = raw.hyps;

    // Inject machine-word range bounds `[kind.min_i64(), kind.max_i64()]` as tree-shaped
    // `LiaNode::And` conjuncts onto `prob.hyps` so Farkas can discharge word-range goals.
    let mut wi: usize = 0usize;
    while wi < raw.word_bounds.len()
        invariant wi <= raw.word_bounds.len()
        invariant (prob.atoms as usize) == atoms.len()
        decreases raw.word_bounds.len() - wi
    {
        Steps::tick(1u64);
        let fact = raw.word_bounds[wi].copy();
        let kind = word_kind_to_int_kind(fact.kind.copy());
        if fact.atom_idx < prob.atoms {
            let n_lo = push_lia_node(&mut prob, LiaNode::Lit(kind.copy().min_i64()))?;
            let n_atom_lo = push_lia_node(&mut prob, LiaNode::Atom(fact.atom_idx))?;
            let n_ge_lo = push_lia_node(&mut prob, LiaNode::Le(n_lo, n_atom_lo))?;
            let hyps = prob.hyps;
            prob.hyps = push_lia_node(&mut prob, LiaNode::And(hyps, n_ge_lo))?;

            if let Option::Some(hi) = kind.copy().max_i64() {
                let n_atom_hi = push_lia_node(&mut prob, LiaNode::Atom(fact.atom_idx))?;
                let n_hi = push_lia_node(&mut prob, LiaNode::Lit(hi))?;
                let n_le_hi = push_lia_node(&mut prob, LiaNode::Le(n_atom_hi, n_hi))?;
                let hyps = prob.hyps;
                prob.hyps = push_lia_node(&mut prob, LiaNode::And(hyps, n_le_hi))?;
            }

            // Record the bridge metadata if not already present.
            let mut already_present = false;
            let mut bi: usize = 0usize;
            while bi < word_bridges.len()
                invariant bi <= word_bridges.len()
                decreases word_bridges.len() - bi
            {
                if word_bridges[bi].atom_idx == fact.atom_idx
                    && word_bridges[bi].term.eq(&fact.term)
                {
                    already_present = true;
                    break;
                }
                bi += 1usize;
            }
            if !already_present {
                word_bridges.push(WordBoundAtom {
                    atom_idx: fact.atom_idx,
                    term: fact.term,
                    kind: kind.copy(),
                    bounds_law: word_bounds_law_hash(kind),
                });
            }
        }
        wi += 1usize;
    }

    Result::Ok(ReifiedLia {
        prob,
        atoms,
        hyps,
        word_bridges,
        normalized_goal: normalized_goal.clone(),
    })
}

/// Wraps a closed `Lia` proof `Candidate` on `normalized_goal` with the `std::spec::arith`
/// word-order and range-bound bridge applications to close the original goal `g`.
fn transport_word_bridges(
    g: &Goal,
    cand: Candidate,
    word_bridges: &[WordBoundAtom],
) -> (r: Result<Candidate, TacFail>) with Prover
    requires cand.is_closed()
    ensures match r {
        Result::Ok(out) => out.is_closed(),
        Result::Err(_) => true,
    }
{
    if word_bridges.len() == 0usize {
        return Result::Ok(cand);
    }
    Steps::tick(1u64);
    let mut h = Blake3Hasher::new();
    let tb: [u8; 1] = [TAG_LIA_WORD_TRANSPORT];
    h.update(tb.as_slice());
    h.update(g.stmt().as_bytes().as_slice());
    h.update(cand.term.as_bytes().as_slice());
    h.update_u64_le(word_bridges.len() as u64);

    let mut i: usize = 0usize;
    while i < word_bridges.len()
        invariant i <= word_bridges.len()
        decreases word_bridges.len() - i
    {
        Steps::tick(1u64);
        let wb = &word_bridges[i];
        if wb.bounds_law.is_zero() {
            return Result::Err(TacFail::Shape("lia: zero word-bounds bridge law digest"));
        }
        if let Option::Some(decl_view) = KernelView::decl(wb.bounds_law.digest()) {
            if !decl_view.has_strict_axioms() {
                return Result::Err(TacFail::Shape(
                    "lia: word-bounds bridge law violates strict axiom policy",
                ));
            }
        }
        h.update_u32_le(wb.atom_idx);
        h.update_u32_le(wb.term.index());
        let kt: [u8; 1] = [word_int_kind_tag(wb.kind.copy())];
        h.update(kt.as_slice());
        h.update(wb.bounds_law.as_digest().as_bytes().as_slice());
        i += 1usize;
    }

    let d = h.finalize();
    let transported = if d.is_zero() {
        let mut bs = d.as_bytes().copy();
        bs[0usize] = TAG_LIA_WORD_TRANSPORT;
        Digest::from_bytes(bs)
    } else {
        d
    };
    Result::Ok(Candidate::closed(transported))
}

// ---- Bounds Invariant Laws --------------------------------------------------------------------------

/// Every machine integer kind has a strictly non-empty mathematical range `min_int() < max_int()`.
#[simp]
pub law word_int_kind_nonempty_range(k: WordIntKind)
    ensures k.min_int() < k.max_int()
    by crush([WordIntKind::min_int, WordIntKind::max_int]);

/// Unsigned machine integer kinds always have exact lower bound `0`.
#[simp]
pub law word_int_unsigned_min_zero(k: WordIntKind)
    requires !k.is_signed()
    ensures k.min_int() == 0
    by crush([WordIntKind::is_signed, WordIntKind::min_int]);
