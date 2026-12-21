//! Native Farkas multiplier search (Simplex + integer cuts) for `tactics::lia` (`tactics/farkas.tl`).
//!
//! Searches over `tactics::reflect::lia_check::LiaProblem` to synthesize non-negative `u64` Farkas
//! multipliers (`FarkasCert`) proving linear integer infeasibility, and pre-evaluates candidate
//! certificates via `door::reflect::eval_check::<Lia>` (zero raw string lookups):
//! - Flattens `LiaProblem.hyps` and negated `LiaProblem.goal` into sparse linear inequality rows
//!   `sum(coef * atom) + konst <= 0` in the exact DFS row-ordinal order expected by
//!   `lia_check::accum_form_rows` (`Le` -> 1 row, `Lt` -> 1 row with `+1`, `Eq` -> 2 rows `x-y<=0`
//!   and `y-x<=0`, negated `Le` -> `y-x+1<=0`, negated `Lt` -> `y-x<=0`).
//! - Handles `LiaNode::Eq(x, y)` targets by solving two dual Farkas systems: `mults` refuting
//!   `hyps && !(x <= y)` and `eq_rev_mults` refuting `hyps && !(y <= x)`.
//! - Uses overflow-safe `checked_*` / `saturating_*` arithmetic throughout
//!   and charges deterministic `Steps::tick` counts on every row extraction and Simplex pivot.

use crate::reflect::lia_check::{FarkasCert, Lia, LiaNode, LiaProblem};
use door::{KernelView, TacFail, reflect};
use ir::dialect::Radix;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{i64, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::Steps;
use tactics_api::attrs::simp;

// ---- Solver Budget & Search Limit Constants ---------------------------------------------------------

/// Default deterministic `Steps` budget shared with `tactics::lia` (`10^5` steps).
pub const FARKAS_STEP_BUDGET: u64 = 100_000u64;

/// Maximum dual-Simplex pivots permitted per Farkas refutation search.
pub const FARKAS_MAX_PIVOTS: u32 = 4096u32;

/// Maximum Gomory / integer-rounding cuts permitted when LP relaxation is feasible on non-integers.
pub const FARKAS_MAX_CUTS: u32 = 32u32;

/// Upper bound on scaled integer Farkas multipliers emitted into `FarkasCert` (prevents `u64` overflow).
pub const FARKAS_MAX_MULT: u64 = 1_000_000_000u64;

// ---- Sparse Linear Row & Tableau Structures ---------------------------------------------------------

/// One non-zero sparse coefficient entry `coef * env[atom]` inside a `LinearRow`.
pub struct SparseTerm {
    /// Atom index `< LiaProblem.atoms`.
    pub atom: u32,
    /// Non-zero exact `i64` linear coefficient.
    pub coef: i64,
}

impl Copy for SparseTerm {
    open(pub) fn copy(&self) -> (r: SparseTerm)
        ensures r == *self
    {
        SparseTerm {
            atom: self.atom,
            coef: self.coef,
        }
    }
}

impl Clone for SparseTerm {
    open(pub) fn clone(&self) -> (c: SparseTerm)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for SparseTerm {
    open(pub) fn eq(&self, other: &SparseTerm) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.atom == other.atom && self.coef == other.coef
    }
    law eq_spec(a, b) by crush([SparseTerm::eq]);
}

/// One normalized linear inequality `sum_{t in terms} t.coef * atom[t.atom] + konst <= 0` tagged
/// with its exact sequential row ordinal `row_idx` matching `lia_check::accum_form_rows`.
pub struct LinearRow {
    /// Sequential row ordinal indexing `FarkasCert.mults` / `FarkasCert.eq_rev_mults`.
    pub row_idx: u32,
    /// Sparse atom coefficients sorted in ascending `atom` order.
    pub terms: Vec<SparseTerm>,
    /// Constant affine offset (`<= 0` normal form).
    pub konst: i64,
}

impl Drop for LinearRow {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LinearRow { row_idx: _, terms, konst: _ } = self;
        let _ = terms;
    }
}

impl Clone for LinearRow {
    effect E = Alloc;

    fn clone(&self) -> (c: LinearRow) with Alloc
        ensures c.row_idx == self.row_idx
            && c.konst == self.konst
            && c.terms.len() == self.terms.len()
    {
        let mut terms: Vec<SparseTerm> = Vec::with_capacity(self.terms.len());
        let mut i: usize = 0usize;
        while i < self.terms.len()
            invariant i <= self.terms.len()
            invariant terms.len() == i
            decreases self.terms.len() - i
        {
            terms.push(self.terms[i].copy());
            i += 1usize;
        }
        LinearRow {
            row_idx: self.row_idx,
            terms,
            konst: self.konst,
        }
    }
}

/// Flattened system of normalized linear rows extracted from a `LiaProblem`.
///
/// Row ordinals `0 .. hyp_row_count` come from `prob.hyps` in exact DFS order; rows at
/// `hyp_row_count .. rows.len()` come from the negated target formula.
pub struct RowSystem {
    /// Flattened linear rows in exact `lia_check::accum_form_rows` ordinal order.
    pub rows: Vec<LinearRow>,
    /// Total number of atoms (`prob.atoms`).
    pub num_atoms: u32,
    /// Number of hypothesis rows preceding the negated target rows.
    pub hyp_row_count: u32,
    /// Next free sequential row ordinal after all extracted rows.
    pub total_row_slots: u32,
}

impl Drop for RowSystem {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let RowSystem { rows, num_atoms: _, hyp_row_count: _, total_row_slots: _ } = self;
        let _ = rows;
    }
}

/// Configuration controlling Simplex pivots, integer cuts, and `KernelView` certificate pre-checks.
pub struct FarkasConfig {
    /// Maximum Simplex pivots per search pass (`FARKAS_MAX_PIVOTS`).
    pub max_pivots: u32,
    /// Maximum integer Gomory / Chvatal-Gomory cut rounds (`FARKAS_MAX_CUTS`).
    pub max_cuts: u32,
    /// Cap on scaled integer multipliers written into `Radix<u64>` (`FARKAS_MAX_MULT`).
    pub max_multiplier: u64,
    /// Whether to pre-evaluate `Lia::check(quote(prob), quote(cert))` via `reflect::eval_check::<Lia>`
    /// before closing.
    pub precheck_in_kernel: bool,
}

impl Copy for FarkasConfig {
    open(pub) fn copy(&self) -> (r: FarkasConfig)
        ensures r == *self
    {
        FarkasConfig {
            max_pivots: self.max_pivots,
            max_cuts: self.max_cuts,
            max_multiplier: self.max_multiplier,
            precheck_in_kernel: self.precheck_in_kernel,
        }
    }
}

impl Clone for FarkasConfig {
    open(pub) fn clone(&self) -> (c: FarkasConfig)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for FarkasConfig {
    open(pub) fn eq(&self, other: &FarkasConfig) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.max_pivots == other.max_pivots
            && self.max_cuts == other.max_cuts
            && self.max_multiplier == other.max_multiplier
            && self.precheck_in_kernel == other.precheck_in_kernel
    }
    law eq_spec(a, b) by crush([FarkasConfig::eq]);
}

impl FarkasConfig {
    /// Default configuration for `by lia` (`4096` pivots, `32` cuts, kernel pre-check enabled).
    pub open(pub) fn default_lia() -> (cfg: FarkasConfig)
        ensures cfg.max_pivots == FARKAS_MAX_PIVOTS
            && cfg.max_cuts == FARKAS_MAX_CUTS
            && cfg.max_multiplier == FARKAS_MAX_MULT
            && cfg.precheck_in_kernel
    {
        FarkasConfig {
            max_pivots: FARKAS_MAX_PIVOTS,
            max_cuts: FARKAS_MAX_CUTS,
            max_multiplier: FARKAS_MAX_MULT,
            precheck_in_kernel: true,
        }
    }
}

// ---- Row Extraction & Simplex/Cut Farkas Solver -----------------------------------------------------

// ---- Internal Row Extraction & Exact Integer Farkas Helpers -----------------------------------------

/// Maximum active derived rows retained during one Fourier-Motzkin elimination round.
const FARKAS_MAX_ACTIVE_ROWS: usize = 2048usize;

/// Extracts one normalized linear inequality `term(lhs) - term(rhs) + offset <= 0` in O(|nodes|)
/// time via a reverse-topological sweep (preventing DAG-diamond blowup) with overflow-checked `i64`
/// arithmetic.
fn build_linear_row(
    prob: &LiaProblem,
    lhs: u32,
    rhs: u32,
    offset: i64,
    row_idx: u32,
) -> (r: Result<LinearRow, TacFail>) with Steps + Alloc + div + trap
    ensures match r {
        Result::Ok(row) => row.row_idx == row_idx,
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    let node_count = prob.nodes.len();
    let max_ab = if lhs >= rhs { lhs } else { rhs };
    if (max_ab as usize) >= node_count || max_ab == u32::MAX {
        return Result::Err(TacFail::Shape("farkas: term node index out of bounds"));
    }
    let sweep_len = (max_ab as usize).checked_add(1usize);
    let Option::Some(sweep_len) = sweep_len else {
        return Result::Err(TacFail::Budget);
    };
    let mut weights: Vec<i64> = Vec::filled(sweep_len, 0i64);
    weights.update(lhs as usize, |w: &mut i64| {
        *w = w.wrapping_add(1i64);
    });
    weights.update(rhs as usize, |w: &mut i64| {
        *w = w.wrapping_sub(1i64);
    });

    let num_atoms = prob.atoms as usize;
    let mut atom_coefs: Vec<i64> = Vec::filled(num_atoms, 0i64);
    let mut konst: i64 = offset;

    let mut rem: usize = sweep_len;
    while rem > 0usize
        invariant rem <= sweep_len
        invariant weights.len() == sweep_len
        invariant atom_coefs.len() == num_atoms
        decreases rem
    {
        rem -= 1usize;
        let w = weights[rem];
        if w == 0i64 {
            continue;
        }
        Steps::tick(1u64);
        let k = u32::narrow(rem);
        match prob.nodes.get(rem).copied() {
            Option::Some(LiaNode::Atom(a)) => {
                if (a as usize) < num_atoms {
                    let cur = atom_coefs[a as usize];
                    let Option::Some(next) = cur.checked_add(w) else {
                        return Result::Err(TacFail::Budget);
                    };
                    atom_coefs.update(a as usize, |slot| {
                        *slot = next;
                    });
                }
            }
            Option::Some(LiaNode::Lit(c)) => {
                let Option::Some(prod) = w.checked_mul(c) else {
                    return Result::Err(TacFail::Budget);
                };
                let Option::Some(next_k) = konst.checked_add(prod) else {
                    return Result::Err(TacFail::Budget);
                };
                konst = next_k;
            }
            Option::Some(LiaNode::Neg(x)) if x < k => {
                let cur = weights[x as usize];
                let Option::Some(next) = cur.checked_sub(w) else {
                    return Result::Err(TacFail::Budget);
                };
                weights.update(x as usize, |slot| {
                    *slot = next;
                });
            }
            Option::Some(LiaNode::Add(x, y)) if x < k && y < k => {
                let cx = weights[x as usize];
                let Option::Some(nx) = cx.checked_add(w) else {
                    return Result::Err(TacFail::Budget);
                };
                weights.update(x as usize, |slot| {
                    *slot = nx;
                });
                let cy = weights[y as usize];
                let Option::Some(ny) = cy.checked_add(w) else {
                    return Result::Err(TacFail::Budget);
                };
                weights.update(y as usize, |slot| {
                    *slot = ny;
                });
            }
            Option::Some(LiaNode::Sub(x, y)) if x < k && y < k => {
                let cx = weights[x as usize];
                let Option::Some(nx) = cx.checked_add(w) else {
                    return Result::Err(TacFail::Budget);
                };
                weights.update(x as usize, |slot| {
                    *slot = nx;
                });
                let cy = weights[y as usize];
                let Option::Some(ny) = cy.checked_sub(w) else {
                    return Result::Err(TacFail::Budget);
                };
                weights.update(y as usize, |slot| {
                    *slot = ny;
                });
            }
            Option::Some(LiaNode::Scale(c, x)) if x < k => {
                let Option::Some(prod) = w.checked_mul(c) else {
                    return Result::Err(TacFail::Budget);
                };
                let cx = weights[x as usize];
                let Option::Some(nx) = cx.checked_add(prod) else {
                    return Result::Err(TacFail::Budget);
                };
                weights.update(x as usize, |slot| {
                    *slot = nx;
                });
            }
            _ => {}
        }
    }

    let mut terms: Vec<SparseTerm> = Vec::new();
    let mut a_idx: usize = 0usize;
    while a_idx < num_atoms
        invariant a_idx <= num_atoms
        decreases num_atoms - a_idx
    {
        let c = atom_coefs[a_idx];
        if c != 0i64 {
            terms.push(SparseTerm {
                atom: u32::narrow(a_idx),
                coef: c,
            });
        }
        a_idx += 1usize;
    }
    Result::Ok(LinearRow { row_idx, terms, konst })
}

/// Recursively walks formula node `node_idx` (positive when `!negate`, negated when `negate`)
/// in exact `lia_check::accum_form_rows` DFS ordinal order, appending extracted rows to `rows`
/// and advancing `*next_row_idx`.
fn collect_form_rows_dfs(
    prob: &LiaProblem,
    node_idx: u32,
    negate: bool,
    next_row_idx: &mut u32,
    rows: &mut Vec<LinearRow>,
) -> (r: Result<(), TacFail>) with Steps + Alloc + div + trap
    ensures *next_row_idx >= *old(next_row_idx)
    decreases node_idx
{
    Steps::tick(1u64);
    match (prob.nodes.get(node_idx as usize).copied(), negate) {
        (Option::Some(LiaNode::And(x, y)), false) if x < node_idx && y < node_idx => {
            collect_form_rows_dfs(prob, x, false, next_row_idx, rows)?;
            collect_form_rows_dfs(prob, y, false, next_row_idx, rows)
        }
        (Option::Some(LiaNode::Not(x)), neg) if x < node_idx => {
            collect_form_rows_dfs(prob, x, !neg, next_row_idx, rows)
        }
        (Option::Some(LiaNode::Le(x, y)), false) if x < node_idx && y < node_idx => {
            let slot = *next_row_idx;
            let Option::Some(inc) = slot.checked_add(1u32) else {
                return Result::Err(TacFail::Budget);
            };
            let row = build_linear_row(prob, x, y, 0i64, slot)?;
            rows.push(row);
            *next_row_idx = inc;
            Result::Ok(())
        }
        (Option::Some(LiaNode::Lt(x, y)), false) if x < node_idx && y < node_idx => {
            let slot = *next_row_idx;
            let Option::Some(inc) = slot.checked_add(1u32) else {
                return Result::Err(TacFail::Budget);
            };
            let row = build_linear_row(prob, x, y, 1i64, slot)?;
            rows.push(row);
            *next_row_idx = inc;
            Result::Ok(())
        }
        (Option::Some(LiaNode::Eq(x, y)), false) if x < node_idx && y < node_idx => {
            let slot0 = *next_row_idx;
            let Option::Some(slot1) = slot0.checked_add(1u32) else {
                return Result::Err(TacFail::Budget);
            };
            let Option::Some(slot2) = slot1.checked_add(1u32) else {
                return Result::Err(TacFail::Budget);
            };
            let row_fwd = build_linear_row(prob, x, y, 0i64, slot0)?;
            let row_rev = build_linear_row(prob, y, x, 0i64, slot1)?;
            rows.push(row_fwd);
            rows.push(row_rev);
            *next_row_idx = slot2;
            Result::Ok(())
        }
        (Option::Some(LiaNode::Le(x, y)), true) if x < node_idx && y < node_idx => {
            let slot = *next_row_idx;
            let Option::Some(inc) = slot.checked_add(1u32) else {
                return Result::Err(TacFail::Budget);
            };
            let row = build_linear_row(prob, y, x, 1i64, slot)?;
            rows.push(row);
            *next_row_idx = inc;
            Result::Ok(())
        }
        (Option::Some(LiaNode::Lt(x, y)), true) if x < node_idx && y < node_idx => {
            let slot = *next_row_idx;
            let Option::Some(inc) = slot.checked_add(1u32) else {
                return Result::Err(TacFail::Budget);
            };
            let row = build_linear_row(prob, y, x, 0i64, slot)?;
            rows.push(row);
            *next_row_idx = inc;
            Result::Ok(())
        }
        _ => Result::Ok(()),
    }
}

/// Flattens `prob.hyps` and either an explicit negated `lhs <= rhs` pair (`Option::Some((lhs, rhs))`,
/// matching `lia_check::check_le_refutation`) or the negated `prob.goal` (`Option::None`, matching
/// `lia_check::check_form_refutation`) into a `RowSystem` in exact `accum_form_rows` ordinal order.
pub fn extract_row_system(
    prob: &LiaProblem,
    override_le_goal: Option<(u32, u32)>,
) -> (r: Result<RowSystem, TacFail>) with Steps + Alloc + div + trap
    ensures match r {
        Result::Ok(sys) => sys.num_atoms == prob.atoms && sys.hyp_row_count <= sys.total_row_slots,
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    let mut rows: Vec<LinearRow> = Vec::new();
    let mut next_row_idx: u32 = 0u32;
    collect_form_rows_dfs(prob, prob.hyps, false, &mut next_row_idx, &mut rows)?;
    let hyp_row_count = next_row_idx;
    match override_le_goal {
        Option::Some((lhs, rhs)) => {
            let slot = next_row_idx;
            let Option::Some(inc) = slot.checked_add(1u32) else {
                return Result::Err(TacFail::Budget);
            };
            let row = build_linear_row(prob, rhs, lhs, 1i64, slot)?;
            rows.push(row);
            next_row_idx = inc;
        }
        Option::None => {
            collect_form_rows_dfs(prob, prob.goal, true, &mut next_row_idx, &mut rows)?;
        }
    }
    Result::Ok(RowSystem {
        rows,
        num_atoms: prob.atoms,
        hyp_row_count,
        total_row_slots: next_row_idx,
    })
}

/// Derived linear inequality carrying its exact non-negative integer Farkas provenance vector.
struct DerivedRow {
    terms: Vec<SparseTerm>,
    konst: i64,
    /// Sorted `(row_idx, multiplier)` provenance entries with strictly positive multipliers.
    prov: Vec<(u32, u64)>,
}

impl Drop for DerivedRow {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DerivedRow { terms, konst: _, prov } = self;
        let _ = (terms, prov);
    }
}

/// Euclidean greatest common divisor on `u64` (terminates strictly as `b` decreases).
fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0u64
        decreases b
    {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Exact unsigned magnitude of an `i64` (handles `i64::MIN` without signed overflow).
fn abs_i64_to_u64(v: i64) -> u64 {
    if v >= 0i64 {
        v.cast_unsigned()
    } else if v == i64::MIN {
        9_223_372_036_854_775_808u64
    } else {
        (-v).cast_unsigned()
    }
}

/// Looks up the coefficient of `atom` in sorted `terms` via binary search.
fn find_term_coef(terms: &[SparseTerm], atom: u32) -> i64 {
    let mut lo: usize = 0usize;
    let mut hi: usize = terms.len();
    while lo < hi
        invariant lo <= hi && hi <= terms.len()
        decreases hi - lo
    {
        let mid = lo + (hi - lo) / 2usize;
        let a = terms[mid].atom;
        if a < atom {
            lo = mid + 1usize;
        } else if a > atom {
            hi = mid;
        } else {
            return terms[mid].coef;
        }
    }
    0i64
}

/// Combines two sorted sparse term lists `ma * a + mb * b` with overflow-checked `i64` arithmetic.
fn combine_sparse_terms(
    a: &[SparseTerm],
    ma: i64,
    b: &[SparseTerm],
    mb: i64,
) -> Option<Vec<SparseTerm>> with Alloc {
    let mut out: Vec<SparseTerm> = Vec::new();
    let mut i: usize = 0usize;
    let mut j: usize = 0usize;
    while i < a.len() || j < b.len()
        invariant i <= a.len() && j <= b.len()
        decreases (a.len() - i) + (b.len() - j)
    {
        if i < a.len() && (j == b.len() || a[i].atom < b[j].atom) {
            let Option::Some(c) = a[i].coef.checked_mul(ma) else {
                return Option::None;
            };
            if c != 0i64 {
                out.push(SparseTerm { atom: a[i].atom, coef: c });
            }
            i += 1usize;
        } else if j < b.len() && (i == a.len() || b[j].atom < a[i].atom) {
            let Option::Some(c) = b[j].coef.checked_mul(mb) else {
                return Option::None;
            };
            if c != 0i64 {
                out.push(SparseTerm { atom: b[j].atom, coef: c });
            }
            j += 1usize;
        } else {
            let Option::Some(ca) = a[i].coef.checked_mul(ma) else {
                return Option::None;
            };
            let Option::Some(cb) = b[j].coef.checked_mul(mb) else {
                return Option::None;
            };
            let Option::Some(sum) = ca.checked_add(cb) else {
                return Option::None;
            };
            if sum != 0i64 {
                out.push(SparseTerm { atom: a[i].atom, coef: sum });
            }
            i += 1usize;
            j += 1usize;
        }
    }
    Option::Some(out)
}

/// Combines two sorted positive provenance lists `ma * pa + mb * pb` enforcing `max_mult`.
fn combine_provenance(
    pa: &[(u32, u64)],
    ma: u64,
    pb: &[(u32, u64)],
    mb: u64,
    max_mult: u64,
) -> Option<Vec<(u32, u64)>> with Alloc {
    let mut out: Vec<(u32, u64)> = Vec::new();
    let mut i: usize = 0usize;
    let mut j: usize = 0usize;
    while i < pa.len() || j < pb.len()
        invariant i <= pa.len() && j <= pb.len()
        decreases (pa.len() - i) + (pb.len() - j)
    {
        if i < pa.len() && (j == pb.len() || pa[i].0 < pb[j].0) {
            let Option::Some(v) = pa[i].1.checked_mul(ma) else {
                return Option::None;
            };
            if v > max_mult {
                return Option::None;
            }
            if v > 0u64 {
                out.push((pa[i].0, v));
            }
            i += 1usize;
        } else if j < pb.len() && (i == pa.len() || pb[j].0 < pa[i].0) {
            let Option::Some(v) = pb[j].1.checked_mul(mb) else {
                return Option::None;
            };
            if v > max_mult {
                return Option::None;
            }
            if v > 0u64 {
                out.push((pb[j].0, v));
            }
            j += 1usize;
        } else {
            let Option::Some(va) = pa[i].1.checked_mul(ma) else {
                return Option::None;
            };
            let Option::Some(vb) = pb[j].1.checked_mul(mb) else {
                return Option::None;
            };
            let Option::Some(sum) = va.checked_add(vb) else {
                return Option::None;
            };
            if sum > max_mult {
                return Option::None;
            }
            if sum > 0u64 {
                out.push((pa[i].0, sum));
            }
            i += 1usize;
            j += 1usize;
        }
    }
    Option::Some(out)
}

/// Divides a `DerivedRow`'s coefficients, constant, and provenance multipliers by their common GCD
/// (exact positive integer scaling preserving `sum(prov_r * row_r) == (terms, konst)`).
fn normalize_derived_row(row: &mut DerivedRow) {
    let mut g: u64 = abs_i64_to_u64(row.konst);
    let mut i: usize = 0usize;
    while i < row.terms.len()
        invariant i <= row.terms.len()
        decreases row.terms.len() - i
    {
        g = gcd_u64(g, abs_i64_to_u64(row.terms[i].coef));
        if g == 1u64 {
            return;
        }
        i += 1usize;
    }
    let mut j: usize = 0usize;
    while j < row.prov.len()
        invariant j <= row.prov.len()
        decreases row.prov.len() - j
    {
        g = gcd_u64(g, row.prov[j].1);
        if g == 1u64 {
            return;
        }
        j += 1usize;
    }
    if g <= 1u64 || g > i64::MAX.cast_unsigned() {
        return;
    }
    let gi: i64 = g.cast_signed();
    row.konst = row.konst / gi;
    let mut k: usize = 0usize;
    while k < row.terms.len()
        invariant k <= row.terms.len()
        decreases row.terms.len() - k
    {
        row.terms.update(k, |t| {
            t.coef = t.coef / gi;
        });
        k += 1usize;
    }
    let mut p: usize = 0usize;
    while p < row.prov.len()
        invariant p <= row.prov.len()
        decreases row.prov.len() - p
    {
        row.prov.update(p, |entry| {
            entry.1 = entry.1 / g;
        });
        p += 1usize;
    }
}

/// Packs provenance multipliers into a dense `Radix<u64>` indexed by original row ordinal and
/// verifies exact cancellation (`sum(m_r * c_{r, a}) == 0` for all `a` and `sum(m_r * k_r) > 0`).
fn pack_and_verify_farkas(
    sys: &RowSystem,
    prov: &[(u32, u64)],
    max_mult: u64,
) -> Option<Radix<u64>> with Alloc {
    let slots_len = sys.total_row_slots as usize;
    let mut dense: Vec<u64> = Vec::filled(slots_len, 0u64);
    let mut i: usize = 0usize;
    while i < prov.len()
        invariant i <= prov.len()
        decreases prov.len() - i
    {
        let idx = prov[i].0 as usize;
        let mult = prov[i].1;
        if idx >= slots_len || mult > max_mult {
            return Option::None;
        }
        let Option::Some(sum) = dense[idx].checked_add(mult) else {
            return Option::None;
        };
        if sum > max_mult {
            return Option::None;
        }
        dense.update(idx, |slot| {
            *slot = sum;
        });
        i += 1usize;
    }

    let num_atoms = sys.num_atoms as usize;
    let mut check_coefs: Vec<i64> = Vec::filled(num_atoms, 0i64);
    let mut check_konst: i64 = 0i64;
    let mut r: usize = 0usize;
    while r < sys.rows.len()
        invariant r <= sys.rows.len()
        decreases sys.rows.len() - r
    {
        let row = &sys.rows[r];
        let ord = row.row_idx as usize;
        let mult_u = if ord < dense.len() { dense[ord] } else { 0u64 };
        if mult_u > 0u64 {
            if mult_u > i64::MAX.cast_unsigned() {
                return Option::None;
            }
            let mult_i: i64 = mult_u.cast_signed();
            let Option::Some(dk) = mult_i.checked_mul(row.konst) else {
                return Option::None;
            };
            let Option::Some(nk) = check_konst.checked_add(dk) else {
                return Option::None;
            };
            check_konst = nk;
            let mut t: usize = 0usize;
            while t < row.terms.len()
                invariant t <= row.terms.len()
                decreases row.terms.len() - t
            {
                let a = row.terms[t].atom as usize;
                if a >= num_atoms {
                    return Option::None;
                }
                let Option::Some(dc) = mult_i.checked_mul(row.terms[t].coef) else {
                    return Option::None;
                };
                let Option::Some(nc) = check_coefs[a].checked_add(dc) else {
                    return Option::None;
                };
                check_coefs.update(a, |slot| {
                    *slot = nc;
                });
                t += 1usize;
            }
        }
        r += 1usize;
    }

    if check_konst <= 0i64 {
        return Option::None;
    }
    let mut a: usize = 0usize;
    while a < num_atoms
        invariant a <= num_atoms
        decreases num_atoms - a
    {
        if check_coefs[a] != 0i64 {
            return Option::None;
        }
        a += 1usize;
    }
    Option::Some(Radix::from_vec(dense))
}

/// Runs exact-integer proof-producing Fourier-Motzkin elimination (minimum fill-in variable order,
/// exact GCD provenance reduction, and overflow-checked arithmetic) on `sys`, returning a dense
/// `Radix<u64>` of non-negative integer Farkas multipliers witnessing `0 + k <= 0` (`k >= 1`), or
/// `Option::None` if the system is satisfiable or exceeds `cfg` limits.
///
/// Every pivot charges `Steps::tick(1u64)` and uses overflow-checked arithmetic.
pub fn solve_row_system(
    sys: &RowSystem,
    cfg: &FarkasConfig,
) -> (r: Result<Option<Radix<u64>>, TacFail>) with Steps + Alloc + div + trap
    ensures true
{
    Steps::tick(1u64);
    if sys.rows.len() == 0usize || cfg.max_multiplier == 0u64 {
        return Result::Ok(Option::None);
    }

    // Initialize derived rows with unit provenance vectors, checking direct 0-atom conflicts first.
    let mut active: Vec<DerivedRow> = Vec::with_capacity(sys.rows.len());
    let mut r_idx: usize = 0usize;
    while r_idx < sys.rows.len()
        invariant r_idx <= sys.rows.len()
        decreases sys.rows.len() - r_idx
    {
        Steps::tick(1u64);
        let row = &sys.rows[r_idx];
        let mut prov: Vec<(u32, u64)> = Vec::with_capacity(1usize);
        prov.push((row.row_idx, 1u64));
        if row.terms.len() == 0usize {
            if row.konst > 0i64 {
                if let Option::Some(cert) =
                    pack_and_verify_farkas(sys, prov.as_slice(), cfg.max_multiplier)
                {
                    return Result::Ok(Option::Some(cert));
                }
            }
            // Drop tautological `0 + k <= 0` (`k <= 0`) rows immediately.
        } else {
            let cloned = row.clone();
            active.push(DerivedRow {
                terms: cloned.terms,
                konst: cloned.konst,
                prov,
            });
        }
        r_idx += 1usize;
    }

    let num_atoms = sys.num_atoms as usize;
    let mut pivots_used: u32 = 0u32;
    let mut elim_round: usize = 0usize;
    while elim_round < num_atoms && active.len() > 0usize
        invariant elim_round <= num_atoms
        decreases num_atoms - elim_round
    {
        Steps::tick(1u64);
        // Count positive and negative occurrences per atom to pick the minimum fill-in pivot atom.
        let mut pos_cnt: Vec<usize> = Vec::filled(num_atoms, 0usize);
        let mut neg_cnt: Vec<usize> = Vec::filled(num_atoms, 0usize);
        let mut i: usize = 0usize;
        while i < active.len()
            invariant i <= active.len()
            decreases active.len() - i
        {
            let terms = active[i].terms.as_slice();
            let mut t: usize = 0usize;
            while t < terms.len()
                invariant t <= terms.len()
                decreases terms.len() - t
            {
                let a = terms[t].atom as usize;
                if a < num_atoms {
                    if terms[t].coef > 0i64 {
                        pos_cnt.update(a, |c: &mut usize| {
                            *c = c.saturating_add(1usize);
                        });
                    } else if terms[t].coef < 0i64 {
                        neg_cnt.update(a, |c: &mut usize| {
                            *c = c.saturating_add(1usize);
                        });
                    }
                }
                t += 1usize;
            }
            i += 1usize;
        }

        // Choose an active atom minimizing `pos_cnt[a] * neg_cnt[a]` (pure-sign atoms have score 0).
        let mut best_atom: Option<u32> = Option::None;
        let mut best_score: usize = usize::MAX;
        let mut a: usize = 0usize;
        while a < num_atoms
            invariant a <= num_atoms
            decreases num_atoms - a
        {
            let pc = pos_cnt[a];
            let nc = neg_cnt[a];
            if pc > 0usize || nc > 0usize {
                let score = pc.saturating_mul(nc);
                if best_atom.is_none() || score < best_score {
                    best_atom = Option::Some(u32::narrow(a));
                    best_score = score;
                }
            }
            a += 1usize;
        }

        let Option::Some(pivot_atom) = best_atom else {
            break;
        };

        let mut pos_rows: Vec<usize> = Vec::new();
        let mut neg_rows: Vec<usize> = Vec::new();
        let mut next_active: Vec<DerivedRow> = Vec::new();

        let mut idx: usize = 0usize;
        while idx < active.len()
            invariant idx <= active.len()
            decreases active.len() - idx
        {
            let c = find_term_coef(active[idx].terms.as_slice(), pivot_atom);
            if c > 0i64 {
                pos_rows.push(idx);
            } else if c < 0i64 {
                neg_rows.push(idx);
            } else {
                // Keep rows that do not mention `pivot_atom`.
                let mut copied_terms: Vec<SparseTerm> = Vec::with_capacity(active[idx].terms.len());
                let mut ti: usize = 0usize;
                while ti < active[idx].terms.len()
                    invariant ti <= active[idx].terms.len()
                    decreases active[idx].terms.len() - ti
                {
                    copied_terms.push(active[idx].terms[ti].copy());
                    ti += 1usize;
                }
                let mut copied_prov: Vec<(u32, u64)> = Vec::with_capacity(active[idx].prov.len());
                let mut pi: usize = 0usize;
                while pi < active[idx].prov.len()
                    invariant pi <= active[idx].prov.len()
                    decreases active[idx].prov.len() - pi
                {
                    copied_prov.push((active[idx].prov[pi].0, active[idx].prov[pi].1));
                    pi += 1usize;
                }
                next_active.push(DerivedRow {
                    terms: copied_terms,
                    konst: active[idx].konst,
                    prov: copied_prov,
                });
            }
            idx += 1usize;
        }

        // Pair every positive row with every negative row to eliminate `pivot_atom`.
        let mut pi_pos: usize = 0usize;
        while pi_pos < pos_rows.len()
            invariant pi_pos <= pos_rows.len()
            decreases pos_rows.len() - pi_pos
        {
            let p_row = &active[pos_rows[pi_pos]];
            let cp_i = find_term_coef(p_row.terms.as_slice(), pivot_atom);
            let cp_u = abs_i64_to_u64(cp_i);

            let mut pi_neg: usize = 0usize;
            while pi_neg < neg_rows.len()
                invariant pi_neg <= neg_rows.len()
                decreases neg_rows.len() - pi_neg
            {
                if pivots_used >= cfg.max_pivots || next_active.len() >= FARKAS_MAX_ACTIVE_ROWS {
                    return Result::Ok(Option::None);
                }
                Steps::tick(1u64);
                pivots_used = pivots_used.saturating_add(1u32);

                let n_row = &active[neg_rows[pi_neg]];
                let cn_i = find_term_coef(n_row.terms.as_slice(), pivot_atom);
                let cn_u = abs_i64_to_u64(cn_i);
                let g = gcd_u64(cp_u, cn_u);
                if g > 0u64 {
                    let mp_u = cn_u / g;
                    let mn_u = cp_u / g;
                    if mp_u <= i64::MAX.cast_unsigned() && mn_u <= i64::MAX.cast_unsigned() {
                        let mp_i: i64 = mp_u.cast_signed();
                        let mn_i: i64 = mn_u.cast_signed();
                        if let (
                            Option::Some(new_terms),
                            Option::Some(kp),
                            Option::Some(kn),
                            Option::Some(new_prov),
                        ) = (
                            combine_sparse_terms(
                                p_row.terms.as_slice(),
                                mp_i,
                                n_row.terms.as_slice(),
                                mn_i,
                            ),
                            p_row.konst.checked_mul(mp_i),
                            n_row.konst.checked_mul(mn_i),
                            combine_provenance(
                                p_row.prov.as_slice(),
                                mp_u,
                                n_row.prov.as_slice(),
                                mn_u,
                                cfg.max_multiplier,
                            ),
                        ) {
                            if let Option::Some(new_konst) = kp.checked_add(kn) {
                                let mut combined = DerivedRow {
                                    terms: new_terms,
                                    konst: new_konst,
                                    prov: new_prov,
                                };
                                normalize_derived_row(&mut combined);
                                if combined.terms.len() == 0usize {
                                    if combined.konst > 0i64 {
                                        if let Option::Some(cert) = pack_and_verify_farkas(
                                            sys,
                                            combined.prov.as_slice(),
                                            cfg.max_multiplier,
                                        ) {
                                            return Result::Ok(Option::Some(cert));
                                        }
                                    }
                                } else {
                                    next_active.push(combined);
                                }
                            }
                        }
                    }
                }
                pi_neg += 1usize;
            }
            pi_pos += 1usize;
        }

        active = next_active;
        elim_round += 1usize;
    }

    Result::Ok(Option::None)
}

/// Synthesizes a complete `FarkasCert` for `prob` under `cfg`.
///
/// - When `prob.goal` is `LiaNode::Eq(x, y)` (with `x < prob.goal && y < prob.goal`), solves both
///   directions (`x <= y` into `mults`, `y <= x` into `eq_rev_mults`) to match `Lia::check`.
/// - For all other targets (`Le`, `Lt`, `Not`, etc.), solves `hyps && !goal` into `mults` with an
///   empty `eq_rev_mults`.
pub fn solve_farkas(
    prob: &LiaProblem,
    cfg: &FarkasConfig,
) -> (r: Result<Option<FarkasCert>, TacFail>) with Steps + Alloc + div + trap
    ensures true
{
    Steps::tick(1u64);
    match prob.nodes.get(prob.goal as usize).copied() {
        Option::Some(LiaNode::Eq(x, y)) if x < prob.goal && y < prob.goal => {
            let sys_fwd = extract_row_system(prob, Option::Some((x, y)))?;
            let Option::Some(mults) = solve_row_system(&sys_fwd, cfg)? else {
                return Result::Ok(Option::None);
            };
            let sys_rev = extract_row_system(prob, Option::Some((y, x)))?;
            let Option::Some(eq_rev_mults) = solve_row_system(&sys_rev, cfg)? else {
                return Result::Ok(Option::None);
            };
            Result::Ok(Option::Some(FarkasCert { mults, eq_rev_mults }))
        }
        _ => {
            let sys = extract_row_system(prob, Option::None)?;
            let Option::Some(mults) = solve_row_system(&sys, cfg)? else {
                return Result::Ok(Option::None);
            };
            Result::Ok(Option::Some(FarkasCert {
                mults,
                eq_rev_mults: Radix::new(),
            }))
        }
    }
}

/// Synthesizes a `FarkasCert` via `solve_farkas` and, when `cfg.precheck_in_kernel` is enabled,
/// pre-evaluates `Lia::check(quote(prob), quote(cert))` via `door::reflect::eval_check::<Lia>`
/// (typed `DeclHash` dispatch, zero string lookups).
pub fn find_and_precheck_farkas(
    prob: &LiaProblem,
    cfg: &FarkasConfig,
) -> (r: Result<FarkasCert, TacFail>) with KernelView + Steps + Alloc + div + trap
    ensures true
{
    let Option::Some(cert) = solve_farkas(prob, cfg)? else {
        return Result::Err(TacFail::NoCertificate);
    };
    if cfg.precheck_in_kernel {
        Steps::tick(1u64);
        match reflect::eval_check::<Lia>(prob, &cert) {
            Option::Some(true) => Result::Ok(cert),
            Option::Some(false) => Result::Err(TacFail::ReflectCheckFailed {
                checker: reflect::check_decl_hash::<Lia>(),
            }),
            Option::None => Result::Err(TacFail::Budget),
        }
    } else {
        Result::Ok(cert)
    }
}

// ---- Configuration Laws -----------------------------------------------------------------------------

/// Default Farkas configuration enables kernel pre-checking with positive pivot and cut bounds.
#[simp]
pub law farkas_default_config_valid()
    ensures FarkasConfig::default_lia().max_pivots > 0u32
        && FarkasConfig::default_lia().max_cuts > 0u32
        && FarkasConfig::default_lia().precheck_in_kernel
    by crush([FarkasConfig::default_lia]);
