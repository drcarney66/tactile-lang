//! Symbolic operations, patterns, rewrite rules, `sym_eval`, `rule_valid`, and `rule_check` (`pcb/sim/rule.tl`).
//!
//! Ghost-only definitions and theorems bound 1-to-1 to `pcb/lean/Sim.lean` (`Pcb.SymOp`,
//! `Pcb.SymPat`, `Pcb.SymPats`, `Pcb.Rule`, `Pcb.ScalarSort`, `Pcb.SymEnv`, `Pcb.symEvalOp`,
//! `Pcb.lookupSymVars`, `Pcb.sym_eval`, `Pcb.sym_eval_list`, `Pcb.ruleSideHolds`, `Pcb.rule_valid`,
//! `Pcb.symOpSorts`, `Pcb.litFitsSort`, `Pcb.patIsMaskedAt`, `Pcb.findPow2Below`, `Pcb.symNormOp`,
//! `Pcb.symNorm`, `Pcb.symNormList`, `Pcb.rule_check`, `Pcb.rule_check_sound`).
//!
//! (`numNested == 0`).

use crate::corelang::ext::{ExtRef, Exts, OpKey};
use crate::corelang::tok::TokPrim;
use crate::corelang::val::{Bin, CmpRel, Sg, W};
use crate::dialect::FunId;
use crate::radix::Radix;
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::proof::Proof;
use lang::seq::Seq;

// ============================================================================
// 1. Symbolic Operations (`SymOp`) & Unnested Patterns (`SymPat` / `SymPats`)
// ============================================================================

/// Symbolic operation vocabulary into which every dialect maps its operations (`Pcb.SymOp`).
///
/// Checked and wrapping operations share the same reading (`Word`/`WordSg`), and `Index`/`IndexU`
/// share `Elem`, so `Sim` proves check elimination once a cited `NoTrap` rules out the source trap.
#[kernel("Pcb.SymOp")]
pub ghost enum SymOp {
    /// Unsigned/signless binary word operation (`Bin`, `W`).
    Word(Bin, W),
    /// Signed-sensitive binary word operation (`Div`, `Rem`, `Shr` with `Sg`, `W`).
    WordSg(Bin, Sg, W),
    /// Machine-word comparison (`CmpRel`, `Sg`, `W`).
    Cmp(CmpRel, Sg, W),
    /// Lossless zero or sign extension (`Sg`, `w_from`, `w_to`).
    Conv(Sg, W, W),
    /// Bitwise truncation (`w_from`, `w_to`).
    Trunc(W, W),
    /// Checked narrowing (`sg_from`, `w_from`, `sg_to`, `w_to`).
    Narrow(Sg, W, Sg, W),
    /// Bitwise word complement at width `W`.
    BitNot(W),
    /// Boolean negation.
    BoolNot,
    /// Conditional value selection.
    Select,
    /// Non-destructive aggregate field read at field index `idx`.
    Field(Nat),
    /// Linear aggregate field extraction at field index `idx`.
    Take(Nat),
    /// Aggregate field update at field index `idx`.
    SetField(Nat),
    /// Aggregate construction `(ty_ix, discr)`.
    Make(Nat, Nat),
    /// Aggregate discriminant read.
    Tag,
    /// Array splat of count `n`.
    ArrSplat(Nat),
    /// Array/slice element indexing (`Index` / `IndexU`).
    Elem,
    /// Array element functional update (`Update` / `UpdateU`).
    ElemUpd,
    /// Array/slice length query.
    Len,
    /// Contiguous sub-slice extraction.
    SubSlice,
    /// Memory load at element type index `ty`.
    Load(Nat),
    /// Memory store at element type index `ty`.
    Store(Nat),
    /// Pointer offset arithmetic at element type index `ty`.
    PtrAdd(Nat),
    /// Linear permission token primitive (`TokPrim`).
    TokOp(TokPrim),
    /// Slice view construction at element type index `ty`.
    SliceOf(Nat),
    /// First-class function reference literal `FunId`.
    FnRef(FunId),
    /// Userland `#[ext_op(def)]` extension operation identified by `OpKey`.
    Ext(OpKey),
}

impl SymOp {
    /// Structural boolean equality on `SymOp` (`Pcb.SymOp.beq`).
    #[kernel("Pcb.SymOp.beq")]
    pub fn beq(self, other: SymOp) -> (eq: bool)
        ensures eq <==> (self == other);

    /// `a.beq(b) == true` implies `a == b` (`Pcb.SymOp.eq_of_beq`).
    #[kernel("Pcb.SymOp.eq_of_beq")]
    pub law eq_of_beq(a: SymOp, b: SymOp)
        requires a.beq(b) == true
        ensures a == b;
}

/// Unnested symbolic rewrite pattern (`Pcb.SymPat`, `numNested == 0`).
#[kernel("Pcb.SymPat")]
pub ghost enum SymPat {
    /// Pattern variable index `i` looked up in `env: Radix<Nat>`.
    Var(Nat),
    /// Masked `Nat` constant literal `c`.
    Lit(Nat),
    /// Symbolic operation applied to unnested argument list `SymPats`.
    Op(SymOp, SymPats),
    /// Named ghost constant calculation `Calc(ext_ref, var_indices)`.
    Calc(ExtRef, Seq<Nat>),
}

/// Unnested argument list of `SymPat` nodes (`Pcb.SymPats`, `numNested == 0`).
#[kernel("Pcb.SymPats")]
pub ghost enum SymPats {
    /// Empty pattern argument list (`Pcb.SymPats.nil`).
    Nil,
    /// Head `SymPat` followed by tail `SymPats` (`Pcb.SymPats.cons`).
    Cons(SymPat, SymPats),
}

impl SymPat {
    /// Structural boolean equality on `SymPat` (`Pcb.SymPat.beq`).
    #[kernel("Pcb.SymPat.beq")]
    pub fn beq(self, other: SymPat) -> (eq: bool)
        ensures eq <==> (self == other);

    /// `a.beq(b) == true` implies `a == b` (`Pcb.SymPat.eq_of_beq`).
    #[kernel("Pcb.SymPat.eq_of_beq")]
    pub law eq_of_beq(a: SymPat, b: SymPat)
        requires a.beq(b) == true
        ensures a == b;
}

impl SymPats {
    /// Structural boolean equality on `SymPats` (`Pcb.SymPats.beq`).
    #[kernel("Pcb.SymPats.beq")]
    pub fn beq(self, other: SymPats) -> (eq: bool)
        ensures eq <==> (self == other);

    /// `a.beq(b) == true` implies `a == b` (`Pcb.SymPats.eq_of_beq`).
    #[kernel("Pcb.SymPats.eq_of_beq")]
    pub law eq_of_beq(a: SymPats, b: SymPats)
        requires a.beq(b) == true
        ensures a == b;
}

/// Symbolic rewrite or instruction-selection rule (`Pcb.Rule`).
/// Stated purely over `SymOp` / `sym_eval` with an optional ghost side-condition reference.
#[kernel("Pcb.Rule")]
pub ghost struct Rule {
    /// Left-hand source pattern.
    pub lhs: SymPat,
    /// Right-hand rewritten or selected target pattern.
    pub rhs: SymPat,
    /// Optional ghost side-condition predicate reference (`None` for unconditional rules).
    pub side: Option<ExtRef>,
}

// ============================================================================
// 2. Scalar Sorts, `SymEnv`, `sym_eval`, and `rule_valid`
// ============================================================================

/// Scalar sort discipline for symbolic `Rule` rewrites (`Pcb.ScalarSort`).
#[kernel("Pcb.ScalarSort")]
pub ghost enum ScalarSort {
    /// Concrete `w`-bit signless machine word (`Pcb.ScalarSort.word`).
    Word(W),
    /// Any machine word width (used for shift counts; `Pcb.ScalarSort.anyWord`).
    AnyWord,
    /// Boolean scalar represented as `0` or `1` (`Pcb.ScalarSort.bool`).
    Bool,
}

impl ScalarSort {
    /// Structural boolean equality on `ScalarSort` (`Pcb.ScalarSort.beq`).
    #[kernel("Pcb.ScalarSort.beq")]
    pub fn beq(self, other: ScalarSort) -> (eq: bool)
        ensures eq <==> (self == other);

    /// Whether `self` is a concrete sort (`Word(_)` or `Bool`; `Pcb.ScalarSort.isConcrete`).
    #[kernel("Pcb.ScalarSort.isConcrete")]
    pub fn is_concrete(self) -> bool;

    /// Sort subsumption `self <= other` (any `Word(_)` subsumes `AnyWord`; `Pcb.ScalarSort.subsumes`).
    #[kernel("Pcb.ScalarSort.subsumes")]
    pub fn subsumes(self, other: ScalarSort) -> bool;

    /// `a.beq(b) == true` implies `a == b` (`Pcb.ScalarSort.eq_of_beq`).
    #[kernel("Pcb.ScalarSort.eq_of_beq")]
    pub law eq_of_beq(a: ScalarSort, b: ScalarSort)
        requires a.beq(b) == true
        ensures a == b;
}

/// Interpretation of userland `#[ext_op]` scalar definitions, `Calc` helpers, and rule side conditions (`Pcb.SymEnv`).
#[kernel("Pcb.SymEnv")]
pub ghost struct SymEnv {
    /// Scalar evaluator for `SymOp::Ext(key)`.
    pub ext: ghost fn(OpKey, Seq<Nat>) -> Option<Nat>,
    /// Argument and output `ScalarSort` signature of `SymOp::Ext(key)`.
    pub ext_sorts: ghost fn(OpKey) -> Option<(Seq<ScalarSort>, ScalarSort)>,
    /// Evaluator for `SymPat::Calc(ref, vars)`.
    pub calc_fn: ghost fn(ExtRef, Seq<Nat>) -> Option<Nat>,
    /// Propositional side-condition semantics over `Radix<Nat>` valuations.
    pub side: ghost fn(ExtRef, Radix<Nat>) -> Prop,
    /// Decidable side-condition checker over literal valuations.
    pub check_side: ghost fn(ExtRef, Radix<Nat>) -> bool,
    /// Soundness proof that `check_side` implies `side` on any extending valuation.
    pub check_side_sound: Proof[
        forall r: ExtRef, lit_env: Radix<Nat>, val_env: Radix<Nat> {
            (forall v: Nat, c: Nat { lit_env.get(v) == Option::Some(c) ==> val_env.get(v) == Option::Some(c) })
                ==> (self.check_side)(r, lit_env) == true
                ==> (self.side)(r, val_env)
        }
    ],
}

impl SymEnv {
    /// Derives a scalar `SymEnv` from a Core `Exts` table for single-word / boolean extension ops (`Pcb.SymEnv.ofExts`).
    #[kernel("Pcb.SymEnv.ofExts")]
    pub fn of_exts<X: Exts>(w_default: W) -> SymEnv;
}

/// Masked-`Nat` evaluation of one `SymOp` under `env: &SymEnv` (`Pcb.symEvalOp`).
#[kernel("Pcb.symEvalOp")]
pub ghost fn sym_eval_op(env: &SymEnv, op: SymOp, args: Seq<Nat>) -> Option<Nat>;

/// Looks up a sequence of variable indices in `vals: Radix<Nat>` via O(log_16 N) `Radix::get` (`Pcb.lookupSymVars`).
#[kernel("Pcb.lookupSymVars")]
pub ghost fn lookup_sym_vars(vals: Radix<Nat>, vars: Seq<Nat>) -> Option<Seq<Nat>>;

/// **Symbolic Pattern Evaluator (`sym_eval`):**
/// Total structural evaluation of `pat: &SymPat` over `vals: Radix<Nat>` in masked `Nat` (`Pcb.sym_eval`).
#[kernel("Pcb.sym_eval")]
pub ghost fn sym_eval(env: &SymEnv, pat: &SymPat, vals: Radix<Nat>) -> Option<Nat>;

/// Evaluates an unnested `SymPats` argument list under `env` and `vals` (`Pcb.sym_eval_list`).
#[kernel("Pcb.sym_eval_list")]
pub ghost fn sym_eval_list(env: &SymEnv, pats: &SymPats, vals: Radix<Nat>) -> Option<Seq<Nat>>;

/// Optional side-condition predicate of a `Rule` (`Pcb.ruleSideHolds`).
#[kernel("Pcb.ruleSideHolds")]
pub ghost fn rule_side_holds(env: &SymEnv, side: Option<ExtRef>, vals: Radix<Nat>) -> Prop;

/// **Rule Validity (`rule_valid`):**
/// For every valuation `vals: Radix<Nat>` satisfying `r.side`, `r.lhs` and `r.rhs` evaluate
/// identically under `sym_eval` (`Pcb.rule_valid`).
#[kernel("Pcb.rule_valid")]
pub ghost fn rule_valid(env: &SymEnv, r: &Rule) -> Prop;

/// Argument sorts and output sort of a scalar `SymOp` in a `Rule` (`Pcb.symOpSorts`).
#[kernel("Pcb.symOpSorts")]
pub ghost fn sym_op_sorts(env: &SymEnv, op: SymOp) -> Option<(Seq<ScalarSort>, ScalarSort)>;

/// Every output sort returned by `sym_op_sorts` is concrete (`Pcb.symOpSorts_out_concrete`).
#[kernel("Pcb.symOpSorts_out_concrete")]
pub law sym_op_sorts_out_concrete(
    env: &SymEnv,
    op: SymOp,
    arg_sorts: Seq<ScalarSort>,
    out_sort: ScalarSort,
)
    requires sym_op_sorts(env, op) == Option::Some((arg_sorts, out_sort))
    ensures out_sort.is_concrete() == true;

/// Checks whether constant literal `n` fits inside `ScalarSort` `s` (`Pcb.litFitsSort`).
#[kernel("Pcb.litFitsSort")]
pub ghost fn lit_fits_sort(s: ScalarSort, n: Nat) -> bool;

// ============================================================================
// 3. Reflective Rule Normalizer (`rule_check`) & `rule_check_sound`
// ============================================================================

/// Syntactic test guaranteeing every `Option::Some(v)` evaluation of `p` satisfies `v < w.modulus()` (`Pcb.patIsMaskedAt`).
#[kernel("Pcb.patIsMaskedAt")]
pub ghost fn pat_is_masked_at(w: W, p: &SymPat) -> bool;

/// Soundness of `pat_is_masked_at`: `sym_eval(env, p, vals) == Some(v)` implies `v < w.modulus()` (`Pcb.patIsMaskedAt_lt`).
#[kernel("Pcb.patIsMaskedAt_lt")]
pub law pat_is_masked_at_lt(env: &SymEnv, w: W, p: &SymPat, vals: Radix<Nat>, v: Nat)
    requires pat_is_masked_at(w, p) == true && sym_eval(env, p, vals) == Option::Some(v)
    ensures v < w.modulus();

/// Detects exact power-of-two exponent `k < bound` satisfying `c == 2^k` (`Pcb.findPow2Below`).
#[kernel("Pcb.findPow2Below")]
pub ghost fn find_pow2_below(c: Nat, bound: Nat) -> Option<Nat>;

/// Correctness of `find_pow2_below` (`Pcb.findPow2Below_spec`).
#[kernel("Pcb.findPow2Below_spec")]
pub law find_pow2_below_spec(c: Nat, bound: Nat, k: Nat)
    requires find_pow2_below(c, bound) == Option::Some(k)
    ensures k < bound && c == 2.pow(k);

/// Normalizes one `(SymOp, SymPats)` node after normalizing its children (`Pcb.symNormOp`).
#[kernel("Pcb.symNormOp")]
pub ghost fn sym_norm_op(op: SymOp, args: &SymPats) -> SymPat;

/// Bottom-up canonical normalizer on `SymPat` (`Pcb.symNorm`).
#[kernel("Pcb.symNorm")]
pub ghost fn sym_norm(p: &SymPat) -> SymPat;

/// Bottom-up canonical normalizer on `SymPats` (`Pcb.symNormList`).
#[kernel("Pcb.symNormList")]
pub ghost fn sym_norm_list(ps: &SymPats) -> SymPats;

/// Normalization preserves `sym_eval` identically for every `SymEnv` and valuation (`Pcb.symNorm_sound`).
#[kernel("Pcb.symNorm_sound")]
pub law sym_norm_sound(env: &SymEnv, vals: Radix<Nat>, p: &SymPat)
    ensures sym_eval(env, &sym_norm(p), vals) == sym_eval(env, p, vals);

/// Normalization preserves `sym_eval_list` identically (`Pcb.symNormList_sound`).
#[kernel("Pcb.symNormList_sound")]
pub law sym_norm_list_sound(env: &SymEnv, vals: Radix<Nat>, ps: &SymPats)
    ensures sym_eval_list(env, &sym_norm_list(ps), vals) == sym_eval_list(env, ps, vals);

/// **Reflective Rule Checker (`rule_check`):**
/// Decides side-free algebraic and strength-reduction identities via `sym_norm` (`Pcb.rule_check`).
#[kernel("Pcb.rule_check")]
pub ghost fn rule_check(r: &Rule) -> bool;

/// **Reflective Rule Soundness (`rule_check_sound`):**
/// Every rule accepted by `rule_check` is semantically valid (`rule_valid(env, r)`) under every `SymEnv` (`Pcb.rule_check_sound`).
#[kernel("Pcb.rule_check_sound")]
pub law rule_check_sound(env: &SymEnv, r: &Rule)
    requires rule_check(r) == true
    ensures rule_valid(env, r);
