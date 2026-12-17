//! Core function specifications, contracts, loop-head annotations, `NoTrap` facts, and two-part `Obs` (`pcb/spec.tl`).
//!
//! Ghost-only definitions bound 1-to-1 to `pcb/lean/Blk.lean` (`Pcb.Name`, `Pcb.Span`,
//! `Pcb.CoreOpnd`, `Pcb.SpecOp`, `Pcb.CoreExpr`, `Pcb.CoreExprs`, `Pcb.Clause`, `Pcb.Row`,
//! `Pcb.Contract`, `Pcb.HeadSpec`, `Pcb.FunSpec`, `Pcb.NoTrap`), `pcb/lean/Wf.lean`
//! (`Pcb.exprHasFreshTok`, `Pcb.contractHasFreshness`), `pcb/lean/Rel.lean` (`Pcb.SpecVal`,
//! `Pcb.evalPreExpr`, `Pcb.evalPreClauses`), `pcb/lean/Sim.lean` (`Pcb.no_trap`), and
//! `pcb/lean/Model.lean` (`Pcb.ObsSafe`, `Pcb.ObsPost`, `Pcb.Obs`).
//!

use crate::blk::syntax::Prog;
use crate::corelang::ext::{ExtRef, OpKey};
use crate::corelang::ops::CoreOp;
use crate::corelang::trace::CoreTrace;
use crate::corelang::types::TyShape;
use crate::corelang::val::{Val, W};
pub use crate::dialect::{DialectReq, FunId};
use crate::radix::Radix;
use crate::tree::Tree;
use lang::ghost_num::{Int, Nat, Prop};
use lang::option::Option;
use lang::proof::Proof;
use lang::seq::Seq;

/// Interned 64-bit identifier for named contract and loop-invariant clauses (`Pcb.Name`).
#[kernel("Pcb.Name")]
pub ghost struct Name(pub u64);

/// Source span metadata attached to contract clauses (excluded from semantic interface hashes; `Pcb.Span`).
#[kernel("Pcb.Span")]
pub ghost struct Span {
    /// Source file index.
    pub file: Nat,
    /// Byte start offset in `file`.
    pub lo: Nat,
    /// Byte end offset in `file`.
    pub hi: Nat,
}

/// Core operand inside specification `CoreExpr` (`Pcb.CoreOpnd`, independent of `Oracle` / `Exts` parameters).
#[kernel("Pcb.CoreOpnd")]
pub ghost enum CoreOpnd {
    /// Entry/block parameter index `k`.
    Param(Nat),
    /// Instruction output slot `k`.
    Res(Nat),
    /// Inline `Val` literal.
    Lit(Val),
}

/// Exact `Int`, logical, machine-word, and token-freshness specification operators (`Pcb.SpecOp`).
#[kernel("Pcb.SpecOp")]
pub ghost enum SpecOp {
    /// Exact mathematical integer addition (`+` in ghost positions).
    IntAdd,
    /// Exact mathematical integer subtraction (`-` in ghost positions).
    IntSub,
    /// Exact mathematical integer multiplication (`*` in ghost positions).
    IntMul,
    /// Truncating-toward-zero integer quotient (`/` on `Int`, `Int.tdiv`).
    IntTDiv,
    /// Truncating-toward-zero integer remainder (`%` on `Int`, `Int.tmod`).
    IntTMod,
    /// Euclidean integer quotient (`div_euclid`, `Int.ediv`).
    IntEDiv,
    /// Non-negative Euclidean integer remainder (`rem_euclid`, `Int.emod`).
    IntEMod,
    /// Exact unary integer negation (`-x`).
    IntNeg,
    /// Kernel equality (`==`).
    Eq,
    /// Kernel inequality (`!=`).
    Ne,
    /// Exact integer `<` comparison.
    Lt,
    /// Exact integer `<=` comparison.
    Le,
    /// Short-circuiting boolean/propositional conjunction (`&&`).
    And,
    /// Short-circuiting boolean/propositional disjunction (`||`).
    Or,
    /// Boolean/propositional negation (`!`).
    Not,
    /// Propositional implication (`==>`).
    Implies,
    /// Propositional bi-implication (`<==>`).
    Iff,
    /// Fixed-width word-typed operation (`<<`, `>>`, `&`, `|`, `^`, word `<`/`<=`).
    WordOp(CoreOp),
    /// Trace-level disjoint token freshness clause required on token-returning externs.
    FreshTok,
}

/// Unnested specification expression AST (`Pcb.CoreExpr`, `numNested == 0`).
#[kernel("Pcb.CoreExpr")]
pub ghost enum CoreExpr {
    /// Point operand (`Param`, `Res`, or `Lit`).
    Val(CoreOpnd),
    /// Built-in specification operator applied to `CoreExprs`.
    Op(SpecOp, CoreExprs),
    /// Pure ghost helper call `ExtRef(args)`.
    Call(ExtRef, CoreExprs),
    /// Pre-state `old(p)` snapshot of `&mut` parameter `k`.
    Old(Nat),
    /// Output binder `k` in `ensures`.
    Result(Nat),
}

/// Unnested argument list of `CoreExpr` nodes (`Pcb.CoreExprs`, `numNested == 0`).
#[kernel("Pcb.CoreExprs")]
pub ghost enum CoreExprs {
    /// Empty specification expression list (`Pcb.CoreExprs.nil`).
    Nil,
    /// Head `CoreExpr` followed by tail `CoreExprs` (`Pcb.CoreExprs.cons`).
    Cons(CoreExpr, CoreExprs),
}

/// Named or anonymous specification clause with source span (`Pcb.Clause`).
#[kernel("Pcb.Clause")]
pub ghost struct Clause {
    /// Optional clause label (`requires sorted: ..`, `invariant bounds: ..`).
    pub name: Option<Name>,
    /// Source span for diagnostics and `--leaves` reporting (never `#k` ordinals).
    pub span: Span,
    /// Specification formula.
    pub expr: CoreExpr,
}

/// Effect row summary attached to a Core contract (`Pcb.Row`).
#[kernel("Pcb.Row")]
pub ghost struct Row {
    /// Whether `div` (potential non-termination) is in the function's effect row.
    pub has_div: bool,
    /// Whether `trap` (kept runtime traps instead of proof obligations) is in the effect row.
    pub has_trap: bool,
    /// Capability / user effect keys in the function's effect row (`Alloc`, `World`, user effects).
    pub caps: Seq<u64>,
}

impl Row {
    /// Whether this row permits runtime traps (`Pcb.Row.has_trap`, cited by `no_trap_of_core_eq`).
    #[kernel("Pcb.Row.has_trap")]
    pub fn has_trap(&self) -> (b: bool)
        ensures b == self.has_trap;

    /// Whether this row permits divergence (`Pcb.Row.has_div`).
    #[kernel("Pcb.Row.has_div")]
    pub fn has_div(&self) -> (b: bool)
        ensures b == self.has_div;

    /// Empty pure effect row `()` (`!has_div && !has_trap && caps.is_empty()`).
    pub open(pub) fn pure() -> (r: Row)
        ensures !r.has_div && !r.has_trap && r.caps.len() == 0
    {
        Row {
            has_div: false,
            has_trap: false,
            caps: Seq::empty(),
        }
    }
}

/// Function or extern contract (`Pcb.Contract`).
#[kernel("Pcb.Contract")]
pub ghost struct Contract {
    /// Entry `requires` preconditions conjoined over parameters.
    pub pre: Seq<Clause>,
    /// Normal-return `ensures` postconditions over parameters, `old` snapshots, and outputs.
    pub post: Seq<Clause>,
    /// Abort-edge `exits` clauses checked on `ctl` handler exits.
    pub exits: Seq<Clause>,
    /// Trap-freedom `ok_if` sufficient preconditions on `with trap` functions.
    pub ok_if: Seq<Clause>,
    /// Complete effect row summary.
    pub rows: Row,
}

/// Loop-head `cut` specification (`Pcb.HeadSpec`).
#[kernel("Pcb.HeadSpec")]
pub ghost struct HeadSpec {
    /// Written `invariant` clauses checked on loop entry and back edges.
    pub inv: Seq<Clause>,
    /// Framed outer clauses whose inputs are passed unchanged on every back edge (`frame`).
    pub framed: Seq<Clause>,
    /// Optional termination measure expression (`decreases`).
    pub decreases: Option<CoreExpr>,
}

/// Core-specific function metadata attached as `Fun<CoreD<Wo, X>>.spec` (`Pcb.FunSpec`).
#[kernel("Pcb.FunSpec")]
pub ghost struct FunSpec {
    /// Function contract (`pre`, `post`, `exits`, `ok_if`, `rows`).
    pub contract: Contract,
    /// Loop-head specifications indexed by block ID (`wf` verifies cut-set acyclicity).
    pub heads: Tree<Nat, HeadSpec>,
    /// Dense, components-first topological slot-type table (`TyIx -> TyShape`).
    pub types: Radix<TyShape>,
    /// Packed `Nat` bitset marking which `TyIx` entries contain linear tokens.
    pub linear: Nat,
    /// Extension operation references used inside this function (`OpKey -> ExtRef`).
    pub exts: Tree<OpKey, ExtRef>,
}

/// Whether `e: CoreExpr` syntactically contains `SpecOp::FreshTok` (`Pcb.exprHasFreshTok`).
#[kernel("Pcb.exprHasFreshTok")]
pub ghost fn expr_has_fresh_tok(e: CoreExpr) -> bool;

/// Whether `c.post` carries at least one `SpecOp::FreshTok` freshness clause (`Pcb.contractHasFreshness`).
#[kernel("Pcb.contractHasFreshness")]
pub ghost fn contract_has_freshness(c: &Contract) -> bool;

/// Value domain used when evaluating `CoreExpr` precondition clauses (`Pcb.SpecVal` in `Rel.lean`).
#[kernel("Pcb.SpecVal")]
pub ghost enum SpecVal {
    /// Boolean / decidable proposition value (`Pcb.SpecVal.prop`).
    PropVal(bool),
    /// Exact mathematical integer value (`Pcb.SpecVal.int`).
    IntVal(Int),
    /// Fixed-width masked `Nat` word (`Pcb.SpecVal.word`).
    WordVal(W, Nat),
    /// Arbitrary runtime `Val` (`Pcb.SpecVal.core`).
    CoreVal(Val),
}

/// Evaluates a precondition `CoreExpr` against `args: Radix<Val>` of length `num_args` (`Pcb.evalPreExpr`).
#[kernel("Pcb.evalPreExpr")]
pub ghost fn eval_pre_expr(args: Radix<Val>, num_args: Nat, expr: CoreExpr) -> Option<SpecVal>;

/// Entry precondition proposition denoted by `clauses` at `(args, tr)` (`Pcb.evalPreClauses`).
#[kernel("Pcb.evalPreClauses")]
pub ghost fn eval_pre_clauses(clauses: Seq<Clause>, args: Seq<Val>, tr: CoreTrace) -> Prop;

/// An empty `requires` clause list holds unconditionally (`Pcb.evalPreClauses_nil`).
#[kernel("Pcb.evalPreClauses_nil")]
pub law eval_pre_clauses_nil(args: Seq<Val>, tr: CoreTrace)
    ensures eval_pre_clauses(Seq::empty(), args, tr);

/// Proved site-safety certificate fact: no requirement-safe run of `fun` traps at `site` (`Pcb.NoTrap`).
#[kernel("Pcb.NoTrap")]
pub ghost struct NoTrap {
    /// Function whose numbered site is certified trap-free.
    pub fun: FunId,
    /// Numbered site ID in `Fun.sites`.
    pub site: Nat,
}

/// Semantic meaning of `NoTrap { fun, site }` in program `p` (`Pcb.no_trap` in `Sim.lean`):
/// from every requirement-safe initial configuration `(args, s)` of `nt.fun` in `p`, no run at any
/// fuel bound ends in `Out::Trapped(TrapCode { kind, fun: nt.fun, site: nt.site })`.
#[kernel("Pcb.no_trap")]
pub ghost fn no_trap<D: DialectReq>(p: &Prog<D>, nt: NoTrap) -> Prop;

/// Safety half of `f::Obs` (`Pcb.ObsSafe` in `Model.lean`):
/// bundles every obligation except return `ensures` (checked arithmetic/bounds/narrowing sites,
/// callee `requires`, `!g(args).traps()` on `trap` calls, `unreachable()`, and loop invariants/measures)
/// so `NoTrap` facts exist as soon as `ObsSafe` closes even while `ObsPost` remains open.
#[kernel("Pcb.ObsSafe")]
pub ghost struct ObsSafe<SafeP> {
    /// Witness of the function's conjoined safety obligation proposition (`Proof[P_safe]`).
    pub proof: SafeP,
}

/// Postcondition half of `f::Obs` (`Pcb.ObsPost` in `Model.lean`):
/// bundles the return `ensures` obligations.
#[kernel("Pcb.ObsPost")]
pub ghost struct ObsPost<PostP> {
    /// Witness of the function's conjoined return-postcondition proposition (`Proof[P_post]`).
    pub proof: PostP,
}

/// Two-part internal obligation bundle `f::Obs { safe, post }` (`Pcb.Obs` in `Model.lean`).
/// Lives in `Prop`, so any two witnesses yield identical model values by proof irrelevance.
#[kernel("Pcb.Obs")]
pub ghost struct Obs<SafeP, PostP> {
    /// Non-return safety obligations sufficing for `core_eq_safe` and `NoTrap` check elimination.
    pub safe: ObsSafe<SafeP>,
    /// Return `ensures` postcondition obligations.
    pub post: ObsPost<PostP>,
}

/// Proof irrelevance for `ObsSafe`: any model function taking `ObsSafe<Proof[P]>` produces identical
/// values for any two safety proofs (`Pcb.obsSafe_irrel`).
#[kernel("Pcb.obsSafe_irrel")]
pub law obs_safe_irrel<R>(
    p: Prop,
    f: ghost fn(ObsSafe<Proof[p]>) -> R,
    o1: ObsSafe<Proof[p]>,
    o2: ObsSafe<Proof[p]>,
)
    ensures f(o1) == f(o2);

/// Proof irrelevance for `Obs`: any model function taking `Obs<Proof[S], Proof[Q]>` produces identical
/// values for any two obligation bundles (`Pcb.obs_irrel`).
#[kernel("Pcb.obs_irrel")]
pub law obs_irrel<R>(
    s: Prop,
    q: Prop,
    f: ghost fn(Obs<Proof[s], Proof[q]>) -> R,
    o1: Obs<Proof[s], Proof[q]>,
    o2: Obs<Proof[s], Proof[q]>,
)
    ensures f(o1) == f(o2);
