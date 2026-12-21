//! Specification arithmetic typing, `bool` vs `Prop` decidability checking, and Dafny-style
//! left-to-right clause well-formedness (`compiler/front/spec_wf.tl`).:
//!
//! - Exact ghost arithmetic: `+`, `-`, `*`, unary `-` on machine integers and `Nat` read exact
//!   over `Int` (so `a - b` on `Nat` yields `Int` without silent truncation).
//! - Truncating division/remainder: `/` and `%` on `Int` truncate toward zero (`Int.tdiv`/`Int.tmod`,
//!   obligation `b != 0`), matching Rust's signed `/` and `%` (`div_euclid`/`rem_euclid` for
//!   Euclidean division).
//! - Target-typed `Int -> Nat`: wherever `Nat` is expected in ghost positions (parameter, result,
//!   `pow` exponent, `Seq` index/slice bound, `decreases` measure, `Nat` assignment, `e as Nat`),
//!   unsigned machine integers widen losslessly and `Int` `e` is accepted directly under `0 <= e`.
//! - Fixed-width machine shifts (`0 <= k && k < M::BITS`) and mixed `Int`/word bitwise `& | ^`
//!   narrowing (`M::MIN <= e && e <= M::MAX`; error offering `M::narrow(e)` when neither fixes `M`).
//! - Word-typed `< <= > >=` on matching machine type `M`, widening to `Int` for mixed integer types;
//!   ghost `==` / `!=` denoting kernel equality (`Prop`, decided as `bool` outside `Eq::eq_spec`),
//!   refusing abstract `Prop` case splits (`error[non-decidable-split]`).
//! - Left-to-right clause well-formedness (`SpecWfCtx`): accumulates earlier same-kind clauses,
//!   enclosing `requires`, quantifier domains, `if`/`match` guards, left operands of `&&` and `==>`,
//!   and negated left operand of `||`, emitting every partial-op obligation into `--leaves`.

use crate::hir::{
    ClauseKind, FrontDiagCode, HirArena, HirBinOp, HirClauseId, HirExprId, HirExprKind,
    HirItemId, HirItemKind, HirQuantBinder, HirStmtKind, HirTyId, HirType, HirUnOp, IntKind,
    make_front_diag,
};
use door::types::{DiagSeverity, ObKind, ObLabel, SourceSpan};
use ir::pass::Diag;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Int, Nat, Prop};
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use tactics_api::attrs::simp;
use term::names::{Name, NameComponent};

// ---- Ghost Specification Arithmetic & Bitwise Typing ------------------------------------------------

/// Specific partial-operation well-formedness obligation generated inside a specification expression.
pub enum SpecWfKind {
    /// Sequence/slice/array indexing `s[i]` requires `0 <= i && i < s.len()`.
    SeqIndexBounds,
    /// Sequence/slice subrange `s[a..b]` requires `0 <= a && a <= b && b <= s.len()`.
    SeqSliceBounds,
    /// Truncating `/` or `%` (or `div_euclid`/`rem_euclid`) requires `divisor != 0`.
    DivNonZero,
    /// `Int` expression `e` used in a `Nat`-expected position or `e as Nat` requires `0 <= e`.
    IntToNatNonNeg,
    /// Machine shift `x << k` or `x >> k` requires `0 <= k && k < M::BITS`.
    ShiftInRange { bits: u32 },
    /// Mixed `Int`/word `& | ^` narrowing `e` to machine type `M` requires `M::MIN <= e && e <= M::MAX`.
    BitwiseIntNarrow { target: IntKind },
    /// Direct call to a `trap` function in a specification requires `!g(args).traps()`.
    TrapCallNoTrap { callee: HirItemId },
    /// Call to a function or `ghost fn` with `requires` requires the callee's precondition.
    CallRequires { callee: HirItemId },
    /// Bounded quantifier `forall pat in dom { .. }` requires a finite `IntoIter` domain (not `a..`).
    BoundedQuantFinite,
    /// Ghost `Map` indexing `m[k]` requires `m.contains_key(k)`.
    MapKeyPresent,
}

impl SpecWfKind {
    /// Maps each `SpecWfKind` to its canonical `door::types::ObKind` for `<scope>.<kind>(<anchor>)`.
    pub open(pub) fn to_ob_kind(self) -> (k: ObKind)
        ensures match self {
            SpecWfKind::SeqIndexBounds | SpecWfKind::SeqSliceBounds => k == ObKind::Bounds,
            SpecWfKind::DivNonZero => k == ObKind::DivZero,
            SpecWfKind::IntToNatNonNeg => k == ObKind::NatNonNeg,
            SpecWfKind::ShiftInRange { .. } => k == ObKind::ShiftRange,
            SpecWfKind::BitwiseIntNarrow { .. } => k == ObKind::Narrow,
            SpecWfKind::CallRequires { .. } => k == ObKind::Requires,
            SpecWfKind::TrapCallNoTrap { .. }
            | SpecWfKind::BoundedQuantFinite
            | SpecWfKind::MapKeyPresent => k == ObKind::SpecWf,
        }
    {
        match self {
            SpecWfKind::SeqIndexBounds | SpecWfKind::SeqSliceBounds => ObKind::Bounds,
            SpecWfKind::DivNonZero => ObKind::DivZero,
            SpecWfKind::IntToNatNonNeg => ObKind::NatNonNeg,
            SpecWfKind::ShiftInRange { .. } => ObKind::ShiftRange,
            SpecWfKind::BitwiseIntNarrow { .. } => ObKind::Narrow,
            SpecWfKind::CallRequires { .. } => ObKind::Requires,
            SpecWfKind::TrapCallNoTrap { .. }
            | SpecWfKind::BoundedQuantFinite
            | SpecWfKind::MapKeyPresent => ObKind::SpecWf,
        }
    }
}

impl Copy for SpecWfKind {
    open(pub) fn copy(&self) -> (r: SpecWfKind) ensures r == *self {
        match self {
            SpecWfKind::SeqIndexBounds => SpecWfKind::SeqIndexBounds,
            SpecWfKind::SeqSliceBounds => SpecWfKind::SeqSliceBounds,
            SpecWfKind::DivNonZero => SpecWfKind::DivNonZero,
            SpecWfKind::IntToNatNonNeg => SpecWfKind::IntToNatNonNeg,
            SpecWfKind::ShiftInRange { bits } => SpecWfKind::ShiftInRange { bits: *bits },
            SpecWfKind::BitwiseIntNarrow { target } => SpecWfKind::BitwiseIntNarrow { target: *target },
            SpecWfKind::TrapCallNoTrap { callee } => SpecWfKind::TrapCallNoTrap { callee: *callee },
            SpecWfKind::CallRequires { callee } => SpecWfKind::CallRequires { callee: *callee },
            SpecWfKind::BoundedQuantFinite => SpecWfKind::BoundedQuantFinite,
            SpecWfKind::MapKeyPresent => SpecWfKind::MapKeyPresent,
        }
    }
}
impl Clone for SpecWfKind { open(pub) fn clone(&self) -> (c: SpecWfKind) ensures c == *self { self.copy() } }
impl Eq for SpecWfKind {
    open(pub) fn eq(&self, other: &SpecWfKind) -> (b: bool) ensures b <==> (*self == *other) {
        match (self, other) {
            (SpecWfKind::SeqIndexBounds, SpecWfKind::SeqIndexBounds)
            | (SpecWfKind::SeqSliceBounds, SpecWfKind::SeqSliceBounds)
            | (SpecWfKind::DivNonZero, SpecWfKind::DivNonZero)
            | (SpecWfKind::IntToNatNonNeg, SpecWfKind::IntToNatNonNeg)
            | (SpecWfKind::BoundedQuantFinite, SpecWfKind::BoundedQuantFinite)
            | (SpecWfKind::MapKeyPresent, SpecWfKind::MapKeyPresent) => true,
            (SpecWfKind::ShiftInRange { bits: a }, SpecWfKind::ShiftInRange { bits: b }) => *a == *b,
            (SpecWfKind::BitwiseIntNarrow { target: a }, SpecWfKind::BitwiseIntNarrow { target: b }) => *a == *b,
            (SpecWfKind::TrapCallNoTrap { callee: a }, SpecWfKind::TrapCallNoTrap { callee: b }) => *a == *b,
            (SpecWfKind::CallRequires { callee: a }, SpecWfKind::CallRequires { callee: b }) => *a == *b,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([SpecWfKind::eq]);
}

/// Typing outcome for a ghost specification binary arithmetic, shift, or bitwise operator.
pub struct SpecOpTyping {
    /// Resulting integer kind (`Int` for exact `+ - * / %`, fixed `M` for shifts & machine bitwise).
    pub result_kind: IntKind,
    /// True when `/` or `%` lowers to truncating `Int.tdiv`/`Int.tmod` (never Euclidean).
    pub is_truncating_div: bool,
    /// Optional well-formedness obligation required by this operator.
    pub obligation: Option<SpecWfKind>,
}

impl Copy for SpecOpTyping {
    open(pub) fn copy(&self) -> (r: SpecOpTyping) ensures r == *self {
        SpecOpTyping {
            result_kind: self.result_kind,
            is_truncating_div: self.is_truncating_div,
            obligation: self.obligation.copy(),
        }
    }
}
impl Clone for SpecOpTyping { open(pub) fn clone(&self) -> (c: SpecOpTyping) ensures c == *self { self.copy() } }

/// Normative typing rule for ghost specification `+`, `-`, `*`, `/` (truncating), `%` (truncating),
/// `<<`, `>>`, `&`, `|`, `^` over integer operands `(lhs, rhs)`.
///
/// Returns `Option::None` when neither operand of `& | ^` fixes a machine integer width `M`
/// (caller emits a diagnostic suggesting `M::narrow(e)`).
pub open(pub) fn spec_int_op_typing(
    op: HirBinOp,
    lhs: IntKind,
    rhs: IntKind,
) -> (out: Option<SpecOpTyping>)
    ensures match op {
        HirBinOp::Add | HirBinOp::Sub | HirBinOp::Mul => match out {
            Option::Some(t) => t.result_kind == IntKind::Int && !t.is_truncating_div && t.obligation.is_none(),
            Option::None => false,
        },
        HirBinOp::Div | HirBinOp::Rem => match out {
            Option::Some(t) => t.result_kind == IntKind::Int
                && t.is_truncating_div
                && t.obligation == Option::Some(SpecWfKind::DivNonZero),
            Option::None => false,
        },
        _ => true,
    }
{
    match op {
        HirBinOp::Add | HirBinOp::Sub | HirBinOp::Mul => Option::Some(SpecOpTyping {
            result_kind: IntKind::Int,
            is_truncating_div: false,
            obligation: Option::None,
        }),
        HirBinOp::Div | HirBinOp::Rem => Option::Some(SpecOpTyping {
            result_kind: IntKind::Int,
            is_truncating_div: true,
            obligation: Option::Some(SpecWfKind::DivNonZero),
        }),
        HirBinOp::Shl | HirBinOp::Shr => match lhs.bit_width() {
            Option::Some(bits) => Option::Some(SpecOpTyping {
                result_kind: lhs,
                is_truncating_div: false,
                obligation: Option::Some(SpecWfKind::ShiftInRange { bits }),
            }),
            Option::None => Option::None,
        },
        HirBinOp::BitAnd | HirBinOp::BitOr | HirBinOp::BitXor => {
            if lhs.is_machine() && rhs == lhs {
                Option::Some(SpecOpTyping {
                    result_kind: lhs,
                    is_truncating_div: false,
                    obligation: Option::None,
                })
            } else if lhs.is_machine() && !rhs.is_machine() {
                Option::Some(SpecOpTyping {
                    result_kind: lhs,
                    is_truncating_div: false,
                    obligation: Option::Some(SpecWfKind::BitwiseIntNarrow { target: lhs }),
                })
            } else if !lhs.is_machine() && rhs.is_machine() {
                Option::Some(SpecOpTyping {
                    result_kind: rhs,
                    is_truncating_div: false,
                    obligation: Option::Some(SpecWfKind::BitwiseIntNarrow { target: rhs }),
                })
            } else {
                Option::None
            }
        }
        _ => Option::None,
    }
}

/// Normative `Int -> Nat` coercion rule in ghost positions where `Nat` is expected:
/// - `Nat` and unsigned machine integers (`U8..Usize`) coerce losslessly (`Option::None` obligation);
/// - Signed machine integers (`I8..Isize`) and mathematical `Int` are accepted with `IntToNatNonNeg` (`0 <= e`).
pub open(pub) fn coerce_to_nat_obligation(src: IntKind) -> (ob: Option<SpecWfKind>)
    ensures ob.is_some() <==> src.is_signed()
{
    if src.is_signed() {
        Option::Some(SpecWfKind::IntToNatNonNeg)
    } else {
        Option::None
    }
}

/// Normative ghost comparison rule for `< <= > >=`: preserves fixed machine type `M` when
/// `lhs == rhs && lhs.is_machine()` (keeping Core₀ `u64.lt` identity), otherwise widens to `Int`.
pub open(pub) fn spec_cmp_operand_kind(lhs: IntKind, rhs: IntKind) -> (k: IntKind)
    ensures ((lhs.is_machine() && lhs == rhs) ==> (k == lhs))
        && (!(lhs.is_machine() && lhs == rhs) ==> (k == IntKind::Int))
{
    if lhs.is_machine() && lhs == rhs {
        lhs
    } else {
        IntKind::Int
    }
}

/// Whether ghost `==` / `!=` on type `ty` is decidable as `bool` (outside `Eq::eq_spec`, when
/// `has_eq_impl == true`), or stays pure `Prop`.
pub open(pub) fn ghost_eq_is_decidable(has_eq_impl: bool, inside_eq_spec: bool) -> (dec: bool)
    ensures dec <==> (has_eq_impl && !inside_eq_spec)
{
    has_eq_impl && !inside_eq_spec
}

// ---- Left-to-Right Dafny-Style Clause Context -------------------------------------------------------

/// Single left-to-right path assumption recorded in `SpecWfCtx`.
pub enum PathFact {
    /// Positive condition known to hold (earlier clause, `requires`, LHS of `&&` or `==>`, `if` cond).
    Holds(HirExprId),
    /// Negated condition known to hold (LHS of `||`, `else` branch of `if`).
    Negated(HirExprId),
    /// Bounded quantifier binder domain assumption (`pat in domain`).
    BinderInDomain { domain: HirExprId },
}

impl Copy for PathFact {
    open(pub) fn copy(&self) -> (r: PathFact) ensures r == *self {
        match self {
            PathFact::Holds(e) => PathFact::Holds(*e),
            PathFact::Negated(e) => PathFact::Negated(*e),
            PathFact::BinderInDomain { domain } => PathFact::BinderInDomain { domain: *domain },
        }
    }
}
impl Clone for PathFact { open(pub) fn clone(&self) -> (c: PathFact) ensures c == *self { self.copy() } }

/// Lexical stack of left-to-right assumptions active while checking a specification expression.
pub struct SpecWfCtx {
    pub owner_item: HirItemId,
    pub active_clause: Option<HirClauseId>,
    pub inside_eq_spec: bool,
    pub facts: Vec<PathFact>,
}

impl Drop for SpecWfCtx {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let SpecWfCtx { owner_item: _, active_clause: _, inside_eq_spec: _, facts } = self;
        let _ = facts;
    }
}

impl SpecWfCtx {
    /// Creates an empty left-to-right well-formedness context for `owner_item`.
    pub fn new(owner_item: HirItemId, inside_eq_spec: bool) -> (ctx: SpecWfCtx) with Alloc
        ensures ctx.owner_item == owner_item && ctx.facts.len() == 0usize
    {
        SpecWfCtx {
            owner_item,
            active_clause: Option::None,
            inside_eq_spec,
            facts: Vec::new(),
        }
    }

    /// Saves a stack watermark for scoped branch/subexpression assumptions.
    pub open(pub) fn mark(&self) -> (m: usize)
        ensures m == self.facts.len()
    {
        self.facts.len()
    }

    /// Pushes a left-to-right assumption onto the context stack.
    pub fn push_fact(&mut self, fact: PathFact) with Alloc
        ensures self.facts.len() == old(self).facts.len() + 1usize
    {
        self.facts.push(fact);
    }

    /// Restores the context stack to watermark `mark` when leaving a branch or RHS.
    pub fn truncate(&mut self, mark: usize) with Alloc
        requires mark <= self.facts.len()
        ensures self.facts.len() == mark
    {
        self.facts.truncate(mark);
    }
}

/// Well-formedness obligation recorded for a partial operation inside a specification expression.
pub struct SpecWfObligation {
    pub owner_item: HirItemId,
    pub clause_id: Option<HirClauseId>,
    pub site_expr: HirExprId,
    pub kind: SpecWfKind,
    pub label: ObLabel,
    /// Snapshot of left-to-right assumptions active at `site_expr`.
    pub context_facts: Vec<PathFact>,
    pub span: SourceSpan,
}

impl Drop for SpecWfObligation {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let SpecWfObligation {
            owner_item: _,
            clause_id: _,
            site_expr: _,
            kind: _,
            label,
            context_facts,
            span: _,
        } = self;
        let _ = (label, context_facts);
    }
}

/// Full crate report produced by `spec_wf`.
pub struct SpecWfReport {
    /// Every partial-operation well-formedness obligation discovered in specifications and laws.
    pub obligations: Vec<SpecWfObligation>,
    /// Number of immediate `spec_wf` typing errors reported via `Diag` (e.g. unfixed bitwise `Int`).
    pub error_count: usize,
}

impl Drop for SpecWfReport {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let SpecWfReport { obligations, error_count: _ } = self;
        let _ = obligations;
    }
}

// ---- Helper Predicates & Obligation Recording -------------------------------------------------------

/// Extracts the `IntKind` of `ty_id` if it is a machine or ghost integer type.
fn ty_int_kind(hir: &HirArena, ty_id: HirTyId) -> Option<IntKind> {
    match hir.get_ty(ty_id) {
        Option::Some(HirType::Int(k)) => Option::Some(*k),
        _ => Option::None,
    }
}

/// The kind of an operator's left operand. A shift of `-1i16` keeps the literal's width, although
/// negation in a specification is typed `Int`.
fn shift_lhs_kind(hir: &HirArena, op: HirBinOp, lhs: HirExprId) -> Option<IntKind> {
    let k = ty_int_kind(hir, hir.expr(lhs).ty);
    if op == HirBinOp::Shl || op == HirBinOp::Shr {
        if let HirExprKind::Unary { op: u, operand, .. } = &hir.expr(lhs).kind {
            if *u == HirUnOp::Neg && (operand.index() as usize) < hir.exprs.len() {
                if let HirExprKind::LitInt { suffixed: true, .. } = &hir.expr(*operand).kind {
                    return ty_int_kind(hir, hir.expr(*operand).ty);
                }
            }
        }
    }
    k
}

/// Returns true iff `ty_id` is `HirType::Prop` (non-decidable proposition type).
fn ty_is_prop(hir: &HirArena, ty_id: HirTyId) -> bool {
    match hir.get_ty(ty_id) {
        Option::Some(HirType::Prop) => true,
        _ => false,
    }
}

/// Returns true iff `name`'s last segment matches `seg`.
fn name_tail_eq(name: &Name, seg: &str) -> bool {
    let cs = name.components();
    if cs.len() == 0usize {
        return false;
    }
    match &cs[cs.len() - 1usize] {
        NameComponent::Str(s) => s.as_str() == seg,
        NameComponent::Num(_) => false,
    }
}

/// Returns true iff `base_ty` is a `Map`-like ADT (so `m[k]` emits `MapKeyPresent`).
fn ty_is_map_adt(hir: &HirArena, base_ty: HirTyId, limit: u32) -> bool
    decreases limit
{
    if limit == 0u32 {
        return false;
    }
    match hir.get_ty(base_ty) {
        Option::Some(HirType::Adt { item, .. }) => {
            if (item.index() as usize) < hir.items.len() {
                let nm = &hir.item(*item).name;
                name_tail_eq(nm, "Map") || name_tail_eq(nm, "HashMap") || name_tail_eq(nm, "BTreeMap")
            } else {
                false
            }
        }
        Option::Some(HirType::Ref { inner, .. }) | Option::Some(HirType::MutRef(inner)) => {
            ty_is_map_adt(hir, *inner, limit - 1u32)
        }
        _ => false,
    }
}

/// Canonical `#k`-free anchor string for a `SpecWfKind`.
fn spec_wf_anchor(kind: SpecWfKind) -> String with Alloc {
    match kind {
        SpecWfKind::SeqIndexBounds => String::from_str("index"),
        SpecWfKind::SeqSliceBounds => String::from_str("slice"),
        SpecWfKind::DivNonZero => String::from_str("div_zero"),
        SpecWfKind::IntToNatNonNeg => String::from_str("nat_nonneg"),
        SpecWfKind::ShiftInRange { .. } => String::from_str("shift_range"),
        SpecWfKind::BitwiseIntNarrow { .. } => String::from_str("bitwise_narrow"),
        SpecWfKind::TrapCallNoTrap { .. } => String::from_str("no_trap"),
        SpecWfKind::CallRequires { .. } => String::from_str("requires"),
        SpecWfKind::BoundedQuantFinite => String::from_str("finite_dom"),
        SpecWfKind::MapKeyPresent => String::from_str("map_key"),
    }
}

/// Snapshots `ctx.facts` and pushes a `SpecWfObligation` onto `out`.
fn record_spec_wf_ob(
    hir: &HirArena,
    ctx: &SpecWfCtx,
    site_expr: HirExprId,
    kind: SpecWfKind,
    span: SourceSpan,
    out: &mut Vec<SpecWfObligation>,
) with Alloc
    ensures out.len() == old(out).len() + 1usize
{
    let mut facts_copy: Vec<PathFact> = Vec::with_capacity(ctx.facts.len());
    for i in 0usize..ctx.facts.len()
        invariant facts_copy.len() == i
    {
        facts_copy.push(ctx.facts[i].copy());
    }
    let ob_kind = kind.copy().to_ob_kind();
    let label = if (ctx.owner_item.index() as usize) < hir.items.len() {
        let clause_name = match ctx.active_clause {
            Option::Some(cid) => {
                if (cid.index() as usize) < hir.clauses.len() {
                    match &hir.clause(cid).label {
                        Option::Some(n) => Option::Some(n.clone()),
                        Option::None => Option::None,
                    }
                } else {
                    Option::None
                }
            }
            Option::None => Option::None,
        };
        hir.make_ob_label(ctx.owner_item, Option::None, ob_kind, clause_name, spec_wf_anchor(kind))
    } else {
        ObLabel::new(Vec::new(), ob_kind, spec_wf_anchor(kind))
    };
    out.push(SpecWfObligation {
        owner_item: ctx.owner_item,
        clause_id: ctx.active_clause,
        site_expr,
        kind,
        label,
        context_facts: facts_copy,
        span,
    });
}

/// Checks whether a `decreases` expression (or tuple of measures) needs `IntToNatNonNeg` (`0 <= e`).
fn check_decreases_nonneg(
    hir: &HirArena,
    expr_id: HirExprId,
    ctx: &SpecWfCtx,
    out: &mut Vec<SpecWfObligation>,
    limit: u32,
) with Alloc
    ensures out.len() >= old(out).len()
    decreases limit
{
    if limit == 0u32 || (expr_id.index() as usize) >= hir.exprs.len() {
        return;
    }
    let expr = hir.expr(expr_id);
    match &expr.kind {
        HirExprKind::TupleLit(es) => {
            for i in 0usize..es.len()
                invariant out.len() >= old(out).len()
            {
                check_decreases_nonneg(hir, es[i], ctx, out, limit - 1u32);
            }
        }
        _ => match ty_int_kind(hir, expr.ty) {
            Option::Some(k) => match coerce_to_nat_obligation(k) {
                Option::Some(ob) => {
                    record_spec_wf_ob(hir, ctx, expr_id, ob, expr.span.copy(), out);
                }
                Option::None => {}
            },
            Option::None => {}
        },
    }
}

/// Checks a specification expression `expr` left-to-right under `ctx`, recording every partial-op
/// obligation (`s[i]`, `s[a..b]`, truncating `/` `%`, `Int -> Nat`, shifts, mixed bitwise `Int`,
/// `trap` calls, `requires` calls, `Map` indexing) into `out` and refusing abstract `Prop` splits.
pub fn check_spec_expr_wf(
    hir: &HirArena,
    expr: HirExprId,
    ctx: &mut SpecWfCtx,
    out: &mut Vec<SpecWfObligation>,
) -> (errors: usize) with Diag + Alloc + Steps + div
    requires (expr.index() as usize) < hir.exprs.len()
    ensures ctx.facts.len() == old(ctx).facts.len()
        && out.len() >= old(out).len()
{
    Steps::tick(1u64);
    let saved_mark = ctx.mark();
    let e = hir.expr(expr);
    let mut errors = 0usize;

    match &e.kind {
        HirExprKind::Binary { op, lhs, rhs, .. } => {
            match op {
                HirBinOp::And | HirBinOp::Implies => {
                    if (lhs.index() as usize) < hir.exprs.len() {
                        errors += check_spec_expr_wf(hir, *lhs, ctx, out);
                    }
                    let m = ctx.mark();
                    ctx.push_fact(PathFact::Holds(*lhs));
                    if (rhs.index() as usize) < hir.exprs.len() {
                        errors += check_spec_expr_wf(hir, *rhs, ctx, out);
                    }
                    ctx.truncate(m);
                }
                HirBinOp::Or => {
                    if (lhs.index() as usize) < hir.exprs.len() {
                        errors += check_spec_expr_wf(hir, *lhs, ctx, out);
                    }
                    let m = ctx.mark();
                    ctx.push_fact(PathFact::Negated(*lhs));
                    if (rhs.index() as usize) < hir.exprs.len() {
                        errors += check_spec_expr_wf(hir, *rhs, ctx, out);
                    }
                    ctx.truncate(m);
                }
                HirBinOp::Add
                | HirBinOp::Sub
                | HirBinOp::Mul
                | HirBinOp::Div
                | HirBinOp::Rem
                | HirBinOp::Shl
                | HirBinOp::Shr
                | HirBinOp::BitAnd
                | HirBinOp::BitOr
                | HirBinOp::BitXor => {
                    if (lhs.index() as usize) < hir.exprs.len() {
                        errors += check_spec_expr_wf(hir, *lhs, ctx, out);
                    }
                    if (rhs.index() as usize) < hir.exprs.len() {
                        errors += check_spec_expr_wf(hir, *rhs, ctx, out);
                    }
                    if (lhs.index() as usize) < hir.exprs.len() && (rhs.index() as usize) < hir.exprs.len() {
                        match (shift_lhs_kind(hir, *op, *lhs), ty_int_kind(hir, hir.expr(*rhs).ty)) {
                            (Option::Some(lk), Option::Some(rk)) => {
                                match spec_int_op_typing(*op, lk, rk) {
                                    Option::Some(typing) => match typing.obligation {
                                        Option::Some(wf_kind) => {
                                            record_spec_wf_ob(hir, ctx, expr, wf_kind, e.span.copy(), out);
                                        }
                                        Option::None => {}
                                    },
                                    Option::None => {
                                        if *op == HirBinOp::BitAnd || *op == HirBinOp::BitOr || *op == HirBinOp::BitXor {
                                            Diag::report(make_front_diag(
                                                FrontDiagCode::SpecWfFailed,
                                                DiagSeverity::Error,
                                                "bitwise `& | ^` in specifications requires at least one fixed-width machine integer operand",
                                                e.span.copy(),
                                                Option::Some("narrow an `Int` operand explicitly with `M::narrow(e)` (e.g. `u64::narrow(e)`)"),
                                            ));
                                            errors += 1usize;
                                        } else if *op == HirBinOp::Shl || *op == HirBinOp::Shr {
                                            Diag::report(make_front_diag(
                                                FrontDiagCode::SpecWfFailed,
                                                DiagSeverity::Error,
                                                "ghost bit shifts `<<`/`>>` require a fixed-width machine integer LHS",
                                                e.span.copy(),
                                                Option::Some("narrow the left operand to a fixed-width integer `M::narrow(x)` before shifting"),
                                            ));
                                            errors += 1usize;
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
                _ => {
                    if (lhs.index() as usize) < hir.exprs.len() {
                        errors += check_spec_expr_wf(hir, *lhs, ctx, out);
                    }
                    if (rhs.index() as usize) < hir.exprs.len() {
                        errors += check_spec_expr_wf(hir, *rhs, ctx, out);
                    }
                }
            }
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            if (cond.index() as usize) < hir.exprs.len() {
                if ty_is_prop(hir, hir.expr(*cond).ty) {
                    Diag::report(make_front_diag(
                        FrontDiagCode::NonDecidableSplit,
                        DiagSeverity::Error,
                        "cannot case-split with `if` on an abstract `Prop` condition (Tactile stays within `{propext, Quot.sound}`)",
                        hir.expr(*cond).span.copy(),
                        Option::Some("use a `bool` specification condition or match on an explicit decidability witness"),
                    ));
                    errors += 1usize;
                }
                errors += check_spec_expr_wf(hir, *cond, ctx, out);
            }
            let m = ctx.mark();
            ctx.push_fact(PathFact::Holds(*cond));
            if (then_branch.index() as usize) < hir.exprs.len() {
                errors += check_spec_expr_wf(hir, *then_branch, ctx, out);
            }
            ctx.truncate(m);
            match else_branch {
                Option::Some(eb) => {
                    ctx.push_fact(PathFact::Negated(*cond));
                    if (eb.index() as usize) < hir.exprs.len() {
                        errors += check_spec_expr_wf(hir, *eb, ctx, out);
                    }
                    ctx.truncate(m);
                }
                Option::None => {}
            }
        }
        HirExprKind::Match { scrutinee, arms } => {
            if (scrutinee.index() as usize) < hir.exprs.len() {
                if ty_is_prop(hir, hir.expr(*scrutinee).ty) {
                    Diag::report(make_front_diag(
                        FrontDiagCode::NonDecidableSplit,
                        DiagSeverity::Error,
                        "cannot `match` on an abstract `Prop` scrutinee",
                        hir.expr(*scrutinee).span.copy(),
                        Option::Some("case-split only on `bool` or inductive/data values"),
                    ));
                    errors += 1usize;
                }
                errors += check_spec_expr_wf(hir, *scrutinee, ctx, out);
            }
            for ai in 0usize..arms.len()
                invariant ctx.facts.len() == saved_mark && out.len() >= old(out).len()
            {
                let m = ctx.mark();
                match arms[ai].guard {
                    Option::Some(g) => {
                        if (g.index() as usize) < hir.exprs.len() {
                            if ty_is_prop(hir, hir.expr(g).ty) {
                                Diag::report(make_front_diag(
                                    FrontDiagCode::NonDecidableSplit,
                                    DiagSeverity::Error,
                                    "`match` arm guard must be decidable `bool`, not abstract `Prop`",
                                    hir.expr(g).span.copy(),
                                    Option::Some("replace the `Prop` guard with a `bool` expression"),
                                ));
                                errors += 1usize;
                            }
                            errors += check_spec_expr_wf(hir, g, ctx, out);
                        }
                        ctx.push_fact(PathFact::Holds(g));
                    }
                    Option::None => {}
                }
                if (arms[ai].body.index() as usize) < hir.exprs.len() {
                    errors += check_spec_expr_wf(hir, arms[ai].body, ctx, out);
                }
                ctx.truncate(m);
            }
        }
        HirExprKind::Cast { expr: inner, target, .. } => {
            if (inner.index() as usize) < hir.exprs.len() {
                errors += check_spec_expr_wf(hir, *inner, ctx, out);
                let target_is_nat = match ty_int_kind(hir, *target) {
                    Option::Some(IntKind::Nat) => true,
                    _ => false,
                };
                if target_is_nat {
                    match ty_int_kind(hir, hir.expr(*inner).ty) {
                        Option::Some(src_k) => match coerce_to_nat_obligation(src_k) {
                            Option::Some(ob) => {
                                record_spec_wf_ob(hir, ctx, expr, ob, e.span.copy(), out);
                            }
                            Option::None => {}
                        },
                        Option::None => {}
                    }
                }
            }
        }
        HirExprKind::Index { base, index } => {
            if (base.index() as usize) < hir.exprs.len() {
                errors += check_spec_expr_wf(hir, *base, ctx, out);
            }
            if (index.index() as usize) < hir.exprs.len() {
                errors += check_spec_expr_wf(hir, *index, ctx, out);
                match ty_int_kind(hir, hir.expr(*index).ty) {
                    Option::Some(idx_k) => match coerce_to_nat_obligation(idx_k) {
                        Option::Some(ob) => {
                            record_spec_wf_ob(hir, ctx, *index, ob, hir.expr(*index).span.copy(), out);
                        }
                        Option::None => {}
                    },
                    Option::None => {}
                }
            }
            let is_map = (base.index() as usize) < hir.exprs.len()
                && ty_is_map_adt(hir, hir.expr(*base).ty, 16u32);
            let wf_kind = if is_map {
                SpecWfKind::MapKeyPresent
            } else {
                SpecWfKind::SeqIndexBounds
            };
            record_spec_wf_ob(hir, ctx, expr, wf_kind, e.span.copy(), out);
        }
        HirExprKind::Slice { base, lo, hi, .. } => {
            if (base.index() as usize) < hir.exprs.len() {
                errors += check_spec_expr_wf(hir, *base, ctx, out);
            }
            match lo {
                Option::Some(le) => {
                    if (le.index() as usize) < hir.exprs.len() {
                        errors += check_spec_expr_wf(hir, *le, ctx, out);
                        match ty_int_kind(hir, hir.expr(*le).ty) {
                            Option::Some(k) => match coerce_to_nat_obligation(k) {
                                Option::Some(ob) => {
                                    record_spec_wf_ob(hir, ctx, *le, ob, hir.expr(*le).span.copy(), out);
                                }
                                Option::None => {}
                            },
                            Option::None => {}
                        }
                    }
                }
                Option::None => {}
            }
            match hi {
                Option::Some(he) => {
                    if (he.index() as usize) < hir.exprs.len() {
                        errors += check_spec_expr_wf(hir, *he, ctx, out);
                        match ty_int_kind(hir, hir.expr(*he).ty) {
                            Option::Some(k) => match coerce_to_nat_obligation(k) {
                                Option::Some(ob) => {
                                    record_spec_wf_ob(hir, ctx, *he, ob, hir.expr(*he).span.copy(), out);
                                }
                                Option::None => {}
                            },
                            Option::None => {}
                        }
                    }
                }
                Option::None => {}
            }
            record_spec_wf_ob(hir, ctx, expr, SpecWfKind::SeqSliceBounds, e.span.copy(), out);
        }
        HirExprKind::Call { callee, args, .. } => {
            for ai in 0usize..args.len()
                invariant ctx.facts.len() == saved_mark && out.len() >= old(out).len()
            {
                let (ae, _) = args[ai];
                if (ae.index() as usize) < hir.exprs.len() {
                    errors += check_spec_expr_wf(hir, ae, ctx, out);
                }
            }
            if (callee.index() as usize) < hir.items.len() {
                match &hir.item(*callee).kind {
                    HirItemKind::Fn { params, row, clauses, .. } => {
                        // Target-typed `Int -> Nat` check for `Nat` parameters.
                        for ai in 0usize..args.len()
                            invariant out.len() >= old(out).len()
                        {
                            if ai < params.len() {
                                let pid = params[ai];
                                let (ae, _) = args[ai];
                                if (pid.index() as usize) < hir.locals.len()
                                    && (ae.index() as usize) < hir.exprs.len()
                                {
                                    let param_is_nat = match ty_int_kind(hir, hir.local(pid).ty) {
                                        Option::Some(IntKind::Nat) => true,
                                        _ => false,
                                    };
                                    if param_is_nat {
                                        match ty_int_kind(hir, hir.expr(ae).ty) {
                                            Option::Some(arg_k) => match coerce_to_nat_obligation(arg_k) {
                                                Option::Some(ob) => {
                                                    record_spec_wf_ob(hir, ctx, ae, ob, hir.expr(ae).span.copy(), out);
                                                }
                                                Option::None => {}
                                            },
                                            Option::None => {}
                                        }
                                    }
                                }
                            }
                        }
                        let mut has_req = false;
                        for ci in 0usize..clauses.len() {
                            let cid = clauses[ci];
                            if (cid.index() as usize) < hir.clauses.len()
                                && hir.clause(cid).kind == ClauseKind::Requires
                            {
                                has_req = true;
                                break;
                            }
                        }
                        if has_req {
                            record_spec_wf_ob(hir, ctx, expr, SpecWfKind::CallRequires { callee: *callee }, e.span.copy(), out);
                        }
                        if (row.index() as usize) < hir.rows.len() && hir.row(*row).has_trap() {
                            record_spec_wf_ob(hir, ctx, expr, SpecWfKind::TrapCallNoTrap { callee: *callee }, e.span.copy(), out);
                        }
                    }
                    HirItemKind::Law { clauses, .. } => {
                        let mut has_req = false;
                        for ci in 0usize..clauses.len() {
                            let cid = clauses[ci];
                            if (cid.index() as usize) < hir.clauses.len()
                                && hir.clause(cid).kind == ClauseKind::Requires
                            {
                                has_req = true;
                                break;
                            }
                        }
                        if has_req {
                            record_spec_wf_ob(hir, ctx, expr, SpecWfKind::CallRequires { callee: *callee }, e.span.copy(), out);
                        }
                    }
                    _ => {}
                }
            }
        }
        HirExprKind::Quant { binders, body, .. } => {
            let m = ctx.mark();
            for bi in 0usize..binders.len()
                invariant out.len() >= old(out).len()
            {
                match &binders[bi] {
                    HirQuantBinder::Bounded { pat: _, domain, domain_is_finite } => {
                        if (domain.index() as usize) < hir.exprs.len() {
                            errors += check_spec_expr_wf(hir, *domain, ctx, out);
                        }
                        if !(*domain_is_finite) {
                            Diag::report(make_front_diag(
                                FrontDiagCode::SpecWfFailed,
                                DiagSeverity::Error,
                                "bounded quantifier domain must be finite (open-ended range `a..` is refused)",
                                e.span.copy(),
                                Option::Some("use a finite range `a..b` or a typed quantifier `forall x: T`"),
                            ));
                            errors += 1usize;
                            record_spec_wf_ob(hir, ctx, *domain, SpecWfKind::BoundedQuantFinite, e.span.copy(), out);
                        }
                        ctx.push_fact(PathFact::BinderInDomain { domain: *domain });
                    }
                    HirQuantBinder::Typed { .. } => {}
                }
            }
            if (body.index() as usize) < hir.exprs.len() {
                errors += check_spec_expr_wf(hir, *body, ctx, out);
            }
            ctx.truncate(m);
        }
        HirExprKind::Block { stmts, tail } => {
            let m = ctx.mark();
            for si in 0usize..stmts.len()
                invariant out.len() >= old(out).len()
            {
                let sid = stmts[si];
                if (sid.index() as usize) < hir.stmts.len() {
                    match &hir.stmt(sid).kind {
                        HirStmtKind::Let { ascribed_ty, init, else_block, .. } => {
                            if (init.index() as usize) < hir.exprs.len() {
                                errors += check_spec_expr_wf(hir, *init, ctx, out);
                                match ascribed_ty {
                                    Option::Some(aty) => {
                                        let expects_nat = match ty_int_kind(hir, *aty) {
                                            Option::Some(IntKind::Nat) => true,
                                            _ => false,
                                        };
                                        if expects_nat {
                                            match ty_int_kind(hir, hir.expr(*init).ty) {
                                                Option::Some(ik) => match coerce_to_nat_obligation(ik) {
                                                    Option::Some(ob) => {
                                                        record_spec_wf_ob(hir, ctx, *init, ob, hir.expr(*init).span.copy(), out);
                                                    }
                                                    Option::None => {}
                                                },
                                                Option::None => {}
                                            }
                                        }
                                    }
                                    Option::None => {}
                                }
                            }
                            match else_block {
                                Option::Some(eb) => {
                                    if (eb.index() as usize) < hir.exprs.len() {
                                        errors += check_spec_expr_wf(hir, *eb, ctx, out);
                                    }
                                }
                                Option::None => {}
                            }
                        }
                        HirStmtKind::Assert { prop, .. } => {
                            if (prop.index() as usize) < hir.exprs.len() {
                                errors += check_spec_expr_wf(hir, *prop, ctx, out);
                                ctx.push_fact(PathFact::Holds(*prop));
                            }
                        }
                        HirStmtKind::Expr { expr: se, .. } | HirStmtKind::GhostStmt(se) => {
                            if (se.index() as usize) < hir.exprs.len() {
                                errors += check_spec_expr_wf(hir, *se, ctx, out);
                            }
                        }
                        _ => {}
                    }
                }
            }
            match tail {
                Option::Some(t) => {
                    if (t.index() as usize) < hir.exprs.len() {
                        errors += check_spec_expr_wf(hir, *t, ctx, out);
                    }
                }
                Option::None => {}
            }
            ctx.truncate(m);
        }
        HirExprKind::Unary { operand, .. }
        | HirExprKind::Field { base: operand, .. }
        | HirExprKind::Narrow { expr: operand, .. }
        | HirExprKind::GhostBlock(operand) => {
            if (operand.index() as usize) < hir.exprs.len() {
                errors += check_spec_expr_wf(hir, *operand, ctx, out);
            }
        }
        HirExprKind::CallValue { callee_expr, args } => {
            if (callee_expr.index() as usize) < hir.exprs.len() && !hir.callee_is_field_of_receiver(*callee_expr, args) {
                errors += check_spec_expr_wf(hir, *callee_expr, ctx, out);
            }
            for ai in 0usize..args.len()
                invariant ctx.facts.len() == saved_mark && out.len() >= old(out).len()
            {
                let (ae, _) = args[ai];
                if (ae.index() as usize) < hir.exprs.len() {
                    errors += check_spec_expr_wf(hir, ae, ctx, out);
                }
            }
        }
        HirExprKind::TupleLit(es) | HirExprKind::ArrayLit(es) => {
            for ei in 0usize..es.len()
                invariant ctx.facts.len() == saved_mark && out.len() >= old(out).len()
            {
                if (es[ei].index() as usize) < hir.exprs.len() {
                    errors += check_spec_expr_wf(hir, es[ei], ctx, out);
                }
            }
        }
        HirExprKind::StructLit { fields, .. } => {
            for fi in 0usize..fields.len()
                invariant ctx.facts.len() == saved_mark && out.len() >= old(out).len()
            {
                let (_, fe) = fields[fi];
                if (fe.index() as usize) < hir.exprs.len() {
                    errors += check_spec_expr_wf(hir, fe, ctx, out);
                }
            }
        }
        HirExprKind::Returns { call, expected, .. } => {
            if (call.index() as usize) < hir.exprs.len() {
                errors += check_spec_expr_wf(hir, *call, ctx, out);
            }
            if (expected.index() as usize) < hir.exprs.len() {
                errors += check_spec_expr_wf(hir, *expected, ctx, out);
            }
        }
        HirExprKind::Calc { start, steps } => {
            if (start.index() as usize) < hir.exprs.len() {
                errors += check_spec_expr_wf(hir, *start, ctx, out);
            }
            for si in 0usize..steps.len()
                invariant ctx.facts.len() == saved_mark && out.len() >= old(out).len()
            {
                if (steps[si].rhs.index() as usize) < hir.exprs.len() {
                    errors += check_spec_expr_wf(hir, steps[si].rhs, ctx, out);
                }
            }
        }
        _ => {}
    }

    ctx.truncate(saved_mark);
    errors
}

/// Helper: checks all clauses of `target_kind` in `clauses` left-to-right starting from `base_mark`.
fn check_clause_kind_group(
    hir: &HirArena,
    clauses: &[HirClauseId],
    target_kind: ClauseKind,
    ctx: &mut SpecWfCtx,
    base_mark: usize,
    out: &mut Vec<SpecWfObligation>,
) -> usize with Diag + Alloc + Steps + div
    requires base_mark <= ctx.facts.len()
    ensures ctx.facts.len() == base_mark && out.len() >= old(out).len()
{
    ctx.truncate(base_mark);
    let mut errs = 0usize;
    for i in 0usize..clauses.len()
        invariant base_mark <= ctx.facts.len() && out.len() >= old(out).len()
    {
        let cid = clauses[i];
        if (cid.index() as usize) < hir.clauses.len() {
            let cl = hir.clause(cid);
            if cl.kind == target_kind {
                ctx.active_clause = Option::Some(cid);
                if (cl.expr.index() as usize) < hir.exprs.len() {
                    errs += check_spec_expr_wf(hir, cl.expr, ctx, out);
                    if target_kind == ClauseKind::Decreases {
                        check_decreases_nonneg(hir, cl.expr, ctx, out, 16u32);
                    }
                    ctx.push_fact(PathFact::Holds(cl.expr));
                }
            }
        }
    }
    ctx.active_clause = Option::None;
    ctx.truncate(base_mark);
    errs
}

/// Checks an ordered clause slice left-to-right (accumulating earlier clauses of the same kind
/// and enclosing `requires` into `ctx`) and emits all well-formedness obligations.
pub fn check_clause_seq_wf(
    hir: &HirArena,
    owner: HirItemId,
    clauses: &[HirClauseId],
    inside_eq_spec: bool,
    out: &mut Vec<SpecWfObligation>,
) -> (errors: usize) with Diag + Alloc + Steps + div
    requires (owner.index() as usize) < hir.items.len()
    ensures out.len() >= old(out).len()
{
    let mut ctx = SpecWfCtx::new(owner, inside_eq_spec);
    let mut errors = 0usize;

    // 1. Check `requires` left-to-right and keep them assumed for all remaining clause kinds.
    for i in 0usize..clauses.len()
        invariant out.len() >= old(out).len()
    {
        let cid = clauses[i];
        if (cid.index() as usize) < hir.clauses.len() {
            let cl = hir.clause(cid);
            if cl.kind == ClauseKind::Requires {
                ctx.active_clause = Option::Some(cid);
                if (cl.expr.index() as usize) < hir.exprs.len() {
                    errors += check_spec_expr_wf(hir, cl.expr, &mut ctx, out);
                    ctx.push_fact(PathFact::Holds(cl.expr));
                }
            }
        }
    }
    ctx.active_clause = Option::None;
    let req_mark = ctx.mark();

    // 2. Check each remaining clause kind independently on top of `requires` (disjoint exit kinds).
    errors += check_clause_kind_group(hir, clauses, ClauseKind::OkIf, &mut ctx, req_mark, out);
    errors += check_clause_kind_group(hir, clauses, ClauseKind::Ensures, &mut ctx, req_mark, out);
    errors += check_clause_kind_group(hir, clauses, ClauseKind::Exits, &mut ctx, req_mark, out);
    errors += check_clause_kind_group(hir, clauses, ClauseKind::Decreases, &mut ctx, req_mark, out);
    errors += check_clause_kind_group(hir, clauses, ClauseKind::Invariant, &mut ctx, req_mark, out);

    errors
}

/// Scans an item body for embedded loop invariants/decreases, handler invariants, and `assert`s.
fn scan_body_spec_wf(
    hir: &HirArena,
    owner: HirItemId,
    expr_id: HirExprId,
    ctx: &mut SpecWfCtx,
    out: &mut Vec<SpecWfObligation>,
) -> usize with Diag + Alloc + Steps + div
    requires (owner.index() as usize) < hir.items.len()
    ensures ctx.facts.len() == old(ctx).facts.len() && out.len() >= old(out).len()
{
    Steps::tick(1u64);
    let saved_mark = ctx.mark();
    if (expr_id.index() as usize) >= hir.exprs.len() {
        return 0usize;
    }
    let mut errs = 0usize;
    match &hir.expr(expr_id).kind {
        HirExprKind::Loop { invariants, decreases, body, .. } => {
            errs += check_clause_kind_group(hir, invariants.as_slice(), ClauseKind::Invariant, ctx, saved_mark, out);
            match decreases {
                Option::Some(cid) => {
                    if (cid.index() as usize) < hir.clauses.len() {
                        let cl = hir.clause(*cid);
                        ctx.active_clause = Option::Some(*cid);
                        if (cl.expr.index() as usize) < hir.exprs.len() {
                            errs += check_spec_expr_wf(hir, cl.expr, ctx, out);
                            check_decreases_nonneg(hir, cl.expr, ctx, out, 16u32);
                        }
                        ctx.active_clause = Option::None;
                    }
                }
                Option::None => {}
            }
            errs += scan_body_spec_wf(hir, owner, *body, ctx, out);
        }
        HirExprKind::While { cond, invariants, decreases, body, .. } => {
            errs += scan_body_spec_wf(hir, owner, *cond, ctx, out);
            errs += check_clause_kind_group(hir, invariants.as_slice(), ClauseKind::Invariant, ctx, saved_mark, out);
            match decreases {
                Option::Some(cid) => {
                    if (cid.index() as usize) < hir.clauses.len() {
                        let cl = hir.clause(*cid);
                        ctx.active_clause = Option::Some(*cid);
                        if (cl.expr.index() as usize) < hir.exprs.len() {
                            errs += check_spec_expr_wf(hir, cl.expr, ctx, out);
                            check_decreases_nonneg(hir, cl.expr, ctx, out, 16u32);
                        }
                        ctx.active_clause = Option::None;
                    }
                }
                Option::None => {}
            }
            errs += scan_body_spec_wf(hir, owner, *body, ctx, out);
        }
        HirExprKind::For { iter_expr, invariants, body, .. } => {
            errs += scan_body_spec_wf(hir, owner, *iter_expr, ctx, out);
            errs += check_clause_kind_group(hir, invariants.as_slice(), ClauseKind::Invariant, ctx, saved_mark, out);
            errs += scan_body_spec_wf(hir, owner, *body, ctx, out);
        }
        HirExprKind::Handle { scrutinee, invariants, arms, .. } => {
            errs += scan_body_spec_wf(hir, owner, *scrutinee, ctx, out);
            errs += check_clause_kind_group(hir, invariants.as_slice(), ClauseKind::Invariant, ctx, saved_mark, out);
            for ai in 0usize..arms.len()
                invariant ctx.facts.len() == saved_mark && out.len() >= old(out).len()
            {
                errs += scan_body_spec_wf(hir, owner, arms[ai].body, ctx, out);
            }
        }
        HirExprKind::Block { stmts, tail } => {
            for si in 0usize..stmts.len()
                invariant out.len() >= old(out).len()
            {
                let sid = stmts[si];
                if (sid.index() as usize) < hir.stmts.len() {
                    match &hir.stmt(sid).kind {
                        HirStmtKind::Assert { prop, .. } => {
                            if (prop.index() as usize) < hir.exprs.len() {
                                errs += check_spec_expr_wf(hir, *prop, ctx, out);
                                ctx.push_fact(PathFact::Holds(*prop));
                            }
                        }
                        HirStmtKind::Let { init, else_block, .. } => {
                            errs += scan_body_spec_wf(hir, owner, *init, ctx, out);
                            match else_block {
                                Option::Some(eb) => { errs += scan_body_spec_wf(hir, owner, *eb, ctx, out); }
                                Option::None => {}
                            }
                        }
                        HirStmtKind::Expr { expr: e, .. }
                        | HirStmtKind::Defer(e)
                        | HirStmtKind::GhostStmt(e) => {
                            errs += scan_body_spec_wf(hir, owner, *e, ctx, out);
                        }
                        HirStmtKind::LocalItem(_) => {}
                    }
                }
            }
            match tail {
                Option::Some(t) => { errs += scan_body_spec_wf(hir, owner, *t, ctx, out); }
                Option::None => {}
            }
            ctx.truncate(saved_mark);
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            errs += scan_body_spec_wf(hir, owner, *cond, ctx, out);
            errs += scan_body_spec_wf(hir, owner, *then_branch, ctx, out);
            match else_branch {
                Option::Some(eb) => { errs += scan_body_spec_wf(hir, owner, *eb, ctx, out); }
                Option::None => {}
            }
        }
        HirExprKind::Match { scrutinee, arms } => {
            errs += scan_body_spec_wf(hir, owner, *scrutinee, ctx, out);
            for ai in 0usize..arms.len()
                invariant ctx.facts.len() == saved_mark && out.len() >= old(out).len()
            {
                errs += scan_body_spec_wf(hir, owner, arms[ai].body, ctx, out);
            }
        }
        HirExprKind::GhostBlock(inner) => {
            if (inner.index() as usize) < hir.exprs.len() {
                errs += check_spec_expr_wf(hir, *inner, ctx, out);
            }
        }
        _ => {}
    }
    ctx.truncate(saved_mark);
    errs
}

/// Runs specification arithmetic validation and left-to-right `spec_wf` obligation generation across
/// every function, law, loop, handler, and struct invariant in `hir`.
pub fn check_crate_spec_wf(
    hir: &HirArena,
) -> (report: SpecWfReport) with Diag + Alloc + Steps + div
    ensures true
{
    let mut obligations: Vec<SpecWfObligation> = Vec::new();
    let mut error_count = 0usize;

    for i in 0usize..hir.items.len() {
        Steps::tick(1u64);
        let it = &hir.items[i];
        match &it.kind {
            HirItemKind::Fn { clauses, body, .. } => {
                error_count += check_clause_seq_wf(hir, it.id, clauses.as_slice(), false, &mut obligations);
                match body {
                    Option::Some(bid) => {
                        if (bid.index() as usize) < hir.bodies.len() {
                            let mut ctx = SpecWfCtx::new(it.id, false);
                            for ci in 0usize..clauses.len() {
                                let cid = clauses[ci];
                                if (cid.index() as usize) < hir.clauses.len()
                                    && hir.clause(cid).kind == ClauseKind::Requires
                                {
                                    ctx.push_fact(PathFact::Holds(hir.clause(cid).expr));
                                }
                            }
                            error_count += scan_body_spec_wf(hir, it.id, hir.body(*bid).root, &mut ctx, &mut obligations);
                        }
                    }
                    Option::None => {}
                }
            }
            HirItemKind::Law { clauses, body, .. } => {
                let inside_eq = name_tail_eq(&it.name, "eq_spec");
                error_count += check_clause_seq_wf(hir, it.id, clauses.as_slice(), inside_eq, &mut obligations);
                match body {
                    Option::Some(bid) => {
                        if (bid.index() as usize) < hir.bodies.len() {
                            let mut ctx = SpecWfCtx::new(it.id, inside_eq);
                            for ci in 0usize..clauses.len() {
                                let cid = clauses[ci];
                                if (cid.index() as usize) < hir.clauses.len()
                                    && hir.clause(cid).kind == ClauseKind::Requires
                                {
                                    ctx.push_fact(PathFact::Holds(hir.clause(cid).expr));
                                }
                            }
                            error_count += scan_body_spec_wf(hir, it.id, hir.body(*bid).root, &mut ctx, &mut obligations);
                        }
                    }
                    Option::None => {}
                }
            }
            HirItemKind::Struct { invariants, .. } => {
                if invariants.len() > 0usize {
                    error_count += check_clause_seq_wf(hir, it.id, invariants.as_slice(), false, &mut obligations);
                }
            }
            HirItemKind::Effect { ops, .. } => {
                for oi in 0usize..ops.len() {
                    if ops[oi].clauses.len() > 0usize {
                        error_count += check_clause_seq_wf(
                            hir,
                            it.id,
                            ops[oi].clauses.as_slice(),
                            false,
                            &mut obligations,
                        );
                    }
                }
            }
            _ => {}
        }
    }

    SpecWfReport {
        obligations,
        error_count,
    }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// In ghost specifications, `/` and `%` always type over `Int` with truncating semantics and
/// require `SpecWfKind::DivNonZero`.
pub law spec_div_and_rem_truncate_with_nonzero(lhs: IntKind, rhs: IntKind)
    ensures spec_int_op_typing(HirBinOp::Div, lhs, rhs)
            == Option::Some(SpecOpTyping {
                result_kind: IntKind::Int,
                is_truncating_div: true,
                obligation: Option::Some(SpecWfKind::DivNonZero),
            })
        && spec_int_op_typing(HirBinOp::Rem, lhs, rhs)
            == Option::Some(SpecOpTyping {
                result_kind: IntKind::Int,
                is_truncating_div: true,
                obligation: Option::Some(SpecWfKind::DivNonZero),
            })
    by crush([spec_int_op_typing]);

/// Coercing `Int` to `Nat` always generates `SpecWfKind::IntToNatNonNeg` (`0 <= e`), while
/// unsigned machine types and `Nat` widen losslessly without an obligation.
pub law int_to_nat_coercion_rules()
    ensures coerce_to_nat_obligation(IntKind::Int) == Option::Some(SpecWfKind::IntToNatNonNeg)
        && coerce_to_nat_obligation(IntKind::I64) == Option::Some(SpecWfKind::IntToNatNonNeg)
        && coerce_to_nat_obligation(IntKind::U64) == Option::None
        && coerce_to_nat_obligation(IntKind::Usize) == Option::None
        && coerce_to_nat_obligation(IntKind::Nat) == Option::None
    by crush([coerce_to_nat_obligation, IntKind::is_signed]);

/// Mixed `Int`/word bitwise `& | ^` narrows the `Int` operand to machine type `M` under
/// `SpecWfKind::BitwiseIntNarrow { target: M }`.
pub law mixed_bitwise_narrows_int_to_machine(m: IntKind)
    requires m.is_machine()
    ensures spec_int_op_typing(HirBinOp::BitAnd, m, IntKind::Int)
            == Option::Some(SpecOpTyping {
                result_kind: m,
                is_truncating_div: false,
                obligation: Option::Some(SpecWfKind::BitwiseIntNarrow { target: m }),
            })
        && spec_int_op_typing(HirBinOp::BitAnd, IntKind::Int, m)
            == Option::Some(SpecOpTyping {
                result_kind: m,
                is_truncating_div: false,
                obligation: Option::Some(SpecWfKind::BitwiseIntNarrow { target: m }),
            })
    by crush([spec_int_op_typing, IntKind::is_machine]);

/// Inside `Eq::eq_spec`, ghost `==` stays non-evaluable `Prop` so `eq_spec` never degenerates
/// into a tautology.
#[simp]
pub law eq_spec_keeps_prop_equality(has_eq: bool)
    ensures !ghost_eq_is_decidable(has_eq, true)
    by crush([ghost_eq_is_decidable]);
