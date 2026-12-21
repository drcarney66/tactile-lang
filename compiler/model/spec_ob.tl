//! Definedness obligations and width-correct operator translation for specification expressions
//! (`compiler/model/spec_ob.tl`).
//!
//! The CIC model is total (`x / 0`, `Nat` subtraction and `mod` all have some value) and carries
//! no machine width. Source specifications are neither, so every partial operator records a proof
//! that it is defined under the enclosing path conditions (the proof is embedded in the emitted
//! declaration and checked by the kernel), and width-dependent operators are translated to their
//! exact modular meaning. An obligation that cannot be proved fails the whole declaration.

use compiler::front::lex::IntLitData;
use compiler::front::parse::BinOp;
use compiler::front::spec_src::{SrcBind, SrcTy, limbs_in_range, lit_limbs, src_within, str_eq, suffix_bits};
use compiler::model::spec_elab::{ProofState, SpecElabCtx, SpecElabErr, VarBind};
use compiler::model::spec_lit::lit_digits;
use lang::bool::bool;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use term::arena::{BinderInfo, FVarId, TermId, TermNode};
use term::debruijn::{close_binder, instantiate1};
use term::names::{Name, NameId};

// ---- Locals ------------------------------------------------------------------------------------------

/// A binding in scope while a specification is lowered, with its source type.
pub struct AstLocal {
    pub name: String,
    pub fvar: FVarId,
    pub term: TermId,
    pub ty: TermId,
    pub src: SrcTy,
}

impl Drop for AstLocal {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let AstLocal { name, fvar: _, term: _, ty: _, src: _ } = self;
        let _ = name;
    }
}

impl AstLocal {
    pub fn clone_local(&self) -> AstLocal with Alloc {
        AstLocal {
            name: self.name.clone(),
            fvar: self.fvar.copy(),
            term: self.term.copy(),
            ty: self.ty.copy(),
            src: self.src,
        }
    }
}

/// Source type of the innermost local called `name`.
pub fn src_named(locals: &[AstLocal], name: &str) -> SrcTy {
    let mut i = locals.len();
    while i > 0usize decreases i {
        i -= 1usize;
        if str_eq(locals[i].name.as_str(), name) {
            return locals[i].src;
        }
    }
    SrcTy::Unknown
}

/// Source types of the names in scope.
pub fn src_env(locals: &[AstLocal]) -> Vec<SrcBind> with Alloc {
    let mut env = Vec::<SrcBind>::with_capacity(locals.len());
    for i in 0usize..locals.len() {
        env.push(SrcBind { name: locals[i].name.clone(), ty: locals[i].src });
    }
    env
}

/// Source type of `self`, which resolves `Self` in type annotations.
pub fn src_self(locals: &[AstLocal]) -> SrcTy {
    let mut i = locals.len();
    while i > 0usize decreases i {
        i -= 1usize;
        if str_eq(locals[i].name.as_str(), "self") {
            return locals[i].src;
        }
    }
    SrcTy::Unknown
}

// ---- Literals ----------------------------------------------------------------------------------------

/// An integer literal as a `Nat` or `Int` term, at arbitrary precision.
pub fn int_lit(ctx: &mut SpecElabCtx, srcs: &[String], neg: bool, data: IntLitData, expected_ty: Option<TermId>) -> Result<TermId, SpecElabErr> with Alloc + div {
    let limbs = match lit_limbs(srcs, data) {
        Option::Some(l) => l,
        Option::None => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("integer literal too large"))),
    };
    let mut int_suffix = false;
    if let Option::Some((bits, signed)) = suffix_bits(data.suffix) {
        if !limbs_in_range(limbs.as_slice(), neg, bits, signed) {
            return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("integer literal out of range for its suffix")));
        }
        int_suffix = signed;
    }
    let n = ctx.arena.big_nat_lit(limbs.as_slice());
    let as_nat = expected_ty == Option::Some(ctx.base.nat_ty) || (!int_suffix && expected_ty != Option::Some(ctx.base.int_ty));
    if !neg && as_nat {
        return Result::Ok(n);
    }
    let pos = ctx.arena.app(ctx.base.int_of_nat, n);
    Result::Ok(if neg { ctx.arena.app(ctx.base.int_neg, pos) } else { pos })
}

/// Names the declaration whose definedness proof failed (outermost last).
pub fn in_decl(r: Result<NameId, SpecElabErr>, name: &str) -> Result<NameId, SpecElabErr> with Alloc {
    match r {
        Result::Err(SpecElabErr::Obligation(mut msg)) => {
            msg.push_str(" (in `");
            msg.push_str(name);
            msg.push_str("`)");
            Result::Err(SpecElabErr::Obligation(msg))
        }
        other => other,
    }
}

// ---- Obligation Context -----------------------------------------------------------------------------

/// A path condition in scope while lowering: `pf : prop` with `pf = FVar fvar`.
#[derive(Copy, Eq)]
pub struct ObHyp {
    pub fvar: FVarId,
    pub pf: TermId,
    pub prop: TermId,
}

/// A `let` binding that is substituted away after its block is lowered.
#[derive(Copy, Eq)]
pub struct ObLet {
    pub fvar: FVarId,
    pub val: TermId,
}

/// A discharged obligation `proof : stmt`, closed over its path conditions and then over every
/// binder that leaves scope while it is pending.
#[derive(Copy, Eq)]
pub struct ObProof {
    pub stmt: TermId,
    pub proof: TermId,
}

/// A call's precondition met in a proof body, and the path conditions it was met under.
pub struct ObOwed {
    pub hyps: Vec<ObHyp>,
    pub goal: TermId,
}

impl Drop for ObOwed {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ObOwed { hyps, goal: _ } = self;
        let _ = hyps;
    }
}

/// State of the enclosing declaration, saved while a referenced declaration is elaborated.
#[derive(Copy, Eq)]
pub struct ObFrame {
    pub hyp_floor: usize,
    pub let_floor: usize,
    pub proof_floor: usize,
    pub lenient: bool,
    pub proof_steps: bool,
    pub calls_only: bool,
    pub collect: bool,
    pub defer_exec: bool,
    pub want: SrcTy,
    pub hint: SrcTy,
}

pub struct ObCtx {
    pub hyps: Vec<ObHyp>,
    pub lets: Vec<ObLet>,
    pub proofs: Vec<ObProof>,
    pub hyp_floor: usize,
    pub let_floor: usize,
    pub proof_floor: usize,
    /// Inside proof bodies the lowered terms are only proof steps (never part of a statement), so
    /// nothing is recorded or refused.
    pub lenient: bool,
    /// Inside proof bodies (and `by` hints) a subtraction that cannot be shown exact keeps the `Nat`
    /// form of the definitions it is matched against; the term is only a proof step the kernel checks.
    pub proof_steps: bool,
    /// Set, with `lenient`, where only the preconditions of calls are owed: a `decreases` measure
    /// may be any number.
    pub calls_only: bool,
    /// Set in a proof body: the preconditions of the calls lowered are kept in `owed`, each with
    /// its path conditions, for the proof to discharge where the call stands.
    pub collect: bool,
    /// Set while a law's statement is lowered: the preconditions of executable calls go to `owed`
    /// too, to be proved once the `ensures` of the functions it calls are known.
    pub defer_exec: bool,
    pub owed: Vec<ObOwed>,
    /// Source type expected by the context of the next lowered expression.
    pub want: SrcTy,
    /// Width hint for a literal left operand of a shift (the type of the sibling operand).
    pub hint: SrcTy,
}

impl Drop for ObCtx {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ObCtx { hyps, lets, proofs, hyp_floor: _, let_floor: _, proof_floor: _, lenient: _, proof_steps: _, calls_only: _, collect: _, defer_exec: _, owed, want: _, hint: _ } = self;
        let _ = (hyps, lets, proofs, owed);
    }
}

fn ob_err(what: &str) -> SpecElabErr with Alloc {
    SpecElabErr::Obligation(String::from_str(what))
}

impl ObCtx {
    pub fn new() -> ObCtx with Alloc {
        ObCtx {
            hyps: Vec::new(),
            lets: Vec::new(),
            proofs: Vec::new(),
            hyp_floor: 0usize,
            let_floor: 0usize,
            proof_floor: 0usize,
            lenient: false,
            proof_steps: false,
            calls_only: false,
            collect: false,
            defer_exec: false,
            owed: Vec::new(),
            want: SrcTy::Unknown,
            hint: SrcTy::Unknown,
        }
    }

    /// Starts a new declaration: outer path conditions and `let`s are invisible to it.
    pub fn enter(&mut self) -> ObFrame {
        let frame = ObFrame {
            hyp_floor: self.hyp_floor,
            let_floor: self.let_floor,
            proof_floor: self.proof_floor,
            lenient: self.lenient,
            proof_steps: self.proof_steps,
            calls_only: self.calls_only,
            collect: self.collect,
            defer_exec: self.defer_exec,
            want: self.want,
            hint: self.hint,
        };
        self.hyp_floor = self.hyps.len();
        self.let_floor = self.lets.len();
        self.proof_floor = self.proofs.len();
        self.lenient = false;
        self.proof_steps = false;
        self.calls_only = false;
        self.collect = false;
        self.defer_exec = false;
        self.want = SrcTy::Unknown;
        self.hint = SrcTy::Unknown;
        frame
    }

    /// Obligations recorded by the current declaration (in recording order).
    pub fn pending(&self) -> Vec<ObProof> with Alloc {
        let mut out = Vec::<ObProof>::new();
        let mut i = self.proof_floor;
        while i < self.proofs.len() decreases self.proofs.len() - i {
            out.push(self.proofs[i]);
            i += 1usize;
        }
        out
    }

    /// Ends a declaration and restores the enclosing one.
    pub fn leave(&mut self, frame: ObFrame) {
        self.proofs.truncate(self.proof_floor);
        self.hyps.truncate(self.hyp_floor);
        self.lets.truncate(self.let_floor);
        self.hyp_floor = frame.hyp_floor;
        self.let_floor = frame.let_floor;
        self.proof_floor = frame.proof_floor;
        self.lenient = frame.lenient;
        self.proof_steps = frame.proof_steps;
        self.calls_only = frame.calls_only;
        self.collect = frame.collect;
        self.defer_exec = frame.defer_exec;
        self.want = frame.want;
        self.hint = frame.hint;
    }

    /// Marks used to discard a failed lowering attempt.
    pub fn snapshot(&self) -> (usize, usize, usize) {
        (self.hyps.len(), self.lets.len(), self.proofs.len())
    }

    pub fn restore(&mut self, snap: (usize, usize, usize)) {
        let (h, l, p) = snap;
        self.hyps.truncate(h);
        self.lets.truncate(l);
        self.proofs.truncate(p);
        self.want = SrcTy::Unknown;
        self.hint = SrcTy::Unknown;
    }

    /// Sets the source types expected of the next lowered expression (see `want`/`hint`).
    pub fn expect(&mut self, want: SrcTy, hint: SrcTy) {
        self.want = want;
        self.hint = hint;
    }

    /// Consumes the expectations set by `expect`.
    pub fn take(&mut self) -> (SrcTy, SrcTy) {
        let r = (self.want, self.hint);
        self.want = SrcTy::Unknown;
        self.hint = SrcTy::Unknown;
        r
    }

    /// Adds the path condition `prop` and returns the mark to restore with `pop_hyps`.
    pub fn assume(&mut self, ctx: &mut SpecElabCtx, prop: TermId) -> usize with Alloc {
        let mark = self.hyps.len();
        let (fv, pf) = ctx.fresh_fvar();
        self.hyps.push(ObHyp { fvar: fv, pf, prop });
        mark
    }

    /// Adds a path condition whose proof variable the caller already bound.
    pub fn assume_bound(&mut self, fvar: FVarId, pf: TermId, prop: TermId) with Alloc {
        self.hyps.push(ObHyp { fvar, pf, prop });
    }

    pub fn pop_hyps(&mut self, mark: usize) {
        self.hyps.truncate(mark);
    }

    pub fn push_let(&mut self, fvar: FVarId, val: TermId) with Alloc {
        self.lets.push(ObLet { fvar, val });
    }

    pub fn pop_lets(&mut self, mark: usize) {
        self.lets.truncate(mark);
    }

    fn subst_lets(&self, ctx: &mut SpecElabCtx, t: TermId) -> TermId with Alloc {
        let mut cur = t;
        let mut i = self.lets.len();
        while i > self.let_floor decreases i {
            i -= 1usize;
            cur = ctx.subst_fvar(cur, self.lets[i].fvar, self.lets[i].val);
        }
        cur
    }

    /// Searches for a proof of `goal` under the path conditions (no recording).
    fn solve(&self, ctx: &mut SpecElabCtx, goal: TermId) -> Option<TermId> with Alloc + div {
        let g = self.subst_lets(ctx, goal);
        ctx.ensure_foundational_helpers();
        let mut st = ProofState::new(Option::None);
        let mut i = self.hyp_floor;
        while i < self.hyps.len() decreases self.hyps.len() - i {
            let h = self.hyps[i];
            let p = self.subst_lets(ctx, h.prop);
            ctx.assume_hyp(&mut st, h.pf, p, 8u32);
            i += 1usize;
        }
        match ctx.prove_goal(&mut st, g, 8u32) {
            Result::Ok(pf) => Option::Some(pf),
            Result::Err(_) => match prove_positive(ctx, &mut st, g, 6u32) {
                Option::Some(pf) => Option::Some(pf),
                Option::None => match prove_below(ctx, &mut st, g) {
                    Option::Some(pf) => Option::Some(pf),
                    Option::None => prove_sum_below(ctx, &st, g),
                },
            },
        }
    }

    fn record(&mut self, ctx: &mut SpecElabCtx, goal: TermId, pf: TermId) with Alloc {
        let mut stmt = self.subst_lets(ctx, goal);
        let mut proof = pf;
        let mut i = self.hyps.len();
        while i > self.hyp_floor decreases i {
            i -= 1usize;
            let h = self.hyps[i];
            let p = self.subst_lets(ctx, h.prop);
            stmt = ctx.mk_forall_fv(ctx.base.nm_h, BinderInfo::Default, p, h.fvar, stmt);
            proof = ctx.mk_lam_fv(ctx.base.nm_h, BinderInfo::Default, p, h.fvar, proof);
        }
        self.proofs.push(ObProof { stmt, proof });
    }

    /// Requires `goal` under the path conditions, or fails the declaration with `what`.
    pub fn require(&mut self, ctx: &mut SpecElabCtx, goal: TermId, what: &str) -> Result<(), SpecElabErr> with Alloc + div {
        if self.lenient {
            return Result::Ok(());
        }
        match self.solve(ctx, goal) {
            Option::Some(pf) => {
                self.record(ctx, goal, pf);
                Result::Ok(())
            }
            Option::None => Result::Err(ob_err(what)),
        }
    }

    /// `true` (and recorded) when `goal` is provable under the path conditions.
    pub fn try_require(&mut self, ctx: &mut SpecElabCtx, goal: TermId) -> bool with Alloc + div {
        match self.solve(ctx, goal) {
            Option::Some(pf) => {
                if !self.lenient {
                    self.record(ctx, goal, pf);
                }
                true
            }
            Option::None => false,
        }
    }

    /// Keeps the precondition `goal` of a call, with the path conditions it is met under.
    pub fn owe(&mut self, ctx: &mut SpecElabCtx, goal: TermId) with Alloc {
        let mut hyps = Vec::<ObHyp>::new();
        let mut i = self.hyp_floor;
        while i < self.hyps.len() decreases self.hyps.len() - i {
            let h = self.hyps[i];
            let prop = self.subst_lets(ctx, h.prop);
            hyps.push(ObHyp { fvar: h.fvar, pf: h.pf, prop });
            i += 1usize;
        }
        let goal = self.subst_lets(ctx, goal);
        self.owed.push(ObOwed { hyps, goal });
    }

    /// Proves what `owed` holds in the proof state `st`, and empties it. Returns a goal not proved.
    pub(crate) fn discharge_owed(&mut self, ctx: &mut SpecElabCtx, st: &ProofState) -> Option<TermId> with Alloc + div {
        let mut failed: Option<TermId> = Option::None;
        for i in 0usize..self.owed.len() {
            if failed.is_some() { break; }
            let o = &self.owed[i];
            let mut here = st.clone_state();
            for k in 0usize..o.hyps.len() {
                ctx.assume_hyp(&mut here, o.hyps[k].pf, o.hyps[k].prop, 8u32);
            }
            let goal = o.goal;
            let proved = match ctx.prove_goal(&mut here, goal, 8u32) {
                Result::Ok(_) => true,
                Result::Err(_) => prove_positive(ctx, &mut here, goal, 6u32).is_some() || prove_below(ctx, &mut here, goal).is_some()
                    || prove_sum_below(ctx, &here, goal).is_some() || prove_succ_below(ctx, &here, goal).is_some(),
            };
            if !proved { failed = Option::Some(goal); }
        }
        self.owed.clear();
        failed
    }

    /// Closes pending obligations over the variable `fv : ty`, which is leaving scope.
    pub fn bind(&mut self, ctx: &mut SpecElabCtx, nm: NameId, ty: TermId, fv: FVarId) with Alloc {
        for i in 0usize..self.proofs.len() {
            let ob = self.proofs[i];
            let s2 = match close_binder(&mut ctx.arena, ob.stmt, fv) {
                Result::Ok(t) => t,
                Result::Err(_) => ob.stmt,
            };
            let p2 = match close_binder(&mut ctx.arena, ob.proof, fv) {
                Result::Ok(t) => t,
                Result::Err(_) => ob.proof,
            };
            if s2 != ob.stmt || p2 != ob.proof {
                let stmt = ctx.arena.forall_e(nm, BinderInfo::Default, ty, s2);
                let proof = ctx.arena.lam(nm, BinderInfo::Default, ty, p2);
                self.proofs[i] = ObProof { stmt, proof };
            }
        }
    }
}

/// Makes unfolding `name` (recorded as `recorded`) use the equal `body` without its embedded proofs.
pub fn unfold_without_proofs(ctx: &mut SpecElabCtx, name: NameId, recorded: TermId, body: TermId) with Alloc {
    let cur = match ctx.def_by_cic_name.get(&name.index()) {
        Option::Some(v) => *v,
        Option::None => return,
    };
    if cur != recorded {
        return;
    }
    let _ = ctx.def_by_cic_name.insert(name.index(), body);
    if ctx.abbrev_by_cic_name.contains_key(&name.index()) {
        let _ = ctx.abbrev_by_cic_name.insert(name.index(), body);
    }
}

/// Embeds discharged obligations around the closed term `body` as `(fun (_ : stmt) => body) proof`,
/// so the kernel checks each proof. Refuses obligations that still mention free variables.
pub fn wrap_obligations(ctx: &mut SpecElabCtx, obs: &[ObProof], body: TermId) -> Result<TermId, SpecElabErr> with Alloc {
    let mut cur = body;
    let mut i = obs.len();
    while i > 0usize decreases i {
        i -= 1usize;
        let ob = obs[i];
        if ctx.arena.has_fvar(ob.stmt) || ctx.arena.has_fvar(ob.proof) {
            return Result::Err(ob_err("definedness proof escapes its scope"));
        }
        let (fv, _) = ctx.fresh_fvar();
        let lam = ctx.mk_lam_fv(ctx.base.nm_h, BinderInfo::Default, ob.stmt, fv, cur);
        cur = ctx.arena.app(lam, ob.proof);
    }
    Result::Ok(cur)
}

// ---- Constants & Coercions --------------------------------------------------------------------------

fn base_const(ctx: &mut SpecElabCtx, ns: &str, n: &str) -> TermId with Alloc {
    let nm = ctx.arena.intern_name(&Name::str2(ns, n));
    ctx.arena.const_term(nm, &[])
}

/// `2^k` as a literal (`k < 4096`).
pub fn pow2_lit(ctx: &mut SpecElabCtx, k: u32) -> TermId with Alloc {
    let mut limbs = Vec::<u64>::new();
    let mut rem = k;
    while rem >= 64u32 decreases rem {
        limbs.push(0u64);
        rem -= 64u32;
    }
    limbs.push(1u64 << rem);
    ctx.arena.big_nat_lit(limbs.as_slice())
}

/// `2^bits - 1` as a literal.
pub fn max_lit(ctx: &mut SpecElabCtx, bits: u32) -> TermId with Alloc {
    let mut limbs = Vec::<u64>::new();
    let mut rem = bits;
    while rem >= 64u32 decreases rem {
        limbs.push(18446744073709551615u64);
        rem -= 64u32;
    }
    if rem > 0u32 {
        limbs.push((1u64 << rem) - 1u64);
    }
    ctx.arena.big_nat_lit(limbs.as_slice())
}

/// The modulus `2^w`: a literal below `2^64`, `Nat.pow 2 w` from there on.
pub fn two_pow(ctx: &mut SpecElabCtx, w: u32) -> TermId with Alloc {
    if w < 64u32 {
        return ctx.arena.nat_lit(1u64 << w);
    }
    let two = ctx.arena.nat_lit(2u64);
    let e = ctx.arena.nat_lit(w as u64);
    ctx.mk_app2(ctx.base.nat_pow, two, e)
}

pub fn of_nat(ctx: &mut SpecElabCtx, t: TermId) -> TermId with Alloc {
    ctx.arena.app(ctx.base.int_of_nat, t)
}

/// Lifts a `Nat` term to `Int` (no-op on `Int` terms).
pub fn to_int(ctx: &mut SpecElabCtx, t: TermId, is_int: bool) -> TermId with Alloc {
    if is_int { t } else { of_nat(ctx, t) }
}

fn int_le(ctx: &mut SpecElabCtx, a: TermId, b: TermId) -> TermId with Alloc {
    ctx.ensure_int_arith_helpers();
    ctx.mk_app2(ctx.helpers.int_le_def, a, b)
}

/// The operand `x` of an `Int.ofNat x` term.
fn as_of_nat(ctx: &SpecElabCtx, t: TermId) -> Option<TermId> {
    if let Option::Some((f, x)) = ctx.unfold_app1(t) {
        if f == ctx.base.int_of_nat {
            return Option::Some(x);
        }
    }
    Option::None
}

fn is_lit(ctx: &SpecElabCtx, t: TermId) -> bool {
    match ctx.arena.term_node(t) {
        TermNode::NatLit(_) => true,
        _ => false,
    }
}

/// `true` for a literal other than zero.
fn is_nonzero_lit(ctx: &SpecElabCtx, t: TermId) -> bool {
    is_lit(ctx, t) && ctx.try_nat_lit(t) != Option::Some(0u64)
}

/// The `Nat` term denoting the same value as `t : Int`, when one exists syntactically (or after a
/// proof that a subtraction does not go negative).
fn natify(ob: &mut ObCtx, ctx: &mut SpecElabCtx, t: TermId, depth: u32) -> Option<TermId> with Alloc + div
    decreases depth
{
    if let Option::Some(x) = as_of_nat(ctx, t) {
        return Option::Some(x);
    }
    if depth == 0u32 {
        return Option::None;
    }
    ctx.ensure_int_arith_helpers();
    if let Option::Some((f, a, b)) = ctx.unfold_app2(t) {
        if f == ctx.helpers.int_add_def || f == ctx.helpers.int_mul_def || f == ctx.helpers.int_sub_def {
            let na = natify(ob, ctx, a, depth - 1u32);
            let nb = natify(ob, ctx, b, depth - 1u32);
            if let (Option::Some(x), Option::Some(y)) = (na, nb) {
                if f == ctx.helpers.int_add_def {
                    return Option::Some(ctx.mk_app2(ctx.base.nat_add, x, y));
                }
                if f == ctx.helpers.int_mul_def {
                    return Option::Some(ctx.mk_app2(ctx.base.nat_mul, x, y));
                }
                if sub_is_nat(ob, ctx, x, y) {
                    return Option::Some(ctx.mk_app2(ctx.base.nat_sub, x, y));
                }
            }
        }
    }
    Option::None
}

/// An `Int` value in a `Nat` position: requires `0 <= t`.
pub fn coerce_nat(ob: &mut ObCtx, ctx: &mut SpecElabCtx, t: TermId) -> Result<TermId, SpecElabErr> with Alloc + div {
    if let Option::Some(n) = natify(ob, ctx, t, 8u32) {
        return Result::Ok(n);
    }
    let z = ctx.arena.nat_lit(0u64);
    let zi = of_nat(ctx, z);
    let ge = int_le(ctx, zi, t);
    require_defined(ob, ctx, ge, "Int value used as Nat may be negative")?;
    Result::Ok(ctx.arena.app(ctx.base.int_nat_abs, t))
}

/// Converts `t : t_ty` to the `expected` carrier when they are the two integer carriers.
pub fn coerce(ob: &mut ObCtx, ctx: &mut SpecElabCtx, t: TermId, t_ty: TermId, expected: Option<TermId>) -> Result<TermId, SpecElabErr> with Alloc + div {
    if let Option::Some(e) = expected {
        if e == ctx.base.nat_ty && t_ty == ctx.base.int_ty {
            return coerce_nat(ob, ctx, t);
        }
        if e == ctx.base.int_ty && t_ty == ctx.base.nat_ty {
            return Result::Ok(of_nat(ctx, t));
        }
    }
    Result::Ok(t)
}

/// The CIC carrier of a numeric source type.
/// A binding used by name (struct field shorthand) flowing into a typed slot: converted to the
/// slot type, and proved representable when the slot is machine-typed.
pub fn fill_slot(ob: &mut ObCtx, ctx: &mut SpecElabCtx, t: TermId, t_ty: TermId, slot_ty: TermId, slot: SrcTy, src: SrcTy) -> Result<TermId, SpecElabErr> with Alloc + div {
    let v = coerce(ob, ctx, t, t_ty, Option::Some(slot_ty))?;
    if let SrcTy::Word(bits, signed) = slot {
        if !src_within(src, bits, signed) {
            range_ob(ob, ctx, v, slot_ty == ctx.base.int_ty, bits, signed)?;
        }
    }
    Result::Ok(v)
}

pub fn carrier(ctx: &SpecElabCtx, src: SrcTy) -> Option<TermId> {
    match src {
        SrcTy::Word(_, signed) => Option::Some(if signed { ctx.base.int_ty } else { ctx.base.nat_ty }),
        SrcTy::Nat => Option::Some(ctx.base.nat_ty),
        SrcTy::Int => Option::Some(ctx.base.int_ty),
        _ => Option::None,
    }
}

/// `v` lies in the range of a `(bits, signed)` machine integer (what its type guarantees).
pub fn word_range(ctx: &mut SpecElabCtx, v: TermId, bits: u32, signed: bool) -> TermId with Alloc {
    if !signed {
        let max = max_lit(ctx, bits);
        return ctx.mk_app2(ctx.base.nat_le, v, max);
    }
    let half = pow2_lit(ctx, bits - 1u32);
    let hmax = max_lit(ctx, bits - 1u32);
    let half_i = of_nat(ctx, half);
    let neg = ctx.arena.app(ctx.base.int_neg, half_i);
    let lo = int_le(ctx, neg, v);
    let hmax_i = of_nat(ctx, hmax);
    let hi = int_le(ctx, v, hmax_i);
    ctx.mk_app2(ctx.base.and_c, lo, hi)
}

/// `l < r` or `l <= r` (`op`) as a proposition, for `Nat` or `Int` operands.
pub fn bound_prop(ctx: &mut SpecElabCtx, op: BinOp, l: CmpSide, l_int: bool, r: CmpSide, r_int: bool) -> Result<TermId, SpecElabErr> with Alloc {
    if !l_int && !r_int {
        return order_cmp(ctx, op, l, r, true);
    }
    let a = side_to_int(ctx, l, l_int);
    let b = side_to_int(ctx, r, r_int);
    ctx.ensure_int_arith_helpers();
    let f = if op == BinOp::Le { ctx.helpers.int_le_def } else { ctx.helpers.int_lt_def };
    Result::Ok(ctx.mk_app2(f, a, b))
}

/// `t` converted to the source type `target`; `lossless` when the source type alone keeps every
/// value. `T::truncate` (`wraps`) keeps the low bits. `as` never drops any, so otherwise it owes
/// that the value fits. `Int -> Nat` requires `0 <= t`.
pub fn cast_to(ob: &mut ObCtx, ctx: &mut SpecElabCtx, t: TermId, t_ty: TermId, target: SrcTy, lossless: bool, wraps: bool) -> Result<TermId, SpecElabErr> with Alloc + div {
    let goal = carrier(ctx, target);
    let numeric = t_ty == ctx.base.nat_ty || t_ty == ctx.base.int_ty;
    match target {
        SrcTy::Word(w, signed) => {
            let is_int = t_ty == ctx.base.int_ty;
            if lossless || (!signed && numeric && provably_in_range(ob, ctx, t, is_int, w)) {
                return coerce(ob, ctx, t, t_ty, goal);
            }
            if !numeric {
                return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("cast of a non-integer value")));
            }
            if !wraps {
                let v = coerce(ob, ctx, t, t_ty, goal)?;
                range_ob(ob, ctx, v, goal == Option::Some(ctx.base.int_ty), w, signed)?;
                return Result::Ok(v);
            }
            let low = truncate_bits(ctx, t, is_int, w);
            if signed { cast_signed(ctx, low, w) } else { Result::Ok(low) }
        }
        SrcTy::Nat | SrcTy::Int => coerce(ob, ctx, t, t_ty, goal),
        _ => {
            if numeric {
                return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("unsupported cast target")));
            }
            Result::Ok(t)
        }
    }
}

/// `true` when `0 <= t <= 2^w - 1` follows from the path conditions.
fn provably_in_range(ob: &mut ObCtx, ctx: &mut SpecElabCtx, t: TermId, t_is_int: bool, w: u32) -> bool with Alloc + div {
    let n = match natify(ob, ctx, t, 8u32) {
        Option::Some(n) => n,
        Option::None => {
            if t_is_int {
                return false;
            }
            t
        }
    };
    let max = max_lit(ctx, w);
    let g = ctx.mk_app2(ctx.base.nat_le, n, max);
    ob.try_require(ctx, g)
}

/// Requires `t` to be representable in a `(bits, signed)` machine integer.
pub fn range_ob(ob: &mut ObCtx, ctx: &mut SpecElabCtx, t: TermId, t_is_int: bool, bits: u32, signed: bool) -> Result<(), SpecElabErr> with Alloc + div {
    let what = "value may not fit its machine integer type";
    if !signed {
        let max = max_lit(ctx, bits);
        if !t_is_int {
            let g = ctx.mk_app2(ctx.base.nat_le, t, max);
            return ob.require(ctx, g, what);
        }
        let z = ctx.arena.nat_lit(0u64);
        let zi = of_nat(ctx, z);
        let lo = int_le(ctx, zi, t);
        ob.require(ctx, lo, what)?;
        let mi = of_nat(ctx, max);
        let hi = int_le(ctx, t, mi);
        return ob.require(ctx, hi, what);
    }
    let ti = to_int(ctx, t, t_is_int);
    let half = pow2_lit(ctx, bits - 1u32);
    let hmax = max_lit(ctx, bits - 1u32);
    let hi_n = of_nat(ctx, hmax);
    let hi = int_le(ctx, ti, hi_n);
    ob.require(ctx, hi, what)?;
    let half_i = of_nat(ctx, half);
    let neg = ctx.arena.app(ctx.base.int_neg, half_i);
    let lo = int_le(ctx, neg, ti);
    ob.require(ctx, lo, what)
}

// ---- Arithmetic -------------------------------------------------------------------------------------

/// `Int` `+ - * / %` (truncating division requires a nonzero divisor).
pub fn int_arith(ob: &mut ObCtx, ctx: &mut SpecElabCtx, op: BinOp, a: TermId, b: TermId) -> Result<TermId, SpecElabErr> with Alloc + div {
    ctx.ensure_int_arith_helpers();
    match op {
        BinOp::Add => Result::Ok(ctx.mk_app2(ctx.helpers.int_add_def, a, b)),
        BinOp::Sub => Result::Ok(ctx.mk_app2(ctx.helpers.int_sub_def, a, b)),
        BinOp::Mul => Result::Ok(ctx.mk_app2(ctx.helpers.int_mul_def, a, b)),
        BinOp::Div | BinOp::Rem => {
            let what = "divisor may be zero";
            let mag = match as_of_nat(ctx, b) {
                Option::Some(x) => Option::Some(x),
                Option::None => match ctx.unfold_app1(b) {
                    Option::Some((f, x)) => if f == ctx.base.int_neg { as_of_nat(ctx, x) } else { Option::None },
                    Option::None => Option::None,
                },
            };
            match mag {
                Option::Some(m) => {
                    if !is_nonzero_lit(ctx, m) {
                        let z = ctx.arena.nat_lit(0u64);
                        let pos = ctx.mk_app2(ctx.base.nat_lt, z, m);
                        require_defined(ob, ctx, pos, what)?;
                    }
                }
                Option::None => {
                    let z = ctx.arena.nat_lit(0u64);
                    let zi = of_nat(ctx, z);
                    let eqz = ctx.mk_eq(ctx.base.int_ty, b, zi);
                    let ne = ctx.arena.app(ctx.base.not_c, eqz);
                    require_defined(ob, ctx, ne, what)?;
                }
            }
            let f = base_const(ctx, "Int", if op == BinOp::Div { "tdiv" } else { "tmod" });
            Result::Ok(ctx.mk_app2(f, a, b))
        }
        _ => Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("unsupported binary operator"))),
    }
}

/// `Nat` `+ - * / %`. A subtraction not provably non-negative is exact over `Int`.
pub fn nat_arith(ob: &mut ObCtx, ctx: &mut SpecElabCtx, op: BinOp, a: TermId, b: TermId) -> Result<TermId, SpecElabErr> with Alloc + div {
    match op {
        BinOp::Add => Result::Ok(ctx.mk_app2(ctx.base.nat_add, a, b)),
        BinOp::Mul => Result::Ok(ctx.mk_app2(ctx.base.nat_mul, a, b)),
        BinOp::Sub => {
            if sub_is_nat(ob, ctx, a, b) {
                return Result::Ok(ctx.mk_app2(ctx.base.nat_sub, a, b));
            }
            ctx.ensure_int_arith_helpers();
            let ai = of_nat(ctx, a);
            let bi = of_nat(ctx, b);
            Result::Ok(ctx.mk_app2(ctx.helpers.int_sub_def, ai, bi))
        }
        BinOp::Div | BinOp::Rem => {
            if !is_nonzero_lit(ctx, b) {
                let z = ctx.arena.nat_lit(0u64);
                let pos = ctx.mk_app2(ctx.base.nat_lt, z, b);
                require_defined(ob, ctx, pos, "divisor may be zero")?;
            }
            Result::Ok(ctx.mk_app2(if op == BinOp::Div { ctx.base.nat_div } else { ctx.base.nat_mod }, a, b))
        }
        _ => Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("unsupported binary operator"))),
    }
}

/// `true` when `a - b` over `Nat` is exact (`b <= a` holds on every path reaching it).
pub fn sub_is_nat(ob: &mut ObCtx, ctx: &mut SpecElabCtx, a: TermId, b: TermId) -> bool with Alloc + div {
    match ctx.try_nat_lit(b) {
        Option::Some(vb) => {
            if vb == 0u64 {
                return true;
            }
            if let Option::Some(va) = ctx.try_nat_lit(a) {
                return va >= vb;
            }
        }
        Option::None => {}
    }
    let le = ctx.mk_app2(ctx.base.nat_le, b, a);
    ob.try_require(ctx, le) || ob.proof_steps
}

// ---- Machine Arithmetic -----------------------------------------------------------------------------
//
// An operator on machine-typed operands is the machine operation. The machine traps rather than
// produce a value outside the type, so each occurrence is meaningful only with a proof that it does
// not. Mathematics is done on `Nat` and `Int`, reached by an explicit `as Nat` / `as Int`.

/// The name of the machine integer type `(bits, signed)` (`usize` reads as `u64`).
pub fn word_name(bits: u32, signed: bool) -> String with Alloc {
    let mut s = String::from_str(if signed { "i" } else { "u" });
    s.push_str(if bits == 8u32 { "8" } else if bits == 16u32 { "16" } else if bits == 32u32 { "32" } else { "64" });
    s
}

fn mismatch_err(a: u32, sa: bool, b: u32, sb: bool) -> SpecElabErr with Alloc {
    let mut s = String::from_str("operands of different machine types (");
    s.push_str(word_name(a, sa).as_str());
    s.push_str(" and ");
    s.push_str(word_name(b, sb).as_str());
    s.push_str("): convert one, or write `as Nat` / `as Int` for mathematics");
    SpecElabErr::Obligation(s)
}

/// The machine type `(bits, signed)` an arithmetic operator on operands of source types `ls` and
/// `rs` works at, or `None` for `Nat`/`Int` arithmetic. `outer`, the type the context asks for,
/// types an operator on two literals.
pub fn arith_type(ls: SrcTy, rs: SrcTy, outer: SrcTy) -> Result<Option<(u32, bool)>, SpecElabErr> with Alloc {
    match (ls, rs) {
        (SrcTy::Word(a, sa), SrcTy::Word(b, sb)) => {
            if a == b && sa == sb {
                return Result::Ok(Option::Some((a, sa)));
            }
            Result::Err(mismatch_err(a, sa, b, sb))
        }
        // An operand of unknown type is taken into the other's, owing that it fits.
        (SrcTy::Word(w, s), SrcTy::Lit | SrcTy::Unknown) => Result::Ok(Option::Some((w, s))),
        (SrcTy::Lit | SrcTy::Unknown, SrcTy::Word(w, s)) => Result::Ok(Option::Some((w, s))),
        (SrcTy::Lit, SrcTy::Lit) => match outer {
            SrcTy::Word(w, s) => Result::Ok(Option::Some((w, s))),
            _ => Result::Ok(Option::None),
        },
        (SrcTy::Nat | SrcTy::Int | SrcTy::Lit, SrcTy::Nat | SrcTy::Int | SrcTy::Lit) => Result::Ok(Option::None),
        (SrcTy::Word(_, _), SrcTy::Nat | SrcTy::Int) | (SrcTy::Nat | SrcTy::Int, SrcTy::Word(_, _)) => {
            Result::Err(ob_err("a machine integer and a `Nat`/`Int` operand do not mix: convert the machine operand with `as Nat` or `as Int`"))
        }
        _ => Result::Err(ob_err("arithmetic on an operand of unknown integer type: annotate it, or convert it with `as Nat` / `as Int`")),
    }
}

/// Requires `goal` for the machine operation named `op` on `(bits, signed)` not to trap.
fn require_no_trap(ob: &mut ObCtx, ctx: &mut SpecElabCtx, goal: TermId, op: &str, bits: u32, signed: bool) -> Result<(), SpecElabErr> with Alloc + div {
    let mut what = word_name(bits, signed);
    what.push_str(" `");
    what.push_str(op);
    what.push_str("` may trap");
    ob.require(ctx, goal, what.as_str())
}

/// Requires the exact result `r : Int` of the signed operation `op` to be in the type.
fn require_signed_fits(ob: &mut ObCtx, ctx: &mut SpecElabCtx, r: TermId, op: &str, bits: u32) -> Result<(), SpecElabErr> with Alloc + div {
    let hmax = max_lit(ctx, bits - 1u32);
    let hi_i = of_nat(ctx, hmax);
    let hi = int_le(ctx, r, hi_i);
    require_no_trap(ob, ctx, hi, op, bits, true)?;
    let half = pow2_lit(ctx, bits - 1u32);
    let half_i = of_nat(ctx, half);
    let neg = ctx.arena.app(ctx.base.int_neg, half_i);
    let lo = int_le(ctx, neg, r);
    require_no_trap(ob, ctx, lo, op, bits, true)
}

/// `a op b` for `+ - * / %` at the machine type `(bits, signed)`; the operands are in the type's
/// carrier (`Nat` unsigned, `Int` signed). The value is the mathematical one, with a proof that the
/// machine operation does not trap.
pub fn machine_arith(ob: &mut ObCtx, ctx: &mut SpecElabCtx, op: BinOp, bits: u32, signed: bool, a: TermId, b: TermId) -> Result<TermId, SpecElabErr> with Alloc + div {
    if signed {
        let r = int_arith(ob, ctx, op, a, b)?;
        match op {
            BinOp::Add => require_signed_fits(ob, ctx, r, "+", bits)?,
            BinOp::Sub => require_signed_fits(ob, ctx, r, "-", bits)?,
            BinOp::Mul => require_signed_fits(ob, ctx, r, "*", bits)?,
            BinOp::Div => require_signed_fits(ob, ctx, r, "/", bits)?,
            // `MIN % -1` traps: the quotient does not fit although the remainder does.
            _ => {
                let f = base_const(ctx, "Int", "tdiv");
                let q = ctx.mk_app2(f, a, b);
                require_signed_fits(ob, ctx, q, "%", bits)?;
            }
        }
        return Result::Ok(r);
    }
    match op {
        BinOp::Add | BinOp::Mul => {
            let f = if op == BinOp::Add { ctx.base.nat_add } else { ctx.base.nat_mul };
            let r = ctx.mk_app2(f, a, b);
            let max = max_lit(ctx, bits);
            let fits = ctx.mk_app2(ctx.base.nat_le, r, max);
            require_no_trap(ob, ctx, fits, if op == BinOp::Add { "+" } else { "*" }, bits, false)?;
            Result::Ok(r)
        }
        BinOp::Sub => {
            if ctx.try_nat_lit(b) != Option::Some(0u64) {
                let le = ctx.mk_app2(ctx.base.nat_le, b, a);
                require_no_trap(ob, ctx, le, "-", bits, false)?;
            }
            Result::Ok(ctx.mk_app2(ctx.base.nat_sub, a, b))
        }
        _ => nat_arith(ob, ctx, op, a, b),
    }
}

/// `-v` at the machine type `(bits, signed)`, `v : Int`.
pub fn machine_neg(ob: &mut ObCtx, ctx: &mut SpecElabCtx, v: TermId, bits: u32, signed: bool) -> Result<TermId, SpecElabErr> with Alloc + div {
    if !signed {
        return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("unary `-` on an unsigned integer")));
    }
    let r = ctx.arena.app(ctx.base.int_neg, v);
    require_signed_fits(ob, ctx, r, "-", bits)?;
    Result::Ok(r)
}

/// The machine type `-x` negates at (`None` for `Int`), from the type `os` of the operand; a
/// literal takes the type the context asks for.
pub fn neg_type(os: SrcTy, want: SrcTy, hint: SrcTy) -> Result<Option<(u32, bool)>, SpecElabErr> with Alloc {
    match (os, want, hint) {
        (SrcTy::Word(w, s), _, _) => Result::Ok(Option::Some((w, s))),
        (SrcTy::Lit, SrcTy::Word(w, s), _) => Result::Ok(Option::Some((w, s))),
        (SrcTy::Lit, _, SrcTy::Word(w, s)) => Result::Ok(Option::Some((w, s))),
        (SrcTy::Lit | SrcTy::Nat | SrcTy::Int, _, _) => Result::Ok(Option::None),
        _ => Result::Err(ob_err("unary `-` on an operand of unknown integer type: annotate it, or convert it with `as Int`")),
    }
}

/// The machine type `!x` complements at (`None` for `bool`), from the type `os` of the operand; a
/// literal takes the type the context asks for.
pub fn not_type(os: SrcTy, want: SrcTy, hint: SrcTy) -> Result<Option<(u32, bool)>, SpecElabErr> with Alloc {
    match (os, want, hint) {
        (SrcTy::Word(w, s), _, _) => Result::Ok(Option::Some((w, s))),
        (SrcTy::Lit, SrcTy::Word(w, s), _) => Result::Ok(Option::Some((w, s))),
        (SrcTy::Lit, _, SrcTy::Word(w, s)) => Result::Ok(Option::Some((w, s))),
        (SrcTy::Lit | SrcTy::Nat | SrcTy::Int, _, _) => Result::Err(ob_err("unary `!` on an operand of unknown integer type: annotate it")),
        _ => Result::Ok(Option::None),
    }
}

/// Whether `a - b` on these operands is mathematics rather than a machine operation.
pub fn is_math_arith(ls: SrcTy, rs: SrcTy, outer: SrcTy) -> bool with Alloc {
    match arith_type(ls, rs, outer) {
        Result::Ok(t) => t.is_none(),
        Result::Err(_) => false,
    }
}

/// `r = base.pow(..)`: a machine power traps rather than leave the type of its base; a literal
/// base takes the machine type the context asks for.
pub fn pow_fits(ob: &mut ObCtx, ctx: &mut SpecElabCtx, r: TermId, base: SrcTy, want: SrcTy, hint: SrcTy) -> Result<TermId, SpecElabErr> with Alloc + div {
    let at = match base {
        SrcTy::Lit => match hint { SrcTy::Word(_, _) => hint, _ => want },
        s => s,
    };
    if let SrcTy::Word(bits, signed) = at {
        range_ob(ob, ctx, r, false, bits, signed)?;
    }
    Result::Ok(r)
}

/// `x << k` / `x >> k` where `x` has source type `ws`.
pub fn shift_at(ob: &mut ObCtx, ctx: &mut SpecElabCtx, is_shl: bool, x: TermId, x_is_int: bool, k: TermId, ws: SrcTy) -> Result<TermId, SpecElabErr> with Alloc + div {
    match ws {
        SrcTy::Word(w, signed) => shift(ob, ctx, is_shl, x, x_is_int, k, Option::Some((w, signed))),
        SrcTy::Nat | SrcTy::Int => shift(ob, ctx, is_shl, x, x_is_int, k, Option::None),
        // Nothing gives the width: only results every machine width computes alike.
        _ => if is_shl { shl_any_width(ob, ctx, x, x_is_int, k) } else { shr_any_width(ob, ctx, x, x_is_int, k) },
    }
}

// ---- Comparisons ------------------------------------------------------------------------------------

/// A `Nat` comparison operand: a term, or a subtraction `a - b` that may be negative.
#[derive(Copy, Eq)]
pub enum CmpSide {
    Val(TermId),
    Diff(TermId, TermId),
}

/// A comparison operand lifted to `Int`.
pub fn side_to_int(ctx: &mut SpecElabCtx, s: CmpSide, is_int: bool) -> TermId with Alloc {
    match s {
        CmpSide::Val(t) => to_int(ctx, t, is_int),
        CmpSide::Diff(a, b) => {
            ctx.ensure_int_arith_helpers();
            let ai = of_nat(ctx, a);
            let bi = of_nat(ctx, b);
            ctx.mk_app2(ctx.helpers.int_sub_def, ai, bi)
        }
    }
}

fn le_form(ctx: &mut SpecElabCtx, a: TermId, b: TermId, as_prop: bool) -> TermId with Alloc {
    if as_prop {
        ctx.mk_app2(ctx.base.nat_le, a, b)
    } else {
        ctx.mk_app2(ctx.base.nat_ble, a, b)
    }
}

fn lt_form(ctx: &mut SpecElabCtx, a: TermId, b: TermId, as_prop: bool) -> TermId with Alloc {
    if as_prop {
        ctx.mk_app2(ctx.base.nat_lt, a, b)
    } else {
        let sa = ctx.arena.app(ctx.base.nat_succ, a);
        ctx.mk_app2(ctx.base.nat_ble, sa, b)
    }
}

/// `l <= r` over the integers, for `Nat`-based sides.
fn side_le(ctx: &mut SpecElabCtx, l: CmpSide, r: CmpSide, as_prop: bool) -> TermId with Alloc {
    match (l, r) {
        (CmpSide::Val(x), CmpSide::Val(y)) => le_form(ctx, x, y, as_prop),
        (CmpSide::Diff(a, b), CmpSide::Val(y)) => {
            let d = ctx.mk_app2(ctx.base.nat_sub, a, b);
            le_form(ctx, d, y, as_prop)
        }
        (CmpSide::Val(x), CmpSide::Diff(c, d)) => {
            let g = le_form(ctx, d, c, as_prop);
            let s = ctx.mk_app2(ctx.base.nat_sub, c, d);
            let h = le_form(ctx, x, s, as_prop);
            ctx.mk_app2(if as_prop { ctx.base.and_c } else { ctx.base.bool_and }, g, h)
        }
        (CmpSide::Diff(a, b), CmpSide::Diff(c, d)) => {
            let ad = ctx.mk_app2(ctx.base.nat_add, a, d);
            let cb = ctx.mk_app2(ctx.base.nat_add, c, b);
            le_form(ctx, ad, cb, as_prop)
        }
    }
}

/// `l < r` over the integers, for `Nat`-based sides.
fn side_lt(ctx: &mut SpecElabCtx, l: CmpSide, r: CmpSide, as_prop: bool) -> TermId with Alloc {
    match (l, r) {
        (CmpSide::Val(x), CmpSide::Val(y)) => lt_form(ctx, x, y, as_prop),
        (CmpSide::Diff(a, b), CmpSide::Val(y)) => {
            let yb = ctx.mk_app2(ctx.base.nat_add, y, b);
            lt_form(ctx, a, yb, as_prop)
        }
        (CmpSide::Val(x), CmpSide::Diff(c, d)) => {
            let s = ctx.mk_app2(ctx.base.nat_sub, c, d);
            lt_form(ctx, x, s, as_prop)
        }
        (CmpSide::Diff(a, b), CmpSide::Diff(c, d)) => {
            let ad = ctx.mk_app2(ctx.base.nat_add, a, d);
            let cb = ctx.mk_app2(ctx.base.nat_add, c, b);
            lt_form(ctx, ad, cb, as_prop)
        }
    }
}

/// `l op r` for `op` in `< <= > >=` over `Nat`-based sides.
pub fn order_cmp(ctx: &mut SpecElabCtx, op: BinOp, l: CmpSide, r: CmpSide, as_prop: bool) -> Result<TermId, SpecElabErr> with Alloc {
    match op {
        BinOp::Le => Result::Ok(side_le(ctx, l, r, as_prop)),
        BinOp::Ge => Result::Ok(side_le(ctx, r, l, as_prop)),
        BinOp::Lt => Result::Ok(side_lt(ctx, l, r, as_prop)),
        BinOp::Gt => Result::Ok(side_lt(ctx, r, l, as_prop)),
        _ => Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("unsupported binary operator"))),
    }
}

/// `Nat` terms `(x, y)` with `x = y` exactly when `l = r` over the integers.
pub fn eq_sides(ctx: &mut SpecElabCtx, l: CmpSide, r: CmpSide) -> (TermId, TermId) with Alloc {
    match (l, r) {
        (CmpSide::Val(x), CmpSide::Val(y)) => (x, y),
        (CmpSide::Diff(a, b), CmpSide::Val(y)) => (a, ctx.mk_app2(ctx.base.nat_add, y, b)),
        (CmpSide::Val(x), CmpSide::Diff(c, d)) => (ctx.mk_app2(ctx.base.nat_add, x, d), c),
        (CmpSide::Diff(a, b), CmpSide::Diff(c, d)) => {
            (ctx.mk_app2(ctx.base.nat_add, a, d), ctx.mk_app2(ctx.base.nat_add, c, b))
        }
    }
}

// ---- Shifts, Wrapping, Saturation & Casts -----------------------------------------------------------

/// `floor(xi / p2)`. A visibly non-negative `xi` divides as a `Nat`, which the prover can evaluate.
fn int_shr(ctx: &mut SpecElabCtx, xi: TermId, p2: TermId) -> TermId with Alloc {
    if let Option::Some(a) = as_of_nat(ctx, xi) {
        let q = ctx.mk_app2(ctx.base.nat_div, a, p2);
        return of_nat(ctx, q);
    }
    let pi = of_nat(ctx, p2);
    let f = base_const(ctx, "Int", "ediv");
    ctx.mk_app2(f, xi, pi)
}

/// `x << k` / `x >> k`. `width` is the machine type of `x` (`None` for `Nat`/`Int`, exact).
pub fn shift(
    ob: &mut ObCtx,
    ctx: &mut SpecElabCtx,
    is_shl: bool,
    x: TermId,
    x_is_int: bool,
    k: TermId,
    width: Option<(u32, bool)>,
) -> Result<TermId, SpecElabErr> with Alloc + div {
    let k_lit = ctx.try_nat_lit(k);
    let p2 = match k_lit {
        Option::Some(v) if v <= 63u64 => ctx.arena.nat_lit(1u64 << u32::truncate(v)),
        _ => {
            let two = ctx.arena.nat_lit(2u64);
            ctx.mk_app2(ctx.base.nat_pow, two, k)
        }
    };
    if let Option::Some((w, _)) = width {
        let what = "shift amount may reach the width of the shifted type";
        match k_lit {
            Option::Some(v) => {
                if v >= w as u64 {
                    return Result::Err(ob_err(what));
                }
            }
            Option::None => {
                if is_lit(ctx, k) {
                    return Result::Err(ob_err(what));
                }
                let wl = ctx.arena.nat_lit(w as u64);
                let g = ctx.mk_app2(ctx.base.nat_lt, k, wl);
                ob.require(ctx, g, what)?;
            }
        }
    }
    match width {
        Option::Some((w, false)) => {
            let xn = if x_is_int { coerce_nat(ob, ctx, x)? } else { x };
            if !is_shl {
                return Result::Ok(ctx.mk_app2(ctx.base.nat_div, xn, p2));
            }
            if ctx.try_nat_lit(xn) == Option::Some(1u64) {
                return Result::Ok(p2);
            }
            if ctx.try_nat_lit(xn) == Option::Some(0u64) {
                return Result::Ok(xn);
            }
            let prod = ctx.mk_app2(ctx.base.nat_mul, xn, p2);
            let max = max_lit(ctx, w);
            let fits = ctx.mk_app2(ctx.base.nat_le, prod, max);
            if ob.try_require(ctx, fits) {
                return Result::Ok(prod);
            }
            let m = two_pow(ctx, w);
            Result::Ok(ctx.mk_app2(ctx.base.nat_mod, prod, m))
        }
        Option::Some((w, true)) => {
            let xi = to_int(ctx, x, x_is_int);
            if !is_shl {
                return Result::Ok(int_shr(ctx, xi, p2));
            }
            // The low `w` bits of the shifted pattern, read back in two's complement.
            let pat = to_bits(ctx, xi, w);
            let prod = ctx.mk_app2(ctx.base.nat_mul, pat, p2);
            let m = two_pow(ctx, w);
            let low = ctx.mk_app2(ctx.base.nat_mod, prod, m);
            cast_signed(ctx, low, w)
        }
        Option::None => {
            if x_is_int {
                if is_shl {
                    let pi = of_nat(ctx, p2);
                    ctx.ensure_int_arith_helpers();
                    return Result::Ok(ctx.mk_app2(ctx.helpers.int_mul_def, x, pi));
                }
                return Result::Ok(int_shr(ctx, x, p2));
            }
            Result::Ok(ctx.mk_app2(if is_shl { ctx.base.nat_mul } else { ctx.base.nat_div }, x, p2))
        }
    }
}

/// `x << k` where the translation cannot see the width the type checker gave `x` (an arithmetic
/// result, an untyped literal binding, a generic value): requires a result that every machine width
/// computes alike, `k < 8` and `-128 <= x * 2^k <= 127`.
pub fn shl_any_width(ob: &mut ObCtx, ctx: &mut SpecElabCtx, x: TermId, x_is_int: bool, k: TermId) -> Result<TermId, SpecElabErr> with Alloc + div {
    let what = "left shift of a value of unknown width may overflow";
    match ctx.try_nat_lit(k) {
        Option::Some(v) => {
            if v >= 8u64 {
                return Result::Err(ob_err(what));
            }
        }
        Option::None => {
            let w = ctx.arena.nat_lit(8u64);
            let g = ctx.mk_app2(ctx.base.nat_lt, k, w);
            faithful_only_if(ob, ctx, g, what)?;
        }
    }
    let r = shift(ob, ctx, true, x, x_is_int, k, Option::None)?;
    let max = ctx.arena.nat_lit(127u64);
    if !x_is_int {
        let g = ctx.mk_app2(ctx.base.nat_le, r, max);
        faithful_only_if(ob, ctx, g, what)?;
        return Result::Ok(r);
    }
    let max_i = of_nat(ctx, max);
    let hi = int_le(ctx, r, max_i);
    faithful_only_if(ob, ctx, hi, what)?;
    let low = ctx.arena.nat_lit(128u64);
    let low_i = of_nat(ctx, low);
    let neg = ctx.arena.app(ctx.base.int_neg, low_i);
    let lo = int_le(ctx, neg, r);
    faithful_only_if(ob, ctx, lo, what)?;
    Result::Ok(r)
}

/// `x >> k` where the translation cannot see the width of `x` (see `shl_any_width`): a shift
/// amount every width accepts, on a value that is not negative.
pub fn shr_any_width(ob: &mut ObCtx, ctx: &mut SpecElabCtx, x: TermId, x_is_int: bool, k: TermId) -> Result<TermId, SpecElabErr> with Alloc + div {
    let what = "right shift of a value of unknown width may trap";
    if x_is_int {
        return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("right shift of a signed or unknown value of unknown width")));
    }
    match ctx.try_nat_lit(k) {
        Option::Some(v) => {
            if v >= 8u64 {
                return Result::Err(ob_err(what));
            }
        }
        Option::None => {
            let w = ctx.arena.nat_lit(8u64);
            let g = ctx.mk_app2(ctx.base.nat_lt, k, w);
            faithful_only_if(ob, ctx, g, what)?;
        }
    }
    shift(ob, ctx, false, x, false, k, Option::None)
}

/// A machine method on a receiver whose width the translation cannot see (see `shl_any_width`):
/// only results every machine width computes alike are translated, exactly, over `Nat`.
pub fn method_any_width(ob: &mut ObCtx, ctx: &mut SpecElabCtx, m: &str, x: TermId, x_is_int: bool, y: TermId) -> Result<TermId, SpecElabErr> with Alloc + div {
    let what = "machine operation on a value of unknown width may overflow";
    if x_is_int {
        return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("machine operation on a value of unknown or signed width")));
    }
    let max = ctx.arena.nat_lit(127u64);
    let r = if str_eq(m, "cast_unsigned") || str_eq(m, "cast_signed") {
        x
    } else if str_eq(m, "wrapping_add") || str_eq(m, "saturating_add") {
        ctx.mk_app2(ctx.base.nat_add, x, y)
    } else if str_eq(m, "wrapping_mul") || str_eq(m, "saturating_mul") {
        ctx.mk_app2(ctx.base.nat_mul, x, y)
    } else if str_eq(m, "wrapping_sub") || str_eq(m, "saturating_sub") {
        let le = ctx.mk_app2(ctx.base.nat_le, y, x);
        faithful_only_if(ob, ctx, le, what)?;
        let lx = ctx.mk_app2(ctx.base.nat_le, x, max);
        faithful_only_if(ob, ctx, lx, what)?;
        ctx.mk_app2(ctx.base.nat_sub, x, y)
    } else {
        return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("machine operation on a value of unknown width")));
    };
    let le = ctx.mk_app2(ctx.base.nat_le, r, max);
    faithful_only_if(ob, ctx, le, what)?;
    Result::Ok(if str_eq(m, "cast_signed") { of_nat(ctx, r) } else { r })
}

/// Requires `goal` in `requires` clauses too: where it fails, the source expression has no value
/// and the translation would invent one (`Int.natAbs`, `x / 0 = 0`). Proof steps are exempt: the
/// kernel checks the proofs they build against the statement.
fn require_defined(ob: &mut ObCtx, ctx: &mut SpecElabCtx, goal: TermId, what: &str) -> Result<(), SpecElabErr> with Alloc + div {
    if ob.proof_steps {
        return Result::Ok(());
    }
    faithful_only_if(ob, ctx, goal, what)
}

/// Requires `goal`, also where obligations are otherwise skipped (`requires` clauses, proof
/// steps): without it the translation means something else.
fn faithful_only_if(ob: &mut ObCtx, ctx: &mut SpecElabCtx, goal: TermId, what: &str) -> Result<(), SpecElabErr> with Alloc + div {
    if ob.try_require(ctx, goal) { Result::Ok(()) } else { Result::Err(ob_err(what)) }
}

/// `ite(cond, t, e)` over `ty`.
fn ite(ctx: &mut SpecElabCtx, ty: TermId, cond: TermId, t: TermId, e: TermId) -> Result<TermId, SpecElabErr> with Alloc + div {
    let dec = match ctx.build_decidable(cond, 12u32) {
        Option::Some(d) => d,
        Option::None => return Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("non-decidable condition"))),
    };
    Result::Ok(ctx.mk_app5(ctx.base.ite_1, ty, cond, dec, t, e))
}

/// `true` for the machine methods translated by `wrap_method`.
pub fn is_wrap_method(m: &str) -> bool {
    str_eq(m, "wrapping_add") || str_eq(m, "wrapping_sub") || str_eq(m, "wrapping_mul")
        || str_eq(m, "wrapping_neg") || str_eq(m, "wrapping_shl") || str_eq(m, "wrapping_shr")
        || str_eq(m, "saturating_add") || str_eq(m, "saturating_sub") || str_eq(m, "saturating_mul")
}

/// `x.wrapping_*(y)` / `x.saturating_*(y)` on an unsigned `w`-bit integer (`y` unused by `neg`).
pub fn wrap_method(ctx: &mut SpecElabCtx, m: &str, x: TermId, y: TermId, w: u32) -> Result<TermId, SpecElabErr> with Alloc + div {
    let m_w = two_pow(ctx, w);
    if str_eq(m, "saturating_sub") {
        return Result::Ok(ctx.mk_app2(ctx.base.nat_sub, x, y));
    }
    if str_eq(m, "saturating_add") || str_eq(m, "saturating_mul") {
        let op = if str_eq(m, "saturating_add") { ctx.base.nat_add } else { ctx.base.nat_mul };
        let exact = ctx.mk_app2(op, x, y);
        let max = max_lit(ctx, w);
        let cond = ctx.mk_app2(ctx.base.nat_le, exact, max);
        return ite(ctx, ctx.base.nat_ty, cond, exact, max);
    }
    let v = if str_eq(m, "wrapping_add") {
        ctx.mk_app2(ctx.base.nat_add, x, y)
    } else if str_eq(m, "wrapping_mul") {
        ctx.mk_app2(ctx.base.nat_mul, x, y)
    } else if str_eq(m, "wrapping_sub") {
        return Result::Ok(ctx.mk_wrap_sub(x, y, m_w));
    } else if str_eq(m, "wrapping_neg") {
        ctx.mk_app2(ctx.base.nat_sub, m_w, x)
    } else {
        let wl = ctx.arena.nat_lit(w as u64);
        let k = ctx.mk_app2(ctx.base.nat_mod, y, wl);
        let two = ctx.arena.nat_lit(2u64);
        let p2 = ctx.mk_app2(ctx.base.nat_pow, two, k);
        if str_eq(m, "wrapping_shr") {
            return Result::Ok(ctx.mk_app2(ctx.base.nat_div, x, p2));
        }
        ctx.mk_app2(ctx.base.nat_mul, x, p2)
    };
    Result::Ok(ctx.mk_app2(ctx.base.nat_mod, v, m_w))
}

/// The plain result of a wrapping or saturating `+ - *` that provably stays within `0..2^w`.
fn exact_if_fits(ob: &mut ObCtx, ctx: &mut SpecElabCtx, m: &str, x: TermId, y: TermId, w: u32) -> Option<TermId> with Alloc + div {
    let max = max_lit(ctx, w);
    if str_eq(m, "wrapping_sub") {
        let le = ctx.mk_app2(ctx.base.nat_le, y, x);
        if !ob.try_require(ctx, le) {
            return Option::None;
        }
        let xm = ctx.mk_app2(ctx.base.nat_le, x, max);
        if !ob.try_require(ctx, xm) {
            return Option::None;
        }
        return Option::Some(ctx.mk_app2(ctx.base.nat_sub, x, y));
    }
    let op = if str_eq(m, "wrapping_add") || str_eq(m, "saturating_add") {
        ctx.base.nat_add
    } else if str_eq(m, "wrapping_mul") || str_eq(m, "saturating_mul") {
        ctx.base.nat_mul
    } else {
        return Option::None;
    };
    let r = ctx.mk_app2(op, x, y);
    let fits = ctx.mk_app2(ctx.base.nat_le, r, max);
    if ob.try_require(ctx, fits) { Option::Some(r) } else { Option::None }
}

/// `exact : Int` clamped to the signed `w`-bit range: `Int.rec` on its sign, clamping the
/// magnitude (`ofNat m` and `negSucc m` both clamp `m` to `2^(w-1) - 1`).
fn signed_clamp(ctx: &mut SpecElabCtx, exact: TermId, w: u32) -> Result<TermId, SpecElabErr> with Alloc + div {
    let hmax = max_lit(ctx, w - 1u32);
    let nat = ctx.base.nat_ty;
    let int = ctx.base.int_ty;
    let (fm, m) = ctx.fresh_fvar();
    let cond = ctx.mk_app2(ctx.base.nat_le, m, hmax);
    let c = ite(ctx, nat, cond, m, hmax)?;
    let pos_body = of_nat(ctx, c);
    let neg_body = ctx.arena.app(ctx.base.int_neg_succ, c);
    let pos = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, nat, fm, pos_body);
    let neg = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, nat, fm, neg_body);
    let (ft, _) = ctx.fresh_fvar();
    let mot = ctx.mk_lam_fv(ctx.base.nm_t, BinderInfo::Default, int, ft, int);
    Result::Ok(ctx.mk_app4(ctx.base.int_rec_1, mot, pos, neg, exact))
}

/// `x.wrapping_*(y)` / `x.saturating_*(y)` on a signed `w`-bit `x : Int` (`y : Int`, or the `Nat`
/// shift amount): the exact result, reduced modulo `2^w` or clamped.
fn signed_wrap_method(ob: &mut ObCtx, ctx: &mut SpecElabCtx, m: &str, x: TermId, y: TermId, w: u32) -> Result<TermId, SpecElabErr> with Alloc + div {
    ctx.ensure_int_arith_helpers();
    let exact = if str_eq(m, "wrapping_add") || str_eq(m, "saturating_add") {
        ctx.mk_app2(ctx.helpers.int_add_def, x, y)
    } else if str_eq(m, "wrapping_sub") || str_eq(m, "saturating_sub") {
        ctx.mk_app2(ctx.helpers.int_sub_def, x, y)
    } else if str_eq(m, "wrapping_mul") || str_eq(m, "saturating_mul") {
        ctx.mk_app2(ctx.helpers.int_mul_def, x, y)
    } else if str_eq(m, "wrapping_neg") {
        ctx.arena.app(ctx.base.int_neg, x)
    } else {
        let wl = ctx.arena.nat_lit(w as u64);
        let k = ctx.mk_app2(ctx.base.nat_mod, y, wl);
        let two = ctx.arena.nat_lit(2u64);
        let p2 = ctx.mk_app2(ctx.base.nat_pow, two, k);
        if str_eq(m, "wrapping_shr") {
            return Result::Ok(int_shr(ctx, x, p2));
        }
        let p = of_nat(ctx, p2);
        ctx.mk_app2(ctx.helpers.int_mul_def, x, p)
    };
    // Proved in range, the result is exact.
    let half = pow2_lit(ctx, w - 1u32);
    let half_i = of_nat(ctx, half);
    let min = ctx.arena.app(ctx.base.int_neg, half_i);
    let hmax = max_lit(ctx, w - 1u32);
    let max_i = of_nat(ctx, hmax);
    let hi = int_le(ctx, exact, max_i);
    let lo = int_le(ctx, min, exact);
    if ob.try_require(ctx, hi) && ob.try_require(ctx, lo) {
        return Result::Ok(exact);
    }
    if str_eq(m, "saturating_add") || str_eq(m, "saturating_sub") || str_eq(m, "saturating_mul") {
        return signed_clamp(ctx, exact, w);
    }
    let pat = cast_unsigned(ctx, exact, w);
    cast_signed(ctx, pat, w)
}

/// A `wrapping_*` / `saturating_*` / `cast_*signed` method on a receiver of source type `rs`
/// (`y` is its argument, unused by the unary ones). Unknown widths fail.
pub fn machine_method(ob: &mut ObCtx, ctx: &mut SpecElabCtx, m: &str, x: TermId, x_is_int: bool, rs: SrcTy, y: TermId) -> Result<TermId, SpecElabErr> with Alloc + div {
    if str_eq(m, "cast_signed") {
        if let SrcTy::Word(w, false) = rs {
            if !x_is_int {
                return cast_signed(ctx, x, w);
            }
        }
    } else if str_eq(m, "cast_unsigned") {
        if let SrcTy::Word(w, signed) = rs {
            if signed {
                let xi = to_int(ctx, x, x_is_int);
                return Result::Ok(cast_unsigned(ctx, xi, w));
            }
            if !x_is_int {
                return Result::Ok(x);
            }
        }
    } else if let SrcTy::Word(w, true) = rs {
        if x_is_int && is_wrap_method(m) {
            return signed_wrap_method(ob, ctx, m, x, y, w);
        }
    } else if !x_is_int {
        if let SrcTy::Word(w, false) = rs {
            if let Option::Some(exact) = exact_if_fits(ob, ctx, m, x, y, w) {
                return Result::Ok(exact);
            }
            return wrap_method(ctx, m, x, y, w);
        }
        if rs == SrcTy::Nat {
            let f = if str_eq(m, "saturating_sub") {
                Option::Some(ctx.base.nat_sub)
            } else if str_eq(m, "saturating_add") {
                Option::Some(ctx.base.nat_add)
            } else if str_eq(m, "saturating_mul") {
                Option::Some(ctx.base.nat_mul)
            } else {
                Option::None
            };
            if let Option::Some(op) = f {
                return Result::Ok(ctx.mk_app2(op, x, y));
            }
        }
    }
    Result::Err(SpecElabErr::UnsupportedExpr(String::from_str("machine operation on a value of unknown or signed width")))
}

/// The `w`-bit pattern of a signed value `v` already proved to lie in range, as a `Nat`.
pub fn to_bits(ctx: &mut SpecElabCtx, v: TermId, w: u32) -> TermId with Alloc {
    // A non-negative value is its own pattern, and a negative literal `-n` is `2^w - n`.
    if let Option::Some(n) = as_of_nat(ctx, v) {
        return n;
    }
    if let Option::Some((f, x)) = ctx.unfold_app1(v) {
        if f == ctx.base.int_neg {
            if let Option::Some(n) = as_of_nat(ctx, x) {
                if let Option::Some(k) = ctx.try_nat_lit(n) {
                    if k != 0u64 && w <= 64u32 {
                        let top = if w == 64u32 { 18446744073709551615u64 } else { (1u64 << w) - 1u64 };
                        if k - 1u64 <= top {
                            return ctx.arena.nat_lit(top - (k - 1u64));
                        }
                    }
                }
            }
        }
    }
    cast_unsigned(ctx, v, w)
}

/// Two's complement reinterpretation of a signed `w`-bit value as unsigned.
pub fn cast_unsigned(ctx: &mut SpecElabCtx, x: TermId, w: u32) -> TermId with Alloc {
    let m = two_pow(ctx, w);
    let mi = of_nat(ctx, m);
    let f = base_const(ctx, "Int", "emod");
    let r = ctx.mk_app2(f, x, mi);
    ctx.arena.app(ctx.base.int_nat_abs, r)
}

/// Two's complement reinterpretation of an unsigned `w`-bit value as signed.
pub fn cast_signed(ctx: &mut SpecElabCtx, x: TermId, w: u32) -> Result<TermId, SpecElabErr> with Alloc + div {
    let half = pow2_lit(ctx, w - 1u32);
    let cond = ctx.mk_app2(ctx.base.nat_lt, x, half);
    let xi = of_nat(ctx, x);
    let m = two_pow(ctx, w);
    let mi = of_nat(ctx, m);
    ctx.ensure_int_arith_helpers();
    let neg = ctx.mk_app2(ctx.helpers.int_sub_def, xi, mi);
    ite(ctx, ctx.base.int_ty, cond, xi, neg)
}

/// Low `w` bits of an integer (`w < 4096`).
pub fn truncate_bits(ctx: &mut SpecElabCtx, x: TermId, x_is_int: bool, w: u32) -> TermId with Alloc {
    if x_is_int {
        return cast_unsigned(ctx, x, w);
    }
    let m = two_pow(ctx, w);
    ctx.mk_app2(ctx.base.nat_mod, x, m)
}

// ---- Positivity -------------------------------------------------------------------------------------

/// `a <= m` from `a < m + 1`, the shape a `requires x < 256` leaves for a `u8` slot.
fn prove_below(ctx: &mut SpecElabCtx, st: &mut ProofState, goal: TermId) -> Option<TermId> with Alloc + div {
    let (h, a, m) = match ctx.unfold_app2(goal) {
        Option::Some(parts) => parts,
        Option::None => return Option::None,
    };
    if h != ctx.base.nat_le {
        return Option::None;
    }
    let mut limbs = match lit_digits(&ctx.arena, m) {
        Option::Some(l) => l,
        Option::None => return Option::None,
    };
    let mut i = 0usize;
    while i < limbs.len() && limbs[i] == u64::MAX decreases limbs.len() - i {
        limbs.update(i, |slot| { *slot = 0u64; });
        i += 1usize;
    }
    if i == limbs.len() {
        limbs.push(1u64);
    } else {
        let bumped = limbs[i] + 1u64;
        limbs.update(i, |slot| { *slot = bumped; });
    }
    let next = ctx.arena.big_nat_lit(limbs.as_slice());
    let lt = ctx.mk_app2(ctx.base.nat_lt, a, next);
    match ctx.prove_goal(st, lt, 6u32) {
        Result::Ok(p) => Option::Some(ctx.mk_app3(ctx.base.nat_le_of_succ_le_succ, a, m, p)),
        Result::Err(_) => Option::None,
    }
}

/// A proof of `a <= h` for sums in the order of `canon_nat_add_proof`, where `h` has every summand
/// of `a`.
fn sum_leq(ctx: &mut SpecElabCtx, a: TermId, h: TermId, depth: u32) -> Option<TermId> with Alloc + div
    decreases depth
{
    if a == h {
        return Option::Some(ctx.arena.app(ctx.base.nat_le_refl, a));
    }
    if depth == 0u32 {
        return Option::None;
    }
    let (h1, rest) = match ctx.unfold_app2(h) {
        Option::Some((f, x, y)) => {
            if f != ctx.base.nat_add {
                return Option::None;
            }
            (x, y)
        }
        Option::None => return Option::None,
    };
    let (first, tail) = match ctx.unfold_app2(a) {
        Option::Some((f, x, y)) => if f == ctx.base.nat_add { (Option::Some(x), y) } else { (Option::None, a) },
        Option::None => (Option::None, a),
    };
    match first {
        Option::Some(a1) => {
            if a1 == h1 {
                let p = sum_leq(ctx, tail, rest, depth - 1u32)?;
                return Option::Some(ctx.mk_app4(ctx.base.nat_add_le_add_left, tail, rest, p, h1));
            }
        }
        Option::None => {
            if a == h1 {
                return Option::Some(ctx.mk_app2(ctx.base.nat_le_add_right, h1, rest));
            }
        }
    }
    let p = sum_leq(ctx, a, rest, depth - 1u32)?;
    let skip = ctx.mk_app2(ctx.helpers.nat_le_add_left, rest, h1);
    Option::Some(ctx.mk_app5(ctx.base.nat_le_trans, a, rest, h, p, skip))
}

/// `l <= m` from a hypothesis `h <= m` whose sum has every summand of `l`.
fn prove_sum_below(ctx: &mut SpecElabCtx, st: &ProofState, goal: TermId) -> Option<TermId> with Alloc + div {
    let (f, l, m) = ctx.unfold_app2(goal)?;
    if f != ctx.base.nat_le {
        return Option::None;
    }
    ctx.ensure_foundational_helpers();
    let ln = ctx.normalize_term(l, 16u32);
    let (lc, pl) = ctx.canon_nat_add_proof(ln, 32u32);
    let nat = ctx.base.nat_ty;
    for i in 0usize..st.hyps.len() {
        let hp = st.hyps[i].prop_term;
        let hpf = st.hyps[i].proof_term;
        let Option::Some((g, h, b)) = ctx.unfold_app2(hp) else { continue; };
        if g != ctx.base.nat_le || b != m {
            continue;
        }
        let hn = ctx.normalize_term(h, 16u32);
        let (hc, ph) = ctx.canon_nat_add_proof(hn, 32u32);
        let Option::Some(p) = sum_leq(ctx, lc, hc, 64u32) else { continue; };
        // Back from the canonical sums: `ln <= hc`, then `ln <= hn`, then `ln <= m`.
        let (fx, x) = ctx.fresh_fvar();
        let at_hc = ctx.mk_app2(ctx.base.nat_le, x, hc);
        let mot_l = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, nat, fx, at_hc);
        let back_l = ctx.mk_eq_symm(nat, ln, lc, pl);
        let p1 = ctx.mk_eq_ndrec(nat, lc, mot_l, p, ln, back_l);
        let (fy, y) = ctx.fresh_fvar();
        let at_ln = ctx.mk_app2(ctx.base.nat_le, ln, y);
        let mot_h = ctx.mk_lam_fv(ctx.base.nm_y, BinderInfo::Default, nat, fy, at_ln);
        let back_h = ctx.mk_eq_symm(nat, hn, hc, ph);
        let p2 = ctx.mk_eq_ndrec(nat, hc, mot_h, p1, hn, back_h);
        return Option::Some(ctx.mk_app5(ctx.base.nat_le_trans, ln, hn, m, p2, hpf));
    }
    Option::None
}

/// `l <= m` from a hypothesis that reduces to `succ l <= succ m`, as a length of a `cons` does.
fn prove_succ_below(ctx: &mut SpecElabCtx, st: &ProofState, goal: TermId) -> Option<TermId> with Alloc + div {
    let gn = ctx.normalize_term(goal, 16u32);
    let (f, l, m) = ctx.unfold_app2(gn)?;
    if f != ctx.base.nat_le {
        return Option::None;
    }
    for i in 0usize..st.hyps.len() {
        let hpf = st.hyps[i].proof_term;
        let hn = ctx.normalize_term(st.hyps[i].prop_term, 16u32);
        let Option::Some((g, h, b)) = ctx.unfold_app2(hn) else { continue; };
        if g != ctx.base.nat_le {
            continue;
        }
        let TermNode::App { fun: hs, arg: a } = ctx.arena.term_node(h) else { continue; };
        let TermNode::App { fun: bs, arg: c } = ctx.arena.term_node(b) else { continue; };
        if hs == ctx.base.nat_succ && bs == ctx.base.nat_succ && a == l && c == m {
            return Option::Some(ctx.mk_app3(ctx.base.nat_le_of_succ_le_succ, l, m, hpf));
        }
    }
    Option::None
}

/// Proves `0 < x` for the shapes the generic search misses: powers of a positive base, products of
/// positives, and structurally recursive functions on `Nat` (by induction).
fn prove_positive(ctx: &mut SpecElabCtx, st: &mut ProofState, goal: TermId, depth: u32) -> Option<TermId> with Alloc + div
    decreases depth
{
    if depth == 0u32 {
        return Option::None;
    }
    let x = match ctx.unfold_app2(goal) {
        Option::Some((h, a, b)) => {
            if h != ctx.base.nat_lt || ctx.try_nat_lit(a) != Option::Some(0u64) {
                return Option::None;
            }
            b
        }
        Option::None => return Option::None,
    };
    if let Option::Some((h, b, e)) = ctx.unfold_app2(x) {
        if h == ctx.base.nat_pow {
            if let Option::Some(p) = positive(ctx, st, b, depth - 1u32) {
                return Option::Some(ctx.mk_app3(ctx.base.nat_pow_pos, b, e, p));
            }
        }
        if h == ctx.base.nat_mul {
            let pa = positive(ctx, st, b, depth - 1u32);
            let pb = positive(ctx, st, e, depth - 1u32);
            if let (Option::Some(p), Option::Some(q)) = (pa, pb) {
                return Option::Some(ctx.mk_app4(ctx.base.nat_mul_pos, b, e, p, q));
            }
        }
    }
    prove_rec_positive(ctx, st, x, depth - 1u32)
}

/// `0 < t`, by the generic search or one of the positivity shapes.
fn positive(ctx: &mut SpecElabCtx, st: &mut ProofState, t: TermId, depth: u32) -> Option<TermId> with Alloc + div
    decreases depth
{
    if depth == 0u32 {
        return Option::None;
    }
    let z = ctx.arena.nat_lit(0u64);
    let goal = ctx.mk_app2(ctx.base.nat_lt, z, t);
    match ctx.prove_goal(st, goal, 6u32) {
        Result::Ok(p) => Option::Some(p),
        Result::Err(_) => prove_positive(ctx, st, goal, depth - 1u32),
    }
}

/// Strips the `(fun (_ : stmt) => body) proof` wrappers that embed definedness obligations.
fn strip_wrappers(ctx: &mut SpecElabCtx, t: TermId) -> TermId with Alloc {
    let mut cur = t;
    for _ in 0usize..64usize {
        let next = match ctx.arena.term_node(cur) {
            TermNode::App { fun, arg } => match ctx.arena.term_node(fun) {
                TermNode::Lam { body, .. } => match instantiate1(&mut ctx.arena, body, arg) {
                    Result::Ok(r) => Option::Some(r),
                    Result::Err(_) => Option::None,
                },
                _ => Option::None,
            },
            _ => Option::None,
        };
        match next {
            Option::Some(r) => cur = r,
            Option::None => break,
        }
    }
    cur
}

/// `0 < f n` where `f := fun k => Nat.rec (fun _ => Nat) z (fun k ih => s) k`: by induction on
/// `n`, from `0 < z` and `0 < s` given `0 < ih`.
fn prove_rec_positive(ctx: &mut SpecElabCtx, st: &mut ProofState, x: TermId, depth: u32) -> Option<TermId> with Alloc + div
    decreases depth
{
    if depth == 0u32 {
        return Option::None;
    }
    let (f, n) = match ctx.unfold_app1(x) {
        Option::Some(app) => app,
        Option::None => return Option::None,
    };
    let val = match ctx.arena.term_node(f) {
        TermNode::Const { name, .. } => match ctx.def_by_cic_name.get(&name.index()) {
            Option::Some(v) => *v,
            Option::None => return Option::None,
        },
        _ => return Option::None,
    };
    let kbody = match ctx.arena.term_node(strip_wrappers(ctx, val)) {
        TermNode::Lam { body, .. } => body,
        _ => return Option::None,
    };
    let (_, k) = ctx.fresh_fvar();
    let applied = match instantiate1(&mut ctx.arena, kbody, k) {
        Result::Ok(r) => r,
        Result::Err(_) => return Option::None,
    };
    let rec_app = strip_wrappers(ctx, applied);
    let (rh, ra) = ctx.unfold_app_head(rec_app);
    if rh != ctx.base.nat_rec_1 || ra.len() != 4usize || ra[3usize] != k {
        return Option::None;
    }
    match ctx.arena.term_node(ra[0usize]) {
        TermNode::Lam { body, .. } => if body != ctx.base.nat_ty {
            return Option::None;
        },
        _ => return Option::None,
    }
    let z_val = ra[1usize];
    let step_body = match ctx.arena.term_node(ra[2usize]) {
        TermNode::Lam { body, .. } => match ctx.arena.term_node(body) {
            TermNode::Lam { body, .. } => body,
            _ => return Option::None,
        },
        _ => return Option::None,
    };
    let mut st_z = st.clone_state();
    let base_pf = positive(ctx, &mut st_z, z_val, depth - 1u32)?;
    // `ih` (bound last) and then the predecessor `p`.
    let (fp, p) = ctx.fresh_fvar();
    let (fi, ih) = ctx.fresh_fvar();
    let s_ih = match instantiate1(&mut ctx.arena, step_body, ih) {
        Result::Ok(r) => r,
        Result::Err(_) => return Option::None,
    };
    let s = match instantiate1(&mut ctx.arena, s_ih, p) {
        Result::Ok(r) => r,
        Result::Err(_) => return Option::None,
    };
    let zero = ctx.arena.nat_lit(0u64);
    let ih_pos = ctx.mk_app2(ctx.base.nat_lt, zero, ih);
    let (fh, h) = ctx.fresh_fvar();
    let mut st_s = st.clone_state();
    ctx.assume_hyp(&mut st_s, h, ih_pos, 4u32);
    let step_pf = positive(ctx, &mut st_s, s, depth - 1u32)?;
    // Replace `ih` by `f p` and close over `p` and the induction hypothesis.
    let fp_app = ctx.arena.app(f, p);
    let step_pf = ctx.subst_fvar(step_pf, fi, fp_app);
    let hyp_ty = ctx.mk_app2(ctx.base.nat_lt, zero, fp_app);
    let nat = ctx.base.nat_ty;
    let step_h = ctx.mk_lam_fv(ctx.base.nm_h, BinderInfo::Default, hyp_ty, fh, step_pf);
    let step = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, nat, fp, step_h);
    let (fm, m) = ctx.fresh_fvar();
    let fm_app = ctx.arena.app(f, m);
    let at_m = ctx.mk_app2(ctx.base.nat_lt, zero, fm_app);
    let motive = ctx.mk_lam_fv(ctx.base.nm_x, BinderInfo::Default, nat, fm, at_m);
    Option::Some(ctx.mk_app4(ctx.base.nat_rec_0, motive, base_pf, step, n))
}

/// The CIC type of a lowered term (`vars` types the free variables).
pub fn term_ty(ctx: &mut SpecElabCtx, t: TermId, vars: &[VarBind]) -> TermId with Alloc + div {
    for i in 0usize..vars.len() {
        if vars[i].term == t {
            return vars[i].ty;
        }
    }
    if let TermNode::Proj { struct_name, field_idx, expr } = ctx.arena.term_node(t) {
        if ctx.helpers.prod_emitted && struct_name == ctx.helpers.prod_name {
            let sty = term_ty(ctx, expr, vars);
            let (_, sa) = ctx.unfold_app_head(sty);
            if sa.len() == 2usize {
                return if field_idx == 0u32 { sa[0usize] } else { sa[1usize] };
            }
        }
        if let Option::Some(ik) = ctx.induct_by_cic_name.get(&struct_name.index()) {
            if let Option::Some(im) = ctx.inducts.get(ik) {
                if !im.ctors.is_empty() && (field_idx as usize) < im.ctors[0usize].fields.len() {
                    return im.ctors[0usize].fields[field_idx as usize].ty;
                }
            }
        }
    }
    let (head, args) = ctx.unfold_app_head(t);
    if let TermNode::FVar(fv) = ctx.arena.term_node(head) {
        // A `#[kernel]` assumption variable applied to its arguments.
        for ki in 0usize..ctx.kernel_fn_fvars.len() {
            if ctx.kernel_fn_fvars[ki].fvar == fv && !args.is_empty() {
                return ctx.kernel_fn_fvars[ki].ret_ty;
            }
        }
    }
    if let TermNode::Const { name, .. } = ctx.arena.term_node(head) {
        if ctx.helpers.list_helpers_emitted {
            if name == ctx.helpers.list_len_name {
                return ctx.base.nat_ty;
            }
            if name == ctx.helpers.list_get_name && args.len() >= 1usize {
                return args[0usize];
            }
            if (name == ctx.helpers.list_tail_name || name == ctx.helpers.list_snoc_name
                || name == ctx.helpers.list_drop_name || name == ctx.helpers.list_take_name)
                && args.len() >= 1usize
            {
                return ctx.arena.app(ctx.base.list_0, args[0usize]);
            }
            if name == ctx.helpers.list_map_name && args.len() >= 2usize {
                return ctx.arena.app(ctx.base.list_0, args[1usize]);
            }
            if name == ctx.helpers.list_foldl_name && args.len() >= 2usize {
                return args[1usize];
            }
        }
        if head == ctx.base.list_nil_0 && args.len() >= 1usize {
            return ctx.arena.app(ctx.base.list_0, args[0usize]);
        }
        if head == ctx.base.list_cons_0 && args.len() >= 1usize {
            return ctx.arena.app(ctx.base.list_0, args[0usize]);
        }
        if head == ctx.base.list_append_0 && args.len() >= 1usize {
            return ctx.arena.app(ctx.base.list_0, args[0usize]);
        }
        if name == ctx.base.nm_ite && args.len() >= 1usize {
            return args[0usize];
        }
        if ctx.helpers.opt_emitted {
            if (name == ctx.helpers.opt_none_name || name == ctx.helpers.opt_some_name) && args.len() >= 1usize {
                return ctx.arena.app(ctx.helpers.opt_0, args[0usize]);
            }
        }
        if ctx.helpers.prod_emitted && name == ctx.helpers.prod_mk_name && args.len() >= 2usize {
            return ctx.mk_app2(ctx.helpers.prod_0_0, args[0usize], args[1usize]);
        }
        if name == ctx.base.nm_int_of_nat || name == ctx.base.nm_int_neg_succ
            || name == ctx.base.nm_int_neg || name == ctx.base.nm_int_neg_of_nat
            || name == ctx.base.nm_int_sub_nat_nat
        {
            return ctx.base.int_ty;
        }
        if name == ctx.base.nm_int_nat_abs {
            return ctx.base.nat_ty;
        }
        // `Int.rec` with a constant motive (`signed_clamp`) has the motive's result type.
        if name == ctx.base.nm_int_rec && args.len() == 4usize {
            if let TermNode::Lam { body, .. } = ctx.arena.term_node(args[0usize]) {
                if ctx.arena.loose_bvar_bound(body) == 0u32 {
                    return body;
                }
            }
        }
        if ctx.helpers.int_arith_emitted {
            if name == ctx.helpers.int_add_name || name == ctx.helpers.int_sub_name || name == ctx.helpers.int_mul_name {
                return ctx.base.int_ty;
            }
            if name == ctx.helpers.int_le_name || name == ctx.helpers.int_lt_name {
                return ctx.base.prop_ty;
            }
        }
        if args.len() == 2usize {
            let tdiv = base_const(ctx, "Int", "tdiv");
            let tmod = base_const(ctx, "Int", "tmod");
            let ediv = base_const(ctx, "Int", "ediv");
            let emod = base_const(ctx, "Int", "emod");
            if head == tdiv || head == tmod || head == ediv || head == emod {
                return ctx.base.int_ty;
            }
        }
    }
    // `f x` where `f : K -> Option V` (`Map::lookup`) or `T -> Prop` (`Set::contains`).
    if let TermNode::App { fun, .. } = ctx.arena.term_node(t) {
        let fty = term_ty(ctx, fun, vars);
        if let TermNode::ForallE { body, .. } = ctx.arena.term_node(fty) {
            if ctx.arena.loose_bvar_bound(body) == 0u32 {
                return body;
            }
        }
    }
    ctx.infer_cic_ty(t, vars)
}

// ---- Recursive definitions --------------------------------------------------------------------------

/// The type of a recursive function after its `skip_pi` parameter: the other parameters to the
/// result.
pub fn rec_ho_ty(
    ctx: &mut SpecElabCtx,
    param_specs: &[(String, NameId, FVarId, TermId, TermId)],
    ret_ty: TermId,
    skip_pi: Option<usize>,
) -> TermId with Alloc {
    let mut ho_ty = ret_ty;
    let mut oi = param_specs.len();
    while oi > 0usize decreases oi {
        oi -= 1usize;
        if skip_pi != Option::Some(oi) {
            ho_ty = ctx.mk_arrow(param_specs[oi].4, ho_ty);
        }
    }
    ho_ty
}

/// `res` applied to every parameter but `skip_pi`.
pub fn rec_apply_other_args(
    ctx: &mut SpecElabCtx,
    param_specs: &[(String, NameId, FVarId, TermId, TermId)],
    skip_pi: Option<usize>,
    mut res: TermId,
) -> TermId with Alloc {
    for oi in 0usize..param_specs.len() {
        if skip_pi != Option::Some(oi) {
            res = ctx.arena.app(res, param_specs[oi].3);
        }
    }
    res
}
