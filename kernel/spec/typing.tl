//! Declarative `lean4lean` CIC typing, definitional equality, and declaration-stream
//! validity specification (`kernel/spec/typing.tl`).
//!
//! `Lookup`, `IsDefEq` and `IsDefEqCtx` are lean4lean's inductive families, rule for rule; on
//! them, `HasType`, `IsType`, `IsDefEqU`, well-formedness, the rule typing `PatWF` and the
//! declaration judgments `VDeclWF` and `VEnv::WF`. `ValidDecl` and `ValidStream` restrict those to
//! the safe fragment of T1.

use crate::spec::env::{
    AllowedAxiomName, Matches, PatCheck, PatPath, PatRHS, Pattern, TemplateHeaded, VConstVal, VConstant, VDecl, VDefEq,
    VDefVal, VEnv, VInductDecl, VPatCheck, VPatRule, VProjectionEntry, VProjectionInfo,
    add_induct, add_quot, proj_fields, quot_ready,
};
use crate::spec::expr::VExpr;
use crate::spec::level::{VLevel, VName, levels_equiv, levels_wf};
use lang::bool::bool;
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;
use std::alloc::string::String;
use std::spec::set::Set;

// ---- Context Lookup --------------------------------------------------------------------------------

/// Context lookup (`Lean4Lean.Lookup`): `ctx` maps de Bruijn index `idx` to the lifted type `ty`.
pub ghost enum Lookup(ctx: Seq<VExpr>, idx: Nat, ty: VExpr) -> Prop {
    zero(ty: VExpr, rest: Seq<VExpr>) ensures Lookup(Seq::cons(ty, rest), 0, ty.lift()),
    succ(rest: Seq<VExpr>, n: Nat, ty: VExpr, a: VExpr)
        requires Lookup(rest, n, ty)
        ensures Lookup(Seq::cons(a, rest), n + 1, ty.lift()),
}

// ---- Typed Definitional Equality --------------------------------------------------------------------

/// Typed definitional equality (`Lean4Lean.VEnv.IsDefEq`): `env; uvars; ctx ⊢ e1 ≡ e2 : ty`, rule
/// for rule.
pub ghost enum IsDefEq(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, e1: VExpr, e2: VExpr, ty: VExpr) -> Prop {
    bvar(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, i: Nat, a: VExpr)
        requires Lookup(ctx, i, a)
        ensures IsDefEq(env, uvars, ctx, VExpr::bvar(i), VExpr::bvar(i), a),
    symm(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, e1: VExpr, e2: VExpr, a: VExpr)
        requires IsDefEq(env, uvars, ctx, e1, e2, a)
        ensures IsDefEq(env, uvars, ctx, e2, e1, a),
    trans(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, e1: VExpr, e2: VExpr, a: VExpr, e3: VExpr)
        requires IsDefEq(env, uvars, ctx, e1, e2, a)
        requires IsDefEq(env, uvars, ctx, e2, e3, a)
        ensures IsDefEq(env, uvars, ctx, e1, e3, a),
    sortDF(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, l1: VLevel, l2: VLevel)
        requires l1.WF(uvars)
        requires l2.WF(uvars)
        requires l1.Equiv(l2)
        ensures IsDefEq(env, uvars, ctx, VExpr::sort(l1), VExpr::sort(l2), VExpr::sort(VLevel::succ(l1))),
    constDF(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, c: VName, ci: VConstant, ls1: Seq<VLevel>, ls2: Seq<VLevel>)
        requires env.constants.get(c) == Option::Some(ci)
        requires levels_wf(ls1, uvars)
        requires levels_wf(ls2, uvars)
        requires ls1.len() == ci.uvars
        requires levels_equiv(ls1, ls2)
        ensures IsDefEq(env, uvars, ctx, VExpr::r#const(c, ls1), VExpr::r#const(c, ls2), ci.r#type.instL(ls1)),
    appDF(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, f1: VExpr, f2: VExpr, dom: VExpr, body: VExpr, a1: VExpr, a2: VExpr)
        requires IsDefEq(env, uvars, ctx, f1, f2, VExpr::forallE(dom, body))
        requires IsDefEq(env, uvars, ctx, a1, a2, dom)
        ensures IsDefEq(env, uvars, ctx, VExpr::app(f1, a1), VExpr::app(f2, a2), body.inst(a1)),
    projDF(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, typeName: VName, info: VProjectionInfo, levels: Seq<VLevel>,
        params: Seq<VExpr>, indexArgs: Seq<VExpr>, index: Nat, sourceMajor: VExpr, major1: VExpr, major2: VExpr,
        fieldType: VExpr, fieldLevel: VLevel)
        requires env.projections.contains(VProjectionEntry { typeName: typeName, info: info })
        requires levels_wf(levels, uvars)
        requires levels.len() == info.uvars
        requires params.len() == info.nparams
        requires indexArgs.len() == info.nindices
        requires info.fieldType(typeName, levels, params, index, sourceMajor) == Option::Some(fieldType)
        requires IsDefEq(env, uvars, ctx, fieldType, fieldType, VExpr::sort(fieldLevel))
        requires IsDefEq(env, uvars, ctx, sourceMajor, major1, VExpr::mkApps(VExpr::r#const(typeName, levels), params ++ indexArgs))
        requires IsDefEq(env, uvars, ctx, sourceMajor, major2, VExpr::mkApps(VExpr::r#const(typeName, levels), params ++ indexArgs))
        requires info.ctorType.ClosedN(0)
        requires info.resultLevel.inst(levels).IsNeverZero() || fieldLevel.Equiv(VLevel::zero)
        ensures IsDefEq(env, uvars, ctx, VExpr::proj(typeName, index, major1), VExpr::proj(typeName, index, major2), fieldType),
    lamDF(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, dom1: VExpr, dom2: VExpr, u: VLevel, b1: VExpr, b2: VExpr, cod: VExpr)
        requires IsDefEq(env, uvars, ctx, dom1, dom2, VExpr::sort(u))
        requires IsDefEq(env, uvars, Seq::cons(dom1, ctx), b1, b2, cod)
        ensures IsDefEq(env, uvars, ctx, VExpr::lam(dom1, b1), VExpr::lam(dom2, b2), VExpr::forallE(dom1, cod)),
    forallEDF(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, dom1: VExpr, dom2: VExpr, u: VLevel, b1: VExpr, b2: VExpr, v: VLevel)
        requires IsDefEq(env, uvars, ctx, dom1, dom2, VExpr::sort(u))
        requires IsDefEq(env, uvars, Seq::cons(dom1, ctx), b1, b2, VExpr::sort(v))
        ensures IsDefEq(env, uvars, ctx, VExpr::forallE(dom1, b1), VExpr::forallE(dom2, b2), VExpr::sort(VLevel::imax(u, v))),
    defeqDF(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, a: VExpr, b: VExpr, u: VLevel, e1: VExpr, e2: VExpr)
        requires IsDefEq(env, uvars, ctx, a, b, VExpr::sort(u))
        requires IsDefEq(env, uvars, ctx, e1, e2, a)
        ensures IsDefEq(env, uvars, ctx, e1, e2, b),
    beta(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, dom: VExpr, body: VExpr, cod: VExpr, arg: VExpr)
        requires IsDefEq(env, uvars, Seq::cons(dom, ctx), body, body, cod)
        requires IsDefEq(env, uvars, ctx, arg, arg, dom)
        ensures IsDefEq(env, uvars, ctx, VExpr::app(VExpr::lam(dom, body), arg), body.inst(arg), cod.inst(arg)),
    eta(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, e: VExpr, dom: VExpr, cod: VExpr)
        requires IsDefEq(env, uvars, ctx, e, e, VExpr::forallE(dom, cod))
        ensures IsDefEq(env, uvars, ctx, VExpr::lam(dom, VExpr::app(e.lift(), VExpr::bvar(0))), e, VExpr::forallE(dom, cod)),
    proofIrrel(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, p: VExpr, h1: VExpr, h2: VExpr)
        requires IsDefEq(env, uvars, ctx, p, p, VExpr::sort(VLevel::zero))
        requires IsDefEq(env, uvars, ctx, h1, h1, p)
        requires IsDefEq(env, uvars, ctx, h2, h2, p)
        ensures IsDefEq(env, uvars, ctx, h1, h2, p),
    extra(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, df: VDefEq, ls: Seq<VLevel>)
        requires env.defeqs.contains(df)
        requires levels_wf(ls, uvars)
        requires ls.len() == df.uvars
        ensures IsDefEq(env, uvars, ctx, df.lhs.instL(ls), df.rhs.instL(ls), df.r#type.instL(ls)),
    pat(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, p: Pattern, rhs: PatRHS, check: PatCheck, m1: Seq<VLevel>,
        m2: ghost fn(PatPath) -> Option<VExpr>, chk: Seq<VPatCheck>, e: VExpr, a: VExpr)
        requires env.pats.contains(VPatRule { pattern: p, rhs: rhs, check: check })
        requires Matches(p, e, m1, m2)
        requires IsDefEq(env, uvars, ctx, e, e, a)
        requires IsDefEq(env, uvars, ctx, rhs.apply(m1, m2), rhs.apply(m1, m2), a)
        requires check.Realizes(m1, m2, chk)
        requires forall i: Nat {
            i < chk.len() ==>
                IsDefEq(env, uvars, ctx, chk.index_at(i).lhs, chk.index_at(i).rhs, chk.index_at(i).ty)
        }
        ensures IsDefEq(env, uvars, ctx, e, rhs.apply(m1, m2), a),
    projIota(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, typeName: VName, info: VProjectionInfo, index: Nat,
        levels: Seq<VLevel>, args: Seq<VExpr>, fieldType: VExpr, field: VExpr)
        requires env.projections.contains(VProjectionEntry { typeName: typeName, info: info })
        requires IsDefEq(env, uvars, ctx,
            VExpr::proj(typeName, index, VExpr::mkApps(VExpr::r#const(info.ctorName, levels), args)),
            VExpr::proj(typeName, index, VExpr::mkApps(VExpr::r#const(info.ctorName, levels), args)),
            fieldType)
        requires info.nparams + index < args.len()
        requires args.index_at(info.nparams + index) == field
        requires IsDefEq(env, uvars, ctx, field, field, fieldType)
        ensures IsDefEq(env, uvars, ctx,
            VExpr::proj(typeName, index, VExpr::mkApps(VExpr::r#const(info.ctorName, levels), args)), field, fieldType),
    structEta(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, typeName: VName, info: VProjectionInfo, levels: Seq<VLevel>,
        params: Seq<VExpr>, e: VExpr)
        requires env.projections.contains(VProjectionEntry { typeName: typeName, info: info })
        requires params.len() == info.nparams
        requires info.nindices == 0
        requires IsDefEq(env, uvars, ctx, e, e, VExpr::mkApps(VExpr::r#const(typeName, levels), params))
        requires IsDefEq(env, uvars, ctx,
            VExpr::mkApps(VExpr::r#const(info.ctorName, levels), params ++ proj_fields(typeName, e, info.numFields())),
            VExpr::mkApps(VExpr::r#const(info.ctorName, levels), params ++ proj_fields(typeName, e, info.numFields())),
            VExpr::mkApps(VExpr::r#const(typeName, levels), params))
        ensures IsDefEq(env, uvars, ctx,
            VExpr::mkApps(VExpr::r#const(info.ctorName, levels), params ++ proj_fields(typeName, e, info.numFields())),
            e,
            VExpr::mkApps(VExpr::r#const(typeName, levels), params)),
}

/// Typing judgment (`env; uvars; ctx ⊢ e : ty`), the reflexive slice of `IsDefEq`.
pub open(pub) ghost fn HasType(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, e: VExpr, ty: VExpr) -> Prop {
    IsDefEq(env, uvars, ctx, e, e, ty)
}

/// Type-formation judgment (`∃ u, env; uvars; ctx ⊢ ty : Sort(u)`).
pub open(pub) ghost fn IsType(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, ty: VExpr) -> Prop {
    exists u: VLevel { HasType(env, uvars, ctx, ty, VExpr::sort(u)) }
}

/// `e1` and `e2` are definitionally equal at some type (`Lean4Lean.VEnv.IsDefEqU`).
pub open(pub) ghost fn IsDefEqU(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, e1: VExpr, e2: VExpr) -> Prop {
    exists ty: VExpr { IsDefEq(env, uvars, ctx, e1, e2, ty) }
}

/// Pointwise definitional equality of two contexts over a common base `ctx0`
/// (`Lean4Lean.VEnv.IsDefEqCtx`).
pub ghost enum IsDefEqCtx(env: VEnv, uvars: Nat, ctx0: Seq<VExpr>, ctx1: Seq<VExpr>, ctx2: Seq<VExpr>) -> Prop {
    zero(env: VEnv, uvars: Nat, ctx0: Seq<VExpr>)
        ensures IsDefEqCtx(env, uvars, ctx0, ctx0, ctx0),
    succ(env: VEnv, uvars: Nat, ctx0: Seq<VExpr>, ctx1: Seq<VExpr>, ctx2: Seq<VExpr>, a1: VExpr, a2: VExpr, u: VLevel)
        requires IsDefEqCtx(env, uvars, ctx0, ctx1, ctx2)
        requires IsDefEq(env, uvars, ctx1, a1, a2, VExpr::sort(u))
        ensures IsDefEqCtx(env, uvars, ctx0, Seq::cons(a1, ctx1), Seq::cons(a2, ctx2)),
}

/// Every entry of `ctx` satisfies `P` over the context after it (`Lean4Lean.OnCtx`,
/// `Theory/Typing/Lemmas.lean`).
pub open(pub) ghost fn OnCtx(ctx: Seq<VExpr>, P: ghost fn(Seq<VExpr>, VExpr) -> Prop) -> Prop
    decreases ctx.len()
{
    if ctx.len() == 0 { true }
    else { OnCtx(ctx.subrange(1, ctx.len()), P) && P(ctx.subrange(1, ctx.len()), ctx.index_at(0)) }
}

// ---- Reduction rules --------------------------------------------------------------------------------

/// The typing of a rule (`Lean4Lean.VEnv.PatTyped`): a generic instance of the redex, its holes
/// that the reduct uses being exactly the variables of a context, and the reduct have one type. The
/// side conditions are not assumed.
pub open(pub) ghost fn PatTyped(env: VEnv, p: Pattern, rhs: PatRHS, check: PatCheck) -> Prop {
    exists uvars: Nat, ctx: Seq<VExpr>, e: VExpr, m2: ghost fn(PatPath) -> Option<VExpr>, ty: VExpr {
        Matches(p, e, VLevel::params(uvars), m2) && rhs.Generic(m2, ctx.len())
            && HasType(env, uvars, ctx, e, ty) && HasType(env, uvars, ctx, rhs.apply(VLevel::params(uvars), m2), ty)
    }
}

/// A well-formed rule is typed and its reduct is a λ-template applied to arguments
/// (`Lean4Lean.VEnv.PatWF`).
pub open(pub) ghost fn PatWF(env: VEnv, p: Pattern, rhs: PatRHS, check: PatCheck) -> Prop {
    PatTyped(env, p, rhs, check) && TemplateHeaded(rhs)
}

// ---- Well-Formedness --------------------------------------------------------------------------------

impl VExpr {
    /// `self` is well typed in `ctx` (`Lean4Lean.VExpr.WF`).
    pub open(pub) ghost fn WF(self, env: VEnv, uvars: Nat, ctx: Seq<VExpr>) -> Prop {
        IsDefEqU(env, uvars, ctx, self, self)
    }
}

impl VConstant {
    /// The type of a constant is a type (`Lean4Lean.VConstant.WF`).
    pub open(pub) ghost fn WF(self, env: VEnv) -> Prop {
        IsType(env, self.uvars, Seq::empty(), self.r#type)
    }
}

impl VDefEq {
    /// Both sides of a defining equation have its type (`Lean4Lean.VDefEq.WF`).
    pub open(pub) ghost fn WF(self, env: VEnv) -> Prop {
        HasType(env, self.uvars, Seq::empty(), self.lhs, self.r#type)
            && HasType(env, self.uvars, Seq::empty(), self.rhs, self.r#type)
    }
}

impl VDefVal {
    /// The value of a definition has its type (`Lean4Lean.VDefVal.WF`).
    pub open(pub) ghost fn WF(self, env: VEnv) -> Prop {
        HasType(env, self.toVConstVal.toVConstant.uvars, Seq::empty(), self.value, self.toVConstVal.toVConstant.r#type)
    }
}

// ---- Declarations (`Theory/Typing/Env.lean`) -------------------------------------------------------

/// `Lean4Lean.VInductDecl.WF`, not specified yet: no inductive declaration is well formed.
pub open(pub) ghost fn induct_decl_wf(env: VEnv, decl: VInductDecl) -> Prop {
    false
}

/// `Lean4Lean.VInductDecl.ProjectionStage`, not specified yet either.
pub open(pub) ghost fn induct_projection_stage(env: VEnv, decl: VInductDecl, env2: VEnv) -> Prop {
    false
}

/// The declaration `d` takes `env` to `env2` (`Lean4Lean.VDecl.WF`).
pub ghost enum VDeclWF(env: VEnv, d: VDecl, env2: VEnv) -> Prop {
    axiom(env: VEnv, ci: VConstVal, env2: VEnv)
        requires ci.toVConstant.WF(env)
        requires env.add_const(ci.name, ci.toVConstant) == Option::Some(env2)
        ensures VDeclWF(env, VDecl::axiom(ci), env2),
    def(env: VEnv, ci: VDefVal, env2: VEnv)
        requires ci.WF(env)
        requires env.add_const(ci.toVConstVal.name, ci.toVConstVal.toVConstant) == Option::Some(env2)
        ensures VDeclWF(env, VDecl::def(ci), env2.add_defeq(ci.toDefEq())),
    mutualDef(env: VEnv, cis: Seq<VDefVal>, env2: VEnv)
        requires forall i: Nat { i < cis.len() ==> cis.index_at(i).toVConstVal.toVConstant.WF(env) }
        requires env.add_consts(cis) == Option::Some(env2)
        requires forall i: Nat { i < cis.len() ==> cis.index_at(i).WF(env2) }
        ensures VDeclWF(env, VDecl::mutualDef(cis), env2.add_defeqs(cis)),
    opaque(env: VEnv, ci: VDefVal, env2: VEnv)
        requires ci.WF(env)
        requires env.add_const(ci.toVConstVal.name, ci.toVConstVal.toVConstant) == Option::Some(env2)
        ensures VDeclWF(env, VDecl::opaque(ci), env2),
    example(env: VEnv, ci: VDefVal)
        requires ci.WF(env)
        ensures VDeclWF(env, VDecl::example(ci), env),
    quot(env: VEnv, env2: VEnv)
        requires quot_ready(env)
        requires add_quot(env) == Option::Some(env2)
        ensures VDeclWF(env, VDecl::quot, env2),
    induct(env: VEnv, decl: VInductDecl, env2: VEnv)
        requires induct_decl_wf(env, decl)
        requires add_induct(env, decl) == Option::Some(env2)
        ensures VDeclWF(env, VDecl::induct(decl), env2),
}

/// `env` is reached from the empty environment by the declarations `ds`, newest first
/// (`Lean4Lean.VEnv.WF'`).
pub ghost enum VEnvWFDecls(ds: Seq<VDecl>, env: VEnv) -> Prop {
    empty()
        ensures VEnvWFDecls(Seq::empty(), VEnv::empty()),
    decl(env: VEnv, d: VDecl, env2: VEnv, ds: Seq<VDecl>)
        requires VDeclWF(env, d, env2)
        requires VEnvWFDecls(ds, env)
        ensures VEnvWFDecls(Seq::cons(d, ds), env2),
    inductProjections(env: VEnv, decl: VInductDecl, env2: VEnv, ds: Seq<VDecl>)
        requires induct_projection_stage(env, decl, env2)
        requires VEnvWFDecls(ds, env)
        ensures VEnvWFDecls(Seq::cons(VDecl::induct(decl), ds), env2),
}

impl VEnv {
    /// `self` is reached by some list of declarations (`Lean4Lean.VEnv.WF`).
    pub open(pub) ghost fn WF(self) -> Prop {
        exists ds: Seq<VDecl> { VEnvWFDecls(ds, self) }
    }
}

// ---- Literals and reflection (`Verify/Typing/Expr.lean`) -------------------------------------------

pub open(pub) ghost fn nat_name() -> VName { VName::str(VName::anonymous, String::from_str("Nat")) }
pub open(pub) ghost fn nat_zero_name() -> VName { VName::str(nat_name(), String::from_str("zero")) }
pub open(pub) ghost fn nat_succ_name() -> VName { VName::str(nat_name(), String::from_str("succ")) }
pub open(pub) ghost fn bool_name() -> VName { VName::str(VName::anonymous, String::from_str("Bool")) }
pub open(pub) ghost fn bool_true_name() -> VName { VName::str(bool_name(), String::from_str("true")) }
pub open(pub) ghost fn bool_false_name() -> VName { VName::str(bool_name(), String::from_str("false")) }

impl VExpr {
    /// The literal terms (`Lean4Lean.VExpr.nat`, `natZero`, `natSucc`, `natLit`, `bool`, `boolTrue`,
    /// `boolFalse`, `boolLit`): a `Nat` literal is its unary numeral.
    pub open(pub) ghost fn nat() -> VExpr { VExpr::r#const(nat_name(), Seq::empty()) }

    pub open(pub) ghost fn natZero() -> VExpr { VExpr::r#const(nat_zero_name(), Seq::empty()) }

    pub open(pub) ghost fn natSucc() -> VExpr { VExpr::r#const(nat_succ_name(), Seq::empty()) }

    pub open(pub) ghost fn natLit(n: Nat) -> VExpr
        decreases n
    {
        if n == 0 { VExpr::natZero() }
        else { VExpr::app(VExpr::natSucc(), VExpr::natLit(n - 1)) }
    }

    pub open(pub) ghost fn bool() -> VExpr { VExpr::r#const(bool_name(), Seq::empty()) }

    pub open(pub) ghost fn boolTrue() -> VExpr { VExpr::r#const(bool_true_name(), Seq::empty()) }

    pub open(pub) ghost fn boolFalse() -> VExpr { VExpr::r#const(bool_false_name(), Seq::empty()) }

    pub open(pub) ghost fn boolLit(b: bool) -> VExpr {
        if b { VExpr::boolTrue() } else { VExpr::boolFalse() }
    }
}

// A term reflects a function when applying it to literals computes the literal answer
// (`Lean4Lean.VEnv.ReflectsNatNat'` and its siblings, `..Term` here); the forms without `Term` are
// those of a constant, if declared. The kernel's `Nat` acceleration is sound where its operations
// reflect (kernel/proofs/whnf_sound.tl).

impl VEnv {
    pub open(pub) ghost fn ReflectsNatNatTerm(self, e: VExpr, f: ghost fn(Nat) -> Nat) -> Prop {
        HasType(self, 0, Seq::empty(), e, VExpr::forallE(VExpr::nat(), VExpr::nat()))
            && forall a: Nat {
                IsDefEqU(self, 0, Seq::empty(), VExpr::app(e, VExpr::natLit(a)), VExpr::natLit(f(a)))
            }
    }

    pub open(pub) ghost fn ReflectsNatNatNatTerm(self, e: VExpr, f: ghost fn(Nat, Nat) -> Nat) -> Prop {
        HasType(self, 0, Seq::empty(), e, VExpr::forallE(VExpr::nat(), VExpr::forallE(VExpr::nat(), VExpr::nat())))
            && forall a: Nat, b: Nat {
                IsDefEqU(self, 0, Seq::empty(),
                    VExpr::app(VExpr::app(e, VExpr::natLit(a)), VExpr::natLit(b)), VExpr::natLit(f(a, b)))
            }
    }

    pub open(pub) ghost fn ReflectsNatNatBoolTerm(self, e: VExpr, f: ghost fn(Nat, Nat) -> bool) -> Prop {
        HasType(self, 0, Seq::empty(), e, VExpr::forallE(VExpr::nat(), VExpr::forallE(VExpr::nat(), VExpr::bool())))
            && forall a: Nat, b: Nat {
                IsDefEqU(self, 0, Seq::empty(),
                    VExpr::app(VExpr::app(e, VExpr::natLit(a)), VExpr::natLit(b)), VExpr::boolLit(f(a, b)))
            }
    }

    pub open(pub) ghost fn ReflectsNatNat(self, fc: VName, f: ghost fn(Nat) -> Nat) -> Prop {
        self.contains(fc) ==> self.ReflectsNatNatTerm(VExpr::r#const(fc, Seq::empty()), f)
    }

    pub open(pub) ghost fn ReflectsNatNatNat(self, fc: VName, f: ghost fn(Nat, Nat) -> Nat) -> Prop {
        self.contains(fc) ==> self.ReflectsNatNatNatTerm(VExpr::r#const(fc, Seq::empty()), f)
    }

    pub open(pub) ghost fn ReflectsNatNatBool(self, fc: VName, f: ghost fn(Nat, Nat) -> bool) -> Prop {
        self.contains(fc) ==> self.ReflectsNatNatBoolTerm(VExpr::r#const(fc, Seq::empty()), f)
    }
}

// ---- The safe fragment (T1, ROADMAP.md) ------------------------------------------------------------

/// The declarations T1 admits: no `mutualDef`, no unsafe inductive, no axiom but `propext` and
/// `Quot.sound`. The two names are not enough: `propext` mentions `Iff`, which a definition could
/// make `True`, so axioms stay closed (`false`) until the two statements and the inductives they
/// mention are specified (tools/fuzz-kernel/spec_false_axiom.tl.in).
pub open(pub) ghost fn SafeDecl(d: VDecl) -> Prop {
    match d {
        VDecl::axiom(ci) => AllowedAxiomName(ci.name) && false,
        VDecl::mutualDef(_) => false,
        VDecl::induct(block) => block.isUnsafe == false,
        _ => true,
    }
}

/// A declaration of a safe stream: well formed (`VDeclWF`) and safe (`SafeDecl`). No inductive is
/// well formed until `VInductDecl.WF` is specified (tools/fuzz-kernel/spec_false_induct.tl.in).
pub open(pub) ghost fn ValidDecl(env: VEnv, decl: VDecl, env2: VEnv) -> Prop {
    VDeclWF(env, decl, env2) && SafeDecl(decl)
}

/// Valid multi-declaration environment stream starting from `env`.
pub open(pub) ghost fn ValidStreamFrom(env: VEnv, decls: Seq<VDecl>, out_env: VEnv) -> Prop
    decreases decls.len()
{
    if decls.len() == 0 {
        out_env == env
    } else {
        exists next_env: VEnv {
            ValidDecl(env, decls.index_at(0), next_env)
                && ValidStreamFrom(next_env, decls.subrange(1, decls.len()), out_env)
        }
    }
}

/// Valid multi-declaration environment stream starting from `VEnv::empty()`.
pub open(pub) ghost fn ValidStream(decls: Seq<VDecl>, out_env: VEnv) -> Prop {
    ValidStreamFrom(VEnv::empty(), decls, out_env)
}

// ---- Core Metatheory Laws ---------------------------------------------------------------------------

/// The type `ctx` gives index `idx`, as a function (`bvar 0` for an index out of range).
pub open(pub) ghost fn lookup_ty(ctx: Seq<VExpr>, idx: Nat) -> VExpr
    decreases idx
{
    if ctx.len() == 0 {
        VExpr::bvar(0)
    } else if idx == 0 {
        ctx.index_at(0).lift()
    } else {
        lookup_ty(ctx.subrange(1, ctx.len()), idx - 1).lift()
    }
}

law lookup_ty_of_lookup(ctx: Seq<VExpr>, idx: Nat, ty: VExpr)
    requires h: Lookup(ctx, idx, ty)
    ensures lookup_ty(ctx, idx) == ty
{
    induction h using Lookup {
        zero(t, rest) => {
            by crush([lookup_ty])
        }
        succ(rest, n, t, a, hr) => {
            lookup_ty_of_lookup(rest, n, t);
            assert(Seq::cons(a, rest).subrange(1, Seq::cons(a, rest).len()) == rest);
            by crush([lookup_ty])
        }
    }
}

/// Context lookup is deterministic: any two lookups of `idx` in `ctx` give the same type.
pub law lookup_deterministic(ctx: Seq<VExpr>, idx: Nat, ty1: VExpr, ty2: VExpr)
    requires Lookup(ctx, idx, ty1) && Lookup(ctx, idx, ty2)
    ensures ty1 == ty2
{
    lookup_ty_of_lookup(ctx, idx, ty1);
    lookup_ty_of_lookup(ctx, idx, ty2);
    by crush
}

/// Environment monotonicity of `IsDefEq`, by induction over its rules.
pub law is_def_eq_env_mono(
    env1: VEnv, env2: VEnv, uvars: Nat, ctx: Seq<VExpr>, e1: VExpr, e2: VExpr, ty: VExpr,
)
    requires env1.le(env2)
    requires h: IsDefEq(env1, uvars, ctx, e1, e2, ty)
    ensures IsDefEq(env2, uvars, ctx, e1, e2, ty)
{
    induction h using IsDefEq {
        bvar(_, _, g, i, a, hl) => {
            IsDefEq::bvar(env2, uvars, g, i, a);
        }
        symm(_, _, g, x, y, a, h1) => {
            is_def_eq_env_mono(env1, env2, uvars, g, x, y, a);
            IsDefEq::symm(env2, uvars, g, x, y, a);
        }
        trans(_, _, g, x, y, a, z, h1, h2) => {
            is_def_eq_env_mono(env1, env2, uvars, g, x, y, a);
            is_def_eq_env_mono(env1, env2, uvars, g, y, z, a);
            IsDefEq::trans(env2, uvars, g, x, y, a, z);
        }
        sortDF(_, _, g, l1, l2, h1, h2, h3) => {
            IsDefEq::sortDF(env2, uvars, g, l1, l2);
        }
        constDF(_, _, g, c, ci, ls1, ls2, h1, h2, h3, h4, h5) => {
            assert(env2.constants.get(c) == Option::Some(ci)) by { by crush([VEnv::le]) };
            IsDefEq::constDF(env2, uvars, g, c, ci, ls1, ls2);
        }
        appDF(_, _, g, f1, f2, dom, body, a1, a2, hf, ha) => {
            is_def_eq_env_mono(env1, env2, uvars, g, f1, f2, VExpr::forallE(dom, body));
            is_def_eq_env_mono(env1, env2, uvars, g, a1, a2, dom);
            IsDefEq::appDF(env2, uvars, g, f1, f2, dom, body, a1, a2);
        }
        projDF(_, _, g, tn, info, levels, params, indexArgs, index, sm, m1, m2, ft, fl) => {
            assert(env2.projections.contains(VProjectionEntry { typeName: tn, info: info })) by {
                by crush([VEnv::le, Set::subset_elim])
            };
            is_def_eq_env_mono(env1, env2, uvars, g, ft, ft, VExpr::sort(fl));
            is_def_eq_env_mono(env1, env2, uvars, g, sm, m1, VExpr::mkApps(VExpr::r#const(tn, levels), params ++ indexArgs));
            is_def_eq_env_mono(env1, env2, uvars, g, sm, m2, VExpr::mkApps(VExpr::r#const(tn, levels), params ++ indexArgs));
            IsDefEq::projDF(env2, uvars, g, tn, info, levels, params, indexArgs, index, sm, m1, m2, ft, fl);
        }
        lamDF(_, _, g, dom1, dom2, u, b1, b2, cod, hd, hb) => {
            is_def_eq_env_mono(env1, env2, uvars, g, dom1, dom2, VExpr::sort(u));
            is_def_eq_env_mono(env1, env2, uvars, Seq::cons(dom1, g), b1, b2, cod);
            IsDefEq::lamDF(env2, uvars, g, dom1, dom2, u, b1, b2, cod);
        }
        forallEDF(_, _, g, dom1, dom2, u, b1, b2, v, hd, hb) => {
            is_def_eq_env_mono(env1, env2, uvars, g, dom1, dom2, VExpr::sort(u));
            is_def_eq_env_mono(env1, env2, uvars, Seq::cons(dom1, g), b1, b2, VExpr::sort(v));
            IsDefEq::forallEDF(env2, uvars, g, dom1, dom2, u, b1, b2, v);
        }
        defeqDF(_, _, g, a, b, u, x, y, ht, he) => {
            is_def_eq_env_mono(env1, env2, uvars, g, a, b, VExpr::sort(u));
            is_def_eq_env_mono(env1, env2, uvars, g, x, y, a);
            IsDefEq::defeqDF(env2, uvars, g, a, b, u, x, y);
        }
        beta(_, _, g, dom, body, cod, arg, hb, ha) => {
            is_def_eq_env_mono(env1, env2, uvars, Seq::cons(dom, g), body, body, cod);
            is_def_eq_env_mono(env1, env2, uvars, g, arg, arg, dom);
            IsDefEq::beta(env2, uvars, g, dom, body, cod, arg);
        }
        eta(_, _, g, e, dom, cod, he) => {
            is_def_eq_env_mono(env1, env2, uvars, g, e, e, VExpr::forallE(dom, cod));
            IsDefEq::eta(env2, uvars, g, e, dom, cod);
        }
        proofIrrel(_, _, g, p, p1, p2, hp, h1, h2) => {
            is_def_eq_env_mono(env1, env2, uvars, g, p, p, VExpr::sort(VLevel::zero));
            is_def_eq_env_mono(env1, env2, uvars, g, p1, p1, p);
            is_def_eq_env_mono(env1, env2, uvars, g, p2, p2, p);
            IsDefEq::proofIrrel(env2, uvars, g, p, p1, p2);
        }
        extra(_, _, g, df, ls, h1, h2, h3) => {
            assert(env2.defeqs.contains(df)) by { by crush([VEnv::le, Set::subset_elim]) };
            IsDefEq::extra(env2, uvars, g, df, ls);
        }
        pat(_, _, g, p, rhs, check, m1, m2, chk, x, a) => {
            assert(env2.pats.contains(VPatRule { pattern: p, rhs: rhs, check: check })) by {
                by crush([VEnv::le, Set::subset_elim])
            };
            is_def_eq_env_mono(env1, env2, uvars, g, x, x, a);
            is_def_eq_env_mono(env1, env2, uvars, g, rhs.apply(m1, m2), rhs.apply(m1, m2), a);
            assert(forall i: Nat {
                i < chk.len() ==>
                    IsDefEq(env2, uvars, g, chk.index_at(i).lhs, chk.index_at(i).rhs, chk.index_at(i).ty)
            }) by { by crush };
            IsDefEq::pat(env2, uvars, g, p, rhs, check, m1, m2, chk, x, a);
        }
        projIota(_, _, g, tn, info, index, levels, args, ft, field) => {
            assert(env2.projections.contains(VProjectionEntry { typeName: tn, info: info })) by {
                by crush([VEnv::le, Set::subset_elim])
            };
            let redex: VExpr = VExpr::proj(tn, index, VExpr::mkApps(VExpr::r#const(info.ctorName, levels), args));
            is_def_eq_env_mono(env1, env2, uvars, g, redex, redex, ft);
            is_def_eq_env_mono(env1, env2, uvars, g, field, field, ft);
            IsDefEq::projIota(env2, uvars, g, tn, info, index, levels, args, ft, field);
        }
        structEta(_, _, g, tn, info, levels, params, e) => {
            assert(env2.projections.contains(VProjectionEntry { typeName: tn, info: info })) by {
                by crush([VEnv::le, Set::subset_elim])
            };
            let sty: VExpr = VExpr::mkApps(VExpr::r#const(tn, levels), params);
            let ctor: VExpr = VExpr::mkApps(VExpr::r#const(info.ctorName, levels), params ++ proj_fields(tn, e, info.numFields()));
            is_def_eq_env_mono(env1, env2, uvars, g, e, e, sty);
            is_def_eq_env_mono(env1, env2, uvars, g, ctor, ctor, sty);
            IsDefEq::structEta(env2, uvars, g, tn, info, levels, params, e);
        }
    }
}

/// Environment monotonicity of `HasType`.
pub law has_type_env_mono(env1: VEnv, env2: VEnv, uvars: Nat, ctx: Seq<VExpr>, e: VExpr, ty: VExpr)
    requires env1.le(env2) && HasType(env1, uvars, ctx, e, ty)
    ensures HasType(env2, uvars, ctx, e, ty)
    by crush([HasType, is_def_eq_env_mono]);
