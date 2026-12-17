//! Declarative `lean4lean` CIC typing, definitional equality, and declaration-stream
//! validity specification (`kernel/spec/typing.tl`).
//!
//! Pure encoding via explicit inductive derivation trees (`LookupDeriv`, `IsDefEqDeriv`),
//! recursive validity predicates (`lookup_deriv_valid`, `is_def_eq_deriv_valid`), and existential
//! judgments (`Lookup`, `IsDefEq`, `HasType`, `IsType`, `ValidAx`, `ValidDef`, `ValidQuot`, `ValidStream`).

use crate::spec::env::{
    AllowedAxiomName, VConstVal, VConstant, VDecl, VDefEq, VDefVal, VEnv, VInductDecl,
    VInductiveType, add_const_vals, add_induct, add_quot, quot_ready,
};
use crate::spec::expr::VExpr;
use crate::spec::level::{VLevel, VName, levels_equiv, levels_wf};
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;
use std::spec::set::Set;

// ---- Context Lookup Derivation Tree & Judgment ------------------------------------------------------

/// Inductive derivation tree for de Bruijn context lookup (`Lean4Lean.Lookup`).
pub ghost enum LookupDeriv {
    Zero(VExpr, Seq<VExpr>),
    Succ(VExpr, Seq<VExpr>, Nat, VExpr, LookupDeriv),
}

/// Checks that `d` is a valid derivation of `Lookup(ctx, idx, out_ty)`.
pub open(pub) ghost fn lookup_deriv_valid(d: LookupDeriv, ctx: Seq<VExpr>, idx: Nat, out_ty: VExpr) -> Prop {
    match d {
        LookupDeriv::Zero(ty, rest) => ctx == Seq::cons(ty, rest) && idx == 0 && out_ty == ty.lift(),
        LookupDeriv::Succ(a, rest, n, ty, sub) =>
            ctx == Seq::cons(a, rest) && idx == n + 1 && out_ty == ty.lift() && lookup_deriv_valid(sub, rest, n, ty),
    }
}

/// Context lookup judgment: `ctx` maps de Bruijn index `idx` to lifted type `out_ty`.
pub open(pub) ghost fn Lookup(ctx: Seq<VExpr>, idx: Nat, out_ty: VExpr) -> Prop {
    exists d: LookupDeriv { lookup_deriv_valid(d, ctx, idx, out_ty) }
}

// ---- Mutual Typing & Definitional Equality Derivation Tree (All 13 Rules) ---------------------------

/// Inductive derivation tree for typed definitional equality (`Lean4Lean.VEnv.IsDefEq`).
pub ghost enum IsDefEqDeriv {
    BVarRule(Nat, LookupDeriv),
    Symm(VExpr, VExpr, IsDefEqDeriv),
    Trans(VExpr, VExpr, VExpr, IsDefEqDeriv, IsDefEqDeriv),
    SortDF(VLevel, VLevel),
    ConstDF(VName, VConstant, Seq<VLevel>, Seq<VLevel>),
    AppDF(VExpr, VExpr, VExpr, VExpr, VExpr, VExpr, IsDefEqDeriv, IsDefEqDeriv),
    LamDF(VExpr, VExpr, VLevel, VExpr, VExpr, VExpr, IsDefEqDeriv, IsDefEqDeriv),
    ForallDF(VExpr, VExpr, VLevel, VExpr, VExpr, VLevel, IsDefEqDeriv, IsDefEqDeriv),
    Conv(VExpr, VExpr, VLevel, IsDefEqDeriv, IsDefEqDeriv),
    Beta(VExpr, VExpr, VExpr, VExpr, IsDefEqDeriv, IsDefEqDeriv),
    Eta(VExpr, VExpr, VExpr, IsDefEqDeriv),
    ProofIrrel(VExpr, VExpr, VExpr, IsDefEqDeriv, IsDefEqDeriv, IsDefEqDeriv),
    Extra(VDefEq, Seq<VLevel>),
}

/// Checks that `d` is a valid derivation of `env; uvars; ctx ⊢ e1 ≡ e2 : ty`.
pub open(pub) ghost fn is_def_eq_deriv_valid(
    d: IsDefEqDeriv,
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    e1: VExpr,
    e2: VExpr,
    ty: VExpr,
) -> Prop {
    match d {
        IsDefEqDeriv::BVarRule(i, ld) =>
            e1 == VExpr::BVar(i) && e2 == VExpr::BVar(i) && lookup_deriv_valid(ld, ctx, i, ty),
        IsDefEqDeriv::Symm(a, b, sub) =>
            e1 == b && e2 == a && is_def_eq_deriv_valid(sub, env, uvars, ctx, a, b, ty),
        IsDefEqDeriv::Trans(a, b, c, d1, d2) =>
            e1 == a && e2 == c
                && is_def_eq_deriv_valid(d1, env, uvars, ctx, a, b, ty)
                && is_def_eq_deriv_valid(d2, env, uvars, ctx, b, c, ty),
        IsDefEqDeriv::SortDF(l1, l2) =>
            l1.wf(uvars) && l2.wf(uvars) && l1.equiv(l2)
                && e1 == VExpr::Sort(l1) && e2 == VExpr::Sort(l2) && ty == VExpr::Sort(VLevel::Succ(l1)),
        IsDefEqDeriv::ConstDF(c, ci, ls1, ls2) =>
            env.constants.get(c) == Option::Some(ci)
                && levels_wf(ls1, uvars) && levels_wf(ls2, uvars)
                && ls1.len() == ci.uvars && levels_equiv(ls1, ls2)
                && e1 == VExpr::Const(c, ls1) && e2 == VExpr::Const(c, ls2) && ty == ci.ty.inst_l(ls1),
        IsDefEqDeriv::AppDF(f1, f2, a1, a2, dom, body, df, da) =>
            e1 == VExpr::App(f1, a1) && e2 == VExpr::App(f2, a2) && ty == body.inst(a1)
                && is_def_eq_deriv_valid(df, env, uvars, ctx, f1, f2, VExpr::ForallE(dom, body))
                && is_def_eq_deriv_valid(da, env, uvars, ctx, a1, a2, dom),
        IsDefEqDeriv::LamDF(dom1, dom2, u, b1, b2, cod, dd, db) =>
            e1 == VExpr::Lam(dom1, b1) && e2 == VExpr::Lam(dom2, b2) && ty == VExpr::ForallE(dom1, cod)
                && is_def_eq_deriv_valid(dd, env, uvars, ctx, dom1, dom2, VExpr::Sort(u))
                && is_def_eq_deriv_valid(db, env, uvars, Seq::cons(dom1, ctx), b1, b2, cod),
        IsDefEqDeriv::ForallDF(dom1, dom2, u, b1, b2, v, dd, db) =>
            e1 == VExpr::ForallE(dom1, b1) && e2 == VExpr::ForallE(dom2, b2) && ty == VExpr::Sort(VLevel::IMax(u, v))
                && is_def_eq_deriv_valid(dd, env, uvars, ctx, dom1, dom2, VExpr::Sort(u))
                && is_def_eq_deriv_valid(db, env, uvars, Seq::cons(dom1, ctx), b1, b2, VExpr::Sort(v)),
        IsDefEqDeriv::Conv(ty1, ty2, u, dt, de) =>
            ty == ty2
                && is_def_eq_deriv_valid(dt, env, uvars, ctx, ty1, ty2, VExpr::Sort(u))
                && is_def_eq_deriv_valid(de, env, uvars, ctx, e1, e2, ty1),
        IsDefEqDeriv::Beta(dom, body, cod, arg, db, da) =>
            e1 == VExpr::App(VExpr::Lam(dom, body), arg) && e2 == body.inst(arg) && ty == cod.inst(arg)
                && is_def_eq_deriv_valid(db, env, uvars, Seq::cons(dom, ctx), body, body, cod)
                && is_def_eq_deriv_valid(da, env, uvars, ctx, arg, arg, dom),
        IsDefEqDeriv::Eta(dom, cod, f, df) =>
            e1 == VExpr::Lam(dom, VExpr::App(f.lift(), VExpr::BVar(0))) && e2 == f && ty == VExpr::ForallE(dom, cod)
                && is_def_eq_deriv_valid(df, env, uvars, ctx, f, f, VExpr::ForallE(dom, cod)),
        IsDefEqDeriv::ProofIrrel(prop, h1, h2, dp, d1, d2) =>
            e1 == h1 && e2 == h2 && ty == prop
                && is_def_eq_deriv_valid(dp, env, uvars, ctx, prop, prop, VExpr::Sort(VLevel::Zero))
                && is_def_eq_deriv_valid(d1, env, uvars, ctx, h1, h1, prop)
                && is_def_eq_deriv_valid(d2, env, uvars, ctx, h2, h2, prop),
        IsDefEqDeriv::Extra(df, ls) =>
            env.defeqs.contains(df) && levels_wf(ls, uvars) && ls.len() == df.uvars
                && e1 == df.lhs.inst_l(ls) && e2 == df.rhs.inst_l(ls) && ty == df.ty.inst_l(ls),
    }
}

/// Typed definitional equality judgment (`env; uvars; ctx ⊢ e1 ≡ e2 : ty`).
pub open(pub) ghost fn IsDefEq(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, e1: VExpr, e2: VExpr, ty: VExpr) -> Prop {
    exists d: IsDefEqDeriv { is_def_eq_deriv_valid(d, env, uvars, ctx, e1, e2, ty) }
}

/// Typing judgment (`env; uvars; ctx ⊢ e : ty`), the reflexive slice of `IsDefEq`.
pub open(pub) ghost fn HasType(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, e: VExpr, ty: VExpr) -> Prop {
    IsDefEq(env, uvars, ctx, e, e, ty)
}

/// Type-formation judgment (`∃ u, env; uvars; ctx ⊢ ty : Sort(u)`).
pub open(pub) ghost fn IsType(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, ty: VExpr) -> Prop {
    exists u: VLevel { HasType(env, uvars, ctx, ty, VExpr::Sort(u)) }
}

// ---- Declaration & Stream Validity Predicates -------------------------------------------------------

/// Valid strict-two-axiom declaration step (`{propext, Quot.sound}` only).
pub open(pub) ghost fn ValidAx(env: VEnv, cv: VConstVal, env2: VEnv) -> Prop {
    AllowedAxiomName(cv.name)
        && IsType(env, cv.uvars, Seq::empty(), cv.ty)
        && env.add_const(cv.name, cv.to_constant()) == Option::Some(env2)
}

/// Valid transparent definition step: inserts the constant and its unfolding `VDefEq`.
pub open(pub) ghost fn ValidDef(env: VEnv, dv: VDefVal, env2: VEnv) -> Prop {
    HasType(env, dv.uvars, Seq::empty(), dv.value, dv.ty)
        && exists e1: VEnv {
            env.add_const(dv.name, dv.to_const_val().to_constant()) == Option::Some(e1)
                && env2 == e1.add_defeq(dv.to_defeq())
        }
}

/// Valid quotient initialization step (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, and `quot_lift_defeq`).
pub open(pub) ghost fn ValidQuot(env: VEnv, env2: VEnv) -> Prop {
    quot_ready(env) && add_quot(env) == Option::Some(env2)
}

/// Well-formedness of a single inductive type in staged environments.
pub open(pub) ghost fn induct_type_wf(env: VEnv, uvars: Nat, it: VInductiveType) -> Prop {
    it.ind.uvars == uvars
        && IsType(env, uvars, Seq::empty(), it.ind.ty)
        && match env.add_const(it.ind.name, it.ind.to_constant()) {
            Option::None => false,
            Option::Some(e1) =>
                (forall j: Nat { j < it.ctors.len() ==> (it.ctors.index_at(j).uvars == uvars && IsType(e1, uvars, Seq::empty(), it.ctors.index_at(j).ty)) })
                    && match add_const_vals(e1, it.ctors) {
                        Option::None => false,
                        Option::Some(e2) =>
                            IsType(e2, it.rec_val.uvars, Seq::empty(), it.rec_val.ty)
                                && match e2.add_const(it.rec_val.name, it.rec_val.to_constant()) {
                                    Option::None => false,
                                    Option::Some(e3) => forall k: Nat {
                                        k < it.rec_rules.len() ==> {
                                            let df = it.rec_rules.index_at(k).to_defeq(uvars);
                                            HasType(e3, df.uvars, Seq::empty(), df.lhs, df.ty)
                                                && HasType(e3, df.uvars, Seq::empty(), df.rhs, df.ty)
                                        }
                                    },
                                },
                    },
        }
}

/// Valid mutual-inductive declaration step.
pub open(pub) ghost fn ValidInduct(env: VEnv, decl: VInductDecl, env2: VEnv) -> Prop {
    decl.types.len() > 0
        && (forall i: Nat { i < decl.types.len() ==> induct_type_wf(env, decl.uvars, decl.types.index_at(i)) })
        && add_induct(env, decl) == Option::Some(env2)
}

/// Single declaration transition in a strict export stream.
pub open(pub) ghost fn ValidDecl(env: VEnv, decl: VDecl, env2: VEnv) -> Prop {
    match decl {
        VDecl::Axiom(cv) => ValidAx(env, cv, env2),
        VDecl::Def(dv) => ValidDef(env, dv, env2),
        VDecl::Opaque(dv) =>
            HasType(env, dv.uvars, Seq::empty(), dv.value, dv.ty)
                && env.add_const(dv.name, dv.to_const_val().to_constant()) == Option::Some(env2),
        VDecl::Example(dv) => HasType(env, dv.uvars, Seq::empty(), dv.value, dv.ty) && env2 == env,
        VDecl::Quot => ValidQuot(env, env2),
        VDecl::Induct(decl) => ValidInduct(env, decl, env2),
    }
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

// ---- Core Metatheory Laws (3 public laws + 2 structural induction helpers) --------------------------

law lookup_deriv_det(d1: LookupDeriv, d2: LookupDeriv, ctx: Seq<VExpr>, idx: Nat, ty1: VExpr, ty2: VExpr)
    requires lookup_deriv_valid(d1, ctx, idx, ty1) && lookup_deriv_valid(d2, ctx, idx, ty2)
    ensures ty1 == ty2
{
    match d1 {
        LookupDeriv::Zero(_, _) => match d2 {
            LookupDeriv::Zero(_, _) => by crush([lookup_deriv_valid]),
            LookupDeriv::Succ(_, _, _, _, _) => by crush([lookup_deriv_valid]),
        },
        LookupDeriv::Succ(_, r1, n1, t1, s1) => match d2 {
            LookupDeriv::Zero(_, _) => by crush([lookup_deriv_valid]),
            LookupDeriv::Succ(_, _, _, t2, s2) => {
                lookup_deriv_det(s1, s2, r1, n1, t1, t2);
                by crush([lookup_deriv_valid])
            }
        },
    }
}

/// Context lookup is deterministic: any two derivations for `(ctx, idx)` agree on `out_ty`.
pub law lookup_deterministic(ctx: Seq<VExpr>, idx: Nat, ty1: VExpr, ty2: VExpr)
    requires Lookup(ctx, idx, ty1) && Lookup(ctx, idx, ty2)
    ensures ty1 == ty2
    by crush([Lookup, lookup_deriv_det]);

law is_def_eq_deriv_env_mono(
    d: IsDefEqDeriv, env1: VEnv, env2: VEnv, uvars: Nat, ctx: Seq<VExpr>, e1: VExpr, e2: VExpr, ty: VExpr,
)
    requires env1.le(env2) && is_def_eq_deriv_valid(d, env1, uvars, ctx, e1, e2, ty)
    ensures is_def_eq_deriv_valid(d, env2, uvars, ctx, e1, e2, ty)
{
    match d {
        IsDefEqDeriv::BVarRule(_, _) | IsDefEqDeriv::SortDF(_, _) => by crush([is_def_eq_deriv_valid]),
        IsDefEqDeriv::Symm(a, b, sub) => { is_def_eq_deriv_env_mono(sub, env1, env2, uvars, ctx, a, b, ty); by crush([is_def_eq_deriv_valid]) }
        IsDefEqDeriv::Trans(a, b, c, d1, d2) => {
            is_def_eq_deriv_env_mono(d1, env1, env2, uvars, ctx, a, b, ty);
            is_def_eq_deriv_env_mono(d2, env1, env2, uvars, ctx, b, c, ty);
            by crush([is_def_eq_deriv_valid])
        }
        IsDefEqDeriv::ConstDF(_, _, _, _) => by crush([is_def_eq_deriv_valid, VEnv::le]),
        IsDefEqDeriv::AppDF(f1, f2, a1, a2, dom, body, df, da) => {
            is_def_eq_deriv_env_mono(df, env1, env2, uvars, ctx, f1, f2, VExpr::ForallE(dom, body));
            is_def_eq_deriv_env_mono(da, env1, env2, uvars, ctx, a1, a2, dom);
            by crush([is_def_eq_deriv_valid])
        }
        IsDefEqDeriv::LamDF(dom1, dom2, u, b1, b2, cod, dd, db) => {
            is_def_eq_deriv_env_mono(dd, env1, env2, uvars, ctx, dom1, dom2, VExpr::Sort(u));
            is_def_eq_deriv_env_mono(db, env1, env2, uvars, Seq::cons(dom1, ctx), b1, b2, cod);
            by crush([is_def_eq_deriv_valid])
        }
        IsDefEqDeriv::ForallDF(dom1, dom2, u, b1, b2, v, dd, db) => {
            is_def_eq_deriv_env_mono(dd, env1, env2, uvars, ctx, dom1, dom2, VExpr::Sort(u));
            is_def_eq_deriv_env_mono(db, env1, env2, uvars, Seq::cons(dom1, ctx), b1, b2, VExpr::Sort(v));
            by crush([is_def_eq_deriv_valid])
        }
        IsDefEqDeriv::Conv(ty1, ty2, u, dt, de) => {
            is_def_eq_deriv_env_mono(dt, env1, env2, uvars, ctx, ty1, ty2, VExpr::Sort(u));
            is_def_eq_deriv_env_mono(de, env1, env2, uvars, ctx, e1, e2, ty1);
            by crush([is_def_eq_deriv_valid])
        }
        IsDefEqDeriv::Beta(dom, body, cod, arg, db, da) => {
            is_def_eq_deriv_env_mono(db, env1, env2, uvars, Seq::cons(dom, ctx), body, body, cod);
            is_def_eq_deriv_env_mono(da, env1, env2, uvars, ctx, arg, arg, dom);
            by crush([is_def_eq_deriv_valid])
        }
        IsDefEqDeriv::Eta(dom, cod, f, df) => {
            is_def_eq_deriv_env_mono(df, env1, env2, uvars, ctx, f, f, VExpr::ForallE(dom, cod));
            by crush([is_def_eq_deriv_valid])
        }
        IsDefEqDeriv::ProofIrrel(prop, h1, h2, dp, d1, d2) => {
            is_def_eq_deriv_env_mono(dp, env1, env2, uvars, ctx, prop, prop, VExpr::Sort(VLevel::Zero));
            is_def_eq_deriv_env_mono(d1, env1, env2, uvars, ctx, h1, h1, prop);
            is_def_eq_deriv_env_mono(d2, env1, env2, uvars, ctx, h2, h2, prop);
            by crush([is_def_eq_deriv_valid])
        }
        IsDefEqDeriv::Extra(_, _) => by crush([is_def_eq_deriv_valid, VEnv::le, Set::subset_elim]),
    }
}

/// Environment monotonicity of `IsDefEq` across all 13 CIC rules.
pub law is_def_eq_env_mono(
    env1: VEnv, env2: VEnv, uvars: Nat, ctx: Seq<VExpr>, e1: VExpr, e2: VExpr, ty: VExpr,
)
    requires env1.le(env2) && IsDefEq(env1, uvars, ctx, e1, e2, ty)
    ensures IsDefEq(env2, uvars, ctx, e1, e2, ty)
    by crush([IsDefEq, is_def_eq_deriv_env_mono]);

/// Environment monotonicity of `HasType`.
pub law has_type_env_mono(env1: VEnv, env2: VEnv, uvars: Nat, ctx: Seq<VExpr>, e: VExpr, ty: VExpr)
    requires env1.le(env2) && HasType(env1, uvars, ctx, e, ty)
    ensures HasType(env2, uvars, ctx, e, ty)
    by crush([HasType, is_def_eq_env_mono]);
