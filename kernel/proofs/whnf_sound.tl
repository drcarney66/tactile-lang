//! Soundness proofs for weak-head normal form (`whnf_core` & `whnf`) reduction rules
//! (`kernel/proofs/whnf_sound.tl`).
//!
//! Proves that every reduction rule executed by `kernel/tc.tl::{whnf_core, whnf}` —
//! beta, delta constant unfolding, zeta (`LetE`) & `MData` erasure, recursor `iota`,
//! `Quot.lift` computation, structure projection, `BigNat`-accelerated `Nat` arithmetic
//! (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.shiftRight`), head/spine congruence, type
//! conversion, arbitrary multi-step reduction chains, and closed-term cache monotonicity —
//! is sound with respect to declarative `crate::spec::typing::IsDefEq`.
//!
//! 100% ghost-only: zero executable items, zero new `open` exec functions, and zero upward crate edges.

use crate::bignat::BigNat;
use crate::proofs::bignat_sound::{
    bignat_add_sound, bignat_denote, bignat_limbs, bignat_mul_sound, bignat_shr_gt_65536_sound,
    bignat_shr_sound, bignat_sub_sound, bignat_wf, limbs_add, limbs_denote, limbs_mul, limbs_shr,
    limbs_sub, nat_lt_of_le_ne, nat_pos_of_ne_zero, pow2,
};
use crate::spec::env::{
    VDefEq, VDefVal, VEnv, VRecRule, eq_app, quot_lift_defeq, quot_lift_name, quot_lift_tele,
    quot_mk_app, quot_mk_name, quot_rel,
};
use crate::spec::expr::{VExpr, apps, foralls, inst_var, lams, lift_n_zero, lift_var};
use crate::spec::level::{VLevel, VName, level_params, levels_inst, levels_wf, seq_level_get_or};
use crate::spec::typing::{
    HasType, IsDefEq, IsDefEqDeriv, is_def_eq_deriv_valid, is_def_eq_env_mono,
};
use lang::ghost_num::{Nat, Prop};
use lang::int::u8;
use lang::seq::Seq;
use tactics_api::attrs::simp;

// ---- Section 1: Core `IsDefEq` / `HasType` Structural Algebra Laws ----------------------------------

/// Rewrites the expressions and type of `IsDefEq` along propositional equalities.
pub law is_def_eq_rew(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    a1: VExpr,
    b1: VExpr,
    t1: VExpr,
    a2: VExpr,
    b2: VExpr,
    t2: VExpr,
)
    requires IsDefEq(env, uvars, ctx, a1, b1, t1)
    requires a1 == a2
    requires b1 == b2
    requires t1 == t2
    ensures IsDefEq(env, uvars, ctx, a2, b2, t2)
    by crush;

/// Rewrites only the type component of `IsDefEq`.
law is_def_eq_rew_ty(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    a: VExpr,
    b: VExpr,
    t1: VExpr,
    t2: VExpr,
)
    requires IsDefEq(env, uvars, ctx, a, b, t1)
    requires t1 == t2
    ensures IsDefEq(env, uvars, ctx, a, b, t2)
    by crush;

/// Rewrites only the RHS and type components of `IsDefEq`.
law is_def_eq_rew_rhs_ty(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    a: VExpr,
    b1: VExpr,
    t1: VExpr,
    b2: VExpr,
    t2: VExpr,
)
    requires IsDefEq(env, uvars, ctx, a, b1, t1)
    requires b1 == b2
    requires t1 == t2
    ensures IsDefEq(env, uvars, ctx, a, b2, t2)
    by crush;

/// Packs a concrete valid derivation tree into the existential `IsDefEq` judgment.
pub law is_def_eq_of_deriv(
    d: IsDefEqDeriv,
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    e1: VExpr,
    e2: VExpr,
    ty: VExpr,
)
    requires is_def_eq_deriv_valid(d, env, uvars, ctx, e1, e2, ty)
    ensures IsDefEq(env, uvars, ctx, e1, e2, ty)
    by crush([IsDefEq]);

law is_def_eq_symm_of_deriv(
    d: IsDefEqDeriv,
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    a: VExpr,
    b: VExpr,
    ty: VExpr,
)
    requires is_def_eq_deriv_valid(d, env, uvars, ctx, a, b, ty)
    ensures IsDefEq(env, uvars, ctx, b, a, ty)
{
    let d2: IsDefEqDeriv = IsDefEqDeriv::Symm(a, b, d);
    assert(is_def_eq_deriv_valid(d2, env, uvars, ctx, b, a, ty)) by {
        by crush([is_def_eq_deriv_valid])
    };
    is_def_eq_of_deriv(d2, env, uvars, ctx, b, a, ty);
    by crush
}

/// Symmetry of `IsDefEq` (via `IsDefEqDeriv::Symm`).
pub law is_def_eq_symm(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    a: VExpr,
    b: VExpr,
    ty: VExpr,
)
    requires IsDefEq(env, uvars, ctx, a, b, ty)
    ensures IsDefEq(env, uvars, ctx, b, a, ty)
    by crush([IsDefEq, is_def_eq_symm_of_deriv]);

law is_def_eq_trans_of_deriv2(
    d1: IsDefEqDeriv,
    d2: IsDefEqDeriv,
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    a: VExpr,
    b: VExpr,
    c: VExpr,
    ty: VExpr,
)
    requires is_def_eq_deriv_valid(d1, env, uvars, ctx, a, b, ty)
        && is_def_eq_deriv_valid(d2, env, uvars, ctx, b, c, ty)
    ensures IsDefEq(env, uvars, ctx, a, c, ty)
{
    let dt: IsDefEqDeriv = IsDefEqDeriv::Trans(a, b, c, d1, d2);
    assert(is_def_eq_deriv_valid(dt, env, uvars, ctx, a, c, ty)) by {
        by crush([is_def_eq_deriv_valid])
    };
    is_def_eq_of_deriv(dt, env, uvars, ctx, a, c, ty);
    by crush
}

law is_def_eq_trans_of_deriv1(
    d1: IsDefEqDeriv,
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    a: VExpr,
    b: VExpr,
    c: VExpr,
    ty: VExpr,
)
    requires is_def_eq_deriv_valid(d1, env, uvars, ctx, a, b, ty)
        && IsDefEq(env, uvars, ctx, b, c, ty)
    ensures IsDefEq(env, uvars, ctx, a, c, ty)
    by crush([IsDefEq, is_def_eq_trans_of_deriv2]);

/// Transitivity of `IsDefEq` (via `IsDefEqDeriv::Trans`).
pub law is_def_eq_trans(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    a: VExpr,
    b: VExpr,
    c: VExpr,
    ty: VExpr,
)
    requires IsDefEq(env, uvars, ctx, a, b, ty) && IsDefEq(env, uvars, ctx, b, c, ty)
    ensures IsDefEq(env, uvars, ctx, a, c, ty)
    by crush([IsDefEq, is_def_eq_trans_of_deriv1]);

/// Left-hand side typing extracted from `IsDefEq` (via `Symm` + `Trans`).
pub law has_type_of_is_def_eq_lhs(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    a: VExpr,
    b: VExpr,
    ty: VExpr,
)
    requires IsDefEq(env, uvars, ctx, a, b, ty)
    ensures HasType(env, uvars, ctx, a, ty)
{
    is_def_eq_symm(env, uvars, ctx, a, b, ty);
    is_def_eq_trans(env, uvars, ctx, a, b, a, ty);
    by crush([HasType])
}

/// Right-hand side typing extracted from `IsDefEq` (via `Symm` + `Trans`).
pub law has_type_of_is_def_eq_rhs(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    a: VExpr,
    b: VExpr,
    ty: VExpr,
)
    requires IsDefEq(env, uvars, ctx, a, b, ty)
    ensures HasType(env, uvars, ctx, b, ty)
{
    is_def_eq_symm(env, uvars, ctx, a, b, ty);
    is_def_eq_trans(env, uvars, ctx, b, a, b, ty);
    by crush([HasType])
}

law is_def_eq_conv_of_deriv2(
    dt: IsDefEqDeriv,
    de: IsDefEqDeriv,
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    e1: VExpr,
    e2: VExpr,
    ty1: VExpr,
    ty2: VExpr,
    u: VLevel,
)
    requires is_def_eq_deriv_valid(dt, env, uvars, ctx, ty1, ty2, VExpr::Sort(u))
        && is_def_eq_deriv_valid(de, env, uvars, ctx, e1, e2, ty1)
    ensures IsDefEq(env, uvars, ctx, e1, e2, ty2)
{
    let dc: IsDefEqDeriv = IsDefEqDeriv::Conv(ty1, ty2, u, dt, de);
    assert(is_def_eq_deriv_valid(dc, env, uvars, ctx, e1, e2, ty2)) by {
        by crush([is_def_eq_deriv_valid])
    };
    is_def_eq_of_deriv(dc, env, uvars, ctx, e1, e2, ty2);
    by crush
}

law is_def_eq_conv_of_deriv1(
    dt: IsDefEqDeriv,
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    e1: VExpr,
    e2: VExpr,
    ty1: VExpr,
    ty2: VExpr,
    u: VLevel,
)
    requires is_def_eq_deriv_valid(dt, env, uvars, ctx, ty1, ty2, VExpr::Sort(u))
        && IsDefEq(env, uvars, ctx, e1, e2, ty1)
    ensures IsDefEq(env, uvars, ctx, e1, e2, ty2)
    by crush([IsDefEq, is_def_eq_conv_of_deriv2]);

/// Type conversion for `IsDefEq` (via `IsDefEqDeriv::Conv`).
pub law is_def_eq_conv(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    e1: VExpr,
    e2: VExpr,
    ty1: VExpr,
    ty2: VExpr,
    u: VLevel,
)
    requires IsDefEq(env, uvars, ctx, ty1, ty2, VExpr::Sort(u))
        && IsDefEq(env, uvars, ctx, e1, e2, ty1)
    ensures IsDefEq(env, uvars, ctx, e1, e2, ty2)
    by crush([IsDefEq, is_def_eq_conv_of_deriv1]);

/// Type conversion for `HasType`.
pub law has_type_conv(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    e: VExpr,
    ty1: VExpr,
    ty2: VExpr,
    u: VLevel,
)
    requires IsDefEq(env, uvars, ctx, ty1, ty2, VExpr::Sort(u))
        && HasType(env, uvars, ctx, e, ty1)
    ensures HasType(env, uvars, ctx, e, ty2)
    by crush([HasType, is_def_eq_conv]);

law is_def_eq_app_of_deriv2(
    df: IsDefEqDeriv,
    da: IsDefEqDeriv,
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    f1: VExpr,
    f2: VExpr,
    a1: VExpr,
    a2: VExpr,
    dom: VExpr,
    body: VExpr,
)
    requires is_def_eq_deriv_valid(df, env, uvars, ctx, f1, f2, VExpr::ForallE(dom, body))
        && is_def_eq_deriv_valid(da, env, uvars, ctx, a1, a2, dom)
    ensures IsDefEq(env, uvars, ctx, VExpr::App(f1, a1), VExpr::App(f2, a2), body.inst(a1))
{
    let dap: IsDefEqDeriv = IsDefEqDeriv::AppDF(f1, f2, a1, a2, dom, body, df, da);
    assert(is_def_eq_deriv_valid(
        dap, env, uvars, ctx,
        VExpr::App(f1, a1), VExpr::App(f2, a2), body.inst(a1),
    )) by {
        by crush([is_def_eq_deriv_valid])
    };
    is_def_eq_of_deriv(dap, env, uvars, ctx, VExpr::App(f1, a1), VExpr::App(f2, a2), body.inst(a1));
    by crush
}

law is_def_eq_app_of_deriv1(
    df: IsDefEqDeriv,
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    f1: VExpr,
    f2: VExpr,
    a1: VExpr,
    a2: VExpr,
    dom: VExpr,
    body: VExpr,
)
    requires is_def_eq_deriv_valid(df, env, uvars, ctx, f1, f2, VExpr::ForallE(dom, body))
        && IsDefEq(env, uvars, ctx, a1, a2, dom)
    ensures IsDefEq(env, uvars, ctx, VExpr::App(f1, a1), VExpr::App(f2, a2), body.inst(a1))
    by crush([IsDefEq, is_def_eq_app_of_deriv2]);

/// Full application congruence (via `IsDefEqDeriv::AppDF`).
pub law is_def_eq_app_congr(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    f1: VExpr,
    f2: VExpr,
    a1: VExpr,
    a2: VExpr,
    dom: VExpr,
    body: VExpr,
)
    requires IsDefEq(env, uvars, ctx, f1, f2, VExpr::ForallE(dom, body))
        && IsDefEq(env, uvars, ctx, a1, a2, dom)
    ensures IsDefEq(env, uvars, ctx, VExpr::App(f1, a1), VExpr::App(f2, a2), body.inst(a1))
    by crush([IsDefEq, is_def_eq_app_of_deriv1]);

/// Head reduction under a single application.
pub law is_def_eq_app_head(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    f1: VExpr,
    f2: VExpr,
    a: VExpr,
    dom: VExpr,
    body: VExpr,
)
    requires IsDefEq(env, uvars, ctx, f1, f2, VExpr::ForallE(dom, body))
        && HasType(env, uvars, ctx, a, dom)
    ensures IsDefEq(env, uvars, ctx, VExpr::App(f1, a), VExpr::App(f2, a), body.inst(a))
    by crush([HasType, is_def_eq_app_congr]);

// ---- Spine Application Congruence (`apps(f, args)`) -------------------------------------------------

/// Empty spine application is the head itself.
#[simp]
pub law apps_empty(f: VExpr)
    ensures apps(f, Seq::empty()) == f
    by crush([apps, Seq::fold]);

/// Consing one argument onto `apps` associates into the head application.
#[simp]
pub law apps_cons(f: VExpr, a: VExpr, rest: Seq<VExpr>)
    ensures apps(f, Seq::cons(a, rest)) == apps(VExpr::App(f, a), rest)
    by crush([apps, Seq::fold]);

/// Pushing one trailing argument onto `apps` wraps an outer `VExpr::App`.
pub law apps_push(f: VExpr, args: Seq<VExpr>, a: VExpr)
    ensures apps(f, args.push(a)) == VExpr::App(apps(f, args), a)
    decreases args.len()
{
    if args.len() == 0 {
        assert(args == Seq::empty());
        assert(args.push(a) == Seq::cons(a, Seq::empty()));
        apps_empty(f);
        apps_cons(f, a, Seq::empty());
        apps_empty(VExpr::App(f, a));
        by crush
    } else {
        let hd: VExpr = args.index_at(0);
        let tl: Seq<VExpr> = args.subrange(1, args.len());
        assert(args == Seq::cons(hd, tl));
        assert(args.push(a) == Seq::cons(hd, tl.push(a)));
        apps_cons(f, hd, tl);
        apps_cons(f, hd, tl.push(a));
        apps_push(VExpr::App(f, hd), tl, a);
        by crush
    }
}

/// Inductive witness typing a spine of arguments applied to a head of type `head_ty`,
/// producing result type `out_ty` (with optional dependent type conversions along the spine).
pub ghost enum AppSpine {
    Nil(VExpr),
    Cons(VExpr, Seq<VExpr>, VExpr, VExpr, AppSpine),
    Conv(VExpr, VExpr, VLevel, AppSpine),
}

/// Checks that `spine` validly types `args` applied to a head of type `head_ty` yielding `out_ty`.
pub open(pub) ghost fn app_spine_valid(
    spine: AppSpine,
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    head_ty: VExpr,
    args: Seq<VExpr>,
    out_ty: VExpr,
) -> Prop {
    match spine {
        AppSpine::Nil(ty) => args == Seq::empty() && head_ty == ty && out_ty == ty,
        AppSpine::Cons(a, rest, dom, body, sub) =>
            args == Seq::cons(a, rest)
                && head_ty == VExpr::ForallE(dom, body)
                && HasType(env, uvars, ctx, a, dom)
                && app_spine_valid(sub, env, uvars, ctx, body.inst(a), rest, out_ty),
        AppSpine::Conv(ty1, ty2, u, sub) =>
            head_ty == ty1
                && IsDefEq(env, uvars, ctx, ty1, ty2, VExpr::Sort(u))
                && app_spine_valid(sub, env, uvars, ctx, ty2, args, out_ty),
    }
}

/// Existential spine-typing judgment for arbitrary-length argument telescopes.
pub open(pub) ghost fn AppSpineValid(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    head_ty: VExpr,
    args: Seq<VExpr>,
    out_ty: VExpr,
) -> Prop {
    exists spine: AppSpine { app_spine_valid(spine, env, uvars, ctx, head_ty, args, out_ty) }
}

law is_def_eq_spine_congr_ind(
    spine: AppSpine,
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    f1: VExpr,
    f2: VExpr,
    head_ty: VExpr,
    args: Seq<VExpr>,
    out_ty: VExpr,
)
    requires IsDefEq(env, uvars, ctx, f1, f2, head_ty)
        && app_spine_valid(spine, env, uvars, ctx, head_ty, args, out_ty)
    ensures IsDefEq(env, uvars, ctx, apps(f1, args), apps(f2, args), out_ty)
{
    match spine {
        AppSpine::Nil(ty) => {
            assert(args == Seq::empty() && head_ty == ty && out_ty == ty) by {
                by crush([app_spine_valid])
            };
            apps_empty(f1);
            apps_empty(f2);
            is_def_eq_rew(env, uvars, ctx, f1, f2, head_ty, apps(f1, args), apps(f2, args), out_ty);
            by crush
        }
        AppSpine::Cons(a, rest, dom, body, sub) => {
            assert(args == Seq::cons(a, rest)) by { by crush([app_spine_valid]) };
            assert(head_ty == VExpr::ForallE(dom, body)) by { by crush([app_spine_valid]) };
            assert(HasType(env, uvars, ctx, a, dom)) by { by crush([app_spine_valid]) };
            assert(app_spine_valid(sub, env, uvars, ctx, body.inst(a), rest, out_ty)) by {
                by crush([app_spine_valid])
            };
            is_def_eq_rew(env, uvars, ctx, f1, f2, head_ty, f1, f2, VExpr::ForallE(dom, body));
            is_def_eq_app_head(env, uvars, ctx, f1, f2, a, dom, body);
            is_def_eq_spine_congr_ind(
                sub, env, uvars, ctx,
                VExpr::App(f1, a), VExpr::App(f2, a),
                body.inst(a), rest, out_ty,
            );
            apps_cons(f1, a, rest);
            apps_cons(f2, a, rest);
            assert(apps(VExpr::App(f1, a), rest) == apps(f1, args));
            assert(apps(VExpr::App(f2, a), rest) == apps(f2, args));
            is_def_eq_rew(
                env, uvars, ctx,
                apps(VExpr::App(f1, a), rest), apps(VExpr::App(f2, a), rest), out_ty,
                apps(f1, args), apps(f2, args), out_ty,
            );
            by crush
        }
        AppSpine::Conv(ty1, ty2, u, sub) => {
            assert(head_ty == ty1) by { by crush([app_spine_valid]) };
            assert(IsDefEq(env, uvars, ctx, ty1, ty2, VExpr::Sort(u))) by { by crush([app_spine_valid]) };
            assert(app_spine_valid(sub, env, uvars, ctx, ty2, args, out_ty)) by {
                by crush([app_spine_valid])
            };
            is_def_eq_rew(env, uvars, ctx, f1, f2, head_ty, f1, f2, ty1);
            is_def_eq_conv(env, uvars, ctx, f1, f2, ty1, ty2, u);
            is_def_eq_spine_congr_ind(sub, env, uvars, ctx, f1, f2, ty2, args, out_ty);
            by crush
        }
    }
}

/// Spine-head congruence: reducing the head of an arbitrary-length typed application spine
/// `apps(f1, args)` to `apps(f2, args)` preserves `IsDefEq`.
pub law is_def_eq_spine_congr(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    f1: VExpr,
    f2: VExpr,
    head_ty: VExpr,
    args: Seq<VExpr>,
    out_ty: VExpr,
)
    requires IsDefEq(env, uvars, ctx, f1, f2, head_ty)
        && AppSpineValid(env, uvars, ctx, head_ty, args, out_ty)
    ensures IsDefEq(env, uvars, ctx, apps(f1, args), apps(f2, args), out_ty)
    by crush([AppSpineValid, is_def_eq_spine_congr_ind]);

// ---- Section 2: Individual `whnf` Reduction Rules Soundness -----------------------------------------

// ---- 2a. Beta Reduction (`whnf_beta_sound`, `whnf_beta_preserves_type`, `whnf_beta_app_sound`) ------

law whnf_beta_of_deriv2(
    db: IsDefEqDeriv,
    da: IsDefEqDeriv,
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    dom: VExpr,
    body: VExpr,
    cod: VExpr,
    arg: VExpr,
)
    requires is_def_eq_deriv_valid(db, env, uvars, Seq::cons(dom, ctx), body, body, cod)
        && is_def_eq_deriv_valid(da, env, uvars, ctx, arg, arg, dom)
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::App(VExpr::Lam(dom, body), arg),
        body.inst(arg),
        cod.inst(arg),
    )
{
    let dbeta: IsDefEqDeriv = IsDefEqDeriv::Beta(dom, body, cod, arg, db, da);
    assert(is_def_eq_deriv_valid(
        dbeta, env, uvars, ctx,
        VExpr::App(VExpr::Lam(dom, body), arg), body.inst(arg), cod.inst(arg),
    )) by {
        by crush([is_def_eq_deriv_valid])
    };
    is_def_eq_of_deriv(
        dbeta, env, uvars, ctx,
        VExpr::App(VExpr::Lam(dom, body), arg), body.inst(arg), cod.inst(arg),
    );
    by crush
}

law whnf_beta_of_deriv1(
    db: IsDefEqDeriv,
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    dom: VExpr,
    body: VExpr,
    cod: VExpr,
    arg: VExpr,
)
    requires is_def_eq_deriv_valid(db, env, uvars, Seq::cons(dom, ctx), body, body, cod)
        && HasType(env, uvars, ctx, arg, dom)
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::App(VExpr::Lam(dom, body), arg),
        body.inst(arg),
        cod.inst(arg),
    )
    by crush([HasType, IsDefEq, whnf_beta_of_deriv2]);

/// Soundness of single-step beta reduction (via `IsDefEqDeriv::Beta`).
pub law whnf_beta_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    dom: VExpr,
    body: VExpr,
    cod: VExpr,
    arg: VExpr,
)
    requires HasType(env, uvars, Seq::cons(dom, ctx), body, cod)
        && HasType(env, uvars, ctx, arg, dom)
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::App(VExpr::Lam(dom, body), arg),
        body.inst(arg),
        cod.inst(arg),
    )
    by crush([HasType, IsDefEq, whnf_beta_of_deriv1]);

/// Beta reduction preserves typing of the reduced term.
pub law whnf_beta_preserves_type(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    dom: VExpr,
    body: VExpr,
    cod: VExpr,
    arg: VExpr,
)
    requires HasType(env, uvars, Seq::cons(dom, ctx), body, cod)
        && HasType(env, uvars, ctx, arg, dom)
    ensures HasType(env, uvars, ctx, body.inst(arg), cod.inst(arg))
{
    whnf_beta_sound(env, uvars, ctx, dom, body, cod, arg);
    has_type_of_is_def_eq_rhs(
        env, uvars, ctx,
        VExpr::App(VExpr::Lam(dom, body), arg),
        body.inst(arg),
        cod.inst(arg),
    );
    by crush
}

/// Beta-reducing the head of an application `App(App(Lam(dom, body), arg), extra)` via `Beta` + `AppDF`.
pub law whnf_beta_app_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    dom: VExpr,
    body: VExpr,
    cod: VExpr,
    arg: VExpr,
    extra: VExpr,
    edom: VExpr,
    ecod: VExpr,
)
    requires HasType(env, uvars, Seq::cons(dom, ctx), body, cod)
        && HasType(env, uvars, ctx, arg, dom)
        && cod.inst(arg) == VExpr::ForallE(edom, ecod)
        && HasType(env, uvars, ctx, extra, edom)
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::App(VExpr::App(VExpr::Lam(dom, body), arg), extra),
        VExpr::App(body.inst(arg), extra),
        ecod.inst(extra),
    )
{
    whnf_beta_sound(env, uvars, ctx, dom, body, cod, arg);
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::App(VExpr::Lam(dom, body), arg), body.inst(arg), cod.inst(arg),
        VExpr::App(VExpr::Lam(dom, body), arg), body.inst(arg), VExpr::ForallE(edom, ecod),
    );
    is_def_eq_app_head(
        env, uvars, ctx,
        VExpr::App(VExpr::Lam(dom, body), arg),
        body.inst(arg),
        extra, edom, ecod,
    );
    by crush
}

/// Beta-reducing the head of an arbitrary-length application spine.
pub law whnf_beta_spine_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    dom: VExpr,
    body: VExpr,
    cod: VExpr,
    arg: VExpr,
    trailing: Seq<VExpr>,
    out_ty: VExpr,
)
    requires HasType(env, uvars, Seq::cons(dom, ctx), body, cod)
        && HasType(env, uvars, ctx, arg, dom)
        && AppSpineValid(env, uvars, ctx, cod.inst(arg), trailing, out_ty)
    ensures IsDefEq(
        env, uvars, ctx,
        apps(VExpr::App(VExpr::Lam(dom, body), arg), trailing),
        apps(body.inst(arg), trailing),
        out_ty,
    )
{
    whnf_beta_sound(env, uvars, ctx, dom, body, cod, arg);
    is_def_eq_spine_congr(
        env, uvars, ctx,
        VExpr::App(VExpr::Lam(dom, body), arg),
        body.inst(arg),
        cod.inst(arg), trailing, out_ty,
    );
    by crush
}

// ---- 2b. Delta Constant Unfolding (`whnf_delta_sound`, `whnf_delta_preserves_type`, `whnf_delta_app_sound`)

/// Constructive extensionality for `Seq<VLevel>` by induction on length.
pub law seq_level_ext(a: Seq<VLevel>, b: Seq<VLevel>)
    requires a.len() == b.len() && forall i: Nat { i < a.len() ==> a.index_at(i) == b.index_at(i) }
    ensures a == b
    decreases a.len()
{
    if a.len() == 0 {
        if b.len() == 0 {
            by crush
        } else {
            by crush
        }
    } else {
        if b.len() == 0 {
            by crush
        } else {
            let ta: Seq<VLevel> = a.subrange(1, a.len());
            let tb: Seq<VLevel> = b.subrange(1, b.len());
            assert(a.index_at(0) == b.index_at(0));
            assert(forall j: Nat { j < ta.len() ==> ta.index_at(j) == tb.index_at(j) }) by {
                forall j: Nat {
                    if j < ta.len() {
                        assert(j + 1 < a.len());
                        assert(ta.index_at(j) == a.index_at(j + 1));
                        assert(tb.index_at(j) == b.index_at(j + 1));
                        by crush
                    } else {
                        by crush
                    }
                }
            };
            seq_level_ext(ta, tb);
            by crush
        }
    }
}

/// Instantiating the identity universe parameter list `[Param(0), ..., Param(n-1)]` by `ls`
/// (with `ls.len() == n`) recovers `ls` identically.
#[simp]
pub law levels_inst_level_params(ls: Seq<VLevel>)
    ensures levels_inst(level_params(ls.len()), ls) == ls
{
    let ps: Seq<VLevel> = level_params(ls.len());
    let out: Seq<VLevel> = levels_inst(ps, ls);
    assert(out.len() == ls.len());
    assert(forall i: Nat { i < out.len() ==> out.index_at(i) == ls.index_at(i) }) by {
        forall i: Nat {
            if i < out.len() {
                assert(i < ps.len());
                assert(ps.index_at(i) == VLevel::Param(i));
                assert(out.index_at(i) == ps.index_at(i).inst(ls));
                assert(VLevel::Param(i).inst(ls) == seq_level_get_or(ls, i));
                assert(seq_level_get_or(ls, i) == ls.index_at(i));
                by crush
            } else {
                by crush
            }
        }
    };
    seq_level_ext(out, ls);
    by crush
}

law is_def_eq_extra_deriv(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    df: VDefEq,
    ls: Seq<VLevel>,
)
    requires env.defeqs.contains(df) && levels_wf(ls, uvars) && ls.len() == df.uvars
    ensures is_def_eq_deriv_valid(
        IsDefEqDeriv::Extra(df, ls),
        env, uvars, ctx,
        df.lhs.inst_l(ls), df.rhs.inst_l(ls), df.ty.inst_l(ls),
    )
    by crush([is_def_eq_deriv_valid]);

/// Instantiating any environment definitional equation `df ∈ env.defeqs` at well-formed levels `ls`.
pub law is_def_eq_extra(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    df: VDefEq,
    ls: Seq<VLevel>,
)
    requires env.defeqs.contains(df) && levels_wf(ls, uvars) && ls.len() == df.uvars
    ensures IsDefEq(env, uvars, ctx, df.lhs.inst_l(ls), df.rhs.inst_l(ls), df.ty.inst_l(ls))
{
    is_def_eq_extra_deriv(env, uvars, ctx, df, ls);
    is_def_eq_of_deriv(
        IsDefEqDeriv::Extra(df, ls),
        env, uvars, ctx,
        df.lhs.inst_l(ls), df.rhs.inst_l(ls), df.ty.inst_l(ls),
    );
    by crush
}

/// Soundness of delta constant unfolding (`tc.tl::try_unfold_defn`).
pub law whnf_delta_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    dv: VDefVal,
    ls: Seq<VLevel>,
)
    requires env.defeqs.contains(dv.to_defeq()) && levels_wf(ls, uvars) && ls.len() == dv.uvars
    ensures IsDefEq(env, uvars, ctx, VExpr::Const(dv.name, ls), dv.value.inst_l(ls), dv.ty.inst_l(ls))
{
    let df: VDefEq = dv.to_defeq();
    is_def_eq_extra(env, uvars, ctx, df, ls);
    levels_inst_level_params(ls);
    assert(df.lhs.inst_l(ls) == VExpr::Const(dv.name, levels_inst(level_params(dv.uvars), ls))) by {
        by crush([VDefVal::to_defeq, VExpr::inst_l])
    };
    assert(level_params(dv.uvars) == level_params(ls.len()));
    assert(levels_inst(level_params(dv.uvars), ls) == levels_inst(level_params(ls.len()), ls));
    assert(levels_inst(level_params(dv.uvars), ls) == ls);
    assert(VExpr::Const(dv.name, levels_inst(level_params(dv.uvars), ls)) == VExpr::Const(dv.name, ls));
    assert(df.lhs.inst_l(ls) == VExpr::Const(dv.name, ls));
    assert(df.rhs.inst_l(ls) == dv.value.inst_l(ls)) by { by crush([VDefVal::to_defeq]) };
    assert(df.ty.inst_l(ls) == dv.ty.inst_l(ls)) by { by crush([VDefVal::to_defeq]) };
    is_def_eq_rew(
        env, uvars, ctx,
        df.lhs.inst_l(ls), df.rhs.inst_l(ls), df.ty.inst_l(ls),
        VExpr::Const(dv.name, ls), dv.value.inst_l(ls), dv.ty.inst_l(ls),
    );
    by crush
}

/// Delta unfolding preserves typing of the unfolded definition body.
pub law whnf_delta_preserves_type(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    dv: VDefVal,
    ls: Seq<VLevel>,
)
    requires env.defeqs.contains(dv.to_defeq()) && levels_wf(ls, uvars) && ls.len() == dv.uvars
    ensures HasType(env, uvars, ctx, dv.value.inst_l(ls), dv.ty.inst_l(ls))
{
    whnf_delta_sound(env, uvars, ctx, dv, ls);
    has_type_of_is_def_eq_rhs(
        env, uvars, ctx,
        VExpr::Const(dv.name, ls),
        dv.value.inst_l(ls),
        dv.ty.inst_l(ls),
    );
    by crush
}

/// Delta unfolding at the head of an application.
pub law whnf_delta_app_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    dv: VDefVal,
    ls: Seq<VLevel>,
    arg: VExpr,
    dom: VExpr,
    body: VExpr,
)
    requires env.defeqs.contains(dv.to_defeq())
        && levels_wf(ls, uvars)
        && ls.len() == dv.uvars
        && dv.ty.inst_l(ls) == VExpr::ForallE(dom, body)
        && HasType(env, uvars, ctx, arg, dom)
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::App(VExpr::Const(dv.name, ls), arg),
        VExpr::App(dv.value.inst_l(ls), arg),
        body.inst(arg),
    )
{
    whnf_delta_sound(env, uvars, ctx, dv, ls);
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::Const(dv.name, ls), dv.value.inst_l(ls), dv.ty.inst_l(ls),
        VExpr::Const(dv.name, ls), dv.value.inst_l(ls), VExpr::ForallE(dom, body),
    );
    is_def_eq_app_head(
        env, uvars, ctx,
        VExpr::Const(dv.name, ls),
        dv.value.inst_l(ls),
        arg, dom, body,
    );
    by crush
}

/// Delta unfolding at the head of an arbitrary-length application spine (`tc.tl::whnf` loop).
pub law whnf_delta_spine_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    dv: VDefVal,
    ls: Seq<VLevel>,
    args: Seq<VExpr>,
    out_ty: VExpr,
)
    requires env.defeqs.contains(dv.to_defeq())
        && levels_wf(ls, uvars)
        && ls.len() == dv.uvars
        && AppSpineValid(env, uvars, ctx, dv.ty.inst_l(ls), args, out_ty)
    ensures IsDefEq(
        env, uvars, ctx,
        apps(VExpr::Const(dv.name, ls), args),
        apps(dv.value.inst_l(ls), args),
        out_ty,
    )
{
    whnf_delta_sound(env, uvars, ctx, dv, ls);
    is_def_eq_spine_congr(
        env, uvars, ctx,
        VExpr::Const(dv.name, ls),
        dv.value.inst_l(ls),
        dv.ty.inst_l(ls), args, out_ty,
    );
    by crush
}

// ---- 2c. Zeta (`LetE`) & `MData` Reduction (`whnf_mdata_sound`, `whnf_zeta_sound`) ------------------

/// `MData` erasure in `VExpr`: metadata wrappers denote identically to their inner expression.
pub open(pub) ghost fn strip_mdata_vexpr(e: VExpr) -> VExpr { e }

/// Zeta unfolding denotation of `LetE(_, _, val, body, _)` in `VExpr`: `body.inst(val)`.
pub open(pub) ghost fn zeta_unfold(val: VExpr, body: VExpr) -> VExpr { body.inst(val) }

/// Explicit redex encoding of `LetE(_, dom, val, body, _)` as `(fun x: dom => body) val`.
pub open(pub) ghost fn let_as_redex(dom: VExpr, val: VExpr, body: VExpr) -> VExpr {
    VExpr::App(VExpr::Lam(dom, body), val)
}

/// Soundness of `MData` erasure: stripping metadata preserves `IsDefEq` reflexively.
pub law whnf_mdata_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    e: VExpr,
    ty: VExpr,
)
    requires HasType(env, uvars, ctx, e, ty)
    ensures IsDefEq(env, uvars, ctx, e, strip_mdata_vexpr(e), ty)
    by crush([HasType, strip_mdata_vexpr]);

/// Soundness of zeta (`LetE`) denotation: `LetE(_, _, val, body, _)` denotes identically to `body.inst(val)`.
pub law whnf_zeta_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    val: VExpr,
    body: VExpr,
    ty: VExpr,
)
    requires HasType(env, uvars, ctx, zeta_unfold(val, body), ty)
    ensures IsDefEq(env, uvars, ctx, zeta_unfold(val, body), body.inst(val), ty)
    by crush([HasType, zeta_unfold]);

/// Soundness of zeta-unfolding an explicit `LetE` redex `(fun x: dom => body) val ≡ body.inst(val)`.
pub law whnf_zeta_redex_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    dom: VExpr,
    val: VExpr,
    body: VExpr,
    cod: VExpr,
)
    requires HasType(env, uvars, Seq::cons(dom, ctx), body, cod)
        && HasType(env, uvars, ctx, val, dom)
    ensures IsDefEq(env, uvars, ctx, let_as_redex(dom, val, body), zeta_unfold(val, body), cod.inst(val))
{
    whnf_beta_sound(env, uvars, ctx, dom, body, cod, val);
    by crush([let_as_redex, zeta_unfold])
}

// ---- 2d. Recursor `iota` Reduction (`whnf_iota_sound`, `whnf_iota_app_sound`) -----------------------

/// Soundness of recursor `iota` reduction (`tc.tl::reduce_recursor`) via `IsDefEqDeriv::Extra`.
pub law whnf_iota_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    rule: VRecRule,
    rec_uvars: Nat,
    ls: Seq<VLevel>,
)
    requires env.defeqs.contains(rule.to_defeq(rec_uvars))
        && levels_wf(ls, uvars)
        && ls.len() == rec_uvars
    ensures IsDefEq(env, uvars, ctx, rule.eq_lhs.inst_l(ls), rule.eq_rhs.inst_l(ls), rule.eq_ty.inst_l(ls))
{
    let df: VDefEq = rule.to_defeq(rec_uvars);
    is_def_eq_extra(env, uvars, ctx, df, ls);
    assert(df.lhs.inst_l(ls) == rule.eq_lhs.inst_l(ls)) by { by crush([VRecRule::to_defeq]) };
    assert(df.rhs.inst_l(ls) == rule.eq_rhs.inst_l(ls)) by { by crush([VRecRule::to_defeq]) };
    assert(df.ty.inst_l(ls) == rule.eq_ty.inst_l(ls)) by { by crush([VRecRule::to_defeq]) };
    is_def_eq_rew(
        env, uvars, ctx,
        df.lhs.inst_l(ls), df.rhs.inst_l(ls), df.ty.inst_l(ls),
        rule.eq_lhs.inst_l(ls), rule.eq_rhs.inst_l(ls), rule.eq_ty.inst_l(ls),
    );
    by crush
}

/// Recursor `iota` reduction preserves typing of the reduced RHS.
pub law whnf_iota_preserves_type(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    rule: VRecRule,
    rec_uvars: Nat,
    ls: Seq<VLevel>,
)
    requires env.defeqs.contains(rule.to_defeq(rec_uvars))
        && levels_wf(ls, uvars)
        && ls.len() == rec_uvars
    ensures HasType(env, uvars, ctx, rule.eq_rhs.inst_l(ls), rule.eq_ty.inst_l(ls))
{
    whnf_iota_sound(env, uvars, ctx, rule, rec_uvars, ls);
    has_type_of_is_def_eq_rhs(
        env, uvars, ctx,
        rule.eq_lhs.inst_l(ls),
        rule.eq_rhs.inst_l(ls),
        rule.eq_ty.inst_l(ls),
    );
    by crush
}

/// Recursor `iota` reduction with one trailing argument (`AppDF`).
pub law whnf_iota_app_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    rule: VRecRule,
    rec_uvars: Nat,
    ls: Seq<VLevel>,
    extra: VExpr,
    dom: VExpr,
    body: VExpr,
)
    requires env.defeqs.contains(rule.to_defeq(rec_uvars))
        && levels_wf(ls, uvars)
        && ls.len() == rec_uvars
        && rule.eq_ty.inst_l(ls) == VExpr::ForallE(dom, body)
        && HasType(env, uvars, ctx, extra, dom)
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::App(rule.eq_lhs.inst_l(ls), extra),
        VExpr::App(rule.eq_rhs.inst_l(ls), extra),
        body.inst(extra),
    )
{
    whnf_iota_sound(env, uvars, ctx, rule, rec_uvars, ls);
    is_def_eq_rew(
        env, uvars, ctx,
        rule.eq_lhs.inst_l(ls), rule.eq_rhs.inst_l(ls), rule.eq_ty.inst_l(ls),
        rule.eq_lhs.inst_l(ls), rule.eq_rhs.inst_l(ls), VExpr::ForallE(dom, body),
    );
    is_def_eq_app_head(
        env, uvars, ctx,
        rule.eq_lhs.inst_l(ls),
        rule.eq_rhs.inst_l(ls),
        extra, dom, body,
    );
    by crush
}

/// Recursor `iota` reduction with arbitrary trailing arguments
/// (matches `mk_app_range(..., major_idx + 1, args.len())` in `tc.tl::reduce_recursor`).
pub law whnf_iota_spine_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    rule: VRecRule,
    rec_uvars: Nat,
    ls: Seq<VLevel>,
    trailing: Seq<VExpr>,
    out_ty: VExpr,
)
    requires env.defeqs.contains(rule.to_defeq(rec_uvars))
        && levels_wf(ls, uvars)
        && ls.len() == rec_uvars
        && AppSpineValid(env, uvars, ctx, rule.eq_ty.inst_l(ls), trailing, out_ty)
    ensures IsDefEq(
        env, uvars, ctx,
        apps(rule.eq_lhs.inst_l(ls), trailing),
        apps(rule.eq_rhs.inst_l(ls), trailing),
        out_ty,
    )
{
    whnf_iota_sound(env, uvars, ctx, rule, rec_uvars, ls);
    is_def_eq_spine_congr(
        env, uvars, ctx,
        rule.eq_lhs.inst_l(ls),
        rule.eq_rhs.inst_l(ls),
        rule.eq_ty.inst_l(ls), trailing, out_ty,
    );
    by crush
}

// ---- 2e. `Quot.lift` Reduction (`whnf_quot_lift_sound`, `whnf_quot_lift_beta_sound`) ----------------

law inst_var_lt(x: Nat, arg: VExpr, k: Nat)
    requires x < k
    ensures inst_var(x, arg, k) == VExpr::BVar(x)
    by crush([inst_var]);

law inst_var_gt(x: Nat, arg: VExpr, k: Nat)
    requires k < x
    ensures inst_var(x, arg, k) == VExpr::BVar(x - 1)
{
    if x < k {
        by crush
    } else if x == k {
        by crush
    } else {
        by crush([inst_var])
    }
}

law lift_var_succ_inst_var(i: Nat, arg: VExpr, n: Nat, j: Nat, k: Nat)
    requires j <= k && k <= j + n
    ensures inst_var(lift_var(n + 1, i, j), arg, k) == VExpr::BVar(lift_var(n, i, j))
{
    if i < j {
        assert(i < k);
        inst_var_lt(i, arg, k);
        assert(lift_var(n + 1, i, j) == i) by { by crush([lift_var]) };
        assert(lift_var(n, i, j) == i) by { by crush([lift_var]) };
        assert(inst_var(lift_var(n + 1, i, j), arg, k) == inst_var(i, arg, k));
        by crush
    } else {
        assert(j <= i);
        assert(j + n <= i + n);
        assert(k <= i + n);
        assert(i + n == n + i);
        assert(k <= n + i);
        assert((n + 1) + i == (n + i) + 1);
        assert(k < (n + i) + 1);
        assert(k < (n + 1) + i);
        inst_var_gt((n + 1) + i, arg, k);
        assert(((n + i) + 1) - 1 == n + i);
        assert(((n + 1) + i) - 1 == n + i);
        assert(lift_var(n + 1, i, j) == (n + 1) + i) by { by crush([lift_var]) };
        assert(lift_var(n, i, j) == n + i) by { by crush([lift_var]) };
        assert(inst_var(lift_var(n + 1, i, j), arg, k) == inst_var((n + 1) + i, arg, k));
        assert(VExpr::BVar(((n + 1) + i) - 1) == VExpr::BVar(n + i));
        by crush
    }
}

/// De Bruijn cancellation law: substituting into a gap opened by `lift_n(n + 1, j)` yields `lift_n(n, j)`.
pub law lift_n_succ_inst_at(e: VExpr, arg: VExpr, n: Nat, j: Nat, k: Nat)
    requires j <= k && k <= j + n
    ensures e.lift_n(n + 1, j).inst_at(arg, k) == e.lift_n(n, j)
{
    match e {
        VExpr::BVar(i) => {
            lift_var_succ_inst_var(i, arg, n, j, k);
            by crush([VExpr::lift_n, VExpr::inst_at])
        }
        VExpr::Sort(_) | VExpr::Const(_, _) => by crush([VExpr::lift_n, VExpr::inst_at]),
        VExpr::App(f, a) => {
            lift_n_succ_inst_at(f, arg, n, j, k);
            lift_n_succ_inst_at(a, arg, n, j, k);
            by crush([VExpr::lift_n, VExpr::inst_at])
        }
        VExpr::Lam(ty, body) | VExpr::ForallE(ty, body) => {
            lift_n_succ_inst_at(ty, arg, n, j, k);
            assert(j + 1 <= k + 1);
            assert((j + 1) + n == (j + n) + 1);
            assert(k + 1 <= (j + n) + 1);
            assert(k + 1 <= (j + 1) + n);
            lift_n_succ_inst_at(body, arg, n, j + 1, k + 1);
            by crush([VExpr::lift_n, VExpr::inst_at])
        }
    }
}

/// Six-argument application `f a0 a1 a2 a3 a4 a5`.
pub open(pub) ghost fn app6(
    f: VExpr,
    a0: VExpr,
    a1: VExpr,
    a2: VExpr,
    a3: VExpr,
    a4: VExpr,
    a5: VExpr,
) -> VExpr {
    VExpr::App(VExpr::App(VExpr::App(VExpr::App(VExpr::App(VExpr::App(f, a0), a1), a2), a3), a4), a5)
}

/// Six-binder lambda abstraction `fun _ : d0 => ... => fun _ : d5 => body`.
pub open(pub) ghost fn lam6(
    d0: VExpr,
    d1: VExpr,
    d2: VExpr,
    d3: VExpr,
    d4: VExpr,
    d5: VExpr,
    body: VExpr,
) -> VExpr {
    VExpr::Lam(d0, VExpr::Lam(d1, VExpr::Lam(d2, VExpr::Lam(d3, VExpr::Lam(d4, VExpr::Lam(d5, body))))))
}

/// Six-binder dependent product `forall _ : d0, ... -> forall _ : d5, cod`.
pub open(pub) ghost fn forall6(
    d0: VExpr,
    d1: VExpr,
    d2: VExpr,
    d3: VExpr,
    d4: VExpr,
    d5: VExpr,
    cod: VExpr,
) -> VExpr {
    VExpr::ForallE(d0, VExpr::ForallE(d1, VExpr::ForallE(d2, VExpr::ForallE(d3, VExpr::ForallE(d4, VExpr::ForallE(d5, cod))))))
}

/// Six-argument sequential outer-to-inner instantiation matching 6 sequential beta steps.
pub open(pub) ghost fn inst6(
    e: VExpr,
    a0: VExpr,
    a1: VExpr,
    a2: VExpr,
    a3: VExpr,
    a4: VExpr,
    a5: VExpr,
) -> VExpr {
    e.inst_at(a0, 5).inst_at(a1, 4).inst_at(a2, 3).inst_at(a3, 2).inst_at(a4, 1).inst_at(a5, 0)
}

/// Pointwise argument typing telescope for a 6-binder product `forall6(d0..d5, _)`.
pub open(pub) ghost fn beta6_args_typed(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    d0: VExpr,
    d1: VExpr,
    d2: VExpr,
    d3: VExpr,
    d4: VExpr,
    d5: VExpr,
    a0: VExpr,
    a1: VExpr,
    a2: VExpr,
    a3: VExpr,
    a4: VExpr,
    a5: VExpr,
) -> Prop {
    ((HasType(env, uvars, ctx, a0, d0)
        && HasType(env, uvars, ctx, a1, d1.inst_at(a0, 0)))
        && HasType(env, uvars, ctx, a2, d2.inst_at(a0, 1).inst_at(a1, 0)))
        && ((HasType(env, uvars, ctx, a3, d3.inst_at(a0, 2).inst_at(a1, 1).inst_at(a2, 0))
            && HasType(env, uvars, ctx, a4, d4.inst_at(a0, 3).inst_at(a1, 2).inst_at(a2, 1).inst_at(a3, 0)))
            && HasType(env, uvars, ctx, a5, d5.inst_at(a0, 4).inst_at(a1, 3).inst_at(a2, 2).inst_at(a3, 1).inst_at(a4, 0)))
}

/// Intermediate lambda-body typing obligations for 6 sequential `Beta` steps.
pub open(pub) ghost fn beta6_bodies_typed(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    d0: VExpr,
    d1: VExpr,
    d2: VExpr,
    d3: VExpr,
    d4: VExpr,
    d5: VExpr,
    body: VExpr,
    cod: VExpr,
    a0: VExpr,
    a1: VExpr,
    a2: VExpr,
    a3: VExpr,
    a4: VExpr,
    a5: VExpr,
) -> Prop {
    let d1_0: VExpr = d1.inst_at(a0, 0);
    let d2_0: VExpr = d2.inst_at(a0, 1);
    let d3_0: VExpr = d3.inst_at(a0, 2);
    let d4_0: VExpr = d4.inst_at(a0, 3);
    let d5_0: VExpr = d5.inst_at(a0, 4);
    let b_0: VExpr = body.inst_at(a0, 5);
    let c_0: VExpr = cod.inst_at(a0, 5);
    let d2_1: VExpr = d2_0.inst_at(a1, 0);
    let d3_1: VExpr = d3_0.inst_at(a1, 1);
    let d4_1: VExpr = d4_0.inst_at(a1, 2);
    let d5_1: VExpr = d5_0.inst_at(a1, 3);
    let b_1: VExpr = b_0.inst_at(a1, 4);
    let c_1: VExpr = c_0.inst_at(a1, 4);
    let d3_2: VExpr = d3_1.inst_at(a2, 0);
    let d4_2: VExpr = d4_1.inst_at(a2, 1);
    let d5_2: VExpr = d5_1.inst_at(a2, 2);
    let b_2: VExpr = b_1.inst_at(a2, 3);
    let c_2: VExpr = c_1.inst_at(a2, 3);
    let d4_3: VExpr = d4_2.inst_at(a3, 0);
    let d5_3: VExpr = d5_2.inst_at(a3, 1);
    let b_3: VExpr = b_2.inst_at(a3, 2);
    let c_3: VExpr = c_2.inst_at(a3, 2);
    let d5_4: VExpr = d5_3.inst_at(a4, 0);
    let b_4: VExpr = b_3.inst_at(a4, 1);
    let c_4: VExpr = c_3.inst_at(a4, 1);
    ((HasType(
        env, uvars, Seq::cons(d0, ctx),
        VExpr::Lam(d1, VExpr::Lam(d2, VExpr::Lam(d3, VExpr::Lam(d4, VExpr::Lam(d5, body))))),
        VExpr::ForallE(d1, VExpr::ForallE(d2, VExpr::ForallE(d3, VExpr::ForallE(d4, VExpr::ForallE(d5, cod))))),
    ) && HasType(
        env, uvars, Seq::cons(d1_0, ctx),
        VExpr::Lam(d2_0, VExpr::Lam(d3_0, VExpr::Lam(d4_0, VExpr::Lam(d5_0, b_0)))),
        VExpr::ForallE(d2_0, VExpr::ForallE(d3_0, VExpr::ForallE(d4_0, VExpr::ForallE(d5_0, c_0)))),
    )) && HasType(
        env, uvars, Seq::cons(d2_1, ctx),
        VExpr::Lam(d3_1, VExpr::Lam(d4_1, VExpr::Lam(d5_1, b_1))),
        VExpr::ForallE(d3_1, VExpr::ForallE(d4_1, VExpr::ForallE(d5_1, c_1))),
    )) && ((HasType(
        env, uvars, Seq::cons(d3_2, ctx),
        VExpr::Lam(d4_2, VExpr::Lam(d5_2, b_2)),
        VExpr::ForallE(d4_2, VExpr::ForallE(d5_2, c_2)),
    ) && HasType(
        env, uvars, Seq::cons(d4_3, ctx),
        VExpr::Lam(d5_3, b_3),
        VExpr::ForallE(d5_3, c_3),
    )) && HasType(
        env, uvars, Seq::cons(d5_4, ctx),
        b_4,
        c_4,
    ))
}

/// Two-argument head congruence via 2 applications of `AppDF`.
law app2_head_congr(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    f1: VExpr,
    f2: VExpr,
    d0: VExpr,
    d1: VExpr,
    cod: VExpr,
    a0: VExpr,
    a1: VExpr,
)
    requires IsDefEq(env, uvars, ctx, f1, f2, VExpr::ForallE(d0, VExpr::ForallE(d1, cod)))
    requires HasType(env, uvars, ctx, a0, d0)
    requires HasType(env, uvars, ctx, a1, d1.inst_at(a0, 0))
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::App(VExpr::App(f1, a0), a1),
        VExpr::App(VExpr::App(f2, a0), a1),
        cod.inst_at(a0, 1).inst_at(a1, 0),
    )
{
    let t1: VExpr = VExpr::ForallE(d1, cod);
    is_def_eq_app_head(env, uvars, ctx, f1, f2, a0, d0, t1);
    assert(t1.inst(a0) == VExpr::ForallE(d1.inst_at(a0, 0), cod.inst_at(a0, 1))) by {
        by crush([VExpr::inst, VExpr::inst_at])
    };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::App(f1, a0), VExpr::App(f2, a0), t1.inst(a0),
        VExpr::App(f1, a0), VExpr::App(f2, a0), VExpr::ForallE(d1.inst_at(a0, 0), cod.inst_at(a0, 1)),
    );
    is_def_eq_app_head(
        env, uvars, ctx,
        VExpr::App(f1, a0), VExpr::App(f2, a0),
        a1, d1.inst_at(a0, 0), cod.inst_at(a0, 1),
    );
    assert(cod.inst_at(a0, 1).inst(a1) == cod.inst_at(a0, 1).inst_at(a1, 0)) by {
        by crush([VExpr::inst])
    };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::App(VExpr::App(f1, a0), a1), VExpr::App(VExpr::App(f2, a0), a1), cod.inst_at(a0, 1).inst(a1),
        VExpr::App(VExpr::App(f1, a0), a1), VExpr::App(VExpr::App(f2, a0), a1), cod.inst_at(a0, 1).inst_at(a1, 0),
    );
    by crush
}

/// Three-argument head congruence via `AppDF` + `app2_head_congr`.
law app3_head_congr(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    f1: VExpr,
    f2: VExpr,
    d0: VExpr,
    d1: VExpr,
    d2: VExpr,
    cod: VExpr,
    a0: VExpr,
    a1: VExpr,
    a2: VExpr,
)
    requires IsDefEq(env, uvars, ctx, f1, f2, VExpr::ForallE(d0, VExpr::ForallE(d1, VExpr::ForallE(d2, cod))))
    requires HasType(env, uvars, ctx, a0, d0)
    requires HasType(env, uvars, ctx, a1, d1.inst_at(a0, 0))
    requires HasType(env, uvars, ctx, a2, d2.inst_at(a0, 1).inst_at(a1, 0))
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::App(VExpr::App(VExpr::App(f1, a0), a1), a2),
        VExpr::App(VExpr::App(VExpr::App(f2, a0), a1), a2),
        cod.inst_at(a0, 2).inst_at(a1, 1).inst_at(a2, 0),
    )
{
    let t1: VExpr = VExpr::ForallE(d1, VExpr::ForallE(d2, cod));
    is_def_eq_app_head(env, uvars, ctx, f1, f2, a0, d0, t1);
    assert(t1.inst(a0) == VExpr::ForallE(d1.inst_at(a0, 0), VExpr::ForallE(d2.inst_at(a0, 1), cod.inst_at(a0, 2)))) by {
        by crush([VExpr::inst, VExpr::inst_at])
    };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::App(f1, a0), VExpr::App(f2, a0), t1.inst(a0),
        VExpr::App(f1, a0), VExpr::App(f2, a0),
        VExpr::ForallE(d1.inst_at(a0, 0), VExpr::ForallE(d2.inst_at(a0, 1), cod.inst_at(a0, 2))),
    );
    app2_head_congr(
        env, uvars, ctx,
        VExpr::App(f1, a0), VExpr::App(f2, a0),
        d1.inst_at(a0, 0), d2.inst_at(a0, 1), cod.inst_at(a0, 2),
        a1, a2,
    );
    by crush
}

/// Four-argument head congruence via `AppDF` + `app3_head_congr`.
law app4_head_congr(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    f1: VExpr,
    f2: VExpr,
    d0: VExpr,
    d1: VExpr,
    d2: VExpr,
    d3: VExpr,
    cod: VExpr,
    a0: VExpr,
    a1: VExpr,
    a2: VExpr,
    a3: VExpr,
)
    requires IsDefEq(
            env, uvars, ctx, f1, f2,
            VExpr::ForallE(d0, VExpr::ForallE(d1, VExpr::ForallE(d2, VExpr::ForallE(d3, cod)))),
        )
    requires HasType(env, uvars, ctx, a0, d0)
    requires HasType(env, uvars, ctx, a1, d1.inst_at(a0, 0))
    requires HasType(env, uvars, ctx, a2, d2.inst_at(a0, 1).inst_at(a1, 0))
    requires HasType(env, uvars, ctx, a3, d3.inst_at(a0, 2).inst_at(a1, 1).inst_at(a2, 0))
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::App(VExpr::App(VExpr::App(VExpr::App(f1, a0), a1), a2), a3),
        VExpr::App(VExpr::App(VExpr::App(VExpr::App(f2, a0), a1), a2), a3),
        cod.inst_at(a0, 3).inst_at(a1, 2).inst_at(a2, 1).inst_at(a3, 0),
    )
{
    let t1: VExpr = VExpr::ForallE(d1, VExpr::ForallE(d2, VExpr::ForallE(d3, cod)));
    is_def_eq_app_head(env, uvars, ctx, f1, f2, a0, d0, t1);
    assert(t1.inst(a0) == VExpr::ForallE(
        d1.inst_at(a0, 0),
        VExpr::ForallE(d2.inst_at(a0, 1), VExpr::ForallE(d3.inst_at(a0, 2), cod.inst_at(a0, 3))),
    )) by {
        by crush([VExpr::inst, VExpr::inst_at])
    };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::App(f1, a0), VExpr::App(f2, a0), t1.inst(a0),
        VExpr::App(f1, a0), VExpr::App(f2, a0),
        VExpr::ForallE(
            d1.inst_at(a0, 0),
            VExpr::ForallE(d2.inst_at(a0, 1), VExpr::ForallE(d3.inst_at(a0, 2), cod.inst_at(a0, 3))),
        ),
    );
    app3_head_congr(
        env, uvars, ctx,
        VExpr::App(f1, a0), VExpr::App(f2, a0),
        d1.inst_at(a0, 0), d2.inst_at(a0, 1), d3.inst_at(a0, 2), cod.inst_at(a0, 3),
        a1, a2, a3,
    );
    by crush
}

/// Five-argument head congruence via `AppDF` + `app4_head_congr`.
law app5_head_congr(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    f1: VExpr,
    f2: VExpr,
    d0: VExpr,
    d1: VExpr,
    d2: VExpr,
    d3: VExpr,
    d4: VExpr,
    cod: VExpr,
    a0: VExpr,
    a1: VExpr,
    a2: VExpr,
    a3: VExpr,
    a4: VExpr,
)
    requires IsDefEq(
            env, uvars, ctx, f1, f2,
            VExpr::ForallE(d0, VExpr::ForallE(d1, VExpr::ForallE(d2, VExpr::ForallE(d3, VExpr::ForallE(d4, cod))))),
        )
    requires HasType(env, uvars, ctx, a0, d0)
    requires HasType(env, uvars, ctx, a1, d1.inst_at(a0, 0))
    requires HasType(env, uvars, ctx, a2, d2.inst_at(a0, 1).inst_at(a1, 0))
    requires HasType(env, uvars, ctx, a3, d3.inst_at(a0, 2).inst_at(a1, 1).inst_at(a2, 0))
    requires HasType(env, uvars, ctx, a4, d4.inst_at(a0, 3).inst_at(a1, 2).inst_at(a2, 1).inst_at(a3, 0))
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::App(VExpr::App(VExpr::App(VExpr::App(VExpr::App(f1, a0), a1), a2), a3), a4),
        VExpr::App(VExpr::App(VExpr::App(VExpr::App(VExpr::App(f2, a0), a1), a2), a3), a4),
        cod.inst_at(a0, 4).inst_at(a1, 3).inst_at(a2, 2).inst_at(a3, 1).inst_at(a4, 0),
    )
{
    let t1: VExpr = VExpr::ForallE(d1, VExpr::ForallE(d2, VExpr::ForallE(d3, VExpr::ForallE(d4, cod))));
    is_def_eq_app_head(env, uvars, ctx, f1, f2, a0, d0, t1);
    assert(t1.inst(a0) == VExpr::ForallE(
        d1.inst_at(a0, 0),
        VExpr::ForallE(
            d2.inst_at(a0, 1),
            VExpr::ForallE(d3.inst_at(a0, 2), VExpr::ForallE(d4.inst_at(a0, 3), cod.inst_at(a0, 4))),
        ),
    )) by {
        by crush([VExpr::inst, VExpr::inst_at])
    };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::App(f1, a0), VExpr::App(f2, a0), t1.inst(a0),
        VExpr::App(f1, a0), VExpr::App(f2, a0),
        VExpr::ForallE(
            d1.inst_at(a0, 0),
            VExpr::ForallE(
                d2.inst_at(a0, 1),
                VExpr::ForallE(d3.inst_at(a0, 2), VExpr::ForallE(d4.inst_at(a0, 3), cod.inst_at(a0, 4))),
            ),
        ),
    );
    app4_head_congr(
        env, uvars, ctx,
        VExpr::App(f1, a0), VExpr::App(f2, a0),
        d1.inst_at(a0, 0), d2.inst_at(a0, 1), d3.inst_at(a0, 2), d4.inst_at(a0, 3), cod.inst_at(a0, 4),
        a1, a2, a3, a4,
    );
    by crush
}

/// Six-argument head congruence via 6 applications of `AppDF`.
pub law app6_head_congr(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    f1: VExpr,
    f2: VExpr,
    d0: VExpr,
    d1: VExpr,
    d2: VExpr,
    d3: VExpr,
    d4: VExpr,
    d5: VExpr,
    cod: VExpr,
    a0: VExpr,
    a1: VExpr,
    a2: VExpr,
    a3: VExpr,
    a4: VExpr,
    a5: VExpr,
)
    requires IsDefEq(env, uvars, ctx, f1, f2, forall6(d0, d1, d2, d3, d4, d5, cod))
    requires beta6_args_typed(env, uvars, ctx, d0, d1, d2, d3, d4, d5, a0, a1, a2, a3, a4, a5)
    ensures IsDefEq(
        env, uvars, ctx,
        app6(f1, a0, a1, a2, a3, a4, a5),
        app6(f2, a0, a1, a2, a3, a4, a5),
        inst6(cod, a0, a1, a2, a3, a4, a5),
    )
{
    let t1: VExpr = VExpr::ForallE(d1, VExpr::ForallE(d2, VExpr::ForallE(d3, VExpr::ForallE(d4, VExpr::ForallE(d5, cod)))));
    assert(forall6(d0, d1, d2, d3, d4, d5, cod) == VExpr::ForallE(d0, t1)) by { by crush([forall6]) };
    is_def_eq_rew(env, uvars, ctx, f1, f2, forall6(d0, d1, d2, d3, d4, d5, cod), f1, f2, VExpr::ForallE(d0, t1));
    is_def_eq_app_head(env, uvars, ctx, f1, f2, a0, d0, t1);
    assert(t1.inst(a0) == VExpr::ForallE(
        d1.inst_at(a0, 0),
        VExpr::ForallE(
            d2.inst_at(a0, 1),
            VExpr::ForallE(
                d3.inst_at(a0, 2),
                VExpr::ForallE(d4.inst_at(a0, 3), VExpr::ForallE(d5.inst_at(a0, 4), cod.inst_at(a0, 5))),
            ),
        ),
    )) by {
        by crush([VExpr::inst, VExpr::inst_at])
    };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::App(f1, a0), VExpr::App(f2, a0), t1.inst(a0),
        VExpr::App(f1, a0), VExpr::App(f2, a0),
        VExpr::ForallE(
            d1.inst_at(a0, 0),
            VExpr::ForallE(
                d2.inst_at(a0, 1),
                VExpr::ForallE(
                    d3.inst_at(a0, 2),
                    VExpr::ForallE(d4.inst_at(a0, 3), VExpr::ForallE(d5.inst_at(a0, 4), cod.inst_at(a0, 5))),
                ),
            ),
        ),
    );
    app5_head_congr(
        env, uvars, ctx,
        VExpr::App(f1, a0), VExpr::App(f2, a0),
        d1.inst_at(a0, 0), d2.inst_at(a0, 1), d3.inst_at(a0, 2), d4.inst_at(a0, 3), d5.inst_at(a0, 4), cod.inst_at(a0, 5),
        a1, a2, a3, a4, a5,
    );
    by crush([app6, inst6])
}

/// Two-step beta reduction: `App(App(Lam(d0, Lam(d1, body)), a0), a1) ≡ body[a0/1][a1/0]`.
law beta2_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    d0: VExpr,
    d1: VExpr,
    body: VExpr,
    cod: VExpr,
    a0: VExpr,
    a1: VExpr,
)
    requires HasType(env, uvars, ctx, a0, d0)
    requires HasType(env, uvars, ctx, a1, d1.inst_at(a0, 0))
    requires HasType(env, uvars, Seq::cons(d0, ctx), VExpr::Lam(d1, body), VExpr::ForallE(d1, cod))
    requires HasType(env, uvars, Seq::cons(d1.inst_at(a0, 0), ctx), body.inst_at(a0, 1), cod.inst_at(a0, 1))
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::App(VExpr::App(VExpr::Lam(d0, VExpr::Lam(d1, body)), a0), a1),
        body.inst_at(a0, 1).inst_at(a1, 0),
        cod.inst_at(a0, 1).inst_at(a1, 0),
    )
{
    let b1: VExpr = VExpr::Lam(d1, body);
    let c1: VExpr = VExpr::ForallE(d1, cod);
    let d1_0: VExpr = d1.inst_at(a0, 0);
    let b_0: VExpr = body.inst_at(a0, 1);
    let c_0: VExpr = cod.inst_at(a0, 1);
    whnf_beta_sound(env, uvars, ctx, d0, b1, c1, a0);
    assert(b1.inst(a0) == VExpr::Lam(d1_0, b_0)) by { by crush([VExpr::inst, VExpr::inst_at]) };
    assert(c1.inst(a0) == VExpr::ForallE(d1_0, c_0)) by { by crush([VExpr::inst, VExpr::inst_at]) };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::App(VExpr::Lam(d0, b1), a0), b1.inst(a0), c1.inst(a0),
        VExpr::App(VExpr::Lam(d0, b1), a0), VExpr::Lam(d1_0, b_0), VExpr::ForallE(d1_0, c_0),
    );
    is_def_eq_app_head(
        env, uvars, ctx,
        VExpr::App(VExpr::Lam(d0, b1), a0), VExpr::Lam(d1_0, b_0),
        a1, d1_0, c_0,
    );
    whnf_beta_sound(env, uvars, ctx, d1_0, b_0, c_0, a1);
    is_def_eq_trans(
        env, uvars, ctx,
        VExpr::App(VExpr::App(VExpr::Lam(d0, b1), a0), a1),
        VExpr::App(VExpr::Lam(d1_0, b_0), a1),
        b_0.inst(a1),
        c_0.inst(a1),
    );
    assert(b_0.inst(a1) == body.inst_at(a0, 1).inst_at(a1, 0)) by { by crush([VExpr::inst]) };
    assert(c_0.inst(a1) == cod.inst_at(a0, 1).inst_at(a1, 0)) by { by crush([VExpr::inst]) };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::App(VExpr::App(VExpr::Lam(d0, b1), a0), a1), b_0.inst(a1), c_0.inst(a1),
        VExpr::App(VExpr::App(VExpr::Lam(d0, b1), a0), a1),
        body.inst_at(a0, 1).inst_at(a1, 0),
        cod.inst_at(a0, 1).inst_at(a1, 0),
    );
    by crush
}

/// Three-step beta reduction via `whnf_beta_sound` + `app2_head_congr` + `beta2_sound` + `Trans`.
law beta3_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    d0: VExpr,
    d1: VExpr,
    d2: VExpr,
    body: VExpr,
    cod: VExpr,
    a0: VExpr,
    a1: VExpr,
    a2: VExpr,
)
    requires HasType(env, uvars, ctx, a0, d0)
    requires HasType(env, uvars, ctx, a1, d1.inst_at(a0, 0))
    requires HasType(env, uvars, ctx, a2, d2.inst_at(a0, 1).inst_at(a1, 0))
    requires HasType(env, uvars, Seq::cons(d0, ctx), VExpr::Lam(d1, VExpr::Lam(d2, body)), VExpr::ForallE(d1, VExpr::ForallE(d2, cod)))
    requires HasType(env, uvars, Seq::cons(d1.inst_at(a0, 0), ctx), VExpr::Lam(d2.inst_at(a0, 1), body.inst_at(a0, 2)), VExpr::ForallE(d2.inst_at(a0, 1), cod.inst_at(a0, 2)))
    requires HasType(env, uvars, Seq::cons(d2.inst_at(a0, 1).inst_at(a1, 0), ctx), body.inst_at(a0, 2).inst_at(a1, 1), cod.inst_at(a0, 2).inst_at(a1, 1))
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::App(VExpr::App(VExpr::App(VExpr::Lam(d0, VExpr::Lam(d1, VExpr::Lam(d2, body))), a0), a1), a2),
        body.inst_at(a0, 2).inst_at(a1, 1).inst_at(a2, 0),
        cod.inst_at(a0, 2).inst_at(a1, 1).inst_at(a2, 0),
    )
{
    let b1: VExpr = VExpr::Lam(d1, VExpr::Lam(d2, body));
    let c1: VExpr = VExpr::ForallE(d1, VExpr::ForallE(d2, cod));
    let d1_0: VExpr = d1.inst_at(a0, 0);
    let d2_0: VExpr = d2.inst_at(a0, 1);
    let b_0: VExpr = body.inst_at(a0, 2);
    let c_0: VExpr = cod.inst_at(a0, 2);
    whnf_beta_sound(env, uvars, ctx, d0, b1, c1, a0);
    assert(b1.inst(a0) == VExpr::Lam(d1_0, VExpr::Lam(d2_0, b_0))) by { by crush([VExpr::inst, VExpr::inst_at]) };
    assert(c1.inst(a0) == VExpr::ForallE(d1_0, VExpr::ForallE(d2_0, c_0))) by { by crush([VExpr::inst, VExpr::inst_at]) };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::App(VExpr::Lam(d0, b1), a0), b1.inst(a0), c1.inst(a0),
        VExpr::App(VExpr::Lam(d0, b1), a0),
        VExpr::Lam(d1_0, VExpr::Lam(d2_0, b_0)),
        VExpr::ForallE(d1_0, VExpr::ForallE(d2_0, c_0)),
    );
    app2_head_congr(
        env, uvars, ctx,
        VExpr::App(VExpr::Lam(d0, b1), a0),
        VExpr::Lam(d1_0, VExpr::Lam(d2_0, b_0)),
        d1_0, d2_0, c_0, a1, a2,
    );
    beta2_sound(env, uvars, ctx, d1_0, d2_0, b_0, c_0, a1, a2);
    is_def_eq_trans(
        env, uvars, ctx,
        VExpr::App(VExpr::App(VExpr::App(VExpr::Lam(d0, b1), a0), a1), a2),
        VExpr::App(VExpr::App(VExpr::Lam(d1_0, VExpr::Lam(d2_0, b_0)), a1), a2),
        b_0.inst_at(a1, 1).inst_at(a2, 0),
        c_0.inst_at(a1, 1).inst_at(a2, 0),
    );
    by crush
}

/// Four-step beta reduction via `whnf_beta_sound` + `app3_head_congr` + `beta3_sound` + `Trans`.
law beta4_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    d0: VExpr,
    d1: VExpr,
    d2: VExpr,
    d3: VExpr,
    body: VExpr,
    cod: VExpr,
    a0: VExpr,
    a1: VExpr,
    a2: VExpr,
    a3: VExpr,
)
    requires HasType(env, uvars, ctx, a0, d0)
    requires HasType(env, uvars, ctx, a1, d1.inst_at(a0, 0))
    requires HasType(env, uvars, ctx, a2, d2.inst_at(a0, 1).inst_at(a1, 0))
    requires HasType(env, uvars, ctx, a3, d3.inst_at(a0, 2).inst_at(a1, 1).inst_at(a2, 0))
    requires HasType(
            env, uvars, Seq::cons(d0, ctx),
            VExpr::Lam(d1, VExpr::Lam(d2, VExpr::Lam(d3, body))),
            VExpr::ForallE(d1, VExpr::ForallE(d2, VExpr::ForallE(d3, cod))),
        )
    requires HasType(
            env, uvars, Seq::cons(d1.inst_at(a0, 0), ctx),
            VExpr::Lam(d2.inst_at(a0, 1), VExpr::Lam(d3.inst_at(a0, 2), body.inst_at(a0, 3))),
            VExpr::ForallE(d2.inst_at(a0, 1), VExpr::ForallE(d3.inst_at(a0, 2), cod.inst_at(a0, 3))),
        )
    requires HasType(
            env, uvars, Seq::cons(d2.inst_at(a0, 1).inst_at(a1, 0), ctx),
            VExpr::Lam(d3.inst_at(a0, 2).inst_at(a1, 1), body.inst_at(a0, 3).inst_at(a1, 2)),
            VExpr::ForallE(d3.inst_at(a0, 2).inst_at(a1, 1), cod.inst_at(a0, 3).inst_at(a1, 2)),
        )
    requires HasType(
            env, uvars, Seq::cons(d3.inst_at(a0, 2).inst_at(a1, 1).inst_at(a2, 0), ctx),
            body.inst_at(a0, 3).inst_at(a1, 2).inst_at(a2, 1),
            cod.inst_at(a0, 3).inst_at(a1, 2).inst_at(a2, 1),
        )
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::App(VExpr::App(VExpr::App(VExpr::App(VExpr::Lam(d0, VExpr::Lam(d1, VExpr::Lam(d2, VExpr::Lam(d3, body)))), a0), a1), a2), a3),
        body.inst_at(a0, 3).inst_at(a1, 2).inst_at(a2, 1).inst_at(a3, 0),
        cod.inst_at(a0, 3).inst_at(a1, 2).inst_at(a2, 1).inst_at(a3, 0),
    )
{
    let b1: VExpr = VExpr::Lam(d1, VExpr::Lam(d2, VExpr::Lam(d3, body)));
    let c1: VExpr = VExpr::ForallE(d1, VExpr::ForallE(d2, VExpr::ForallE(d3, cod)));
    let d1_0: VExpr = d1.inst_at(a0, 0);
    let d2_0: VExpr = d2.inst_at(a0, 1);
    let d3_0: VExpr = d3.inst_at(a0, 2);
    let b_0: VExpr = body.inst_at(a0, 3);
    let c_0: VExpr = cod.inst_at(a0, 3);
    whnf_beta_sound(env, uvars, ctx, d0, b1, c1, a0);
    assert(b1.inst(a0) == VExpr::Lam(d1_0, VExpr::Lam(d2_0, VExpr::Lam(d3_0, b_0)))) by {
        by crush([VExpr::inst, VExpr::inst_at])
    };
    assert(c1.inst(a0) == VExpr::ForallE(d1_0, VExpr::ForallE(d2_0, VExpr::ForallE(d3_0, c_0)))) by {
        by crush([VExpr::inst, VExpr::inst_at])
    };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::App(VExpr::Lam(d0, b1), a0), b1.inst(a0), c1.inst(a0),
        VExpr::App(VExpr::Lam(d0, b1), a0),
        VExpr::Lam(d1_0, VExpr::Lam(d2_0, VExpr::Lam(d3_0, b_0))),
        VExpr::ForallE(d1_0, VExpr::ForallE(d2_0, VExpr::ForallE(d3_0, c_0))),
    );
    app3_head_congr(
        env, uvars, ctx,
        VExpr::App(VExpr::Lam(d0, b1), a0),
        VExpr::Lam(d1_0, VExpr::Lam(d2_0, VExpr::Lam(d3_0, b_0))),
        d1_0, d2_0, d3_0, c_0, a1, a2, a3,
    );
    beta3_sound(env, uvars, ctx, d1_0, d2_0, d3_0, b_0, c_0, a1, a2, a3);
    is_def_eq_trans(
        env, uvars, ctx,
        VExpr::App(VExpr::App(VExpr::App(VExpr::App(VExpr::Lam(d0, b1), a0), a1), a2), a3),
        VExpr::App(VExpr::App(VExpr::App(VExpr::Lam(d1_0, VExpr::Lam(d2_0, VExpr::Lam(d3_0, b_0))), a1), a2), a3),
        b_0.inst_at(a1, 2).inst_at(a2, 1).inst_at(a3, 0),
        c_0.inst_at(a1, 2).inst_at(a2, 1).inst_at(a3, 0),
    );
    by crush
}

/// Five-step beta reduction via `whnf_beta_sound` + `app4_head_congr` + `beta4_sound` + `Trans`.
law beta5_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    d0: VExpr,
    d1: VExpr,
    d2: VExpr,
    d3: VExpr,
    d4: VExpr,
    body: VExpr,
    cod: VExpr,
    a0: VExpr,
    a1: VExpr,
    a2: VExpr,
    a3: VExpr,
    a4: VExpr,
)
    requires HasType(env, uvars, ctx, a0, d0)
    requires HasType(env, uvars, ctx, a1, d1.inst_at(a0, 0))
    requires HasType(env, uvars, ctx, a2, d2.inst_at(a0, 1).inst_at(a1, 0))
    requires HasType(env, uvars, ctx, a3, d3.inst_at(a0, 2).inst_at(a1, 1).inst_at(a2, 0))
    requires HasType(env, uvars, ctx, a4, d4.inst_at(a0, 3).inst_at(a1, 2).inst_at(a2, 1).inst_at(a3, 0))
    requires HasType(
            env, uvars, Seq::cons(d0, ctx),
            VExpr::Lam(d1, VExpr::Lam(d2, VExpr::Lam(d3, VExpr::Lam(d4, body)))),
            VExpr::ForallE(d1, VExpr::ForallE(d2, VExpr::ForallE(d3, VExpr::ForallE(d4, cod)))),
        )
    requires HasType(
            env, uvars, Seq::cons(d1.inst_at(a0, 0), ctx),
            VExpr::Lam(d2.inst_at(a0, 1), VExpr::Lam(d3.inst_at(a0, 2), VExpr::Lam(d4.inst_at(a0, 3), body.inst_at(a0, 4)))),
            VExpr::ForallE(d2.inst_at(a0, 1), VExpr::ForallE(d3.inst_at(a0, 2), VExpr::ForallE(d4.inst_at(a0, 3), cod.inst_at(a0, 4)))),
        )
    requires HasType(
            env, uvars, Seq::cons(d2.inst_at(a0, 1).inst_at(a1, 0), ctx),
            VExpr::Lam(d3.inst_at(a0, 2).inst_at(a1, 1), VExpr::Lam(d4.inst_at(a0, 3).inst_at(a1, 2), body.inst_at(a0, 4).inst_at(a1, 3))),
            VExpr::ForallE(d3.inst_at(a0, 2).inst_at(a1, 1), VExpr::ForallE(d4.inst_at(a0, 3).inst_at(a1, 2), cod.inst_at(a0, 4).inst_at(a1, 3))),
        )
    requires HasType(
            env, uvars, Seq::cons(d3.inst_at(a0, 2).inst_at(a1, 1).inst_at(a2, 0), ctx),
            VExpr::Lam(d4.inst_at(a0, 3).inst_at(a1, 2).inst_at(a2, 1), body.inst_at(a0, 4).inst_at(a1, 3).inst_at(a2, 2)),
            VExpr::ForallE(d4.inst_at(a0, 3).inst_at(a1, 2).inst_at(a2, 1), cod.inst_at(a0, 4).inst_at(a1, 3).inst_at(a2, 2)),
        )
    requires HasType(
            env, uvars, Seq::cons(d4.inst_at(a0, 3).inst_at(a1, 2).inst_at(a2, 1).inst_at(a3, 0), ctx),
            body.inst_at(a0, 4).inst_at(a1, 3).inst_at(a2, 2).inst_at(a3, 1),
            cod.inst_at(a0, 4).inst_at(a1, 3).inst_at(a2, 2).inst_at(a3, 1),
        )
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::App(VExpr::App(VExpr::App(VExpr::App(VExpr::App(VExpr::Lam(d0, VExpr::Lam(d1, VExpr::Lam(d2, VExpr::Lam(d3, VExpr::Lam(d4, body))))), a0), a1), a2), a3), a4),
        body.inst_at(a0, 4).inst_at(a1, 3).inst_at(a2, 2).inst_at(a3, 1).inst_at(a4, 0),
        cod.inst_at(a0, 4).inst_at(a1, 3).inst_at(a2, 2).inst_at(a3, 1).inst_at(a4, 0),
    )
{
    let b1: VExpr = VExpr::Lam(d1, VExpr::Lam(d2, VExpr::Lam(d3, VExpr::Lam(d4, body))));
    let c1: VExpr = VExpr::ForallE(d1, VExpr::ForallE(d2, VExpr::ForallE(d3, VExpr::ForallE(d4, cod))));
    let d1_0: VExpr = d1.inst_at(a0, 0);
    let d2_0: VExpr = d2.inst_at(a0, 1);
    let d3_0: VExpr = d3.inst_at(a0, 2);
    let d4_0: VExpr = d4.inst_at(a0, 3);
    let b_0: VExpr = body.inst_at(a0, 4);
    let c_0: VExpr = cod.inst_at(a0, 4);
    whnf_beta_sound(env, uvars, ctx, d0, b1, c1, a0);
    assert(b1.inst(a0) == VExpr::Lam(d1_0, VExpr::Lam(d2_0, VExpr::Lam(d3_0, VExpr::Lam(d4_0, b_0))))) by {
        by crush([VExpr::inst, VExpr::inst_at])
    };
    assert(c1.inst(a0) == VExpr::ForallE(d1_0, VExpr::ForallE(d2_0, VExpr::ForallE(d3_0, VExpr::ForallE(d4_0, c_0))))) by {
        by crush([VExpr::inst, VExpr::inst_at])
    };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::App(VExpr::Lam(d0, b1), a0), b1.inst(a0), c1.inst(a0),
        VExpr::App(VExpr::Lam(d0, b1), a0),
        VExpr::Lam(d1_0, VExpr::Lam(d2_0, VExpr::Lam(d3_0, VExpr::Lam(d4_0, b_0)))),
        VExpr::ForallE(d1_0, VExpr::ForallE(d2_0, VExpr::ForallE(d3_0, VExpr::ForallE(d4_0, c_0)))),
    );
    app4_head_congr(
        env, uvars, ctx,
        VExpr::App(VExpr::Lam(d0, b1), a0),
        VExpr::Lam(d1_0, VExpr::Lam(d2_0, VExpr::Lam(d3_0, VExpr::Lam(d4_0, b_0)))),
        d1_0, d2_0, d3_0, d4_0, c_0, a1, a2, a3, a4,
    );
    beta4_sound(env, uvars, ctx, d1_0, d2_0, d3_0, d4_0, b_0, c_0, a1, a2, a3, a4);
    is_def_eq_trans(
        env, uvars, ctx,
        VExpr::App(VExpr::App(VExpr::App(VExpr::App(VExpr::App(VExpr::Lam(d0, b1), a0), a1), a2), a3), a4),
        VExpr::App(VExpr::App(VExpr::App(VExpr::App(VExpr::Lam(d1_0, VExpr::Lam(d2_0, VExpr::Lam(d3_0, VExpr::Lam(d4_0, b_0)))), a1), a2), a3), a4),
        b_0.inst_at(a1, 3).inst_at(a2, 2).inst_at(a3, 1).inst_at(a4, 0),
        c_0.inst_at(a1, 3).inst_at(a2, 2).inst_at(a3, 1).inst_at(a4, 0),
    );
    by crush
}

/// Six-step beta reduction: `app6(lam6(d0..d5, body), a0..a5) ≡ inst6(body, a0..a5) : inst6(cod, a0..a5)`.
pub law beta6_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    d0: VExpr,
    d1: VExpr,
    d2: VExpr,
    d3: VExpr,
    d4: VExpr,
    d5: VExpr,
    body: VExpr,
    cod: VExpr,
    a0: VExpr,
    a1: VExpr,
    a2: VExpr,
    a3: VExpr,
    a4: VExpr,
    a5: VExpr,
)
    requires beta6_args_typed(env, uvars, ctx, d0, d1, d2, d3, d4, d5, a0, a1, a2, a3, a4, a5)
    requires beta6_bodies_typed(env, uvars, ctx, d0, d1, d2, d3, d4, d5, body, cod, a0, a1, a2, a3, a4, a5)
    ensures IsDefEq(
        env, uvars, ctx,
        app6(lam6(d0, d1, d2, d3, d4, d5, body), a0, a1, a2, a3, a4, a5),
        inst6(body, a0, a1, a2, a3, a4, a5),
        inst6(cod, a0, a1, a2, a3, a4, a5),
    )
{
    let b1: VExpr = VExpr::Lam(d1, VExpr::Lam(d2, VExpr::Lam(d3, VExpr::Lam(d4, VExpr::Lam(d5, body)))));
    let c1: VExpr = VExpr::ForallE(d1, VExpr::ForallE(d2, VExpr::ForallE(d3, VExpr::ForallE(d4, VExpr::ForallE(d5, cod)))));
    let d1_0: VExpr = d1.inst_at(a0, 0);
    let d2_0: VExpr = d2.inst_at(a0, 1);
    let d3_0: VExpr = d3.inst_at(a0, 2);
    let d4_0: VExpr = d4.inst_at(a0, 3);
    let d5_0: VExpr = d5.inst_at(a0, 4);
    let b_0: VExpr = body.inst_at(a0, 5);
    let c_0: VExpr = cod.inst_at(a0, 5);
    let l_after: VExpr = VExpr::Lam(d1_0, VExpr::Lam(d2_0, VExpr::Lam(d3_0, VExpr::Lam(d4_0, VExpr::Lam(d5_0, b_0)))));
    let t_after: VExpr = VExpr::ForallE(d1_0, VExpr::ForallE(d2_0, VExpr::ForallE(d3_0, VExpr::ForallE(d4_0, VExpr::ForallE(d5_0, c_0)))));
    whnf_beta_sound(env, uvars, ctx, d0, b1, c1, a0);
    assert(b1.inst(a0) == l_after) by { by crush([VExpr::inst, VExpr::inst_at]) };
    assert(c1.inst(a0) == t_after) by { by crush([VExpr::inst, VExpr::inst_at]) };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::App(VExpr::Lam(d0, b1), a0), b1.inst(a0), c1.inst(a0),
        VExpr::App(VExpr::Lam(d0, b1), a0), l_after, t_after,
    );
    app5_head_congr(
        env, uvars, ctx,
        VExpr::App(VExpr::Lam(d0, b1), a0), l_after,
        d1_0, d2_0, d3_0, d4_0, d5_0, c_0,
        a1, a2, a3, a4, a5,
    );
    beta5_sound(env, uvars, ctx, d1_0, d2_0, d3_0, d4_0, d5_0, b_0, c_0, a1, a2, a3, a4, a5);
    is_def_eq_trans(
        env, uvars, ctx,
        VExpr::App(VExpr::App(VExpr::App(VExpr::App(VExpr::App(VExpr::App(VExpr::Lam(d0, b1), a0), a1), a2), a3), a4), a5),
        VExpr::App(VExpr::App(VExpr::App(VExpr::App(VExpr::App(l_after, a1), a2), a3), a4), a5),
        b_0.inst_at(a1, 4).inst_at(a2, 3).inst_at(a3, 2).inst_at(a4, 1).inst_at(a5, 0),
        c_0.inst_at(a1, 4).inst_at(a2, 3).inst_at(a3, 2).inst_at(a4, 1).inst_at(a5, 0),
    );
    by crush([app6, lam6, inst6])
}

law eq_trans_expr(a: VExpr, b: VExpr, c: VExpr)
    requires a == b
    requires b == c
    ensures a == c
    by crush;

law inst_at_congr_lhs(e1: VExpr, e2: VExpr, arg: VExpr, k: Nat)
    requires e1 == e2
    ensures e1.inst_at(arg, k) == e2.inst_at(arg, k)
    by crush;

law inst_at_bvar_eq(k: Nat, arg: VExpr)
    ensures VExpr::BVar(k).inst_at(arg, k) == arg.lift_n(k, 0)
{
    if k < k {
        by crush
    } else if k == k {
        by crush([VExpr::inst_at, inst_var])
    } else {
        by crush
    }
}

law inst_at_bvar_lt(i: Nat, arg: VExpr, k: Nat)
    requires i < k
    ensures VExpr::BVar(i).inst_at(arg, k) == VExpr::BVar(i)
{
    inst_var_lt(i, arg, k);
    by crush([VExpr::inst_at])
}

law lift_n_step_inst(a: VExpr, arg: VExpr, n: Nat)
    ensures a.lift_n(n + 1, 0).inst_at(arg, n) == a.lift_n(n, 0)
{
    lift_n_succ_inst_at(a, arg, n, 0, n);
    by crush
}

law inst_at_step_chain(e1: VExpr, e2: VExpr, e3: VExpr, arg: VExpr, k: Nat)
    requires e1 == e2
    requires e2.inst_at(arg, k) == e3
    ensures e1.inst_at(arg, k) == e3
{
    inst_at_congr_lhs(e1, e2, arg, k);
    eq_trans_expr(e1.inst_at(arg, k), e2.inst_at(arg, k), e3);
    by crush
}

law inst_at_lift1_zero(a: VExpr, arg: VExpr)
    ensures a.lift_n(1, 0).inst_at(arg, 0) == a
{
    lift_n_step_inst(a, arg, 0);
    lift_n_zero(a, 0);
    eq_trans_expr(a.lift_n(1, 0).inst_at(arg, 0), a.lift_n(0, 0), a);
    by crush
}

law app_congr(f1: VExpr, x1: VExpr, f2: VExpr, x2: VExpr)
    requires f1 == f2
    requires x1 == x2
    ensures VExpr::App(f1, x1) == VExpr::App(f2, x2)
    by crush;

law inst_at_app_step(f: VExpr, x: VExpr, g: VExpr, y: VExpr, arg: VExpr, k: Nat)
    requires f.inst_at(arg, k) == g
    requires x.inst_at(arg, k) == y
    ensures VExpr::App(f, x).inst_at(arg, k) == VExpr::App(g, y)
{
    app_congr(f.inst_at(arg, k), x.inst_at(arg, k), g, y);
    by crush([VExpr::inst_at])
}

law inst_at_app6_step(
    f: VExpr, x0: VExpr, x1: VExpr, x2: VExpr, x3: VExpr, x4: VExpr, x5: VExpr,
    y0: VExpr, y1: VExpr, y2: VExpr, y3: VExpr, y4: VExpr, y5: VExpr,
    g: VExpr, arg: VExpr, k: Nat,
)
    requires f.inst_at(arg, k) == g
    requires x0.inst_at(arg, k) == y0
    requires x1.inst_at(arg, k) == y1
    requires x2.inst_at(arg, k) == y2
    requires x3.inst_at(arg, k) == y3
    requires x4.inst_at(arg, k) == y4
    requires x5.inst_at(arg, k) == y5
    ensures app6(f, x0, x1, x2, x3, x4, x5).inst_at(arg, k) == app6(g, y0, y1, y2, y3, y4, y5)
{
    let a0: VExpr = VExpr::App(f, x0);
    let a1: VExpr = VExpr::App(a0, x1);
    let a2: VExpr = VExpr::App(a1, x2);
    let a3: VExpr = VExpr::App(a2, x3);
    let a4: VExpr = VExpr::App(a3, x4);
    let b0: VExpr = VExpr::App(g, y0);
    let b1: VExpr = VExpr::App(b0, y1);
    let b2: VExpr = VExpr::App(b1, y2);
    let b3: VExpr = VExpr::App(b2, y3);
    let b4: VExpr = VExpr::App(b3, y4);
    inst_at_app_step(f, x0, g, y0, arg, k);
    inst_at_app_step(a0, x1, b0, y1, arg, k);
    inst_at_app_step(a1, x2, b1, y2, arg, k);
    inst_at_app_step(a2, x3, b2, y3, arg, k);
    inst_at_app_step(a3, x4, b3, y4, arg, k);
    inst_at_app_step(a4, x5, b4, y5, arg, k);
    by crush([app6])
}

law inst_at_const(c: VName, us: Seq<VLevel>, arg: VExpr, k: Nat)
    ensures VExpr::Const(c, us).inst_at(arg, k) == VExpr::Const(c, us)
    by crush([VExpr::inst_at]);

law inst_at_quot_mk_step(
    u: VLevel, x0: VExpr, x1: VExpr, x2: VExpr,
    y0: VExpr, y1: VExpr, y2: VExpr,
    arg: VExpr, k: Nat,
)
    requires x0.inst_at(arg, k) == y0
    requires x1.inst_at(arg, k) == y1
    requires x2.inst_at(arg, k) == y2
    ensures quot_mk_app(u, x0, x1, x2).inst_at(arg, k) == quot_mk_app(u, y0, y1, y2)
{
    let c: VExpr = VExpr::Const(quot_mk_name(), Seq::singleton(u));
    inst_at_const(quot_mk_name(), Seq::singleton(u), arg, k);
    inst_at_app_step(c, x0, c, y0, arg, k);
    inst_at_app_step(VExpr::App(c, x0), x1, VExpr::App(c, y0), y1, arg, k);
    inst_at_app_step(VExpr::App(VExpr::App(c, x0), x1), x2, VExpr::App(VExpr::App(c, y0), y1), y2, arg, k);
    by crush([quot_mk_app])
}

law inst3_hi_chain(
    e0: VExpr, m5: VExpr, m4: VExpr, m3: VExpr,
    a0: VExpr, a1: VExpr, a2: VExpr,
)
    requires e0.inst_at(a0, 5) == m5
    requires m5.inst_at(a1, 4) == m4
    requires m4.inst_at(a2, 3) == m3
    ensures e0.inst_at(a0, 5).inst_at(a1, 4).inst_at(a2, 3) == m3
{
    inst_at_step_chain(e0.inst_at(a0, 5), m5, m4, a1, 4);
    inst_at_step_chain(e0.inst_at(a0, 5).inst_at(a1, 4), m4, m3, a2, 3);
    by crush
}

law inst3_lo_chain(
    e3: VExpr, m2: VExpr, m1: VExpr, m0: VExpr,
    a3: VExpr, a4: VExpr, a5: VExpr,
)
    requires e3.inst_at(a3, 2) == m2
    requires m2.inst_at(a4, 1) == m1
    requires m1.inst_at(a5, 0) == m0
    ensures e3.inst_at(a3, 2).inst_at(a4, 1).inst_at(a5, 0) == m0
{
    inst_at_step_chain(e3.inst_at(a3, 2), m2, m1, a4, 1);
    inst_at_step_chain(e3.inst_at(a3, 2).inst_at(a4, 1), m1, m0, a5, 0);
    by crush
}

law inst6_chain(
    e0: VExpr, m5: VExpr, m4: VExpr, m3: VExpr, m2: VExpr, m1: VExpr, m0: VExpr,
    a0: VExpr, a1: VExpr, a2: VExpr, a3: VExpr, a4: VExpr, a5: VExpr,
)
    requires e0.inst_at(a0, 5) == m5
    requires m5.inst_at(a1, 4) == m4
    requires m4.inst_at(a2, 3) == m3
    requires m3.inst_at(a3, 2) == m2
    requires m2.inst_at(a4, 1) == m1
    requires m1.inst_at(a5, 0) == m0
    ensures inst6(e0, a0, a1, a2, a3, a4, a5) == m0
{
    let s3: VExpr = e0.inst_at(a0, 5).inst_at(a1, 4).inst_at(a2, 3);
    inst3_hi_chain(e0, m5, m4, m3, a0, a1, a2);
    inst_at_step_chain(s3, m3, m2, a3, 2);
    inst3_lo_chain(s3, m2, m1, m0, a3, a4, a5);
    by crush([inst6])
}

/// Exact `inst6` evaluation on `BVar(3)` (the codomain type `beta` of `Quot.lift`).
pub law inst6_bvar3(a0: VExpr, a1: VExpr, a2: VExpr, a3: VExpr, a4: VExpr, a5: VExpr)
    ensures inst6(VExpr::BVar(3), a0, a1, a2, a3, a4, a5) == a2
{
    inst_at_bvar_lt(3, a0, 5);
    inst_at_bvar_lt(3, a1, 4);
    inst_at_bvar_eq(3, a2);
    lift_n_step_inst(a2, a3, 2);
    lift_n_step_inst(a2, a4, 1);
    inst_at_lift1_zero(a2, a5);
    inst6_chain(
        VExpr::BVar(3), VExpr::BVar(3), VExpr::BVar(3),
        a2.lift_n(3, 0), a2.lift_n(2, 0), a2.lift_n(1, 0), a2,
        a0, a1, a2, a3, a4, a5,
    );
    by crush
}

/// Two-element universe level argument list `[u, v]`.
pub open(pub) ghost fn levels_pair(u: VLevel, v: VLevel) -> Seq<VLevel> {
    Seq::empty().push(u).push(v)
}

/// The compatibility hypothesis binder type of `Quot.lift.{u, v}` (5th binder in `quot_lift_tele`).
pub open(pub) ghost fn quot_lift_hyp(v: VLevel) -> VExpr {
    VExpr::ForallE(
        VExpr::BVar(3),
        VExpr::ForallE(
            VExpr::BVar(4),
            VExpr::ForallE(
                VExpr::App(VExpr::App(VExpr::BVar(4), VExpr::BVar(1)), VExpr::BVar(0)),
                eq_app(v, VExpr::BVar(4), VExpr::App(VExpr::BVar(3), VExpr::BVar(2)), VExpr::App(VExpr::BVar(3), VExpr::BVar(1))),
            ),
        ),
    )
}

/// Open LHS body of `quot_lift_defeq()` instantiated at universe levels `[u, v]`.
pub open(pub) ghost fn quot_lift_lhs_body(u: VLevel, v: VLevel) -> VExpr {
    let mk_a: VExpr = quot_mk_app(u, VExpr::BVar(5), VExpr::BVar(4), VExpr::BVar(0));
    let lift_c: VExpr = VExpr::Const(quot_lift_name(), levels_pair(u, v));
    app6(lift_c, VExpr::BVar(5), VExpr::BVar(4), VExpr::BVar(3), VExpr::BVar(2), VExpr::BVar(1), mk_a)
}

/// Open RHS body of `quot_lift_defeq()`: `f a` (`App(BVar(2), BVar(0))`).
pub open(pub) ghost fn quot_lift_rhs_body() -> VExpr {
    VExpr::App(VExpr::BVar(2), VExpr::BVar(0))
}

law nat_ge_one_of_ne_zero(i: Nat)
    requires i != 0
    ensures 1 <= i
{
    nat_pos_of_ne_zero(i);
    by crush
}

law nat_ge_two_of_ne_zero_one(i: Nat)
    requires i != 0
    requires i != 1
    ensures 2 <= i
{
    nat_pos_of_ne_zero(i);
    assert(1 <= i);
    nat_lt_of_le_ne(1, i);
    assert(1 < i);
    by crush
}

law level_wf_rew(a: VLevel, b: VLevel, uvars: Nat)
    requires a.wf(uvars)
    requires a == b
    ensures b.wf(uvars)
    by crush;

/// Well-formedness of `[u, v]` from `u.wf(uvars) && v.wf(uvars)`.
pub law levels_wf_pair(u: VLevel, v: VLevel, uvars: Nat)
    requires u.wf(uvars) && v.wf(uvars)
    ensures levels_wf(levels_pair(u, v), uvars) && levels_pair(u, v).len() == 2
{
    let ls: Seq<VLevel> = levels_pair(u, v);
    assert(ls == Seq::cons(u, Seq::cons(v, Seq::empty()))) by { by crush([levels_pair]) };
    assert(ls.len() == 2);
    assert(ls.index_at(0) == u);
    assert(ls.index_at(1) == v);
    assert(forall i: Nat { i < ls.len() ==> ls.index_at(i).wf(uvars) }) by {
        forall i: Nat {
            if i == 0 {
                assert(ls.index_at(i) == ls.index_at(0));
                assert(u == ls.index_at(i));
                level_wf_rew(u, ls.index_at(i), uvars);
                by crush
            } else if i == 1 {
                assert(ls.index_at(i) == ls.index_at(1));
                assert(v == ls.index_at(i));
                level_wf_rew(v, ls.index_at(i), uvars);
                by crush
            } else {
                nat_ge_two_of_ne_zero_one(i);
                assert(ls.len() <= i);
                assert(!(i < ls.len()));
                by crush
            }
        }
    };
    by crush([levels_wf])
}

/// Soundness of instantiating the closed `Quot.lift` equation `quot_lift_defeq()` at `[u, v]`.
pub law whnf_quot_lift_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    u: VLevel,
    v: VLevel,
)
    requires env.defeqs.contains(quot_lift_defeq()) && u.wf(uvars) && v.wf(uvars)
    ensures IsDefEq(
        env, uvars, ctx,
        quot_lift_defeq().lhs.inst_l(levels_pair(u, v)),
        quot_lift_defeq().rhs.inst_l(levels_pair(u, v)),
        quot_lift_defeq().ty.inst_l(levels_pair(u, v)),
    )
{
    levels_wf_pair(u, v, uvars);
    is_def_eq_extra(env, uvars, ctx, quot_lift_defeq(), levels_pair(u, v));
    by crush([quot_lift_defeq])
}

/// Empty binder telescope for `lams` returns `body`.
#[simp]
pub law lams_empty(body: VExpr)
    ensures lams(Seq::empty(), body) == body
    by crush([lams]);

/// Prepending one binder to `lams` wraps an outer `VExpr::Lam`.
pub law lams_cons(b: VExpr, rest: Seq<VExpr>, body: VExpr)
    ensures lams(Seq::cons(b, rest), body) == VExpr::Lam(b, lams(rest, body))
    by crush([lams]);

/// Empty binder telescope for `foralls` returns `cod`.
#[simp]
pub law foralls_empty(cod: VExpr)
    ensures foralls(Seq::empty(), cod) == cod
    by crush([foralls]);

/// Prepending one binder to `foralls` wraps an outer `VExpr::ForallE`.
pub law foralls_cons(b: VExpr, rest: Seq<VExpr>, cod: VExpr)
    ensures foralls(Seq::cons(b, rest), cod) == VExpr::ForallE(b, foralls(rest, cod))
    by crush([foralls]);

/// Unfolds `lams(binders, body)` on a 6-element push-constructed binder sequence.
law lams_push6(b0: VExpr, b1: VExpr, b2: VExpr, b3: VExpr, b4: VExpr, b5: VExpr, body: VExpr)
    ensures lams(Seq::empty().push(b0).push(b1).push(b2).push(b3).push(b4).push(b5), body)
        == lam6(b0, b1, b2, b3, b4, b5, body)
{
    let s0: Seq<VExpr> = Seq::empty();
    let s1: Seq<VExpr> = Seq::cons(b5, s0);
    let s2: Seq<VExpr> = Seq::cons(b4, s1);
    let s3: Seq<VExpr> = Seq::cons(b3, s2);
    let s4: Seq<VExpr> = Seq::cons(b2, s3);
    let s5: Seq<VExpr> = Seq::cons(b1, s4);
    let s6: Seq<VExpr> = Seq::cons(b0, s5);
    assert(Seq::empty().push(b0).push(b1).push(b2).push(b3).push(b4).push(b5) == s6);
    lams_empty(body);
    lams_cons(b5, s0, body);
    lams_cons(b4, s1, body);
    lams_cons(b3, s2, body);
    lams_cons(b2, s3, body);
    lams_cons(b1, s4, body);
    lams_cons(b0, s5, body);
    by crush([lam6])
}

/// Unfolds `foralls(binders, body)` on a 6-element push-constructed binder sequence.
law foralls_push6(b0: VExpr, b1: VExpr, b2: VExpr, b3: VExpr, b4: VExpr, b5: VExpr, cod: VExpr)
    ensures foralls(Seq::empty().push(b0).push(b1).push(b2).push(b3).push(b4).push(b5), cod)
        == forall6(b0, b1, b2, b3, b4, b5, cod)
{
    let s0: Seq<VExpr> = Seq::empty();
    let s1: Seq<VExpr> = Seq::cons(b5, s0);
    let s2: Seq<VExpr> = Seq::cons(b4, s1);
    let s3: Seq<VExpr> = Seq::cons(b3, s2);
    let s4: Seq<VExpr> = Seq::cons(b2, s3);
    let s5: Seq<VExpr> = Seq::cons(b1, s4);
    let s6: Seq<VExpr> = Seq::cons(b0, s5);
    assert(Seq::empty().push(b0).push(b1).push(b2).push(b3).push(b4).push(b5) == s6);
    foralls_empty(cod);
    foralls_cons(b5, s0, cod);
    foralls_cons(b4, s1, cod);
    foralls_cons(b3, s2, cod);
    foralls_cons(b2, s3, cod);
    foralls_cons(b1, s4, cod);
    foralls_cons(b0, s5, cod);
    by crush([forall6])
}

law levels_inst_singleton_param0(u: VLevel, v: VLevel)
    ensures levels_inst(Seq::singleton(VLevel::Param(0)), levels_pair(u, v)) == Seq::singleton(u)
{
    let ls: Seq<VLevel> = levels_pair(u, v);
    let out: Seq<VLevel> = levels_inst(Seq::singleton(VLevel::Param(0)), ls);
    assert(out.len() == 1);
    assert(Seq::singleton(u).len() == 1);
    assert(out.index_at(0) == VLevel::Param(0).inst(ls));
    assert(VLevel::Param(0).inst(ls) == u) by { by crush([levels_pair, VLevel::inst, seq_level_get_or]) };
    assert(Seq::singleton(u).index_at(0) == u);
    assert(forall i: Nat { i < out.len() ==> out.index_at(i) == Seq::singleton(u).index_at(i) }) by {
        forall i: Nat {
            if i == 0 {
                by crush
            } else {
                nat_ge_one_of_ne_zero(i);
                assert(!(i < out.len()));
                by crush
            }
        }
    };
    seq_level_ext(out, Seq::singleton(u));
    by crush
}

law levels_inst_singleton_param1(u: VLevel, v: VLevel)
    ensures levels_inst(Seq::singleton(VLevel::Param(1)), levels_pair(u, v)) == Seq::singleton(v)
{
    let ls: Seq<VLevel> = levels_pair(u, v);
    let out: Seq<VLevel> = levels_inst(Seq::singleton(VLevel::Param(1)), ls);
    assert(out.len() == 1);
    assert(Seq::singleton(v).len() == 1);
    assert(out.index_at(0) == VLevel::Param(1).inst(ls));
    assert(VLevel::Param(1).inst(ls) == v) by { by crush([levels_pair, VLevel::inst, seq_level_get_or]) };
    assert(Seq::singleton(v).index_at(0) == v);
    assert(forall i: Nat { i < out.len() ==> out.index_at(i) == Seq::singleton(v).index_at(i) }) by {
        forall i: Nat {
            if i == 0 {
                by crush
            } else {
                nat_ge_one_of_ne_zero(i);
                assert(!(i < out.len()));
                by crush
            }
        }
    };
    seq_level_ext(out, Seq::singleton(v));
    by crush
}

law levels_inst_pair_params(u: VLevel, v: VLevel)
    ensures levels_inst(levels_pair(VLevel::Param(0), VLevel::Param(1)), levels_pair(u, v)) == levels_pair(u, v)
{
    let ls: Seq<VLevel> = levels_pair(u, v);
    let ps: Seq<VLevel> = levels_pair(VLevel::Param(0), VLevel::Param(1));
    let out: Seq<VLevel> = levels_inst(ps, ls);
    assert(out.len() == 2 && ls.len() == 2);
    assert(ps.index_at(0) == VLevel::Param(0));
    assert(ps.index_at(1) == VLevel::Param(1));
    assert(out.index_at(0) == VLevel::Param(0).inst(ls));
    assert(out.index_at(1) == VLevel::Param(1).inst(ls));
    assert(VLevel::Param(0).inst(ls) == u) by { by crush([levels_pair, VLevel::inst, seq_level_get_or]) };
    assert(VLevel::Param(1).inst(ls) == v) by { by crush([levels_pair, VLevel::inst, seq_level_get_or]) };
    assert(out.index_at(0) == u);
    assert(out.index_at(1) == v);
    assert(ls.index_at(0) == u);
    assert(ls.index_at(1) == v);
    assert(out.index_at(0) == ls.index_at(0));
    assert(out.index_at(1) == ls.index_at(1));
    assert(forall i: Nat { i < out.len() ==> out.index_at(i) == ls.index_at(i) }) by {
        forall i: Nat {
            if i == 0 {
                assert(out.index_at(i) == out.index_at(0));
                assert(ls.index_at(i) == ls.index_at(0));
                by crush
            } else if i == 1 {
                assert(out.index_at(i) == out.index_at(1));
                assert(ls.index_at(i) == ls.index_at(1));
                by crush
            } else {
                nat_ge_two_of_ne_zero_one(i);
                assert(out.len() <= i);
                assert(!(i < out.len()));
                by crush
            }
        }
    };
    seq_level_ext(out, ls);
    by crush
}

law lam6_inst_l(
    d0: VExpr, d1: VExpr, d2: VExpr, d3: VExpr, d4: VExpr, d5: VExpr, body: VExpr, ls: Seq<VLevel>,
)
    ensures lam6(d0, d1, d2, d3, d4, d5, body).inst_l(ls)
        == lam6(
            d0.inst_l(ls), d1.inst_l(ls), d2.inst_l(ls),
            d3.inst_l(ls), d4.inst_l(ls), d5.inst_l(ls), body.inst_l(ls),
        )
    by crush([lam6, VExpr::inst_l]);

law forall6_inst_l(
    d0: VExpr, d1: VExpr, d2: VExpr, d3: VExpr, d4: VExpr, d5: VExpr, cod: VExpr, ls: Seq<VLevel>,
)
    ensures forall6(d0, d1, d2, d3, d4, d5, cod).inst_l(ls)
        == forall6(
            d0.inst_l(ls), d1.inst_l(ls), d2.inst_l(ls),
            d3.inst_l(ls), d4.inst_l(ls), d5.inst_l(ls), cod.inst_l(ls),
        )
    by crush([forall6, VExpr::inst_l]);

law lam6_congr(
    d0: VExpr, d1: VExpr, d2: VExpr, d3: VExpr, d4: VExpr, d5: VExpr, b: VExpr,
    e0: VExpr, e1: VExpr, e2: VExpr, e3: VExpr, e4: VExpr, e5: VExpr, c: VExpr,
)
    requires d0 == e0
    requires d1 == e1
    requires d2 == e2
    requires d3 == e3
    requires d4 == e4
    requires d5 == e5
    requires b == c
    ensures lam6(d0, d1, d2, d3, d4, d5, b) == lam6(e0, e1, e2, e3, e4, e5, c)
    by crush;

law forall6_congr(
    d0: VExpr, d1: VExpr, d2: VExpr, d3: VExpr, d4: VExpr, d5: VExpr, b: VExpr,
    e0: VExpr, e1: VExpr, e2: VExpr, e3: VExpr, e4: VExpr, e5: VExpr, c: VExpr,
)
    requires d0 == e0
    requires d1 == e1
    requires d2 == e2
    requires d3 == e3
    requires d4 == e4
    requires d5 == e5
    requires b == c
    ensures forall6(d0, d1, d2, d3, d4, d5, b) == forall6(e0, e1, e2, e3, e4, e5, c)
    by crush;

law quot_rel_inst_l(u: VLevel, v: VLevel)
    ensures quot_rel().inst_l(levels_pair(u, v)) == quot_rel()
    by crush([quot_rel, VExpr::inst_l, VLevel::inst]);

law const_congr(nm: VName, l1: Seq<VLevel>, l2: Seq<VLevel>)
    requires l1 == l2
    ensures VExpr::Const(nm, l1) == VExpr::Const(nm, l2)
    by crush;

law forall_congr(d1: VExpr, b1: VExpr, d2: VExpr, b2: VExpr)
    requires d1 == d2
    requires b1 == b2
    ensures VExpr::ForallE(d1, b1) == VExpr::ForallE(d2, b2)
    by crush;

law inst_l_const_step(nm: VName, l1: Seq<VLevel>, l2: Seq<VLevel>, ls: Seq<VLevel>)
    requires levels_inst(l1, ls) == l2
    ensures VExpr::Const(nm, l1).inst_l(ls) == VExpr::Const(nm, l2)
{
    const_congr(nm, levels_inst(l1, ls), l2);
    by crush([VExpr::inst_l])
}

law inst_l_bvar(k: Nat, ls: Seq<VLevel>)
    ensures VExpr::BVar(k).inst_l(ls) == VExpr::BVar(k)
    by crush([VExpr::inst_l]);

law inst_l_app_step(f: VExpr, x: VExpr, g: VExpr, y: VExpr, ls: Seq<VLevel>)
    requires f.inst_l(ls) == g
    requires x.inst_l(ls) == y
    ensures VExpr::App(f, x).inst_l(ls) == VExpr::App(g, y)
{
    app_congr(f.inst_l(ls), x.inst_l(ls), g, y);
    by crush([VExpr::inst_l])
}

law inst_l_forall_step(d1: VExpr, b1: VExpr, d2: VExpr, b2: VExpr, ls: Seq<VLevel>)
    requires d1.inst_l(ls) == d2
    requires b1.inst_l(ls) == b2
    ensures VExpr::ForallE(d1, b1).inst_l(ls) == VExpr::ForallE(d2, b2)
{
    forall_congr(d1.inst_l(ls), b1.inst_l(ls), d2, b2);
    by crush([VExpr::inst_l])
}

law eq_app_inst_l_bvars(u: VLevel, v: VLevel)
    ensures eq_app(
            VLevel::Param(1), VExpr::BVar(4),
            VExpr::App(VExpr::BVar(3), VExpr::BVar(2)),
            VExpr::App(VExpr::BVar(3), VExpr::BVar(1)),
        ).inst_l(levels_pair(u, v))
        == eq_app(
            v, VExpr::BVar(4),
            VExpr::App(VExpr::BVar(3), VExpr::BVar(2)),
            VExpr::App(VExpr::BVar(3), VExpr::BVar(1)),
        )
{
    let ls: Seq<VLevel> = levels_pair(u, v);
    let c1: VExpr = VExpr::Const(eq_name(), Seq::singleton(VLevel::Param(1)));
    let c2: VExpr = VExpr::Const(eq_name(), Seq::singleton(v));
    let a1: VExpr = VExpr::BVar(4);
    let a2: VExpr = VExpr::App(VExpr::BVar(3), VExpr::BVar(2));
    let a3: VExpr = VExpr::App(VExpr::BVar(3), VExpr::BVar(1));
    levels_inst_singleton_param1(u, v);
    inst_l_const_step(eq_name(), Seq::singleton(VLevel::Param(1)), Seq::singleton(v), ls);
    inst_l_bvar(4, ls);
    inst_l_bvar(3, ls);
    inst_l_bvar(2, ls);
    inst_l_bvar(1, ls);
    inst_l_app_step(VExpr::BVar(3), VExpr::BVar(2), VExpr::BVar(3), VExpr::BVar(2), ls);
    inst_l_app_step(VExpr::BVar(3), VExpr::BVar(1), VExpr::BVar(3), VExpr::BVar(1), ls);
    inst_l_app_step(c1, a1, c2, a1, ls);
    inst_l_app_step(VExpr::App(c1, a1), a2, VExpr::App(c2, a1), a2, ls);
    inst_l_app_step(VExpr::App(VExpr::App(c1, a1), a2), a3, VExpr::App(VExpr::App(c2, a1), a2), a3, ls);
    by crush([eq_app])
}

law quot_lift_hyp_inst_l(u: VLevel, v: VLevel)
    ensures quot_lift_hyp(VLevel::Param(1)).inst_l(levels_pair(u, v)) == quot_lift_hyp(v)
{
    let ls: Seq<VLevel> = levels_pair(u, v);
    let inner1: VExpr = eq_app(
        VLevel::Param(1), VExpr::BVar(4),
        VExpr::App(VExpr::BVar(3), VExpr::BVar(2)),
        VExpr::App(VExpr::BVar(3), VExpr::BVar(1)),
    );
    let inner2: VExpr = eq_app(
        v, VExpr::BVar(4),
        VExpr::App(VExpr::BVar(3), VExpr::BVar(2)),
        VExpr::App(VExpr::BVar(3), VExpr::BVar(1)),
    );
    let rel_app: VExpr = VExpr::App(VExpr::App(VExpr::BVar(4), VExpr::BVar(1)), VExpr::BVar(0));
    eq_app_inst_l_bvars(u, v);
    inst_l_bvar(4, ls);
    inst_l_bvar(3, ls);
    inst_l_bvar(1, ls);
    inst_l_bvar(0, ls);
    inst_l_app_step(VExpr::BVar(4), VExpr::BVar(1), VExpr::BVar(4), VExpr::BVar(1), ls);
    inst_l_app_step(VExpr::App(VExpr::BVar(4), VExpr::BVar(1)), VExpr::BVar(0), VExpr::App(VExpr::BVar(4), VExpr::BVar(1)), VExpr::BVar(0), ls);
    inst_l_forall_step(rel_app, inner1, rel_app, inner2, ls);
    inst_l_forall_step(VExpr::BVar(4), VExpr::ForallE(rel_app, inner1), VExpr::BVar(4), VExpr::ForallE(rel_app, inner2), ls);
    inst_l_forall_step(
        VExpr::BVar(3), VExpr::ForallE(VExpr::BVar(4), VExpr::ForallE(rel_app, inner1)),
        VExpr::BVar(3), VExpr::ForallE(VExpr::BVar(4), VExpr::ForallE(rel_app, inner2)),
        ls,
    );
    by crush([quot_lift_hyp])
}

law quot_lift_lhs_body_inst_l(u: VLevel, v: VLevel)
    ensures quot_lift_lhs_body(VLevel::Param(0), VLevel::Param(1)).inst_l(levels_pair(u, v))
        == quot_lift_lhs_body(u, v)
{
    let ls: Seq<VLevel> = levels_pair(u, v);
    let p0: VLevel = VLevel::Param(0);
    let p1: VLevel = VLevel::Param(1);
    let c_mk1: VExpr = VExpr::Const(quot_mk_name(), Seq::singleton(p0));
    let c_mk2: VExpr = VExpr::Const(quot_mk_name(), Seq::singleton(u));
    let c_l1: VExpr = VExpr::Const(quot_lift_name(), levels_pair(p0, p1));
    let c_l2: VExpr = VExpr::Const(quot_lift_name(), ls);
    levels_inst_singleton_param0(u, v);
    levels_inst_pair_params(u, v);
    inst_l_const_step(quot_mk_name(), Seq::singleton(p0), Seq::singleton(u), ls);
    inst_l_const_step(quot_lift_name(), levels_pair(p0, p1), ls, ls);
    inst_l_bvar(5, ls);
    inst_l_bvar(4, ls);
    inst_l_bvar(3, ls);
    inst_l_bvar(2, ls);
    inst_l_bvar(1, ls);
    inst_l_bvar(0, ls);
    inst_l_app_step(c_mk1, VExpr::BVar(5), c_mk2, VExpr::BVar(5), ls);
    inst_l_app_step(VExpr::App(c_mk1, VExpr::BVar(5)), VExpr::BVar(4), VExpr::App(c_mk2, VExpr::BVar(5)), VExpr::BVar(4), ls);
    inst_l_app_step(
        VExpr::App(VExpr::App(c_mk1, VExpr::BVar(5)), VExpr::BVar(4)), VExpr::BVar(0),
        VExpr::App(VExpr::App(c_mk2, VExpr::BVar(5)), VExpr::BVar(4)), VExpr::BVar(0),
        ls,
    );
    let mk1: VExpr = quot_mk_app(p0, VExpr::BVar(5), VExpr::BVar(4), VExpr::BVar(0));
    let mk2: VExpr = quot_mk_app(u, VExpr::BVar(5), VExpr::BVar(4), VExpr::BVar(0));
    assert(mk1.inst_l(ls) == mk2) by { by crush([quot_mk_app]) };
    inst_l_app_step(c_l1, VExpr::BVar(5), c_l2, VExpr::BVar(5), ls);
    inst_l_app_step(VExpr::App(c_l1, VExpr::BVar(5)), VExpr::BVar(4), VExpr::App(c_l2, VExpr::BVar(5)), VExpr::BVar(4), ls);
    inst_l_app_step(VExpr::App(VExpr::App(c_l1, VExpr::BVar(5)), VExpr::BVar(4)), VExpr::BVar(3), VExpr::App(VExpr::App(c_l2, VExpr::BVar(5)), VExpr::BVar(4)), VExpr::BVar(3), ls);
    inst_l_app_step(VExpr::App(VExpr::App(VExpr::App(c_l1, VExpr::BVar(5)), VExpr::BVar(4)), VExpr::BVar(3)), VExpr::BVar(2), VExpr::App(VExpr::App(VExpr::App(c_l2, VExpr::BVar(5)), VExpr::BVar(4)), VExpr::BVar(3)), VExpr::BVar(2), ls);
    inst_l_app_step(VExpr::App(VExpr::App(VExpr::App(VExpr::App(c_l1, VExpr::BVar(5)), VExpr::BVar(4)), VExpr::BVar(3)), VExpr::BVar(2)), VExpr::BVar(1), VExpr::App(VExpr::App(VExpr::App(VExpr::App(c_l2, VExpr::BVar(5)), VExpr::BVar(4)), VExpr::BVar(3)), VExpr::BVar(2)), VExpr::BVar(1), ls);
    inst_l_app_step(
        VExpr::App(VExpr::App(VExpr::App(VExpr::App(VExpr::App(c_l1, VExpr::BVar(5)), VExpr::BVar(4)), VExpr::BVar(3)), VExpr::BVar(2)), VExpr::BVar(1)), mk1,
        VExpr::App(VExpr::App(VExpr::App(VExpr::App(VExpr::App(c_l2, VExpr::BVar(5)), VExpr::BVar(4)), VExpr::BVar(3)), VExpr::BVar(2)), VExpr::BVar(1)), mk2,
        ls,
    );
    by crush([quot_lift_lhs_body, app6])
}

law quot_lift_rhs_body_inst_l(u: VLevel, v: VLevel)
    ensures quot_lift_rhs_body().inst_l(levels_pair(u, v)) == quot_lift_rhs_body()
    by crush([quot_lift_rhs_body, VExpr::inst_l]);

law quot_lift_defeq_lhs_inst_l(u: VLevel, v: VLevel)
    ensures quot_lift_defeq().lhs.inst_l(levels_pair(u, v))
        == lam6(
            VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
            VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
            quot_lift_hyp(v), VExpr::BVar(4),
            quot_lift_lhs_body(u, v),
        )
{
    let ls: Seq<VLevel> = levels_pair(u, v);
    let p0: VLevel = VLevel::Param(0);
    let p1: VLevel = VLevel::Param(1);
    let d3: VExpr = VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1));
    lams_push6(
        VExpr::Sort(p0), quot_rel(), VExpr::Sort(p1),
        d3, quot_lift_hyp(p1), VExpr::BVar(4),
        quot_lift_lhs_body(p0, p1),
    );
    assert(quot_lift_defeq().lhs == lam6(
        VExpr::Sort(p0), quot_rel(), VExpr::Sort(p1),
        d3, quot_lift_hyp(p1), VExpr::BVar(4),
        quot_lift_lhs_body(p0, p1),
    )) by {
        by crush([quot_lift_defeq, quot_lift_tele, quot_lift_hyp, quot_lift_lhs_body, app6, levels_pair])
    };
    lam6_inst_l(
        VExpr::Sort(p0), quot_rel(), VExpr::Sort(p1),
        d3, quot_lift_hyp(p1), VExpr::BVar(4),
        quot_lift_lhs_body(p0, p1), ls,
    );
    quot_rel_inst_l(u, v);
    quot_lift_hyp_inst_l(u, v);
    quot_lift_lhs_body_inst_l(u, v);
    assert(VExpr::Sort(p0).inst_l(ls) == VExpr::Sort(u)) by { by crush([levels_pair, VExpr::inst_l, VLevel::inst, seq_level_get_or]) };
    assert(VExpr::Sort(p1).inst_l(ls) == VExpr::Sort(v)) by { by crush([levels_pair, VExpr::inst_l, VLevel::inst, seq_level_get_or]) };
    assert(d3.inst_l(ls) == d3) by { by crush([VExpr::inst_l]) };
    assert(VExpr::BVar(4).inst_l(ls) == VExpr::BVar(4)) by { by crush([VExpr::inst_l]) };
    lam6_congr(
        VExpr::Sort(p0).inst_l(ls), quot_rel().inst_l(ls), VExpr::Sort(p1).inst_l(ls),
        d3.inst_l(ls), quot_lift_hyp(p1).inst_l(ls), VExpr::BVar(4).inst_l(ls),
        quot_lift_lhs_body(p0, p1).inst_l(ls),
        VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
        d3, quot_lift_hyp(v), VExpr::BVar(4),
        quot_lift_lhs_body(u, v),
    );
    by crush
}

law quot_lift_defeq_rhs_inst_l(u: VLevel, v: VLevel)
    ensures quot_lift_defeq().rhs.inst_l(levels_pair(u, v))
        == lam6(
            VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
            VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
            quot_lift_hyp(v), VExpr::BVar(4),
            quot_lift_rhs_body(),
        )
{
    let ls: Seq<VLevel> = levels_pair(u, v);
    let p0: VLevel = VLevel::Param(0);
    let p1: VLevel = VLevel::Param(1);
    let d3: VExpr = VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1));
    lams_push6(
        VExpr::Sort(p0), quot_rel(), VExpr::Sort(p1),
        d3, quot_lift_hyp(p1), VExpr::BVar(4),
        quot_lift_rhs_body(),
    );
    assert(quot_lift_defeq().rhs == lam6(
        VExpr::Sort(p0), quot_rel(), VExpr::Sort(p1),
        d3, quot_lift_hyp(p1), VExpr::BVar(4),
        quot_lift_rhs_body(),
    )) by {
        by crush([quot_lift_defeq, quot_lift_tele, quot_lift_hyp, quot_lift_rhs_body])
    };
    lam6_inst_l(
        VExpr::Sort(p0), quot_rel(), VExpr::Sort(p1),
        d3, quot_lift_hyp(p1), VExpr::BVar(4),
        quot_lift_rhs_body(), ls,
    );
    quot_rel_inst_l(u, v);
    quot_lift_hyp_inst_l(u, v);
    quot_lift_rhs_body_inst_l(u, v);
    assert(VExpr::Sort(p0).inst_l(ls) == VExpr::Sort(u)) by { by crush([levels_pair, VExpr::inst_l, VLevel::inst, seq_level_get_or]) };
    assert(VExpr::Sort(p1).inst_l(ls) == VExpr::Sort(v)) by { by crush([levels_pair, VExpr::inst_l, VLevel::inst, seq_level_get_or]) };
    assert(d3.inst_l(ls) == d3) by { by crush([VExpr::inst_l]) };
    assert(VExpr::BVar(4).inst_l(ls) == VExpr::BVar(4)) by { by crush([VExpr::inst_l]) };
    lam6_congr(
        VExpr::Sort(p0).inst_l(ls), quot_rel().inst_l(ls), VExpr::Sort(p1).inst_l(ls),
        d3.inst_l(ls), quot_lift_hyp(p1).inst_l(ls), VExpr::BVar(4).inst_l(ls),
        quot_lift_rhs_body().inst_l(ls),
        VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
        d3, quot_lift_hyp(v), VExpr::BVar(4),
        quot_lift_rhs_body(),
    );
    by crush
}

law quot_lift_defeq_ty_inst_l(u: VLevel, v: VLevel)
    ensures quot_lift_defeq().ty.inst_l(levels_pair(u, v))
        == forall6(
            VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
            VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
            quot_lift_hyp(v), VExpr::BVar(4),
            VExpr::BVar(3),
        )
{
    let ls: Seq<VLevel> = levels_pair(u, v);
    let p0: VLevel = VLevel::Param(0);
    let p1: VLevel = VLevel::Param(1);
    let d3: VExpr = VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1));
    foralls_push6(
        VExpr::Sort(p0), quot_rel(), VExpr::Sort(p1),
        d3, quot_lift_hyp(p1), VExpr::BVar(4),
        VExpr::BVar(3),
    );
    assert(quot_lift_defeq().ty == forall6(
        VExpr::Sort(p0), quot_rel(), VExpr::Sort(p1),
        d3, quot_lift_hyp(p1), VExpr::BVar(4),
        VExpr::BVar(3),
    )) by {
        by crush([quot_lift_defeq, quot_lift_tele, quot_lift_hyp])
    };
    forall6_inst_l(
        VExpr::Sort(p0), quot_rel(), VExpr::Sort(p1),
        d3, quot_lift_hyp(p1), VExpr::BVar(4),
        VExpr::BVar(3), ls,
    );
    quot_rel_inst_l(u, v);
    quot_lift_hyp_inst_l(u, v);
    assert(VExpr::Sort(p0).inst_l(ls) == VExpr::Sort(u)) by { by crush([levels_pair, VExpr::inst_l, VLevel::inst, seq_level_get_or]) };
    assert(VExpr::Sort(p1).inst_l(ls) == VExpr::Sort(v)) by { by crush([levels_pair, VExpr::inst_l, VLevel::inst, seq_level_get_or]) };
    assert(d3.inst_l(ls) == d3) by { by crush([VExpr::inst_l]) };
    assert(VExpr::BVar(4).inst_l(ls) == VExpr::BVar(4)) by { by crush([VExpr::inst_l]) };
    assert(VExpr::BVar(3).inst_l(ls) == VExpr::BVar(3)) by { by crush([VExpr::inst_l]) };
    forall6_congr(
        VExpr::Sort(p0).inst_l(ls), quot_rel().inst_l(ls), VExpr::Sort(p1).inst_l(ls),
        d3.inst_l(ls), quot_lift_hyp(p1).inst_l(ls), VExpr::BVar(4).inst_l(ls),
        VExpr::BVar(3).inst_l(ls),
        VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
        d3, quot_lift_hyp(v), VExpr::BVar(4),
        VExpr::BVar(3),
    );
    by crush
}

/// Exact structural expansion of `quot_lift_defeq()` instantiated at universe levels `[u, v]`.
pub law quot_lift_defeq_inst_l(u: VLevel, v: VLevel)
    ensures quot_lift_defeq().lhs.inst_l(levels_pair(u, v))
            == lam6(
                VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
                VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
                quot_lift_hyp(v), VExpr::BVar(4),
                quot_lift_lhs_body(u, v),
            )
        && quot_lift_defeq().rhs.inst_l(levels_pair(u, v))
            == lam6(
                VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
                VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
                quot_lift_hyp(v), VExpr::BVar(4),
                quot_lift_rhs_body(),
            )
        && quot_lift_defeq().ty.inst_l(levels_pair(u, v))
            == forall6(
                VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
                VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
                quot_lift_hyp(v), VExpr::BVar(4),
                VExpr::BVar(3),
            )
{
    quot_lift_defeq_lhs_inst_l(u, v);
    quot_lift_defeq_rhs_inst_l(u, v);
    quot_lift_defeq_ty_inst_l(u, v);
    by crush
}

/// Argument typing predicate for `Quot.lift.{u, v} alpha r beta f h (Quot.mk.{u} alpha r a)`.
pub open(pub) ghost fn quot_lift_args_typed(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    u: VLevel,
    v: VLevel,
    alpha: VExpr,
    r: VExpr,
    beta: VExpr,
    f: VExpr,
    h: VExpr,
    a: VExpr,
) -> Prop {
    beta6_args_typed(
        env, uvars, ctx,
        VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
        VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
        quot_lift_hyp(v), VExpr::BVar(4),
        alpha, r, beta, f, h, a,
    )
}

/// Beta-body typing obligations for both sides of `quot_lift_defeq().inst_l([u, v])`.
pub open(pub) ghost fn quot_lift_bodies_typed(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    u: VLevel,
    v: VLevel,
    alpha: VExpr,
    r: VExpr,
    beta: VExpr,
    f: VExpr,
    h: VExpr,
    a: VExpr,
) -> Prop {
    beta6_bodies_typed(
        env, uvars, ctx,
        VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
        VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
        quot_lift_hyp(v), VExpr::BVar(4),
        quot_lift_lhs_body(u, v), VExpr::BVar(3),
        alpha, r, beta, f, h, a,
    ) && beta6_bodies_typed(
        env, uvars, ctx,
        VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
        VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
        quot_lift_hyp(v), VExpr::BVar(4),
        quot_lift_rhs_body(), VExpr::BVar(3),
        alpha, r, beta, f, h, a,
    )
}

law quot_lhs_step5(u: VLevel, v: VLevel, alpha: VExpr)
    ensures quot_lift_lhs_body(u, v).inst_at(alpha, 5)
        == app6(
            VExpr::Const(quot_lift_name(), levels_pair(u, v)),
            alpha.lift_n(5, 0), VExpr::BVar(4), VExpr::BVar(3), VExpr::BVar(2), VExpr::BVar(1),
            quot_mk_app(u, alpha.lift_n(5, 0), VExpr::BVar(4), VExpr::BVar(0)),
        )
{
    inst_at_const(quot_lift_name(), levels_pair(u, v), alpha, 5);
    inst_at_bvar_eq(5, alpha);
    inst_at_bvar_lt(4, alpha, 5);
    inst_at_bvar_lt(3, alpha, 5);
    inst_at_bvar_lt(2, alpha, 5);
    inst_at_bvar_lt(1, alpha, 5);
    inst_at_bvar_lt(0, alpha, 5);
    inst_at_quot_mk_step(u, VExpr::BVar(5), VExpr::BVar(4), VExpr::BVar(0), alpha.lift_n(5, 0), VExpr::BVar(4), VExpr::BVar(0), alpha, 5);
    inst_at_app6_step(
        VExpr::Const(quot_lift_name(), levels_pair(u, v)),
        VExpr::BVar(5), VExpr::BVar(4), VExpr::BVar(3), VExpr::BVar(2), VExpr::BVar(1),
        quot_mk_app(u, VExpr::BVar(5), VExpr::BVar(4), VExpr::BVar(0)),
        alpha.lift_n(5, 0), VExpr::BVar(4), VExpr::BVar(3), VExpr::BVar(2), VExpr::BVar(1),
        quot_mk_app(u, alpha.lift_n(5, 0), VExpr::BVar(4), VExpr::BVar(0)),
        VExpr::Const(quot_lift_name(), levels_pair(u, v)),
        alpha, 5,
    );
    by crush([quot_lift_lhs_body])
}

law quot_lhs_step4(u: VLevel, v: VLevel, alpha: VExpr, r: VExpr)
    ensures app6(
            VExpr::Const(quot_lift_name(), levels_pair(u, v)),
            alpha.lift_n(5, 0), VExpr::BVar(4), VExpr::BVar(3), VExpr::BVar(2), VExpr::BVar(1),
            quot_mk_app(u, alpha.lift_n(5, 0), VExpr::BVar(4), VExpr::BVar(0)),
        ).inst_at(r, 4)
        == app6(
            VExpr::Const(quot_lift_name(), levels_pair(u, v)),
            alpha.lift_n(4, 0), r.lift_n(4, 0), VExpr::BVar(3), VExpr::BVar(2), VExpr::BVar(1),
            quot_mk_app(u, alpha.lift_n(4, 0), r.lift_n(4, 0), VExpr::BVar(0)),
        )
{
    inst_at_const(quot_lift_name(), levels_pair(u, v), r, 4);
    lift_n_step_inst(alpha, r, 4);
    inst_at_bvar_eq(4, r);
    inst_at_bvar_lt(3, r, 4);
    inst_at_bvar_lt(2, r, 4);
    inst_at_bvar_lt(1, r, 4);
    inst_at_bvar_lt(0, r, 4);
    inst_at_quot_mk_step(u, alpha.lift_n(5, 0), VExpr::BVar(4), VExpr::BVar(0), alpha.lift_n(4, 0), r.lift_n(4, 0), VExpr::BVar(0), r, 4);
    inst_at_app6_step(
        VExpr::Const(quot_lift_name(), levels_pair(u, v)),
        alpha.lift_n(5, 0), VExpr::BVar(4), VExpr::BVar(3), VExpr::BVar(2), VExpr::BVar(1),
        quot_mk_app(u, alpha.lift_n(5, 0), VExpr::BVar(4), VExpr::BVar(0)),
        alpha.lift_n(4, 0), r.lift_n(4, 0), VExpr::BVar(3), VExpr::BVar(2), VExpr::BVar(1),
        quot_mk_app(u, alpha.lift_n(4, 0), r.lift_n(4, 0), VExpr::BVar(0)),
        VExpr::Const(quot_lift_name(), levels_pair(u, v)),
        r, 4,
    );
    by crush
}

law quot_lhs_step3(u: VLevel, v: VLevel, alpha: VExpr, r: VExpr, beta: VExpr)
    ensures app6(
            VExpr::Const(quot_lift_name(), levels_pair(u, v)),
            alpha.lift_n(4, 0), r.lift_n(4, 0), VExpr::BVar(3), VExpr::BVar(2), VExpr::BVar(1),
            quot_mk_app(u, alpha.lift_n(4, 0), r.lift_n(4, 0), VExpr::BVar(0)),
        ).inst_at(beta, 3)
        == app6(
            VExpr::Const(quot_lift_name(), levels_pair(u, v)),
            alpha.lift_n(3, 0), r.lift_n(3, 0), beta.lift_n(3, 0), VExpr::BVar(2), VExpr::BVar(1),
            quot_mk_app(u, alpha.lift_n(3, 0), r.lift_n(3, 0), VExpr::BVar(0)),
        )
{
    inst_at_const(quot_lift_name(), levels_pair(u, v), beta, 3);
    lift_n_step_inst(alpha, beta, 3);
    lift_n_step_inst(r, beta, 3);
    inst_at_bvar_eq(3, beta);
    inst_at_bvar_lt(2, beta, 3);
    inst_at_bvar_lt(1, beta, 3);
    inst_at_bvar_lt(0, beta, 3);
    inst_at_quot_mk_step(u, alpha.lift_n(4, 0), r.lift_n(4, 0), VExpr::BVar(0), alpha.lift_n(3, 0), r.lift_n(3, 0), VExpr::BVar(0), beta, 3);
    inst_at_app6_step(
        VExpr::Const(quot_lift_name(), levels_pair(u, v)),
        alpha.lift_n(4, 0), r.lift_n(4, 0), VExpr::BVar(3), VExpr::BVar(2), VExpr::BVar(1),
        quot_mk_app(u, alpha.lift_n(4, 0), r.lift_n(4, 0), VExpr::BVar(0)),
        alpha.lift_n(3, 0), r.lift_n(3, 0), beta.lift_n(3, 0), VExpr::BVar(2), VExpr::BVar(1),
        quot_mk_app(u, alpha.lift_n(3, 0), r.lift_n(3, 0), VExpr::BVar(0)),
        VExpr::Const(quot_lift_name(), levels_pair(u, v)),
        beta, 3,
    );
    by crush
}

law quot_lhs_step2(u: VLevel, v: VLevel, alpha: VExpr, r: VExpr, beta: VExpr, f: VExpr)
    ensures app6(
            VExpr::Const(quot_lift_name(), levels_pair(u, v)),
            alpha.lift_n(3, 0), r.lift_n(3, 0), beta.lift_n(3, 0), VExpr::BVar(2), VExpr::BVar(1),
            quot_mk_app(u, alpha.lift_n(3, 0), r.lift_n(3, 0), VExpr::BVar(0)),
        ).inst_at(f, 2)
        == app6(
            VExpr::Const(quot_lift_name(), levels_pair(u, v)),
            alpha.lift_n(2, 0), r.lift_n(2, 0), beta.lift_n(2, 0), f.lift_n(2, 0), VExpr::BVar(1),
            quot_mk_app(u, alpha.lift_n(2, 0), r.lift_n(2, 0), VExpr::BVar(0)),
        )
{
    inst_at_const(quot_lift_name(), levels_pair(u, v), f, 2);
    lift_n_step_inst(alpha, f, 2);
    lift_n_step_inst(r, f, 2);
    lift_n_step_inst(beta, f, 2);
    inst_at_bvar_eq(2, f);
    inst_at_bvar_lt(1, f, 2);
    inst_at_bvar_lt(0, f, 2);
    inst_at_quot_mk_step(u, alpha.lift_n(3, 0), r.lift_n(3, 0), VExpr::BVar(0), alpha.lift_n(2, 0), r.lift_n(2, 0), VExpr::BVar(0), f, 2);
    inst_at_app6_step(
        VExpr::Const(quot_lift_name(), levels_pair(u, v)),
        alpha.lift_n(3, 0), r.lift_n(3, 0), beta.lift_n(3, 0), VExpr::BVar(2), VExpr::BVar(1),
        quot_mk_app(u, alpha.lift_n(3, 0), r.lift_n(3, 0), VExpr::BVar(0)),
        alpha.lift_n(2, 0), r.lift_n(2, 0), beta.lift_n(2, 0), f.lift_n(2, 0), VExpr::BVar(1),
        quot_mk_app(u, alpha.lift_n(2, 0), r.lift_n(2, 0), VExpr::BVar(0)),
        VExpr::Const(quot_lift_name(), levels_pair(u, v)),
        f, 2,
    );
    by crush
}

law quot_lhs_step1(u: VLevel, v: VLevel, alpha: VExpr, r: VExpr, beta: VExpr, f: VExpr, h: VExpr)
    ensures app6(
            VExpr::Const(quot_lift_name(), levels_pair(u, v)),
            alpha.lift_n(2, 0), r.lift_n(2, 0), beta.lift_n(2, 0), f.lift_n(2, 0), VExpr::BVar(1),
            quot_mk_app(u, alpha.lift_n(2, 0), r.lift_n(2, 0), VExpr::BVar(0)),
        ).inst_at(h, 1)
        == app6(
            VExpr::Const(quot_lift_name(), levels_pair(u, v)),
            alpha.lift_n(1, 0), r.lift_n(1, 0), beta.lift_n(1, 0), f.lift_n(1, 0), h.lift_n(1, 0),
            quot_mk_app(u, alpha.lift_n(1, 0), r.lift_n(1, 0), VExpr::BVar(0)),
        )
{
    inst_at_const(quot_lift_name(), levels_pair(u, v), h, 1);
    lift_n_step_inst(alpha, h, 1);
    lift_n_step_inst(r, h, 1);
    lift_n_step_inst(beta, h, 1);
    lift_n_step_inst(f, h, 1);
    inst_at_bvar_eq(1, h);
    inst_at_bvar_lt(0, h, 1);
    inst_at_quot_mk_step(u, alpha.lift_n(2, 0), r.lift_n(2, 0), VExpr::BVar(0), alpha.lift_n(1, 0), r.lift_n(1, 0), VExpr::BVar(0), h, 1);
    inst_at_app6_step(
        VExpr::Const(quot_lift_name(), levels_pair(u, v)),
        alpha.lift_n(2, 0), r.lift_n(2, 0), beta.lift_n(2, 0), f.lift_n(2, 0), VExpr::BVar(1),
        quot_mk_app(u, alpha.lift_n(2, 0), r.lift_n(2, 0), VExpr::BVar(0)),
        alpha.lift_n(1, 0), r.lift_n(1, 0), beta.lift_n(1, 0), f.lift_n(1, 0), h.lift_n(1, 0),
        quot_mk_app(u, alpha.lift_n(1, 0), r.lift_n(1, 0), VExpr::BVar(0)),
        VExpr::Const(quot_lift_name(), levels_pair(u, v)),
        h, 1,
    );
    by crush
}

law quot_lhs_step0(u: VLevel, v: VLevel, alpha: VExpr, r: VExpr, beta: VExpr, f: VExpr, h: VExpr, a: VExpr)
    ensures app6(
            VExpr::Const(quot_lift_name(), levels_pair(u, v)),
            alpha.lift_n(1, 0), r.lift_n(1, 0), beta.lift_n(1, 0), f.lift_n(1, 0), h.lift_n(1, 0),
            quot_mk_app(u, alpha.lift_n(1, 0), r.lift_n(1, 0), VExpr::BVar(0)),
        ).inst_at(a, 0)
        == app6(
            VExpr::Const(quot_lift_name(), levels_pair(u, v)),
            alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a),
        )
{
    inst_at_const(quot_lift_name(), levels_pair(u, v), a, 0);
    inst_at_lift1_zero(alpha, a);
    inst_at_lift1_zero(r, a);
    inst_at_lift1_zero(beta, a);
    inst_at_lift1_zero(f, a);
    inst_at_lift1_zero(h, a);
    inst_at_bvar_eq(0, a);
    lift_n_zero(a, 0);
    eq_trans_expr(VExpr::BVar(0).inst_at(a, 0), a.lift_n(0, 0), a);
    inst_at_quot_mk_step(u, alpha.lift_n(1, 0), r.lift_n(1, 0), VExpr::BVar(0), alpha, r, a, a, 0);
    inst_at_app6_step(
        VExpr::Const(quot_lift_name(), levels_pair(u, v)),
        alpha.lift_n(1, 0), r.lift_n(1, 0), beta.lift_n(1, 0), f.lift_n(1, 0), h.lift_n(1, 0),
        quot_mk_app(u, alpha.lift_n(1, 0), r.lift_n(1, 0), VExpr::BVar(0)),
        alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a),
        VExpr::Const(quot_lift_name(), levels_pair(u, v)),
        a, 0,
    );
    by crush
}

law quot_lift_lhs_inst6(
    u: VLevel, v: VLevel,
    alpha: VExpr, r: VExpr, beta: VExpr, f: VExpr, h: VExpr, a: VExpr,
)
    ensures inst6(quot_lift_lhs_body(u, v), alpha, r, beta, f, h, a)
        == app6(
            VExpr::Const(quot_lift_name(), levels_pair(u, v)),
            alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a),
        )
{
    let lift_c: VExpr = VExpr::Const(quot_lift_name(), levels_pair(u, v));
    let m5: VExpr = app6(lift_c, alpha.lift_n(5, 0), VExpr::BVar(4), VExpr::BVar(3), VExpr::BVar(2), VExpr::BVar(1), quot_mk_app(u, alpha.lift_n(5, 0), VExpr::BVar(4), VExpr::BVar(0)));
    let m4: VExpr = app6(lift_c, alpha.lift_n(4, 0), r.lift_n(4, 0), VExpr::BVar(3), VExpr::BVar(2), VExpr::BVar(1), quot_mk_app(u, alpha.lift_n(4, 0), r.lift_n(4, 0), VExpr::BVar(0)));
    let m3: VExpr = app6(lift_c, alpha.lift_n(3, 0), r.lift_n(3, 0), beta.lift_n(3, 0), VExpr::BVar(2), VExpr::BVar(1), quot_mk_app(u, alpha.lift_n(3, 0), r.lift_n(3, 0), VExpr::BVar(0)));
    let m2: VExpr = app6(lift_c, alpha.lift_n(2, 0), r.lift_n(2, 0), beta.lift_n(2, 0), f.lift_n(2, 0), VExpr::BVar(1), quot_mk_app(u, alpha.lift_n(2, 0), r.lift_n(2, 0), VExpr::BVar(0)));
    let m1: VExpr = app6(lift_c, alpha.lift_n(1, 0), r.lift_n(1, 0), beta.lift_n(1, 0), f.lift_n(1, 0), h.lift_n(1, 0), quot_mk_app(u, alpha.lift_n(1, 0), r.lift_n(1, 0), VExpr::BVar(0)));
    let m0: VExpr = app6(lift_c, alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a));
    quot_lhs_step5(u, v, alpha);
    quot_lhs_step4(u, v, alpha, r);
    quot_lhs_step3(u, v, alpha, r, beta);
    quot_lhs_step2(u, v, alpha, r, beta, f);
    quot_lhs_step1(u, v, alpha, r, beta, f, h);
    quot_lhs_step0(u, v, alpha, r, beta, f, h, a);
    inst6_chain(quot_lift_lhs_body(u, v), m5, m4, m3, m2, m1, m0, alpha, r, beta, f, h, a);
    by crush
}

law quot_rhs_step_lt(arg: VExpr, k: Nat)
    requires 2 < k
    ensures VExpr::App(VExpr::BVar(2), VExpr::BVar(0)).inst_at(arg, k)
        == VExpr::App(VExpr::BVar(2), VExpr::BVar(0))
{
    assert(0 < 2);
    assert(0 < k);
    inst_at_bvar_lt(2, arg, k);
    inst_at_bvar_lt(0, arg, k);
    inst_at_app_step(VExpr::BVar(2), VExpr::BVar(0), VExpr::BVar(2), VExpr::BVar(0), arg, k);
    by crush
}

law quot_rhs_step5(alpha: VExpr)
    ensures quot_lift_rhs_body().inst_at(alpha, 5) == VExpr::App(VExpr::BVar(2), VExpr::BVar(0))
{
    quot_rhs_step_lt(alpha, 5);
    by crush([quot_lift_rhs_body])
}

law quot_rhs_step2(f: VExpr)
    ensures VExpr::App(VExpr::BVar(2), VExpr::BVar(0)).inst_at(f, 2)
        == VExpr::App(f.lift_n(2, 0), VExpr::BVar(0))
{
    inst_at_bvar_eq(2, f);
    inst_at_bvar_lt(0, f, 2);
    inst_at_app_step(VExpr::BVar(2), VExpr::BVar(0), f.lift_n(2, 0), VExpr::BVar(0), f, 2);
    by crush
}

law quot_rhs_step1(f: VExpr, h: VExpr)
    ensures VExpr::App(f.lift_n(2, 0), VExpr::BVar(0)).inst_at(h, 1)
        == VExpr::App(f.lift_n(1, 0), VExpr::BVar(0))
{
    lift_n_step_inst(f, h, 1);
    inst_at_bvar_lt(0, h, 1);
    inst_at_app_step(f.lift_n(2, 0), VExpr::BVar(0), f.lift_n(1, 0), VExpr::BVar(0), h, 1);
    by crush
}

law quot_rhs_step0(f: VExpr, a: VExpr)
    ensures VExpr::App(f.lift_n(1, 0), VExpr::BVar(0)).inst_at(a, 0) == VExpr::App(f, a)
{
    inst_at_lift1_zero(f, a);
    inst_at_bvar_eq(0, a);
    lift_n_zero(a, 0);
    eq_trans_expr(VExpr::BVar(0).inst_at(a, 0), a.lift_n(0, 0), a);
    inst_at_app_step(f.lift_n(1, 0), VExpr::BVar(0), f, a, a, 0);
    by crush
}

law quot_lift_rhs_inst6(
    alpha: VExpr, r: VExpr, beta: VExpr, f: VExpr, h: VExpr, a: VExpr,
)
    ensures inst6(quot_lift_rhs_body(), alpha, r, beta, f, h, a) == VExpr::App(f, a)
{
    let base: VExpr = VExpr::App(VExpr::BVar(2), VExpr::BVar(0));
    let m2: VExpr = VExpr::App(f.lift_n(2, 0), VExpr::BVar(0));
    let m1: VExpr = VExpr::App(f.lift_n(1, 0), VExpr::BVar(0));
    quot_rhs_step5(alpha);
    quot_rhs_step_lt(r, 4);
    quot_rhs_step_lt(beta, 3);
    quot_rhs_step2(f);
    quot_rhs_step1(f, h);
    quot_rhs_step0(f, a);
    inst6_chain(quot_lift_rhs_body(), base, base, base, m2, m1, VExpr::App(f, a), alpha, r, beta, f, h, a);
    by crush
}

law quot_lift_defeq_inst_l_is_def_eq(
    env: VEnv, uvars: Nat, ctx: Seq<VExpr>, u: VLevel, v: VLevel,
)
    requires env.defeqs.contains(quot_lift_defeq())
    requires u.wf(uvars)
    requires v.wf(uvars)
    ensures IsDefEq(
        env, uvars, ctx,
        lam6(
            VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
            VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
            quot_lift_hyp(v), VExpr::BVar(4), quot_lift_lhs_body(u, v),
        ),
        lam6(
            VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
            VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
            quot_lift_hyp(v), VExpr::BVar(4), quot_lift_rhs_body(),
        ),
        forall6(
            VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
            VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
            quot_lift_hyp(v), VExpr::BVar(4), VExpr::BVar(3),
        ),
    )
{
    whnf_quot_lift_sound(env, uvars, ctx, u, v);
    quot_lift_defeq_inst_l(u, v);
    is_def_eq_rew(
        env, uvars, ctx,
        quot_lift_defeq().lhs.inst_l(levels_pair(u, v)),
        quot_lift_defeq().rhs.inst_l(levels_pair(u, v)),
        quot_lift_defeq().ty.inst_l(levels_pair(u, v)),
        lam6(
            VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
            VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
            quot_lift_hyp(v), VExpr::BVar(4), quot_lift_lhs_body(u, v),
        ),
        lam6(
            VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
            VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
            quot_lift_hyp(v), VExpr::BVar(4), quot_lift_rhs_body(),
        ),
        forall6(
            VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
            VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
            quot_lift_hyp(v), VExpr::BVar(4), VExpr::BVar(3),
        ),
    );
    by crush
}

law quot_lift_step1_applied(
    env: VEnv, uvars: Nat, ctx: Seq<VExpr>,
    u: VLevel, v: VLevel,
    alpha: VExpr, r: VExpr, beta: VExpr, f: VExpr, h: VExpr, a: VExpr,
)
    requires env.defeqs.contains(quot_lift_defeq())
    requires u.wf(uvars)
    requires v.wf(uvars)
    requires quot_lift_args_typed(env, uvars, ctx, u, v, alpha, r, beta, f, h, a)
    ensures IsDefEq(
        env, uvars, ctx,
        app6(
            lam6(
                VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
                VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
                quot_lift_hyp(v), VExpr::BVar(4), quot_lift_lhs_body(u, v),
            ),
            alpha, r, beta, f, h, a,
        ),
        app6(
            lam6(
                VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
                VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
                quot_lift_hyp(v), VExpr::BVar(4), quot_lift_rhs_body(),
            ),
            alpha, r, beta, f, h, a,
        ),
        beta,
    )
{
    quot_lift_defeq_inst_l_is_def_eq(env, uvars, ctx, u, v);
    app6_head_congr(
        env, uvars, ctx,
        lam6(
            VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
            VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
            quot_lift_hyp(v), VExpr::BVar(4), quot_lift_lhs_body(u, v),
        ),
        lam6(
            VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
            VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
            quot_lift_hyp(v), VExpr::BVar(4), quot_lift_rhs_body(),
        ),
        VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
        VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
        quot_lift_hyp(v), VExpr::BVar(4), VExpr::BVar(3),
        alpha, r, beta, f, h, a,
    );
    inst6_bvar3(alpha, r, beta, f, h, a);
    is_def_eq_rew_ty(
        env, uvars, ctx,
        app6(
            lam6(
                VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
                VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
                quot_lift_hyp(v), VExpr::BVar(4), quot_lift_lhs_body(u, v),
            ),
            alpha, r, beta, f, h, a,
        ),
        app6(
            lam6(
                VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
                VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
                quot_lift_hyp(v), VExpr::BVar(4), quot_lift_rhs_body(),
            ),
            alpha, r, beta, f, h, a,
        ),
        inst6(VExpr::BVar(3), alpha, r, beta, f, h, a),
        beta,
    );
    by crush
}

law quot_lift_step2_lhs_beta(
    env: VEnv, uvars: Nat, ctx: Seq<VExpr>,
    u: VLevel, v: VLevel,
    alpha: VExpr, r: VExpr, beta: VExpr, f: VExpr, h: VExpr, a: VExpr,
)
    requires quot_lift_args_typed(env, uvars, ctx, u, v, alpha, r, beta, f, h, a)
    requires quot_lift_bodies_typed(env, uvars, ctx, u, v, alpha, r, beta, f, h, a)
    ensures IsDefEq(
        env, uvars, ctx,
        app6(
            lam6(
                VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
                VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
                quot_lift_hyp(v), VExpr::BVar(4), quot_lift_lhs_body(u, v),
            ),
            alpha, r, beta, f, h, a,
        ),
        app6(
            VExpr::Const(quot_lift_name(), levels_pair(u, v)),
            alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a),
        ),
        beta,
    )
{
    beta6_sound(
        env, uvars, ctx,
        VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
        VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
        quot_lift_hyp(v), VExpr::BVar(4), quot_lift_lhs_body(u, v), VExpr::BVar(3),
        alpha, r, beta, f, h, a,
    );
    quot_lift_lhs_inst6(u, v, alpha, r, beta, f, h, a);
    inst6_bvar3(alpha, r, beta, f, h, a);
    is_def_eq_rew_rhs_ty(
        env, uvars, ctx,
        app6(
            lam6(
                VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
                VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
                quot_lift_hyp(v), VExpr::BVar(4), quot_lift_lhs_body(u, v),
            ),
            alpha, r, beta, f, h, a,
        ),
        inst6(quot_lift_lhs_body(u, v), alpha, r, beta, f, h, a),
        inst6(VExpr::BVar(3), alpha, r, beta, f, h, a),
        app6(
            VExpr::Const(quot_lift_name(), levels_pair(u, v)),
            alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a),
        ),
        beta,
    );
    by crush
}

law quot_lift_step3_rhs_beta(
    env: VEnv, uvars: Nat, ctx: Seq<VExpr>,
    u: VLevel, v: VLevel,
    alpha: VExpr, r: VExpr, beta: VExpr, f: VExpr, h: VExpr, a: VExpr,
)
    requires quot_lift_args_typed(env, uvars, ctx, u, v, alpha, r, beta, f, h, a)
    requires quot_lift_bodies_typed(env, uvars, ctx, u, v, alpha, r, beta, f, h, a)
    ensures IsDefEq(
        env, uvars, ctx,
        app6(
            lam6(
                VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
                VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
                quot_lift_hyp(v), VExpr::BVar(4), quot_lift_rhs_body(),
            ),
            alpha, r, beta, f, h, a,
        ),
        VExpr::App(f, a),
        beta,
    )
{
    beta6_sound(
        env, uvars, ctx,
        VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
        VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
        quot_lift_hyp(v), VExpr::BVar(4), quot_lift_rhs_body(), VExpr::BVar(3),
        alpha, r, beta, f, h, a,
    );
    quot_lift_rhs_inst6(alpha, r, beta, f, h, a);
    inst6_bvar3(alpha, r, beta, f, h, a);
    is_def_eq_rew_rhs_ty(
        env, uvars, ctx,
        app6(
            lam6(
                VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
                VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
                quot_lift_hyp(v), VExpr::BVar(4), quot_lift_rhs_body(),
            ),
            alpha, r, beta, f, h, a,
        ),
        inst6(quot_lift_rhs_body(), alpha, r, beta, f, h, a),
        inst6(VExpr::BVar(3), alpha, r, beta, f, h, a),
        VExpr::App(f, a),
        beta,
    );
    by crush
}

/// Full `Quot.lift` beta-computation soundness (`tc.tl::reduce_quot`):
/// `Quot.lift.{u,v} alpha r beta f h (Quot.mk.{u} alpha r a) ≡ VExpr::App(f, a) : beta`
/// proved via `Extra` + `AppDF` + `Beta` + `Symm` + `Trans`.
pub law whnf_quot_lift_beta_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    u: VLevel,
    v: VLevel,
    alpha: VExpr,
    r: VExpr,
    beta: VExpr,
    f: VExpr,
    h: VExpr,
    a: VExpr,
)
    requires env.defeqs.contains(quot_lift_defeq())
    requires u.wf(uvars)
    requires v.wf(uvars)
    requires quot_lift_args_typed(env, uvars, ctx, u, v, alpha, r, beta, f, h, a)
    requires quot_lift_bodies_typed(env, uvars, ctx, u, v, alpha, r, beta, f, h, a)
    ensures IsDefEq(
        env, uvars, ctx,
        app6(VExpr::Const(quot_lift_name(), levels_pair(u, v)), alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a)),
        VExpr::App(f, a),
        beta,
    )
{
    quot_lift_step1_applied(env, uvars, ctx, u, v, alpha, r, beta, f, h, a);
    quot_lift_step2_lhs_beta(env, uvars, ctx, u, v, alpha, r, beta, f, h, a);
    quot_lift_step3_rhs_beta(env, uvars, ctx, u, v, alpha, r, beta, f, h, a);
    is_def_eq_symm(
        env, uvars, ctx,
        app6(
            lam6(
                VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
                VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
                quot_lift_hyp(v), VExpr::BVar(4), quot_lift_lhs_body(u, v),
            ),
            alpha, r, beta, f, h, a,
        ),
        app6(
            VExpr::Const(quot_lift_name(), levels_pair(u, v)),
            alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a),
        ),
        beta,
    );
    is_def_eq_trans(
        env, uvars, ctx,
        app6(
            VExpr::Const(quot_lift_name(), levels_pair(u, v)),
            alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a),
        ),
        app6(
            lam6(
                VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
                VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
                quot_lift_hyp(v), VExpr::BVar(4), quot_lift_lhs_body(u, v),
            ),
            alpha, r, beta, f, h, a,
        ),
        app6(
            lam6(
                VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
                VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
                quot_lift_hyp(v), VExpr::BVar(4), quot_lift_rhs_body(),
            ),
            alpha, r, beta, f, h, a,
        ),
        beta,
    );
    is_def_eq_trans(
        env, uvars, ctx,
        app6(
            VExpr::Const(quot_lift_name(), levels_pair(u, v)),
            alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a),
        ),
        app6(
            lam6(
                VExpr::Sort(u), quot_rel(), VExpr::Sort(v),
                VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1)),
                quot_lift_hyp(v), VExpr::BVar(4), quot_lift_rhs_body(),
            ),
            alpha, r, beta, f, h, a,
        ),
        VExpr::App(f, a),
        beta,
    );
    by crush
}

/// `Quot.lift` computation preserves typing of the reduced `App(f, a) : beta`.
pub law whnf_quot_lift_preserves_type(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    u: VLevel,
    v: VLevel,
    alpha: VExpr,
    r: VExpr,
    beta: VExpr,
    f: VExpr,
    h: VExpr,
    a: VExpr,
)
    requires env.defeqs.contains(quot_lift_defeq())
    requires u.wf(uvars)
    requires v.wf(uvars)
    requires quot_lift_args_typed(env, uvars, ctx, u, v, alpha, r, beta, f, h, a)
    requires quot_lift_bodies_typed(env, uvars, ctx, u, v, alpha, r, beta, f, h, a)
    ensures HasType(env, uvars, ctx, VExpr::App(f, a), beta)
{
    whnf_quot_lift_beta_sound(env, uvars, ctx, u, v, alpha, r, beta, f, h, a);
    has_type_of_is_def_eq_rhs(
        env, uvars, ctx,
        app6(VExpr::Const(quot_lift_name(), levels_pair(u, v)), alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a)),
        VExpr::App(f, a),
        beta,
    );
    by crush
}

// ---- 2f. Projection Reduction (`whnf_proj_sound`, `whnf_proj_app_sound`) ----------------------------

/// Soundness of structure projection reduction (`tc.tl::reduce_proj`) via `IsDefEqDeriv::Extra`.
pub law whnf_proj_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    df: VDefEq,
    ls: Seq<VLevel>,
)
    requires env.defeqs.contains(df) && levels_wf(ls, uvars) && ls.len() == df.uvars
    ensures IsDefEq(env, uvars, ctx, df.lhs.inst_l(ls), df.rhs.inst_l(ls), df.ty.inst_l(ls))
{
    is_def_eq_extra(env, uvars, ctx, df, ls);
    by crush
}

/// Structure projection reduction applied to an argument via `Extra` + `AppDF`.
pub law whnf_proj_app_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    df: VDefEq,
    ls: Seq<VLevel>,
    arg: VExpr,
    dom: VExpr,
    body: VExpr,
)
    requires env.defeqs.contains(df)
    requires levels_wf(ls, uvars)
    requires ls.len() == df.uvars
    requires df.ty.inst_l(ls) == VExpr::ForallE(dom, body)
    requires HasType(env, uvars, ctx, arg, dom)
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::App(df.lhs.inst_l(ls), arg),
        VExpr::App(df.rhs.inst_l(ls), arg),
        body.inst(arg),
    )
{
    whnf_proj_sound(env, uvars, ctx, df, ls);
    is_def_eq_rew(
        env, uvars, ctx,
        df.lhs.inst_l(ls), df.rhs.inst_l(ls), df.ty.inst_l(ls),
        df.lhs.inst_l(ls), df.rhs.inst_l(ls), VExpr::ForallE(dom, body),
    );
    is_def_eq_app_head(
        env, uvars, ctx,
        df.lhs.inst_l(ls),
        df.rhs.inst_l(ls),
        arg, dom, body,
    );
    by crush
}

// ---- 2g. `Nat` Kernel Reduction via `bignat_sound` --------------------------------------------------

pub open(pub) ghost fn whnf_bytes_nat() -> Seq<u8> { Seq::from::<3usize>([78u8, 97u8, 116u8]) }
pub open(pub) ghost fn whnf_bytes_zero() -> Seq<u8> { Seq::from::<4usize>([122u8, 101u8, 114u8, 111u8]) }
pub open(pub) ghost fn whnf_bytes_succ() -> Seq<u8> { Seq::from::<4usize>([115u8, 117u8, 99u8, 99u8]) }
pub open(pub) ghost fn bytes_add() -> Seq<u8> { Seq::from::<3usize>([97u8, 100u8, 100u8]) }
pub open(pub) ghost fn bytes_sub() -> Seq<u8> { Seq::from::<3usize>([115u8, 117u8, 98u8]) }
pub open(pub) ghost fn bytes_mul() -> Seq<u8> { Seq::from::<3usize>([109u8, 117u8, 108u8]) }
pub open(pub) ghost fn bytes_shift_right() -> Seq<u8> {
    Seq::from::<10usize>([115u8, 104u8, 105u8, 102u8, 116u8, 82u8, 105u8, 103u8, 104u8, 116u8])
}

pub open(pub) ghost fn nat_type_name() -> VName { VName::Str(VName::Anon, whnf_bytes_nat()) }
pub open(pub) ghost fn whnf_nat_zero_name() -> VName { VName::Str(nat_type_name(), whnf_bytes_zero()) }
pub open(pub) ghost fn whnf_nat_succ_name() -> VName { VName::Str(nat_type_name(), whnf_bytes_succ()) }
pub open(pub) ghost fn nat_add_name() -> VName { VName::Str(nat_type_name(), bytes_add()) }
pub open(pub) ghost fn nat_sub_name() -> VName { VName::Str(nat_type_name(), bytes_sub()) }
pub open(pub) ghost fn nat_mul_name() -> VName { VName::Str(nat_type_name(), bytes_mul()) }
pub open(pub) ghost fn nat_shr_name() -> VName { VName::Str(nat_type_name(), bytes_shift_right()) }

/// Closed `Nat` type expression `Const(Nat, [])`.
pub open(pub) ghost fn nat_type_expr() -> VExpr {
    VExpr::Const(nat_type_name(), Seq::empty())
}

/// Canonical Peano numeral expression for `n: Nat` (`Nat.zero` / `Nat.succ`).
pub open(pub) ghost fn nat_expr(n: Nat) -> VExpr
    decreases n
{
    if n == 0 {
        VExpr::Const(whnf_nat_zero_name(), Seq::empty())
    } else {
        VExpr::App(VExpr::Const(whnf_nat_succ_name(), Seq::empty()), nat_expr(n - 1))
    }
}

/// Binary `Nat` arithmetic application `op (nat_expr a) (nat_expr b)`.
pub open(pub) ghost fn nat_op_app(op: VName, a: Nat, b: Nat) -> VExpr {
    VExpr::App(VExpr::App(VExpr::Const(op, Seq::empty()), nat_expr(a)), nat_expr(b))
}

/// Closed environment definitional equation `op (nat_expr a) (nat_expr b) ≡ nat_expr res : Nat`.
pub open(pub) ghost fn nat_op_defeq(op: VName, a: Nat, b: Nat, res: Nat) -> VDefEq {
    VDefEq {
        uvars: 0,
        lhs: nat_op_app(op, a, b),
        rhs: nat_expr(res),
        ty: nat_type_expr(),
    }
}

#[simp]
law levels_inst_empty(ls: Seq<VLevel>)
    ensures levels_inst(Seq::empty(), ls) == Seq::empty()
    by crush([levels_inst]);

#[simp]
law nat_expr_inst_l_empty(n: Nat)
    ensures nat_expr(n).inst_l(Seq::empty()) == nat_expr(n)
    decreases n
{
    if n == 0 {
        levels_inst_empty(Seq::empty());
        by crush([nat_expr, VExpr::inst_l])
    } else {
        nat_expr_inst_l_empty(n - 1);
        levels_inst_empty(Seq::empty());
        by crush([nat_expr, VExpr::inst_l])
    }
}

/// Instantiates a ground `nat_op_defeq(op, a, b, res)` into `IsDefEq`.
pub law whnf_nat_op_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    op: VName,
    a: Nat,
    b: Nat,
    res: Nat,
)
    requires env.defeqs.contains(nat_op_defeq(op, a, b, res))
    ensures IsDefEq(env, uvars, ctx, nat_op_app(op, a, b), nat_expr(res), nat_type_expr())
{
    let df: VDefEq = nat_op_defeq(op, a, b, res);
    assert(levels_wf(Seq::empty(), uvars)) by { by crush([levels_wf]) };
    assert(Seq::empty::<VLevel>().len() == df.uvars);
    is_def_eq_extra(env, uvars, ctx, df, Seq::empty());
    levels_inst_empty(Seq::empty());
    nat_expr_inst_l_empty(a);
    nat_expr_inst_l_empty(b);
    nat_expr_inst_l_empty(res);
    assert(df.lhs.inst_l(Seq::empty()) == nat_op_app(op, a, b)) by {
        by crush([nat_op_defeq, nat_op_app, VExpr::inst_l])
    };
    assert(df.rhs.inst_l(Seq::empty()) == nat_expr(res)) by {
        by crush([nat_op_defeq, VExpr::inst_l])
    };
    assert(df.ty.inst_l(Seq::empty()) == nat_type_expr()) by {
        by crush([nat_op_defeq, nat_type_expr, VExpr::inst_l])
    };
    is_def_eq_rew(
        env, uvars, ctx,
        df.lhs.inst_l(Seq::empty()), df.rhs.inst_l(Seq::empty()), df.ty.inst_l(Seq::empty()),
        nat_op_app(op, a, b), nat_expr(res), nat_type_expr(),
    );
    by crush
}

/// Soundness of `BigNat`-accelerated `Nat.add` reduction (`tc.tl::reduce_nat_op` + `bignat_add_sound`).
pub law whnf_nat_add_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    a: BigNat,
    b: BigNat,
)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(b))
        && env.defeqs.contains(nat_op_defeq(
            nat_add_name(), bignat_denote(a), bignat_denote(b),
            bignat_denote(a) + bignat_denote(b),
        ))
    ensures IsDefEq(
            env, uvars, ctx,
            nat_op_app(nat_add_name(), bignat_denote(a), bignat_denote(b)),
            nat_expr(limbs_denote(limbs_add(bignat_limbs(a), bignat_limbs(b)))),
            nat_type_expr(),
        )
        && bignat_wf(limbs_add(bignat_limbs(a), bignat_limbs(b)))
{
    bignat_add_sound(a, b);
    whnf_nat_op_sound(
        env, uvars, ctx,
        nat_add_name(), bignat_denote(a), bignat_denote(b),
        bignat_denote(a) + bignat_denote(b),
    );
    assert(nat_expr(bignat_denote(a) + bignat_denote(b))
        == nat_expr(limbs_denote(limbs_add(bignat_limbs(a), bignat_limbs(b)))));
    is_def_eq_rew(
        env, uvars, ctx,
        nat_op_app(nat_add_name(), bignat_denote(a), bignat_denote(b)),
        nat_expr(bignat_denote(a) + bignat_denote(b)),
        nat_type_expr(),
        nat_op_app(nat_add_name(), bignat_denote(a), bignat_denote(b)),
        nat_expr(limbs_denote(limbs_add(bignat_limbs(a), bignat_limbs(b)))),
        nat_type_expr(),
    );
    by crush
}

/// Soundness of `BigNat`-accelerated `Nat.sub` reduction (`tc.tl::reduce_nat_op` + `bignat_sub_sound`).
pub law whnf_nat_sub_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    a: BigNat,
    b: BigNat,
)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(b))
        && bignat_denote(a) >= bignat_denote(b)
        && env.defeqs.contains(nat_op_defeq(
            nat_sub_name(), bignat_denote(a), bignat_denote(b),
            bignat_denote(a) - bignat_denote(b),
        ))
    ensures IsDefEq(
            env, uvars, ctx,
            nat_op_app(nat_sub_name(), bignat_denote(a), bignat_denote(b)),
            nat_expr(limbs_denote(limbs_sub(bignat_limbs(a), bignat_limbs(b)))),
            nat_type_expr(),
        )
        && bignat_wf(limbs_sub(bignat_limbs(a), bignat_limbs(b)))
{
    bignat_sub_sound(a, b);
    whnf_nat_op_sound(
        env, uvars, ctx,
        nat_sub_name(), bignat_denote(a), bignat_denote(b),
        bignat_denote(a) - bignat_denote(b),
    );
    assert(nat_expr(bignat_denote(a) - bignat_denote(b))
        == nat_expr(limbs_denote(limbs_sub(bignat_limbs(a), bignat_limbs(b)))));
    is_def_eq_rew(
        env, uvars, ctx,
        nat_op_app(nat_sub_name(), bignat_denote(a), bignat_denote(b)),
        nat_expr(bignat_denote(a) - bignat_denote(b)),
        nat_type_expr(),
        nat_op_app(nat_sub_name(), bignat_denote(a), bignat_denote(b)),
        nat_expr(limbs_denote(limbs_sub(bignat_limbs(a), bignat_limbs(b)))),
        nat_type_expr(),
    );
    by crush
}

/// Soundness of `BigNat`-accelerated `Nat.mul` reduction (`tc.tl::reduce_nat_op` + `bignat_mul_sound`).
pub law whnf_nat_mul_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    a: BigNat,
    b: BigNat,
)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(b))
        && env.defeqs.contains(nat_op_defeq(
            nat_mul_name(), bignat_denote(a), bignat_denote(b),
            bignat_denote(a) * bignat_denote(b),
        ))
    ensures IsDefEq(
            env, uvars, ctx,
            nat_op_app(nat_mul_name(), bignat_denote(a), bignat_denote(b)),
            nat_expr(limbs_denote(limbs_mul(bignat_limbs(a), bignat_limbs(b)))),
            nat_type_expr(),
        )
        && bignat_wf(limbs_mul(bignat_limbs(a), bignat_limbs(b)))
{
    bignat_mul_sound(a, b);
    whnf_nat_op_sound(
        env, uvars, ctx,
        nat_mul_name(), bignat_denote(a), bignat_denote(b),
        bignat_denote(a) * bignat_denote(b),
    );
    assert(nat_expr(bignat_denote(a) * bignat_denote(b))
        == nat_expr(limbs_denote(limbs_mul(bignat_limbs(a), bignat_limbs(b)))));
    is_def_eq_rew(
        env, uvars, ctx,
        nat_op_app(nat_mul_name(), bignat_denote(a), bignat_denote(b)),
        nat_expr(bignat_denote(a) * bignat_denote(b)),
        nat_type_expr(),
        nat_op_app(nat_mul_name(), bignat_denote(a), bignat_denote(b)),
        nat_expr(limbs_denote(limbs_mul(bignat_limbs(a), bignat_limbs(b)))),
        nat_type_expr(),
    );
    by crush
}

/// Soundness of `BigNat`-accelerated `Nat.shiftRight` reduction (`tc.tl::reduce_nat_op` + `bignat_shr_sound`).
pub law whnf_nat_shr_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    a: BigNat,
    shift: BigNat,
)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(shift))
        && env.defeqs.contains(nat_op_defeq(
            nat_shr_name(), bignat_denote(a), bignat_denote(shift),
            bignat_denote(a) / pow2(bignat_denote(shift)),
        ))
    ensures IsDefEq(
            env, uvars, ctx,
            nat_op_app(nat_shr_name(), bignat_denote(a), bignat_denote(shift)),
            nat_expr(limbs_denote(limbs_shr(bignat_limbs(a), bignat_denote(shift)))),
            nat_type_expr(),
        )
        && bignat_wf(limbs_shr(bignat_limbs(a), bignat_denote(shift)))
{
    bignat_shr_sound(a, shift);
    whnf_nat_op_sound(
        env, uvars, ctx,
        nat_shr_name(), bignat_denote(a), bignat_denote(shift),
        bignat_denote(a) / pow2(bignat_denote(shift)),
    );
    assert(nat_expr(bignat_denote(a) / pow2(bignat_denote(shift)))
        == nat_expr(limbs_denote(limbs_shr(bignat_limbs(a), bignat_denote(shift)))));
    is_def_eq_rew(
        env, uvars, ctx,
        nat_op_app(nat_shr_name(), bignat_denote(a), bignat_denote(shift)),
        nat_expr(bignat_denote(a) / pow2(bignat_denote(shift))),
        nat_type_expr(),
        nat_op_app(nat_shr_name(), bignat_denote(a), bignat_denote(shift)),
        nat_expr(limbs_denote(limbs_shr(bignat_limbs(a), bignat_denote(shift)))),
        nat_type_expr(),
    );
    by crush
}

/// Large-shift specialization (`shift >= 65536`) of `Nat.shiftRight` reduction via `bignat_shr_gt_65536_sound`.
pub law whnf_nat_shr_gt_65536_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    a: BigNat,
    shift: BigNat,
)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(shift))
        && bignat_denote(shift) >= 65536
        && env.defeqs.contains(nat_op_defeq(
            nat_shr_name(), bignat_denote(a), bignat_denote(shift),
            bignat_denote(a) / pow2(bignat_denote(shift)),
        ))
    ensures IsDefEq(
            env, uvars, ctx,
            nat_op_app(nat_shr_name(), bignat_denote(a), bignat_denote(shift)),
            nat_expr(limbs_denote(limbs_shr(bignat_limbs(a), bignat_denote(shift)))),
            nat_type_expr(),
        )
        && bignat_wf(limbs_shr(bignat_limbs(a), bignat_denote(shift)))
        && (bignat_denote(shift) >= 32 * bignat_limbs(a).len()
            ==> limbs_shr(bignat_limbs(a), bignat_denote(shift)).len() == 0)
{
    bignat_shr_gt_65536_sound(a, shift);
    whnf_nat_op_sound(
        env, uvars, ctx,
        nat_shr_name(), bignat_denote(a), bignat_denote(shift),
        bignat_denote(a) / pow2(bignat_denote(shift)),
    );
    assert(nat_expr(bignat_denote(a) / pow2(bignat_denote(shift)))
        == nat_expr(limbs_denote(limbs_shr(bignat_limbs(a), bignat_denote(shift)))));
    is_def_eq_rew(
        env, uvars, ctx,
        nat_op_app(nat_shr_name(), bignat_denote(a), bignat_denote(shift)),
        nat_expr(bignat_denote(a) / pow2(bignat_denote(shift))),
        nat_type_expr(),
        nat_op_app(nat_shr_name(), bignat_denote(a), bignat_denote(shift)),
        nat_expr(limbs_denote(limbs_shr(bignat_limbs(a), bignat_denote(shift)))),
        nat_type_expr(),
    );
    by crush
}

// ---- Section 3: Multi-Step `whnf` Reduction Soundness (`WhnfStep`, `WhnfSteps`, Cache Monotonicity) -

/// Single-step weak-head reduction witness covering every reduction rule in `tc.tl::{whnf_core, whnf}`.
pub ghost enum WhnfStep {
    Refl,
    Beta(VExpr, VExpr, VExpr, VExpr),
    Delta(VDefVal, Seq<VLevel>),
    Iota(VRecRule, Nat, Seq<VLevel>),
    QuotLift(VLevel, VLevel, VExpr, VExpr, VExpr, VExpr, VExpr, VExpr),
    Proj(VDefEq, Seq<VLevel>),
    NatAccel(VName, Nat, Nat, Nat),
    AppHead(VExpr, VExpr, VExpr, VExpr, VExpr, WhnfStep),
    Conv(VExpr, VExpr, VLevel, WhnfStep),
}

/// Checks that `step` is a valid single weak-head reduction `e1 ~> e2 : ty` in `(env, uvars, ctx)`.
pub open(pub) ghost fn whnf_step_valid(
    step: WhnfStep,
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    e1: VExpr,
    e2: VExpr,
    ty: VExpr,
) -> Prop {
    match step {
        WhnfStep::Refl => e1 == e2 && HasType(env, uvars, ctx, e1, ty),
        WhnfStep::Beta(dom, body, cod, arg) =>
            (e1 == VExpr::App(VExpr::Lam(dom, body), arg)
                && e2 == body.inst(arg))
                && (ty == cod.inst(arg)
                    && (HasType(env, uvars, Seq::cons(dom, ctx), body, cod)
                        && HasType(env, uvars, ctx, arg, dom))),
        WhnfStep::Delta(dv, ls) =>
            ((env.defeqs.contains(dv.to_defeq())
                && levels_wf(ls, uvars))
                && ls.len() == dv.uvars)
                && ((e1 == VExpr::Const(dv.name, ls)
                    && e2 == dv.value.inst_l(ls))
                    && ty == dv.ty.inst_l(ls)),
        WhnfStep::Iota(rule, rec_uvars, ls) =>
            ((env.defeqs.contains(rule.to_defeq(rec_uvars))
                && levels_wf(ls, uvars))
                && ls.len() == rec_uvars)
                && ((e1 == rule.eq_lhs.inst_l(ls)
                    && e2 == rule.eq_rhs.inst_l(ls))
                    && ty == rule.eq_ty.inst_l(ls)),
        WhnfStep::QuotLift(u, v, alpha, r, beta, f, h, a) =>
            ((env.defeqs.contains(quot_lift_defeq())
                && (u.wf(uvars) && v.wf(uvars)))
                && (quot_lift_args_typed(env, uvars, ctx, u, v, alpha, r, beta, f, h, a)
                    && quot_lift_bodies_typed(env, uvars, ctx, u, v, alpha, r, beta, f, h, a)))
                && ((e1 == app6(
                    VExpr::Const(quot_lift_name(), levels_pair(u, v)),
                    alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a),
                )
                    && e2 == VExpr::App(f, a))
                    && ty == beta),
        WhnfStep::Proj(df, ls) =>
            ((env.defeqs.contains(df)
                && levels_wf(ls, uvars))
                && ls.len() == df.uvars)
                && ((e1 == df.lhs.inst_l(ls)
                    && e2 == df.rhs.inst_l(ls))
                    && ty == df.ty.inst_l(ls)),
        WhnfStep::NatAccel(op, a, b, res) =>
            (env.defeqs.contains(nat_op_defeq(op, a, b, res))
                && e1 == nat_op_app(op, a, b))
                && (e2 == nat_expr(res)
                    && ty == nat_type_expr()),
        WhnfStep::AppHead(f1, f2, arg, dom, body, sub) =>
            (e1 == VExpr::App(f1, arg)
                && e2 == VExpr::App(f2, arg))
                && (ty == body.inst(arg)
                    && (HasType(env, uvars, ctx, arg, dom)
                        && whnf_step_valid(sub, env, uvars, ctx, f1, f2, VExpr::ForallE(dom, body)))),
        WhnfStep::Conv(ty1, ty2, u, sub) =>
            ty == ty2
                && IsDefEq(env, uvars, ctx, ty1, ty2, VExpr::Sort(u))
                && whnf_step_valid(sub, env, uvars, ctx, e1, e2, ty1),
    }
}

/// Every single valid `whnf` reduction step implies declarative `IsDefEq`.
pub law whnf_step_sound(
    step: WhnfStep,
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    e1: VExpr,
    e2: VExpr,
    ty: VExpr,
)
    requires whnf_step_valid(step, env, uvars, ctx, e1, e2, ty)
    ensures IsDefEq(env, uvars, ctx, e1, e2, ty)
{
    match step {
        WhnfStep::Refl => {
            assert(e1 == e2 && HasType(env, uvars, ctx, e1, ty)) by {
                by crush([whnf_step_valid])
            };
            is_def_eq_rew(env, uvars, ctx, e1, e1, ty, e1, e2, ty);
            by crush
        }
        WhnfStep::Beta(dom, body, cod, arg) => {
            assert((e1 == VExpr::App(VExpr::Lam(dom, body), arg)
                && e2 == body.inst(arg))
                && (ty == cod.inst(arg)
                    && (HasType(env, uvars, Seq::cons(dom, ctx), body, cod)
                        && HasType(env, uvars, ctx, arg, dom)))) by {
                by crush([whnf_step_valid])
            };
            whnf_beta_sound(env, uvars, ctx, dom, body, cod, arg);
            is_def_eq_rew(
                env, uvars, ctx,
                VExpr::App(VExpr::Lam(dom, body), arg), body.inst(arg), cod.inst(arg),
                e1, e2, ty,
            );
            by crush
        }
        WhnfStep::Delta(dv, ls) => {
            assert(((env.defeqs.contains(dv.to_defeq())
                && levels_wf(ls, uvars))
                && ls.len() == dv.uvars)
                && ((e1 == VExpr::Const(dv.name, ls)
                    && e2 == dv.value.inst_l(ls))
                    && ty == dv.ty.inst_l(ls))) by {
                by crush([whnf_step_valid])
            };
            whnf_delta_sound(env, uvars, ctx, dv, ls);
            is_def_eq_rew(
                env, uvars, ctx,
                VExpr::Const(dv.name, ls), dv.value.inst_l(ls), dv.ty.inst_l(ls),
                e1, e2, ty,
            );
            by crush
        }
        WhnfStep::Iota(rule, rec_uvars, ls) => {
            assert(((env.defeqs.contains(rule.to_defeq(rec_uvars))
                && levels_wf(ls, uvars))
                && ls.len() == rec_uvars)
                && ((e1 == rule.eq_lhs.inst_l(ls)
                    && e2 == rule.eq_rhs.inst_l(ls))
                    && ty == rule.eq_ty.inst_l(ls))) by {
                by crush([whnf_step_valid])
            };
            whnf_iota_sound(env, uvars, ctx, rule, rec_uvars, ls);
            is_def_eq_rew(
                env, uvars, ctx,
                rule.eq_lhs.inst_l(ls), rule.eq_rhs.inst_l(ls), rule.eq_ty.inst_l(ls),
                e1, e2, ty,
            );
            by crush
        }
        WhnfStep::QuotLift(u, v, alpha, r, beta, f, h, a) => {
            assert(((env.defeqs.contains(quot_lift_defeq())
                && (u.wf(uvars) && v.wf(uvars)))
                && (quot_lift_args_typed(env, uvars, ctx, u, v, alpha, r, beta, f, h, a)
                    && quot_lift_bodies_typed(env, uvars, ctx, u, v, alpha, r, beta, f, h, a)))
                && ((e1 == app6(
                    VExpr::Const(quot_lift_name(), levels_pair(u, v)),
                    alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a),
                )
                    && e2 == VExpr::App(f, a))
                    && ty == beta)) by {
                by crush([whnf_step_valid])
            };
            whnf_quot_lift_beta_sound(env, uvars, ctx, u, v, alpha, r, beta, f, h, a);
            is_def_eq_rew(
                env, uvars, ctx,
                app6(
                    VExpr::Const(quot_lift_name(), levels_pair(u, v)),
                    alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a),
                ),
                VExpr::App(f, a), beta,
                e1, e2, ty,
            );
            by crush
        }
        WhnfStep::Proj(df, ls) => {
            assert(((env.defeqs.contains(df)
                && levels_wf(ls, uvars))
                && ls.len() == df.uvars)
                && ((e1 == df.lhs.inst_l(ls)
                    && e2 == df.rhs.inst_l(ls))
                    && ty == df.ty.inst_l(ls))) by {
                by crush([whnf_step_valid])
            };
            whnf_proj_sound(env, uvars, ctx, df, ls);
            is_def_eq_rew(
                env, uvars, ctx,
                df.lhs.inst_l(ls), df.rhs.inst_l(ls), df.ty.inst_l(ls),
                e1, e2, ty,
            );
            by crush
        }
        WhnfStep::NatAccel(op, a, b, res) => {
            assert((env.defeqs.contains(nat_op_defeq(op, a, b, res))
                && e1 == nat_op_app(op, a, b))
                && (e2 == nat_expr(res)
                    && ty == nat_type_expr())) by {
                by crush([whnf_step_valid])
            };
            whnf_nat_op_sound(env, uvars, ctx, op, a, b, res);
            is_def_eq_rew(
                env, uvars, ctx,
                nat_op_app(op, a, b), nat_expr(res), nat_type_expr(),
                e1, e2, ty,
            );
            by crush
        }
        WhnfStep::AppHead(f1, f2, arg, dom, body, sub) => {
            assert((e1 == VExpr::App(f1, arg)
                && e2 == VExpr::App(f2, arg))
                && (ty == body.inst(arg)
                    && (HasType(env, uvars, ctx, arg, dom)
                        && whnf_step_valid(sub, env, uvars, ctx, f1, f2, VExpr::ForallE(dom, body))))) by {
                by crush([whnf_step_valid])
            };
            whnf_step_sound(sub, env, uvars, ctx, f1, f2, VExpr::ForallE(dom, body));
            is_def_eq_app_head(env, uvars, ctx, f1, f2, arg, dom, body);
            is_def_eq_rew(
                env, uvars, ctx,
                VExpr::App(f1, arg), VExpr::App(f2, arg), body.inst(arg),
                e1, e2, ty,
            );
            by crush
        }
        WhnfStep::Conv(ty1, ty2, u, sub) => {
            assert(ty == ty2
                && IsDefEq(env, uvars, ctx, ty1, ty2, VExpr::Sort(u))
                && whnf_step_valid(sub, env, uvars, ctx, e1, e2, ty1)) by {
                by crush([whnf_step_valid])
            };
            whnf_step_sound(sub, env, uvars, ctx, e1, e2, ty1);
            is_def_eq_conv(env, uvars, ctx, e1, e2, ty1, ty2, u);
            is_def_eq_rew(env, uvars, ctx, e1, e2, ty2, e1, e2, ty);
            by crush
        }
    }
}

/// Arbitrary-length multi-step `whnf_core` + `whnf` reduction chain witness.
pub ghost enum WhnfSteps {
    Done(VExpr),
    Step(VExpr, VExpr, VExpr, WhnfStep, WhnfSteps),
}

/// Checks that `steps` is a valid multi-step weak-head reduction chain `e1 ~>* e2 : ty`.
pub open(pub) ghost fn whnf_steps_valid(
    steps: WhnfSteps,
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    e1: VExpr,
    e2: VExpr,
    ty: VExpr,
) -> Prop {
    match steps {
        WhnfSteps::Done(e) => e1 == e && e2 == e && HasType(env, uvars, ctx, e, ty),
        WhnfSteps::Step(a, b, c, st, rest) =>
            e1 == a && e2 == c
                && whnf_step_valid(st, env, uvars, ctx, a, b, ty)
                && whnf_steps_valid(rest, env, uvars, ctx, b, c, ty),
    }
}

/// Soundness of arbitrary multi-step `whnf_core` + `whnf` reduction chains.
pub law whnf_steps_sound(
    steps: WhnfSteps,
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    e1: VExpr,
    e2: VExpr,
    ty: VExpr,
)
    requires whnf_steps_valid(steps, env, uvars, ctx, e1, e2, ty)
    ensures IsDefEq(env, uvars, ctx, e1, e2, ty)
{
    match steps {
        WhnfSteps::Done(e) => {
            assert(e1 == e && e2 == e && HasType(env, uvars, ctx, e, ty)) by {
                by crush([whnf_steps_valid])
            };
            is_def_eq_rew(env, uvars, ctx, e, e, ty, e1, e2, ty);
            by crush
        }
        WhnfSteps::Step(a, b, c, st, rest) => {
            assert(e1 == a && e2 == c
                && whnf_step_valid(st, env, uvars, ctx, a, b, ty)
                && whnf_steps_valid(rest, env, uvars, ctx, b, c, ty)) by {
                by crush([whnf_steps_valid])
            };
            whnf_step_sound(st, env, uvars, ctx, a, b, ty);
            whnf_steps_sound(rest, env, uvars, ctx, b, c, ty);
            is_def_eq_trans(env, uvars, ctx, a, b, c, ty);
            is_def_eq_rew(env, uvars, ctx, a, c, ty, e1, e2, ty);
            by crush
        }
    }
}

/// Multi-step `whnf` reduction preserves typing (`HasType(env, uvars, ctx, e2, ty)`).
pub law whnf_preserves_has_type(
    steps: WhnfSteps,
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    e1: VExpr,
    e2: VExpr,
    ty: VExpr,
)
    requires whnf_steps_valid(steps, env, uvars, ctx, e1, e2, ty)
    ensures HasType(env, uvars, ctx, e2, ty)
{
    whnf_steps_sound(steps, env, uvars, ctx, e1, e2, ty);
    has_type_of_is_def_eq_rhs(env, uvars, ctx, e1, e2, ty);
    by crush
}

/// Multi-step head reduction under an arbitrary-length typed application spine.
pub law whnf_steps_spine_sound(
    steps: WhnfSteps,
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    f1: VExpr,
    f2: VExpr,
    head_ty: VExpr,
    args: Seq<VExpr>,
    out_ty: VExpr,
)
    requires whnf_steps_valid(steps, env, uvars, ctx, f1, f2, head_ty)
        && AppSpineValid(env, uvars, ctx, head_ty, args, out_ty)
    ensures IsDefEq(env, uvars, ctx, apps(f1, args), apps(f2, args), out_ty)
{
    whnf_steps_sound(steps, env, uvars, ctx, f1, f2, head_ty);
    is_def_eq_spine_congr(env, uvars, ctx, f1, f2, head_ty, args, out_ty);
    by crush
}

/// Soundness of `whnf_cache_closed` across monotone environment extensions (`env1 <= env2`).
pub law whnf_cache_sound(
    steps: WhnfSteps,
    env1: VEnv,
    env2: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    e: VExpr,
    e_out: VExpr,
    ty: VExpr,
)
    requires env1.le(env2) && whnf_steps_valid(steps, env1, uvars, ctx, e, e_out, ty)
    ensures IsDefEq(env2, uvars, ctx, e, e_out, ty)
{
    whnf_steps_sound(steps, env1, uvars, ctx, e, e_out, ty);
    is_def_eq_env_mono(env1, env2, uvars, ctx, e, e_out, ty);
    by crush
}
