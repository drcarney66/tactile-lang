//! Soundness proofs for weak-head normal form (`whnf_core` & `whnf`) reduction rules
//! (`kernel/proofs/whnf_sound.tl`).
//!
//! Proves that every reduction rule executed by `kernel/tc.tl::{whnf_core, whnf}` —
//! beta, delta constant unfolding, zeta (`LetE`) & `MData` erasure, recursor `iota`,
//! `Quot.lift` computation, structure projection, `BigNat`-accelerated `Nat` arithmetic
//! (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.shiftLeft`, `Nat.shiftRight`), head/spine congruence, type
//! conversion, arbitrary multi-step reduction chains, and closed-term cache monotonicity —
//! is sound with respect to declarative `crate::spec::typing::IsDefEq`.
//!
//! 100% ghost-only: zero executable items, zero new `open` exec functions, and zero upward crate edges.

use crate::bignat::{BigNat, MAX_SHIFT_BITS};
use crate::proofs::bignat_sound::{
    bignat_add_sound, bignat_denote, bignat_limbs, bignat_mul_sound, bignat_shl_sound, bignat_shr_gt_65536_sound,
    bignat_shr_sound, bignat_sub_sound, bignat_wf, limbs_add, limbs_denote, limbs_mul, limbs_shl, limbs_shr,
    limbs_sub, nat_div_one, nat_le_trans, nat_lt_of_le_ne, nat_pos_of_ne_zero, pow2,
};
use crate::proofs::expr_sound::{nat_add_sub_cancel, nat_sub1_add1, nat_sub_add_cancel, nat_sub_self};
use crate::spec::env::{
    Matches, PatCheck, PatPath, PatRHS, Pattern, SimplePattern, VDefEq, VDefVal, VEnv, VPatCheck, VPatRule, VRecRule,
    VRecursor, holes_app, holes_const, holes_var, hole_value, iotaPaths, iotaRHS, iotaRHS_prime, iota_ctor_paths,
    iota_fold, iota_rec_paths, varN_pathOf,
    eq_app, eq_name, quot_lift_defeq, quot_lift_name, quot_lift_tele, quot_mk_app, quot_mk_name, quot_rel,
    VProjectionEntry, VProjectionInfo, VConstant,
};
use crate::spec::expr::{VExpr, closed_inst_at_noop, lift_n_zero, liftVar};
use crate::spec::level::{VLevel, VName, levels_equiv, levels_inst, levels_wf, seq_level_get_or};
use crate::spec::typing::{
    HasType, IsDefEq, IsDefEqU, is_def_eq_env_mono, nat_name, nat_succ_name, nat_zero_name,
};
use lang::option::Option;
use lang::ghost_num::{Nat, Prop};
use lang::seq::Seq;
use std::alloc::string::String;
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

/// Symmetry of `IsDefEq` (rule `symm`).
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
{
    IsDefEq::symm(env, uvars, ctx, a, b, ty);
}

/// Transitivity of `IsDefEq` (rule `trans`).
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
{
    IsDefEq::trans(env, uvars, ctx, a, b, ty, c);
}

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

/// Type conversion for `IsDefEq` (rule `defeqDF`).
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
    requires IsDefEq(env, uvars, ctx, ty1, ty2, VExpr::sort(u))
        && IsDefEq(env, uvars, ctx, e1, e2, ty1)
    ensures IsDefEq(env, uvars, ctx, e1, e2, ty2)
{
    IsDefEq::defeqDF(env, uvars, ctx, ty1, ty2, u, e1, e2);
}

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
    requires IsDefEq(env, uvars, ctx, ty1, ty2, VExpr::sort(u))
        && HasType(env, uvars, ctx, e, ty1)
    ensures HasType(env, uvars, ctx, e, ty2)
    by crush([HasType, is_def_eq_conv]);

/// Full application congruence (rule `appDF`).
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
    requires IsDefEq(env, uvars, ctx, f1, f2, VExpr::forallE(dom, body))
        && IsDefEq(env, uvars, ctx, a1, a2, dom)
    ensures IsDefEq(env, uvars, ctx, VExpr::app(f1, a1), VExpr::app(f2, a2), body.inst(a1))
{
    IsDefEq::appDF(env, uvars, ctx, f1, f2, dom, body, a1, a2);
}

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
    requires IsDefEq(env, uvars, ctx, f1, f2, VExpr::forallE(dom, body))
        && HasType(env, uvars, ctx, a, dom)
    ensures IsDefEq(env, uvars, ctx, VExpr::app(f1, a), VExpr::app(f2, a), body.inst(a))
    by crush([HasType, is_def_eq_app_congr]);

// ---- Spine Application Congruence (`VExpr::mkApps(f, args)`) -------------------------------------------------

/// Empty spine application is the head itself.
#[simp]
pub law apps_empty(f: VExpr)
    ensures VExpr::mkApps(f, Seq::empty()) == f
    by crush([VExpr::mkApps, Seq::fold]);

/// Consing one argument onto `apps` associates into the head application.
#[simp]
pub law apps_cons(f: VExpr, a: VExpr, rest: Seq<VExpr>)
    ensures VExpr::mkApps(f, Seq::cons(a, rest)) == VExpr::mkApps(VExpr::app(f, a), rest)
    by crush([VExpr::mkApps, Seq::fold]);

/// Pushing one trailing argument onto `apps` wraps an outer `VExpr::app`.
pub law apps_push(f: VExpr, args: Seq<VExpr>, a: VExpr)
    ensures VExpr::mkApps(f, args.push(a)) == VExpr::app(VExpr::mkApps(f, args), a)
    decreases args.len()
{
    if args.len() == 0 {
        assert(args == Seq::empty());
        assert(args.push(a) == Seq::cons(a, Seq::empty()));
        apps_empty(f);
        apps_cons(f, a, Seq::empty());
        apps_empty(VExpr::app(f, a));
        by crush
    } else {
        let hd: VExpr = args.index_at(0);
        let tl: Seq<VExpr> = args.subrange(1, args.len());
        assert(args == Seq::cons(hd, tl));
        assert(args.push(a) == Seq::cons(hd, tl.push(a)));
        apps_cons(f, hd, tl);
        apps_cons(f, hd, tl.push(a));
        apps_push(VExpr::app(f, hd), tl, a);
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
                && head_ty == VExpr::forallE(dom, body)
                && HasType(env, uvars, ctx, a, dom)
                && app_spine_valid(sub, env, uvars, ctx, body.inst(a), rest, out_ty),
        AppSpine::Conv(ty1, ty2, u, sub) =>
            head_ty == ty1
                && IsDefEq(env, uvars, ctx, ty1, ty2, VExpr::sort(u))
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
    ensures IsDefEq(env, uvars, ctx, VExpr::mkApps(f1, args), VExpr::mkApps(f2, args), out_ty)
{
    match spine {
        AppSpine::Nil(ty) => {
            assert(args == Seq::empty() && head_ty == ty && out_ty == ty) by {
                by crush([app_spine_valid])
            };
            apps_empty(f1);
            apps_empty(f2);
            is_def_eq_rew(env, uvars, ctx, f1, f2, head_ty, VExpr::mkApps(f1, args), VExpr::mkApps(f2, args), out_ty);
            by crush
        }
        AppSpine::Cons(a, rest, dom, body, sub) => {
            assert(args == Seq::cons(a, rest)) by { by crush([app_spine_valid]) };
            assert(head_ty == VExpr::forallE(dom, body)) by { by crush([app_spine_valid]) };
            assert(HasType(env, uvars, ctx, a, dom)) by { by crush([app_spine_valid]) };
            assert(app_spine_valid(sub, env, uvars, ctx, body.inst(a), rest, out_ty)) by {
                by crush([app_spine_valid])
            };
            is_def_eq_rew(env, uvars, ctx, f1, f2, head_ty, f1, f2, VExpr::forallE(dom, body));
            is_def_eq_app_head(env, uvars, ctx, f1, f2, a, dom, body);
            is_def_eq_spine_congr_ind(
                sub, env, uvars, ctx,
                VExpr::app(f1, a), VExpr::app(f2, a),
                body.inst(a), rest, out_ty,
            );
            apps_cons(f1, a, rest);
            apps_cons(f2, a, rest);
            assert(VExpr::mkApps(VExpr::app(f1, a), rest) == VExpr::mkApps(f1, args));
            assert(VExpr::mkApps(VExpr::app(f2, a), rest) == VExpr::mkApps(f2, args));
            is_def_eq_rew(
                env, uvars, ctx,
                VExpr::mkApps(VExpr::app(f1, a), rest), VExpr::mkApps(VExpr::app(f2, a), rest), out_ty,
                VExpr::mkApps(f1, args), VExpr::mkApps(f2, args), out_ty,
            );
            by crush
        }
        AppSpine::Conv(ty1, ty2, u, sub) => {
            assert(head_ty == ty1) by { by crush([app_spine_valid]) };
            assert(IsDefEq(env, uvars, ctx, ty1, ty2, VExpr::sort(u))) by { by crush([app_spine_valid]) };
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
/// `VExpr::mkApps(f1, args)` to `VExpr::mkApps(f2, args)` preserves `IsDefEq`.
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
    ensures IsDefEq(env, uvars, ctx, VExpr::mkApps(f1, args), VExpr::mkApps(f2, args), out_ty)
    by crush([AppSpineValid, is_def_eq_spine_congr_ind]);

// ---- Section 2: Individual `whnf` Reduction Rules Soundness -----------------------------------------

// ---- 2a. Beta Reduction (`whnf_beta_sound`, `whnf_beta_preserves_type`, `whnf_beta_app_sound`) ------

/// Soundness of single-step beta reduction (rule `beta`).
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
        VExpr::app(VExpr::lam(dom, body), arg),
        body.inst(arg),
        cod.inst(arg),
    )
{
    IsDefEq::beta(env, uvars, ctx, dom, body, cod, arg);
    by crush([HasType])
}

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
        VExpr::app(VExpr::lam(dom, body), arg),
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
        && cod.inst(arg) == VExpr::forallE(edom, ecod)
        && HasType(env, uvars, ctx, extra, edom)
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::app(VExpr::app(VExpr::lam(dom, body), arg), extra),
        VExpr::app(body.inst(arg), extra),
        ecod.inst(extra),
    )
{
    whnf_beta_sound(env, uvars, ctx, dom, body, cod, arg);
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::app(VExpr::lam(dom, body), arg), body.inst(arg), cod.inst(arg),
        VExpr::app(VExpr::lam(dom, body), arg), body.inst(arg), VExpr::forallE(edom, ecod),
    );
    is_def_eq_app_head(
        env, uvars, ctx,
        VExpr::app(VExpr::lam(dom, body), arg),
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
        VExpr::mkApps(VExpr::app(VExpr::lam(dom, body), arg), trailing),
        VExpr::mkApps(body.inst(arg), trailing),
        out_ty,
    )
{
    whnf_beta_sound(env, uvars, ctx, dom, body, cod, arg);
    is_def_eq_spine_congr(
        env, uvars, ctx,
        VExpr::app(VExpr::lam(dom, body), arg),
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
    ensures levels_inst(VLevel::params(ls.len()), ls) == ls
{
    let ps: Seq<VLevel> = VLevel::params(ls.len());
    let out: Seq<VLevel> = levels_inst(ps, ls);
    assert(out.len() == ls.len());
    assert(forall i: Nat { i < out.len() ==> out.index_at(i) == ls.index_at(i) }) by {
        forall i: Nat {
            if i < out.len() {
                assert(i < ps.len());
                assert(ps.index_at(i) == VLevel::param(i));
                assert(out.index_at(i) == ps.index_at(i).inst(ls));
                assert(VLevel::param(i).inst(ls) == seq_level_get_or(ls, i));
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

/// Instantiating any environment definitional equation `df ∈ env.defeqs` at well-formed levels `ls`.
pub law is_def_eq_extra(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    df: VDefEq,
    ls: Seq<VLevel>,
)
    requires env.defeqs.contains(df) && levels_wf(ls, uvars) && ls.len() == df.uvars
    ensures IsDefEq(env, uvars, ctx, df.lhs.instL(ls), df.rhs.instL(ls), df.r#type.instL(ls))
{
    IsDefEq::extra(env, uvars, ctx, df, ls);
}

/// Soundness of delta constant unfolding (`tc.tl::try_unfold_defn`).
pub law whnf_delta_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    dv: VDefVal,
    ls: Seq<VLevel>,
)
    requires env.defeqs.contains(dv.toDefEq()) && levels_wf(ls, uvars) && ls.len() == dv.toVConstVal.toVConstant.uvars
    ensures IsDefEq(env, uvars, ctx, VExpr::r#const(dv.toVConstVal.name, ls), dv.value.instL(ls), dv.toVConstVal.toVConstant.r#type.instL(ls))
{
    let df: VDefEq = dv.toDefEq();
    is_def_eq_extra(env, uvars, ctx, df, ls);
    levels_inst_level_params(ls);
    assert(df.lhs.instL(ls) == VExpr::r#const(dv.toVConstVal.name, levels_inst(VLevel::params(dv.toVConstVal.toVConstant.uvars), ls))) by {
        by crush([VDefVal::toDefEq, VExpr::instL])
    };
    assert(VLevel::params(dv.toVConstVal.toVConstant.uvars) == VLevel::params(ls.len()));
    assert(levels_inst(VLevel::params(dv.toVConstVal.toVConstant.uvars), ls) == levels_inst(VLevel::params(ls.len()), ls));
    assert(levels_inst(VLevel::params(dv.toVConstVal.toVConstant.uvars), ls) == ls);
    assert(VExpr::r#const(dv.toVConstVal.name, levels_inst(VLevel::params(dv.toVConstVal.toVConstant.uvars), ls)) == VExpr::r#const(dv.toVConstVal.name, ls));
    assert(df.lhs.instL(ls) == VExpr::r#const(dv.toVConstVal.name, ls));
    assert(df.rhs.instL(ls) == dv.value.instL(ls)) by { by crush([VDefVal::toDefEq]) };
    assert(df.r#type.instL(ls) == dv.toVConstVal.toVConstant.r#type.instL(ls)) by { by crush([VDefVal::toDefEq]) };
    is_def_eq_rew(
        env, uvars, ctx,
        df.lhs.instL(ls), df.rhs.instL(ls), df.r#type.instL(ls),
        VExpr::r#const(dv.toVConstVal.name, ls), dv.value.instL(ls), dv.toVConstVal.toVConstant.r#type.instL(ls),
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
    requires env.defeqs.contains(dv.toDefEq()) && levels_wf(ls, uvars) && ls.len() == dv.toVConstVal.toVConstant.uvars
    ensures HasType(env, uvars, ctx, dv.value.instL(ls), dv.toVConstVal.toVConstant.r#type.instL(ls))
{
    whnf_delta_sound(env, uvars, ctx, dv, ls);
    has_type_of_is_def_eq_rhs(
        env, uvars, ctx,
        VExpr::r#const(dv.toVConstVal.name, ls),
        dv.value.instL(ls),
        dv.toVConstVal.toVConstant.r#type.instL(ls),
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
    requires env.defeqs.contains(dv.toDefEq())
        && levels_wf(ls, uvars)
        && ls.len() == dv.toVConstVal.toVConstant.uvars
        && dv.toVConstVal.toVConstant.r#type.instL(ls) == VExpr::forallE(dom, body)
        && HasType(env, uvars, ctx, arg, dom)
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::app(VExpr::r#const(dv.toVConstVal.name, ls), arg),
        VExpr::app(dv.value.instL(ls), arg),
        body.inst(arg),
    )
{
    whnf_delta_sound(env, uvars, ctx, dv, ls);
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::r#const(dv.toVConstVal.name, ls), dv.value.instL(ls), dv.toVConstVal.toVConstant.r#type.instL(ls),
        VExpr::r#const(dv.toVConstVal.name, ls), dv.value.instL(ls), VExpr::forallE(dom, body),
    );
    is_def_eq_app_head(
        env, uvars, ctx,
        VExpr::r#const(dv.toVConstVal.name, ls),
        dv.value.instL(ls),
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
    requires env.defeqs.contains(dv.toDefEq())
        && levels_wf(ls, uvars)
        && ls.len() == dv.toVConstVal.toVConstant.uvars
        && AppSpineValid(env, uvars, ctx, dv.toVConstVal.toVConstant.r#type.instL(ls), args, out_ty)
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::mkApps(VExpr::r#const(dv.toVConstVal.name, ls), args),
        VExpr::mkApps(dv.value.instL(ls), args),
        out_ty,
    )
{
    whnf_delta_sound(env, uvars, ctx, dv, ls);
    is_def_eq_spine_congr(
        env, uvars, ctx,
        VExpr::r#const(dv.toVConstVal.name, ls),
        dv.value.instL(ls),
        dv.toVConstVal.toVConstant.r#type.instL(ls), args, out_ty,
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
    VExpr::app(VExpr::lam(dom, body), val)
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

// ---- 2d. Recursor `iota` Reduction (`whnf_iota_sound`) -----------------------------------------------
//
// `VEnv::add_rec_rule` registers each recursor rule as a `pats` entry, as lean4lean's `addInduct`
// does, so `tc.tl::reduce_recursor` is a `pat` step. Its match is built here.

/// The rule `add_rec_rule` registers for `ru` of `r`.
pub open(pub) ghost fn iota_rule(r: VRecursor, ru: VRecRule) -> VPatRule {
    VPatRule {
        pattern: SimplePattern::iota(r.toVConstVal.name, r.getMajorIdx(), ru.ctor, ru.ctorParams + ru.nfields).toPattern(),
        rhs: iotaRHS(r.numParams, r.numMotives, r.numMinors, r.numIndices, ru.ctorParams, ru.nfields, ru.rhs),
        check: PatCheck::r#true,
    }
}

/// `iota_rule` is what `add_rec_rule` registers, at the pattern `p` and template `t`.
pub law add_rec_rule_iota(env: VEnv, r: VRecursor, ru: VRecRule, p: Pattern, t: PatRHS)
    requires ru.rhs.closedN_dec(0)
    requires p == SimplePattern::iota(r.toVConstVal.name, r.getMajorIdx(), ru.ctor, ru.ctorParams + ru.nfields).toPattern()
    requires t == iotaRHS(r.numParams, r.numMotives, r.numMinors, r.numIndices, ru.ctorParams, ru.nfields, ru.rhs)
    ensures env.add_rec_rule(r, ru) == Option::Some(env.add_pat(p, t, PatCheck::r#true))
    ensures iota_rule(r, ru) == (VPatRule { pattern: p, rhs: t, check: PatCheck::r#true })
{
    assert(env.add_rec_rule(r, ru) == Option::Some(env.add_pat(p, t, PatCheck::r#true))) by {
        by crush([VEnv::add_rec_rule])
    };
    by crush([iota_rule])
}

/// The redex `r.{ls} rec_args (ctor.{ctor_ls} ctor_args)`.
pub open(pub) ghost fn iota_redex(
    r: VName, ls: Seq<VLevel>, rec_args: Seq<VExpr>, ctor: VName, ctor_ls: Seq<VLevel>, ctor_args: Seq<VExpr>,
) -> VExpr {
    VExpr::app(VExpr::mkApps(VExpr::r#const(r, ls), rec_args), VExpr::mkApps(VExpr::r#const(ctor, ctor_ls), ctor_args))
}

/// Its reduct: the rule's template on the recursor's parameters, motives and minors (`prefix`) and
/// on the constructor's fields.
pub open(pub) ghost fn iota_reduct(rhs: VExpr, ls: Seq<VLevel>, prefix: Seq<VExpr>, fields: Seq<VExpr>) -> VExpr {
    VExpr::mkApps(VExpr::mkApps(rhs.instL(ls), prefix), fields)
}

/// `args[i]`, or `bvar 0` past the end.
pub open(pub) ghost fn arg_at(args: Seq<VExpr>, i: Nat) -> VExpr {
    if i < args.len() { args.index_at(i) } else { VExpr::bvar(0) }
}

/// The first `n` of `args`, built from the back (padded with `bvar 0` past the end).
pub open(pub) ghost fn take_n(args: Seq<VExpr>, n: Nat) -> Seq<VExpr>
    decreases n
{
    if n == 0 { Seq::empty() } else { take_n(args, n - 1).push(arg_at(args, n - 1)) }
}

law take_n_zero(args: Seq<VExpr>)
    ensures take_n(args, 0) == Seq::empty()
    by crush([take_n]);

law take_n_succ(args: Seq<VExpr>, p: Nat, n: Nat)
    requires n == p + 1
    ensures take_n(args, n) == take_n(args, p).push(arg_at(args, p))
    by crush([take_n]);

law push_cons(h: VExpr, xs: Seq<VExpr>, y: VExpr)
    ensures Seq::cons(h, xs).push(y) == Seq::cons(h, xs.push(y))
    by crush;

law arg_at_cons(h: VExpr, t: Seq<VExpr>, p: Nat)
    ensures arg_at(Seq::cons(h, t), p + 1) == arg_at(t, p)
{
    if p < t.len() {
        by crush([arg_at])
    } else {
        by crush([arg_at])
    }
}

law take_n_one(h: VExpr, t: Seq<VExpr>)
    ensures take_n(Seq::cons(h, t), 0 + 1) == Seq::cons(h, take_n(t, 0))
{
    let c: Seq<VExpr> = Seq::cons(h, t);
    take_n_succ(c, 0, 0 + 1);
    take_n_zero(c);
    take_n_zero(t);
    assert(arg_at(c, 0) == h) by { by crush([arg_at]) };
    Seq::push_eq_append(Seq::empty(), h);
    Seq::empty_append(Seq::cons(h, Seq::empty()));
    by crush
}

law take_n_cons(h: VExpr, t: Seq<VExpr>, k: Nat)
    ensures take_n(Seq::cons(h, t), k + 1) == Seq::cons(h, take_n(t, k))
    decreases k
{
    if k == 0 {
        take_n_one(h, t);
        by crush
    } else {
        take_n_cons(h, t, k - 1);
        take_n_succ(Seq::cons(h, t), k, k + 1);
        take_n_succ(t, k - 1, k);
        arg_at_cons(h, t, k - 1);
        push_cons(h, take_n(t, k - 1), arg_at(t, k - 1));
        by crush
    }
}

law take_n_all(s: Seq<VExpr>)
    ensures take_n(s, s.len()) == s
    decreases s.len()
{
    if s.len() == 0 {
        assert(s == Seq::empty());
        take_n_zero(s);
        by crush
    } else {
        let hd: VExpr = s.index_at(0);
        let tl: Seq<VExpr> = s.subrange(1, s.len());
        assert(s == Seq::cons(hd, tl));
        take_n_all(tl);
        take_n_cons(hd, tl, tl.len());
        by crush
    }
}

law take_n_len(s: Seq<VExpr>, n: Nat)
    requires s.len() == n
    ensures take_n(s, n) == s
{
    take_n_all(s);
    by crush
}

law matches_rew(
    p: Pattern, q: Pattern, e: VExpr, x: VExpr, m1: Seq<VLevel>,
    g: ghost fn(PatPath) -> Option<VExpr>, h: ghost fn(PatPath) -> Option<VExpr>,
)
    requires Matches(p, e, m1, g)
    requires p == q && e == x && g == h
    ensures Matches(q, x, m1, h)
    by crush;

/// A match whose first `n` holes are `args`, introduced at a named hole function. Hole functions are
/// closures, so the match is found by existence rather than written down.
law spine_intro(p: Pattern, e: VExpr, ls: Seq<VLevel>, args: Seq<VExpr>, n: Nat, h: ghost fn(PatPath) -> Option<VExpr>)
    requires Matches(p, e, ls, h)
    requires forall i: Nat { i < n ==> h(varN_pathOf(n, i)) == Option::Some(arg_at(args, i)) }
    ensures exists g: ghost fn(PatPath) -> Option<VExpr> {
        Matches(p, e, ls, g) && forall i: Nat { i < n ==> g(varN_pathOf(n, i)) == Option::Some(arg_at(args, i)) }
    }
    by crush;

law varN_pathOf_last(m: Nat, n: Nat)
    requires n == m + 1
    ensures varN_pathOf(n, m) == PatPath::none
    by crush([varN_pathOf]);

law varN_pathOf_prev(m: Nat, n: Nat, i: Nat)
    requires n == m + 1 && i < m
    ensures varN_pathOf(n, i) == PatPath::some(varN_pathOf(m, i))
    by crush([varN_pathOf]);

/// The last hole of `holes_var g x` is `x`.
law holes_var_last(g: ghost fn(PatPath) -> Option<VExpr>, x: VExpr, m: Nat, n: Nat, i: Nat)
    requires n == m + 1 && i == m
    ensures holes_var(g, x)(varN_pathOf(n, i)) == Option::Some(x)
{
    varN_pathOf_last(m, n);
    assert(holes_var(g, x)(PatPath::none) == Option::Some(x)) by { by crush([holes_var]) };
    by crush
}

/// The holes before it are `g`'s.
law holes_var_prev(g: ghost fn(PatPath) -> Option<VExpr>, x: VExpr, m: Nat, n: Nat, i: Nat, v: VExpr)
    requires n == m + 1 && i < m
    requires g(varN_pathOf(m, i)) == Option::Some(v)
    ensures holes_var(g, x)(varN_pathOf(n, i)) == Option::Some(v)
{
    varN_pathOf_prev(m, n, i);
    let y: PatPath = varN_pathOf(m, i);
    assert(holes_var(g, x)(PatPath::some(y)) == g(y)) by { by crush([holes_var]) };
    by crush
}

law matches_varN_step(
    c: VName, ls: Seq<VLevel>, args: Seq<VExpr>, m: Nat, n: Nat, g: ghost fn(PatPath) -> Option<VExpr>,
)
    requires n == m + 1
    requires Matches(Pattern::r#const(c).varN(m), VExpr::mkApps(VExpr::r#const(c, ls), take_n(args, m)), ls, g)
    requires forall i: Nat { i < m ==> g(varN_pathOf(m, i)) == Option::Some(arg_at(args, i)) }
    ensures exists h: ghost fn(PatPath) -> Option<VExpr> {
        Matches(Pattern::r#const(c).varN(n), VExpr::mkApps(VExpr::r#const(c, ls), take_n(args, n)), ls, h)
            && forall i: Nat { i < n ==> h(varN_pathOf(n, i)) == Option::Some(arg_at(args, i)) }
    }
{
    let f: Pattern = Pattern::r#const(c).varN(m);
    let fe: VExpr = VExpr::mkApps(VExpr::r#const(c, ls), take_n(args, m));
    let x: VExpr = arg_at(args, m);
    Matches::var(f, fe, ls, g, x);
    assert(Pattern::var(f) == Pattern::r#const(c).varN(n)) by { by crush([Pattern::varN]) };
    take_n_succ(args, m, n);
    apps_push(VExpr::r#const(c, ls), take_n(args, m), x);
    assert(VExpr::app(fe, x) == VExpr::mkApps(VExpr::r#const(c, ls), take_n(args, n))) by { by crush };
    matches_rew(Pattern::var(f), Pattern::r#const(c).varN(n), VExpr::app(fe, x),
        VExpr::mkApps(VExpr::r#const(c, ls), take_n(args, n)), ls, holes_var(g, x), holes_var(g, x));
    assert(forall i: Nat { i < n ==> holes_var(g, x)(varN_pathOf(n, i)) == Option::Some(arg_at(args, i)) }) by {
        forall i: Nat {
            if i < m {
                assert(g(varN_pathOf(m, i)) == Option::Some(arg_at(args, i)));
                holes_var_prev(g, x, m, n, i, arg_at(args, i));
                by crush
            } else {
                if i < n {
                    assert(i == m) by { by crush };
                    holes_var_last(g, x, m, n, i);
                    by crush
                } else {
                    by crush
                }
            }
        }
    };
    spine_intro(Pattern::r#const(c).varN(n), VExpr::mkApps(VExpr::r#const(c, ls), take_n(args, n)), ls, args, n,
        holes_var(g, x));
    by crush
}

/// `varN n` matches a constant applied to `n` arguments, one hole per argument.
law matches_varN(c: VName, ls: Seq<VLevel>, args: Seq<VExpr>, n: Nat)
    ensures exists g: ghost fn(PatPath) -> Option<VExpr> {
        Matches(Pattern::r#const(c).varN(n), VExpr::mkApps(VExpr::r#const(c, ls), take_n(args, n)), ls, g)
            && forall i: Nat { i < n ==> g(varN_pathOf(n, i)) == Option::Some(arg_at(args, i)) }
    }
    decreases n
{
    if n == 0 {
        take_n_zero(args);
        apps_empty(VExpr::r#const(c, ls));
        assert(Pattern::r#const(c).varN(n) == Pattern::r#const(c)) by { by crush([Pattern::varN]) };
        Matches::r#const(c, ls);
        matches_rew(Pattern::r#const(c), Pattern::r#const(c).varN(n), VExpr::r#const(c, ls),
            VExpr::mkApps(VExpr::r#const(c, ls), take_n(args, n)), ls, holes_const(), holes_const());
        assert(forall i: Nat { i < n ==> holes_const()(varN_pathOf(n, i)) == Option::Some(arg_at(args, i)) }) by {
            forall i: Nat { by crush }
        };
        spine_intro(Pattern::r#const(c).varN(n), VExpr::mkApps(VExpr::r#const(c, ls), take_n(args, n)), ls, args, n,
            holes_const());
        by crush
    } else {
        matches_varN(c, ls, args, n - 1);
        by crush([matches_varN_step])
    }
}

/// A match of an application with holes `a1` in the function spine and `a2` in the argument spine,
/// introduced at a named hole function.
law app_match_intro(
    p: Pattern, e: VExpr, ls: Seq<VLevel>, a1: Seq<VExpr>, n1: Nat, a2: Seq<VExpr>, n2: Nat,
    h: ghost fn(PatPath) -> Option<VExpr>,
)
    requires Matches(p, e, ls, h)
    requires forall i: Nat { i < n1 ==> h(PatPath::inl(varN_pathOf(n1, i))) == Option::Some(arg_at(a1, i)) }
    requires forall j: Nat { j < n2 ==> h(PatPath::inr(varN_pathOf(n2, j))) == Option::Some(arg_at(a2, j)) }
    ensures exists m: ghost fn(PatPath) -> Option<VExpr> {
        Matches(p, e, ls, m)
            && (forall i: Nat { i < n1 ==> m(PatPath::inl(varN_pathOf(n1, i))) == Option::Some(arg_at(a1, i)) })
            && (forall j: Nat { j < n2 ==> m(PatPath::inr(varN_pathOf(n2, j))) == Option::Some(arg_at(a2, j)) })
    }
    by crush;

law app_match_at(
    c1: VName, ls1: Seq<VLevel>, a1: Seq<VExpr>, n1: Nat, c2: VName, ls2: Seq<VLevel>, a2: Seq<VExpr>, n2: Nat,
    g1: ghost fn(PatPath) -> Option<VExpr>, g2: ghost fn(PatPath) -> Option<VExpr>,
)
    requires Matches(Pattern::r#const(c1).varN(n1), VExpr::mkApps(VExpr::r#const(c1, ls1), take_n(a1, n1)), ls1, g1)
    requires forall i: Nat { i < n1 ==> g1(varN_pathOf(n1, i)) == Option::Some(arg_at(a1, i)) }
    requires Matches(Pattern::r#const(c2).varN(n2), VExpr::mkApps(VExpr::r#const(c2, ls2), take_n(a2, n2)), ls2, g2)
    requires forall j: Nat { j < n2 ==> g2(varN_pathOf(n2, j)) == Option::Some(arg_at(a2, j)) }
    ensures exists m: ghost fn(PatPath) -> Option<VExpr> {
        Matches(
            Pattern::app(Pattern::r#const(c1).varN(n1), Pattern::r#const(c2).varN(n2)),
            VExpr::app(VExpr::mkApps(VExpr::r#const(c1, ls1), take_n(a1, n1)), VExpr::mkApps(VExpr::r#const(c2, ls2), take_n(a2, n2))),
            ls1, m)
            && (forall i: Nat { i < n1 ==> m(PatPath::inl(varN_pathOf(n1, i))) == Option::Some(arg_at(a1, i)) })
            && (forall j: Nat { j < n2 ==> m(PatPath::inr(varN_pathOf(n2, j))) == Option::Some(arg_at(a2, j)) })
    }
{
    let h: ghost fn(PatPath) -> Option<VExpr> = holes_app(g1, g2);
    Matches::app(Pattern::r#const(c1).varN(n1), VExpr::mkApps(VExpr::r#const(c1, ls1), take_n(a1, n1)), ls1, g1,
        Pattern::r#const(c2).varN(n2), VExpr::mkApps(VExpr::r#const(c2, ls2), take_n(a2, n2)), ls2, g2);
    assert(forall i: Nat { i < n1 ==> h(PatPath::inl(varN_pathOf(n1, i))) == Option::Some(arg_at(a1, i)) }) by {
        forall i: Nat {
            if i < n1 {
                assert(g1(varN_pathOf(n1, i)) == Option::Some(arg_at(a1, i)));
                by crush([holes_app])
            } else {
                by crush
            }
        }
    };
    assert(forall j: Nat { j < n2 ==> h(PatPath::inr(varN_pathOf(n2, j))) == Option::Some(arg_at(a2, j)) }) by {
        forall j: Nat {
            if j < n2 {
                assert(g2(varN_pathOf(n2, j)) == Option::Some(arg_at(a2, j)));
                by crush([holes_app])
            } else {
                by crush
            }
        }
    };
    app_match_intro(
        Pattern::app(Pattern::r#const(c1).varN(n1), Pattern::r#const(c2).varN(n2)),
        VExpr::app(VExpr::mkApps(VExpr::r#const(c1, ls1), take_n(a1, n1)), VExpr::mkApps(VExpr::r#const(c2, ls2), take_n(a2, n2))),
        ls1, a1, n1, a2, n2, h);
    by crush
}

law app_match_g1(
    c1: VName, ls1: Seq<VLevel>, a1: Seq<VExpr>, n1: Nat, c2: VName, ls2: Seq<VLevel>, a2: Seq<VExpr>, n2: Nat,
    g1: ghost fn(PatPath) -> Option<VExpr>,
)
    requires Matches(Pattern::r#const(c1).varN(n1), VExpr::mkApps(VExpr::r#const(c1, ls1), take_n(a1, n1)), ls1, g1)
    requires forall i: Nat { i < n1 ==> g1(varN_pathOf(n1, i)) == Option::Some(arg_at(a1, i)) }
    ensures exists m: ghost fn(PatPath) -> Option<VExpr> {
        Matches(
            Pattern::app(Pattern::r#const(c1).varN(n1), Pattern::r#const(c2).varN(n2)),
            VExpr::app(VExpr::mkApps(VExpr::r#const(c1, ls1), take_n(a1, n1)), VExpr::mkApps(VExpr::r#const(c2, ls2), take_n(a2, n2))),
            ls1, m)
            && (forall i: Nat { i < n1 ==> m(PatPath::inl(varN_pathOf(n1, i))) == Option::Some(arg_at(a1, i)) })
            && (forall j: Nat { j < n2 ==> m(PatPath::inr(varN_pathOf(n2, j))) == Option::Some(arg_at(a2, j)) })
    }
{
    matches_varN(c2, ls2, a2, n2);
    by crush([app_match_at])
}

/// The application of two `varN` spines matches, one hole per argument of each.
law app_match(c1: VName, ls1: Seq<VLevel>, a1: Seq<VExpr>, n1: Nat, c2: VName, ls2: Seq<VLevel>, a2: Seq<VExpr>, n2: Nat)
    ensures exists m: ghost fn(PatPath) -> Option<VExpr> {
        Matches(
            Pattern::app(Pattern::r#const(c1).varN(n1), Pattern::r#const(c2).varN(n2)),
            VExpr::app(VExpr::mkApps(VExpr::r#const(c1, ls1), take_n(a1, n1)), VExpr::mkApps(VExpr::r#const(c2, ls2), take_n(a2, n2))),
            ls1, m)
            && (forall i: Nat { i < n1 ==> m(PatPath::inl(varN_pathOf(n1, i))) == Option::Some(arg_at(a1, i)) })
            && (forall j: Nat { j < n2 ==> m(PatPath::inr(varN_pathOf(n2, j))) == Option::Some(arg_at(a2, j)) })
    }
{
    matches_varN(c1, ls1, a1, n1);
    by crush([app_match_g1])
}

/// A `pats` rule without a side condition, at a match whose template is `reduct`.
law pat_at(
    env: VEnv, uvars: Nat, ctx: Seq<VExpr>, p: Pattern, t: PatRHS, ls: Seq<VLevel>,
    m: ghost fn(PatPath) -> Option<VExpr>, redex: VExpr, reduct: VExpr, a: VExpr,
)
    requires env.pats.contains(VPatRule { pattern: p, rhs: t, check: PatCheck::r#true })
    requires Matches(p, redex, ls, m)
    requires t.apply(ls, m) == reduct
    requires IsDefEq(env, uvars, ctx, redex, redex, a)
    requires IsDefEq(env, uvars, ctx, reduct, reduct, a)
    ensures IsDefEq(env, uvars, ctx, redex, reduct, a)
{
    let none: Seq<VPatCheck> = Seq::empty();
    assert(PatCheck::r#true.Realizes(ls, m, none)) by { by crush([PatCheck::Realizes]) };
    is_def_eq_rew(env, uvars, ctx, reduct, reduct, a, t.apply(ls, m), t.apply(ls, m), a);
    assert(forall i: Nat {
        i < none.len() ==> IsDefEq(env, uvars, ctx, none.index_at(i).lhs, none.index_at(i).rhs, none.index_at(i).ty)
    }) by { forall i: Nat { by crush } };
    IsDefEq::pat(env, uvars, ctx, p, t, PatCheck::r#true, ls, m, none, redex, a);
    is_def_eq_rew(env, uvars, ctx, redex, t.apply(ls, m), a, redex, reduct, a);
    by crush
}

law pat_exists(
    env: VEnv, uvars: Nat, ctx: Seq<VExpr>, p: Pattern, t: PatRHS, ls: Seq<VLevel>, redex: VExpr, reduct: VExpr, a: VExpr,
)
    requires env.pats.contains(VPatRule { pattern: p, rhs: t, check: PatCheck::r#true })
    requires exists m: ghost fn(PatPath) -> Option<VExpr> { Matches(p, redex, ls, m) && t.apply(ls, m) == reduct }
    requires IsDefEq(env, uvars, ctx, redex, redex, a)
    requires IsDefEq(env, uvars, ctx, reduct, reduct, a)
    ensures IsDefEq(env, uvars, ctx, redex, reduct, a)
    by crush([pat_at]);

law iota_fold_nil(base: PatRHS)
    ensures iota_fold(base, Seq::empty()) == base
    by crush([iota_fold]);

law iota_fold_cons(base: PatRHS, h: PatPath, t: Seq<PatPath>)
    ensures iota_fold(base, Seq::cons(h, t)) == iota_fold(PatRHS::app(base, PatRHS::var(h)), t)
    by crush([iota_fold]);

law paths_cons_push(h: PatPath, t: Seq<PatPath>, x: PatPath)
    ensures Seq::cons(h, t).push(x) == Seq::cons(h, t.push(x))
    by crush;

law iota_fold_push(base: PatRHS, paths: Seq<PatPath>, x: PatPath)
    ensures iota_fold(base, paths.push(x)) == PatRHS::app(iota_fold(base, paths), PatRHS::var(x))
    decreases paths.len()
{
    if paths.len() == 0 {
        assert(paths == Seq::empty());
        Seq::push_eq_append(paths, x);
        Seq::empty_append(Seq::cons(x, Seq::empty()));
        iota_fold_cons(base, x, Seq::empty());
        iota_fold_nil(PatRHS::app(base, PatRHS::var(x)));
        iota_fold_nil(base);
        by crush
    } else {
        let hd: PatPath = paths.index_at(0);
        let tl: Seq<PatPath> = paths.subrange(1, paths.len());
        assert(paths == Seq::cons(hd, tl));
        paths_cons_push(hd, tl, x);
        iota_fold_push(PatRHS::app(base, PatRHS::var(hd)), tl, x);
        iota_fold_cons(base, hd, tl.push(x));
        iota_fold_cons(base, hd, tl);
        by crush
    }
}

law iota_fold_append(base: PatRHS, xs: Seq<PatPath>, ys: Seq<PatPath>)
    ensures iota_fold(base, xs ++ ys) == iota_fold(iota_fold(base, xs), ys)
    decreases xs.len()
{
    if xs.len() == 0 {
        assert(xs == Seq::empty());
        Seq::empty_append(ys);
        iota_fold_nil(base);
        by crush
    } else {
        let hd: PatPath = xs.index_at(0);
        let tl: Seq<PatPath> = xs.subrange(1, xs.len());
        assert(xs == Seq::cons(hd, tl));
        assert(Seq::cons(hd, tl) ++ ys == Seq::cons(hd, tl ++ ys)) by { by crush };
        iota_fold_append(PatRHS::app(base, PatRHS::var(hd)), tl, ys);
        iota_fold_cons(base, hd, tl ++ ys);
        iota_fold_cons(base, hd, tl);
        by crush
    }
}

/// Applying a template to more holes applies its value to theirs.
law iota_rec_apply(base: PatRHS, m1: Seq<VLevel>, g: ghost fn(PatPath) -> Option<VExpr>, args: Seq<VExpr>, m: Nat, n: Nat)
    requires forall i: Nat { i < n ==> g(PatPath::inl(varN_pathOf(m, i))) == Option::Some(arg_at(args, i)) }
    ensures iota_fold(base, iota_rec_paths(m, n)).apply(m1, g) == VExpr::mkApps(base.apply(m1, g), take_n(args, n))
    decreases n
{
    if n == 0 {
        assert(iota_rec_paths(m, n) == Seq::empty()) by { by crush([iota_rec_paths]) };
        iota_fold_nil(base);
        take_n_zero(args);
        apps_empty(base.apply(m1, g));
        by crush
    } else {
        iota_rec_apply(base, m1, g, args, m, n - 1);
        let p: Nat = n - 1;
        let x: PatPath = PatPath::inl(varN_pathOf(m, p));
        let prev: PatRHS = iota_fold(base, iota_rec_paths(m, p));
        assert(iota_rec_paths(m, n) == iota_rec_paths(m, p).push(x)) by { by crush([iota_rec_paths]) };
        iota_fold_push(base, iota_rec_paths(m, p), x);
        assert(g(x) == Option::Some(arg_at(args, p)));
        assert(PatRHS::app(prev, PatRHS::var(x)).apply(m1, g) == VExpr::app(prev.apply(m1, g), arg_at(args, p))) by {
            by crush([PatRHS::apply, hole_value])
        };
        take_n_succ(args, p, n);
        apps_push(base.apply(m1, g), take_n(args, p), arg_at(args, p));
        by crush
    }
}

law iota_ctor_apply(
    base: PatRHS, m1: Seq<VLevel>, g: ghost fn(PatPath) -> Option<VExpr>, args: Seq<VExpr>, m: Nat, cnp: Nat, n: Nat,
)
    requires forall i: Nat { i < n ==> g(PatPath::inr(varN_pathOf(m, cnp + i))) == Option::Some(arg_at(args, i)) }
    ensures iota_fold(base, iota_ctor_paths(m, cnp, n)).apply(m1, g) == VExpr::mkApps(base.apply(m1, g), take_n(args, n))
    decreases n
{
    if n == 0 {
        assert(iota_ctor_paths(m, cnp, n) == Seq::empty()) by { by crush([iota_ctor_paths]) };
        iota_fold_nil(base);
        take_n_zero(args);
        apps_empty(base.apply(m1, g));
        by crush
    } else {
        iota_ctor_apply(base, m1, g, args, m, cnp, n - 1);
        let p: Nat = n - 1;
        let x: PatPath = PatPath::inr(varN_pathOf(m, cnp + p));
        let prev: PatRHS = iota_fold(base, iota_ctor_paths(m, cnp, p));
        assert(iota_ctor_paths(m, cnp, n) == iota_ctor_paths(m, cnp, p).push(x)) by { by crush([iota_ctor_paths]) };
        iota_fold_push(base, iota_ctor_paths(m, cnp, p), x);
        assert(g(x) == Option::Some(arg_at(args, p)));
        assert(PatRHS::app(prev, PatRHS::var(x)).apply(m1, g) == VExpr::app(prev.apply(m1, g), arg_at(args, p))) by {
            by crush([PatRHS::apply, hole_value])
        };
        take_n_succ(args, p, n);
        apps_push(base.apply(m1, g), take_n(args, p), arg_at(args, p));
        by crush
    }
}

law iota_match_intro(
    p: Pattern, e: VExpr, t: PatRHS, ls: Seq<VLevel>, reduct: VExpr, m: ghost fn(PatPath) -> Option<VExpr>,
)
    requires Matches(p, e, ls, m)
    requires t.apply(ls, m) == reduct
    ensures exists g: ghost fn(PatPath) -> Option<VExpr> { Matches(p, e, ls, g) && t.apply(ls, g) == reduct }
    by crush;

/// The spines of an ι redex and the arguments of its reduct fit `r` and its rule `ru`.
pub open(pub) ghost fn iota_shape(
    r: VRecursor, ru: VRecRule, rec_args: Seq<VExpr>, ctor_args: Seq<VExpr>, prefix: Seq<VExpr>, fields: Seq<VExpr>,
) -> Prop {
    rec_args.len() == r.getMajorIdx()
        && ctor_args.len() == ru.ctorParams + ru.nfields
        && prefix.len() == r.getFirstIndexIdx()
        && (forall i: Nat { i < prefix.len() ==> prefix.index_at(i) == rec_args.index_at(i) })
        && fields.len() == ru.nfields
        && (forall j: Nat { j < fields.len() ==> fields.index_at(j) == ctor_args.index_at(ru.ctorParams + j) })
}

/// The reduct template of `ru` at holes filled from the recursor and constructor spines.
law iota_apply_reduct(
    r: VRecursor, ru: VRecRule, ls: Seq<VLevel>, rec_args: Seq<VExpr>, ctor_args: Seq<VExpr>, prefix: Seq<VExpr>,
    fields: Seq<VExpr>, m: ghost fn(PatPath) -> Option<VExpr>,
)
    requires iota_shape(r, ru, rec_args, ctor_args, prefix, fields)
    requires forall i: Nat {
        i < r.getMajorIdx() ==> m(PatPath::inl(varN_pathOf(r.getMajorIdx(), i))) == Option::Some(arg_at(rec_args, i))
    }
    requires forall j: Nat {
        j < ru.ctorParams + ru.nfields
            ==> m(PatPath::inr(varN_pathOf(ru.ctorParams + ru.nfields, j))) == Option::Some(arg_at(ctor_args, j))
    }
    ensures iota_rule(r, ru).rhs.apply(ls, m) == iota_reduct(ru.rhs, ls, prefix, fields)
{
    assert(rec_args.len() == r.getMajorIdx() && ctor_args.len() == ru.ctorParams + ru.nfields) by {
        by crush([iota_shape])
    };
    assert(prefix.len() == r.getFirstIndexIdx() && fields.len() == ru.nfields) by { by crush([iota_shape]) };
    assert(forall i: Nat { i < prefix.len() ==> prefix.index_at(i) == rec_args.index_at(i) }) by {
        by crush([iota_shape])
    };
    assert(forall j: Nat { j < fields.len() ==> fields.index_at(j) == ctor_args.index_at(ru.ctorParams + j) }) by {
        by crush([iota_shape])
    };
    let rule: VPatRule = iota_rule(r, ru);
    let big: Nat = r.getMajorIdx();
    let k: Nat = r.getFirstIndexIdx();
    let cnp: Nat = ru.ctorParams;
    let nf: Nat = ru.nfields;
    let con: Nat = cnp + nf;
    assert(k <= big) by { by crush([VRecursor::getMajorIdx, VRecursor::getFirstIndexIdx]) };
    assert(forall i: Nat { i < k ==> m(PatPath::inl(varN_pathOf(big, i))) == Option::Some(arg_at(prefix, i)) }) by {
        forall i: Nat {
            if i < k {
                nat_le_trans(i + 1, k, big);
                assert(i < big);
                assert(i < prefix.len()) by { by crush };
                assert(prefix.index_at(i) == rec_args.index_at(i));
                assert(arg_at(prefix, i) == rec_args.index_at(i)) by { by crush([arg_at]) };
                assert(arg_at(rec_args, i) == rec_args.index_at(i)) by { by crush([arg_at]) };
                assert(m(PatPath::inl(varN_pathOf(big, i))) == Option::Some(arg_at(rec_args, i)));
                by crush
            } else {
                by crush
            }
        }
    };
    assert(forall j: Nat { j < nf ==> m(PatPath::inr(varN_pathOf(con, cnp + j))) == Option::Some(arg_at(fields, j)) }) by {
        forall j: Nat {
            if j < nf {
                assert(cnp + j < con) by { by crush };
                assert(j < fields.len()) by { by crush };
                assert(fields.index_at(j) == ctor_args.index_at(cnp + j));
                assert(cnp + j < ctor_args.len()) by { by crush };
                assert(arg_at(fields, j) == ctor_args.index_at(cnp + j)) by { by crush([arg_at]) };
                assert(arg_at(ctor_args, cnp + j) == ctor_args.index_at(cnp + j)) by { by crush([arg_at]) };
                assert(m(PatPath::inr(varN_pathOf(con, cnp + j))) == Option::Some(arg_at(ctor_args, cnp + j)));
                by crush
            } else {
                by crush
            }
        }
    };
    let base: PatRHS = PatRHS::fixed(ru.rhs);
    let mid: PatRHS = iota_fold(base, iota_rec_paths(big, k));
    iota_rec_apply(base, ls, m, prefix, big, k);
    iota_ctor_apply(mid, ls, m, fields, con, cnp, nf);
    take_n_len(prefix, k);
    take_n_len(fields, nf);
    assert(base.apply(ls, m) == ru.rhs.instL(ls)) by { by crush([PatRHS::apply]) };
    iota_fold_append(base, iota_rec_paths(big, k), iota_ctor_paths(con, cnp, nf));
    assert(rule.rhs == iota_fold(mid, iota_ctor_paths(con, cnp, nf))) by {
        by crush([iota_rule, iotaRHS, iotaRHS_prime, iotaPaths, VRecursor::getMajorIdx, VRecursor::getFirstIndexIdx])
    };
    by crush([iota_reduct])
}

law iota_match_at(
    r: VRecursor, ru: VRecRule, ls: Seq<VLevel>, ctor_ls: Seq<VLevel>, rec_args: Seq<VExpr>, ctor_args: Seq<VExpr>,
    prefix: Seq<VExpr>, fields: Seq<VExpr>, m: ghost fn(PatPath) -> Option<VExpr>,
)
    requires iota_shape(r, ru, rec_args, ctor_args, prefix, fields)
    requires Matches(
        Pattern::app(
            Pattern::r#const(r.toVConstVal.name).varN(r.getMajorIdx()),
            Pattern::r#const(ru.ctor).varN(ru.ctorParams + ru.nfields)),
        VExpr::app(
            VExpr::mkApps(VExpr::r#const(r.toVConstVal.name, ls), take_n(rec_args, r.getMajorIdx())),
            VExpr::mkApps(VExpr::r#const(ru.ctor, ctor_ls), take_n(ctor_args, ru.ctorParams + ru.nfields))),
        ls, m)
    requires forall i: Nat {
        i < r.getMajorIdx() ==> m(PatPath::inl(varN_pathOf(r.getMajorIdx(), i))) == Option::Some(arg_at(rec_args, i))
    }
    requires forall j: Nat {
        j < ru.ctorParams + ru.nfields
            ==> m(PatPath::inr(varN_pathOf(ru.ctorParams + ru.nfields, j))) == Option::Some(arg_at(ctor_args, j))
    }
    ensures exists g: ghost fn(PatPath) -> Option<VExpr> {
        Matches(iota_rule(r, ru).pattern,
            iota_redex(r.toVConstVal.name, ls, rec_args, ru.ctor, ctor_ls, ctor_args), ls, g)
            && iota_rule(r, ru).rhs.apply(ls, g) == iota_reduct(ru.rhs, ls, prefix, fields)
    }
{
    assert(rec_args.len() == r.getMajorIdx() && ctor_args.len() == ru.ctorParams + ru.nfields) by {
        by crush([iota_shape])
    };
    let big: Nat = r.getMajorIdx();
    let con: Nat = ru.ctorParams + ru.nfields;
    let p: Pattern = Pattern::app(Pattern::r#const(r.toVConstVal.name).varN(big), Pattern::r#const(ru.ctor).varN(con));
    let e: VExpr = VExpr::app(
        VExpr::mkApps(VExpr::r#const(r.toVConstVal.name, ls), take_n(rec_args, big)),
        VExpr::mkApps(VExpr::r#const(ru.ctor, ctor_ls), take_n(ctor_args, con)));
    take_n_len(rec_args, big);
    take_n_len(ctor_args, con);
    let redex: VExpr = iota_redex(r.toVConstVal.name, ls, rec_args, ru.ctor, ctor_ls, ctor_args);
    assert(e == redex) by { by crush([iota_redex]) };
    assert(p == iota_rule(r, ru).pattern) by { by crush([iota_rule, SimplePattern::toPattern]) };
    matches_rew(p, iota_rule(r, ru).pattern, e, redex, ls, m, m);
    iota_apply_reduct(r, ru, ls, rec_args, ctor_args, prefix, fields, m);
    iota_match_intro(iota_rule(r, ru).pattern, redex, iota_rule(r, ru).rhs, ls,
        iota_reduct(ru.rhs, ls, prefix, fields), m);
    by crush
}

/// The ι redex matches its rule's pattern, and the rule's template there is the reduct.
law iota_match(
    r: VRecursor, ru: VRecRule, ls: Seq<VLevel>, ctor_ls: Seq<VLevel>, rec_args: Seq<VExpr>, ctor_args: Seq<VExpr>,
    prefix: Seq<VExpr>, fields: Seq<VExpr>,
)
    requires iota_shape(r, ru, rec_args, ctor_args, prefix, fields)
    ensures exists g: ghost fn(PatPath) -> Option<VExpr> {
        Matches(iota_rule(r, ru).pattern,
            iota_redex(r.toVConstVal.name, ls, rec_args, ru.ctor, ctor_ls, ctor_args), ls, g)
            && iota_rule(r, ru).rhs.apply(ls, g) == iota_reduct(ru.rhs, ls, prefix, fields)
    }
{
    app_match(r.toVConstVal.name, ls, rec_args, r.getMajorIdx(), ru.ctor, ctor_ls, ctor_args, ru.ctorParams + ru.nfields);
    by crush([iota_match_at])
}

/// Soundness of recursor `iota` reduction (`tc.tl::reduce_recursor`): a recursor whose major premise
/// is a constructor application reduces to its rule's template on `prefix` and `fields`, where the
/// redex and the reduct have type `a`.
pub law whnf_iota_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    r: VRecursor,
    ru: VRecRule,
    ls: Seq<VLevel>,
    ctor_ls: Seq<VLevel>,
    rec_args: Seq<VExpr>,
    ctor_args: Seq<VExpr>,
    prefix: Seq<VExpr>,
    fields: Seq<VExpr>,
    a: VExpr,
)
    requires env.pats.contains(iota_rule(r, ru))
    requires rec_args.len() == r.getMajorIdx()
    requires ctor_args.len() == ru.ctorParams + ru.nfields
    requires prefix.len() == r.getFirstIndexIdx()
    requires forall i: Nat { i < prefix.len() ==> prefix.index_at(i) == rec_args.index_at(i) }
    requires fields.len() == ru.nfields
    requires forall j: Nat { j < fields.len() ==> fields.index_at(j) == ctor_args.index_at(ru.ctorParams + j) }
    requires IsDefEq(env, uvars, ctx,
        iota_redex(r.toVConstVal.name, ls, rec_args, ru.ctor, ctor_ls, ctor_args),
        iota_redex(r.toVConstVal.name, ls, rec_args, ru.ctor, ctor_ls, ctor_args), a)
    requires IsDefEq(env, uvars, ctx,
        iota_reduct(ru.rhs, ls, prefix, fields), iota_reduct(ru.rhs, ls, prefix, fields), a)
    ensures IsDefEq(env, uvars, ctx,
        iota_redex(r.toVConstVal.name, ls, rec_args, ru.ctor, ctor_ls, ctor_args),
        iota_reduct(ru.rhs, ls, prefix, fields), a)
{
    let rule: VPatRule = iota_rule(r, ru);
    let redex: VExpr = iota_redex(r.toVConstVal.name, ls, rec_args, ru.ctor, ctor_ls, ctor_args);
    let reduct: VExpr = iota_reduct(ru.rhs, ls, prefix, fields);
    assert(iota_shape(r, ru, rec_args, ctor_args, prefix, fields)) by { by crush([iota_shape]) };
    iota_match(r, ru, ls, ctor_ls, rec_args, ctor_args, prefix, fields);
    assert(env.pats.contains(VPatRule { pattern: rule.pattern, rhs: rule.rhs, check: PatCheck::r#true })) by {
        by crush([iota_rule])
    };
    pat_exists(env, uvars, ctx, rule.pattern, rule.rhs, ls, redex, reduct, a);
    by crush
}

/// `iota` reduction with the arguments past the major premise (`tc.tl::reduce_recursor`'s
/// `mk_app_range(.., major_idx + 1, args.len())`).
pub law whnf_iota_spine_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    redex: VExpr,
    reduct: VExpr,
    head_ty: VExpr,
    trailing: Seq<VExpr>,
    out_ty: VExpr,
)
    requires IsDefEq(env, uvars, ctx, redex, reduct, head_ty)
        && AppSpineValid(env, uvars, ctx, head_ty, trailing, out_ty)
    ensures IsDefEq(env, uvars, ctx, VExpr::mkApps(redex, trailing), VExpr::mkApps(reduct, trailing), out_ty)
{
    is_def_eq_spine_congr(env, uvars, ctx, redex, reduct, head_ty, trailing, out_ty);
    by crush
}

// ---- 2e. `Quot.lift` Reduction (`whnf_quot_lift_sound`, `whnf_quot_lift_beta_sound`) ----------------

law inst_var_lt(x: Nat, arg: VExpr, k: Nat)
    requires x < k
    ensures VExpr::instVar(x, arg, k) == VExpr::bvar(x)
    by crush([VExpr::instVar]);

law inst_var_gt(x: Nat, arg: VExpr, k: Nat)
    requires k < x
    ensures VExpr::instVar(x, arg, k) == VExpr::bvar(x - 1)
{
    if x < k {
        by crush
    } else if x == k {
        by crush
    } else {
        by crush([VExpr::instVar])
    }
}

law lift_var_succ_inst_var(i: Nat, arg: VExpr, n: Nat, j: Nat, k: Nat)
    requires j <= k && k <= j + n
    ensures VExpr::instVar(liftVar(n + 1, i, j), arg, k) == VExpr::bvar(liftVar(n, i, j))
{
    if i < j {
        assert(i < k);
        inst_var_lt(i, arg, k);
        assert(liftVar(n + 1, i, j) == i) by { by crush([liftVar]) };
        assert(liftVar(n, i, j) == i) by { by crush([liftVar]) };
        assert(VExpr::instVar(liftVar(n + 1, i, j), arg, k) == VExpr::instVar(i, arg, k));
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
        assert(liftVar(n + 1, i, j) == (n + 1) + i) by { by crush([liftVar]) };
        assert(liftVar(n, i, j) == n + i) by { by crush([liftVar]) };
        assert(VExpr::instVar(liftVar(n + 1, i, j), arg, k) == VExpr::instVar((n + 1) + i, arg, k));
        assert(VExpr::bvar(((n + 1) + i) - 1) == VExpr::bvar(n + i));
        by crush
    }
}

/// De Bruijn cancellation law: substituting into a gap opened by `lift_n(n + 1, j)` yields `lift_n(n, j)`.
pub law lift_n_succ_inst_at(e: VExpr, arg: VExpr, n: Nat, j: Nat, k: Nat)
    requires j <= k && k <= j + n
    ensures e.liftN(n + 1, j).instN(arg, k) == e.liftN(n, j)
{
    match e {
        VExpr::bvar(i) => {
            lift_var_succ_inst_var(i, arg, n, j, k);
            by crush([VExpr::liftN, VExpr::instN])
        }
        VExpr::sort(_) | VExpr::r#const(_, _) => by crush([VExpr::liftN, VExpr::instN]),
        VExpr::app(f, a) => {
            lift_n_succ_inst_at(f, arg, n, j, k);
            lift_n_succ_inst_at(a, arg, n, j, k);
            by crush([VExpr::liftN, VExpr::instN])
        }
        VExpr::proj(_, _, s) => {
            lift_n_succ_inst_at(s, arg, n, j, k);
            by crush([VExpr::liftN, VExpr::instN])
        }
        VExpr::lam(ty, body) | VExpr::forallE(ty, body) => {
            lift_n_succ_inst_at(ty, arg, n, j, k);
            assert(j + 1 <= k + 1);
            assert((j + 1) + n == (j + n) + 1);
            assert(k + 1 <= (j + n) + 1);
            assert(k + 1 <= (j + 1) + n);
            lift_n_succ_inst_at(body, arg, n, j + 1, k + 1);
            by crush([VExpr::liftN, VExpr::instN])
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
    VExpr::app(VExpr::app(VExpr::app(VExpr::app(VExpr::app(VExpr::app(f, a0), a1), a2), a3), a4), a5)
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
    VExpr::lam(d0, VExpr::lam(d1, VExpr::lam(d2, VExpr::lam(d3, VExpr::lam(d4, VExpr::lam(d5, body))))))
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
    VExpr::forallE(d0, VExpr::forallE(d1, VExpr::forallE(d2, VExpr::forallE(d3, VExpr::forallE(d4, VExpr::forallE(d5, cod))))))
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
    e.instN(a0, 5).instN(a1, 4).instN(a2, 3).instN(a3, 2).instN(a4, 1).instN(a5, 0)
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
        && HasType(env, uvars, ctx, a1, d1.instN(a0, 0)))
        && HasType(env, uvars, ctx, a2, d2.instN(a0, 1).instN(a1, 0)))
        && ((HasType(env, uvars, ctx, a3, d3.instN(a0, 2).instN(a1, 1).instN(a2, 0))
            && HasType(env, uvars, ctx, a4, d4.instN(a0, 3).instN(a1, 2).instN(a2, 1).instN(a3, 0)))
            && HasType(env, uvars, ctx, a5, d5.instN(a0, 4).instN(a1, 3).instN(a2, 2).instN(a3, 1).instN(a4, 0)))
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
    let d1_0: VExpr = d1.instN(a0, 0);
    let d2_0: VExpr = d2.instN(a0, 1);
    let d3_0: VExpr = d3.instN(a0, 2);
    let d4_0: VExpr = d4.instN(a0, 3);
    let d5_0: VExpr = d5.instN(a0, 4);
    let b_0: VExpr = body.instN(a0, 5);
    let c_0: VExpr = cod.instN(a0, 5);
    let d2_1: VExpr = d2_0.instN(a1, 0);
    let d3_1: VExpr = d3_0.instN(a1, 1);
    let d4_1: VExpr = d4_0.instN(a1, 2);
    let d5_1: VExpr = d5_0.instN(a1, 3);
    let b_1: VExpr = b_0.instN(a1, 4);
    let c_1: VExpr = c_0.instN(a1, 4);
    let d3_2: VExpr = d3_1.instN(a2, 0);
    let d4_2: VExpr = d4_1.instN(a2, 1);
    let d5_2: VExpr = d5_1.instN(a2, 2);
    let b_2: VExpr = b_1.instN(a2, 3);
    let c_2: VExpr = c_1.instN(a2, 3);
    let d4_3: VExpr = d4_2.instN(a3, 0);
    let d5_3: VExpr = d5_2.instN(a3, 1);
    let b_3: VExpr = b_2.instN(a3, 2);
    let c_3: VExpr = c_2.instN(a3, 2);
    let d5_4: VExpr = d5_3.instN(a4, 0);
    let b_4: VExpr = b_3.instN(a4, 1);
    let c_4: VExpr = c_3.instN(a4, 1);
    ((HasType(
        env, uvars, Seq::cons(d0, ctx),
        VExpr::lam(d1, VExpr::lam(d2, VExpr::lam(d3, VExpr::lam(d4, VExpr::lam(d5, body))))),
        VExpr::forallE(d1, VExpr::forallE(d2, VExpr::forallE(d3, VExpr::forallE(d4, VExpr::forallE(d5, cod))))),
    ) && HasType(
        env, uvars, Seq::cons(d1_0, ctx),
        VExpr::lam(d2_0, VExpr::lam(d3_0, VExpr::lam(d4_0, VExpr::lam(d5_0, b_0)))),
        VExpr::forallE(d2_0, VExpr::forallE(d3_0, VExpr::forallE(d4_0, VExpr::forallE(d5_0, c_0)))),
    )) && HasType(
        env, uvars, Seq::cons(d2_1, ctx),
        VExpr::lam(d3_1, VExpr::lam(d4_1, VExpr::lam(d5_1, b_1))),
        VExpr::forallE(d3_1, VExpr::forallE(d4_1, VExpr::forallE(d5_1, c_1))),
    )) && ((HasType(
        env, uvars, Seq::cons(d3_2, ctx),
        VExpr::lam(d4_2, VExpr::lam(d5_2, b_2)),
        VExpr::forallE(d4_2, VExpr::forallE(d5_2, c_2)),
    ) && HasType(
        env, uvars, Seq::cons(d4_3, ctx),
        VExpr::lam(d5_3, b_3),
        VExpr::forallE(d5_3, c_3),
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
    requires IsDefEq(env, uvars, ctx, f1, f2, VExpr::forallE(d0, VExpr::forallE(d1, cod)))
    requires HasType(env, uvars, ctx, a0, d0)
    requires HasType(env, uvars, ctx, a1, d1.instN(a0, 0))
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::app(VExpr::app(f1, a0), a1),
        VExpr::app(VExpr::app(f2, a0), a1),
        cod.instN(a0, 1).instN(a1, 0),
    )
{
    let t1: VExpr = VExpr::forallE(d1, cod);
    is_def_eq_app_head(env, uvars, ctx, f1, f2, a0, d0, t1);
    assert(t1.inst(a0) == VExpr::forallE(d1.instN(a0, 0), cod.instN(a0, 1))) by {
        by crush([VExpr::inst, VExpr::instN])
    };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::app(f1, a0), VExpr::app(f2, a0), t1.inst(a0),
        VExpr::app(f1, a0), VExpr::app(f2, a0), VExpr::forallE(d1.instN(a0, 0), cod.instN(a0, 1)),
    );
    is_def_eq_app_head(
        env, uvars, ctx,
        VExpr::app(f1, a0), VExpr::app(f2, a0),
        a1, d1.instN(a0, 0), cod.instN(a0, 1),
    );
    assert(cod.instN(a0, 1).inst(a1) == cod.instN(a0, 1).instN(a1, 0)) by {
        by crush([VExpr::inst])
    };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::app(VExpr::app(f1, a0), a1), VExpr::app(VExpr::app(f2, a0), a1), cod.instN(a0, 1).inst(a1),
        VExpr::app(VExpr::app(f1, a0), a1), VExpr::app(VExpr::app(f2, a0), a1), cod.instN(a0, 1).instN(a1, 0),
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
    requires IsDefEq(env, uvars, ctx, f1, f2, VExpr::forallE(d0, VExpr::forallE(d1, VExpr::forallE(d2, cod))))
    requires HasType(env, uvars, ctx, a0, d0)
    requires HasType(env, uvars, ctx, a1, d1.instN(a0, 0))
    requires HasType(env, uvars, ctx, a2, d2.instN(a0, 1).instN(a1, 0))
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::app(VExpr::app(VExpr::app(f1, a0), a1), a2),
        VExpr::app(VExpr::app(VExpr::app(f2, a0), a1), a2),
        cod.instN(a0, 2).instN(a1, 1).instN(a2, 0),
    )
{
    let t1: VExpr = VExpr::forallE(d1, VExpr::forallE(d2, cod));
    is_def_eq_app_head(env, uvars, ctx, f1, f2, a0, d0, t1);
    assert(t1.inst(a0) == VExpr::forallE(d1.instN(a0, 0), VExpr::forallE(d2.instN(a0, 1), cod.instN(a0, 2)))) by {
        by crush([VExpr::inst, VExpr::instN])
    };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::app(f1, a0), VExpr::app(f2, a0), t1.inst(a0),
        VExpr::app(f1, a0), VExpr::app(f2, a0),
        VExpr::forallE(d1.instN(a0, 0), VExpr::forallE(d2.instN(a0, 1), cod.instN(a0, 2))),
    );
    app2_head_congr(
        env, uvars, ctx,
        VExpr::app(f1, a0), VExpr::app(f2, a0),
        d1.instN(a0, 0), d2.instN(a0, 1), cod.instN(a0, 2),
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
            VExpr::forallE(d0, VExpr::forallE(d1, VExpr::forallE(d2, VExpr::forallE(d3, cod)))),
        )
    requires HasType(env, uvars, ctx, a0, d0)
    requires HasType(env, uvars, ctx, a1, d1.instN(a0, 0))
    requires HasType(env, uvars, ctx, a2, d2.instN(a0, 1).instN(a1, 0))
    requires HasType(env, uvars, ctx, a3, d3.instN(a0, 2).instN(a1, 1).instN(a2, 0))
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::app(VExpr::app(VExpr::app(VExpr::app(f1, a0), a1), a2), a3),
        VExpr::app(VExpr::app(VExpr::app(VExpr::app(f2, a0), a1), a2), a3),
        cod.instN(a0, 3).instN(a1, 2).instN(a2, 1).instN(a3, 0),
    )
{
    let t1: VExpr = VExpr::forallE(d1, VExpr::forallE(d2, VExpr::forallE(d3, cod)));
    is_def_eq_app_head(env, uvars, ctx, f1, f2, a0, d0, t1);
    assert(t1.inst(a0) == VExpr::forallE(
        d1.instN(a0, 0),
        VExpr::forallE(d2.instN(a0, 1), VExpr::forallE(d3.instN(a0, 2), cod.instN(a0, 3))),
    )) by {
        by crush([VExpr::inst, VExpr::instN])
    };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::app(f1, a0), VExpr::app(f2, a0), t1.inst(a0),
        VExpr::app(f1, a0), VExpr::app(f2, a0),
        VExpr::forallE(
            d1.instN(a0, 0),
            VExpr::forallE(d2.instN(a0, 1), VExpr::forallE(d3.instN(a0, 2), cod.instN(a0, 3))),
        ),
    );
    app3_head_congr(
        env, uvars, ctx,
        VExpr::app(f1, a0), VExpr::app(f2, a0),
        d1.instN(a0, 0), d2.instN(a0, 1), d3.instN(a0, 2), cod.instN(a0, 3),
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
            VExpr::forallE(d0, VExpr::forallE(d1, VExpr::forallE(d2, VExpr::forallE(d3, VExpr::forallE(d4, cod))))),
        )
    requires HasType(env, uvars, ctx, a0, d0)
    requires HasType(env, uvars, ctx, a1, d1.instN(a0, 0))
    requires HasType(env, uvars, ctx, a2, d2.instN(a0, 1).instN(a1, 0))
    requires HasType(env, uvars, ctx, a3, d3.instN(a0, 2).instN(a1, 1).instN(a2, 0))
    requires HasType(env, uvars, ctx, a4, d4.instN(a0, 3).instN(a1, 2).instN(a2, 1).instN(a3, 0))
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::app(VExpr::app(VExpr::app(VExpr::app(VExpr::app(f1, a0), a1), a2), a3), a4),
        VExpr::app(VExpr::app(VExpr::app(VExpr::app(VExpr::app(f2, a0), a1), a2), a3), a4),
        cod.instN(a0, 4).instN(a1, 3).instN(a2, 2).instN(a3, 1).instN(a4, 0),
    )
{
    let t1: VExpr = VExpr::forallE(d1, VExpr::forallE(d2, VExpr::forallE(d3, VExpr::forallE(d4, cod))));
    is_def_eq_app_head(env, uvars, ctx, f1, f2, a0, d0, t1);
    assert(t1.inst(a0) == VExpr::forallE(
        d1.instN(a0, 0),
        VExpr::forallE(
            d2.instN(a0, 1),
            VExpr::forallE(d3.instN(a0, 2), VExpr::forallE(d4.instN(a0, 3), cod.instN(a0, 4))),
        ),
    )) by {
        by crush([VExpr::inst, VExpr::instN])
    };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::app(f1, a0), VExpr::app(f2, a0), t1.inst(a0),
        VExpr::app(f1, a0), VExpr::app(f2, a0),
        VExpr::forallE(
            d1.instN(a0, 0),
            VExpr::forallE(
                d2.instN(a0, 1),
                VExpr::forallE(d3.instN(a0, 2), VExpr::forallE(d4.instN(a0, 3), cod.instN(a0, 4))),
            ),
        ),
    );
    app4_head_congr(
        env, uvars, ctx,
        VExpr::app(f1, a0), VExpr::app(f2, a0),
        d1.instN(a0, 0), d2.instN(a0, 1), d3.instN(a0, 2), d4.instN(a0, 3), cod.instN(a0, 4),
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
    let t1: VExpr = VExpr::forallE(d1, VExpr::forallE(d2, VExpr::forallE(d3, VExpr::forallE(d4, VExpr::forallE(d5, cod)))));
    assert(forall6(d0, d1, d2, d3, d4, d5, cod) == VExpr::forallE(d0, t1)) by { by crush([forall6]) };
    is_def_eq_rew(env, uvars, ctx, f1, f2, forall6(d0, d1, d2, d3, d4, d5, cod), f1, f2, VExpr::forallE(d0, t1));
    is_def_eq_app_head(env, uvars, ctx, f1, f2, a0, d0, t1);
    assert(t1.inst(a0) == VExpr::forallE(
        d1.instN(a0, 0),
        VExpr::forallE(
            d2.instN(a0, 1),
            VExpr::forallE(
                d3.instN(a0, 2),
                VExpr::forallE(d4.instN(a0, 3), VExpr::forallE(d5.instN(a0, 4), cod.instN(a0, 5))),
            ),
        ),
    )) by {
        by crush([VExpr::inst, VExpr::instN])
    };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::app(f1, a0), VExpr::app(f2, a0), t1.inst(a0),
        VExpr::app(f1, a0), VExpr::app(f2, a0),
        VExpr::forallE(
            d1.instN(a0, 0),
            VExpr::forallE(
                d2.instN(a0, 1),
                VExpr::forallE(
                    d3.instN(a0, 2),
                    VExpr::forallE(d4.instN(a0, 3), VExpr::forallE(d5.instN(a0, 4), cod.instN(a0, 5))),
                ),
            ),
        ),
    );
    app5_head_congr(
        env, uvars, ctx,
        VExpr::app(f1, a0), VExpr::app(f2, a0),
        d1.instN(a0, 0), d2.instN(a0, 1), d3.instN(a0, 2), d4.instN(a0, 3), d5.instN(a0, 4), cod.instN(a0, 5),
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
    requires HasType(env, uvars, ctx, a1, d1.instN(a0, 0))
    requires HasType(env, uvars, Seq::cons(d0, ctx), VExpr::lam(d1, body), VExpr::forallE(d1, cod))
    requires HasType(env, uvars, Seq::cons(d1.instN(a0, 0), ctx), body.instN(a0, 1), cod.instN(a0, 1))
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::app(VExpr::app(VExpr::lam(d0, VExpr::lam(d1, body)), a0), a1),
        body.instN(a0, 1).instN(a1, 0),
        cod.instN(a0, 1).instN(a1, 0),
    )
{
    let b1: VExpr = VExpr::lam(d1, body);
    let c1: VExpr = VExpr::forallE(d1, cod);
    let d1_0: VExpr = d1.instN(a0, 0);
    let b_0: VExpr = body.instN(a0, 1);
    let c_0: VExpr = cod.instN(a0, 1);
    whnf_beta_sound(env, uvars, ctx, d0, b1, c1, a0);
    assert(b1.inst(a0) == VExpr::lam(d1_0, b_0)) by { by crush([VExpr::inst, VExpr::instN]) };
    assert(c1.inst(a0) == VExpr::forallE(d1_0, c_0)) by { by crush([VExpr::inst, VExpr::instN]) };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::app(VExpr::lam(d0, b1), a0), b1.inst(a0), c1.inst(a0),
        VExpr::app(VExpr::lam(d0, b1), a0), VExpr::lam(d1_0, b_0), VExpr::forallE(d1_0, c_0),
    );
    is_def_eq_app_head(
        env, uvars, ctx,
        VExpr::app(VExpr::lam(d0, b1), a0), VExpr::lam(d1_0, b_0),
        a1, d1_0, c_0,
    );
    whnf_beta_sound(env, uvars, ctx, d1_0, b_0, c_0, a1);
    is_def_eq_trans(
        env, uvars, ctx,
        VExpr::app(VExpr::app(VExpr::lam(d0, b1), a0), a1),
        VExpr::app(VExpr::lam(d1_0, b_0), a1),
        b_0.inst(a1),
        c_0.inst(a1),
    );
    assert(b_0.inst(a1) == body.instN(a0, 1).instN(a1, 0)) by { by crush([VExpr::inst]) };
    assert(c_0.inst(a1) == cod.instN(a0, 1).instN(a1, 0)) by { by crush([VExpr::inst]) };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::app(VExpr::app(VExpr::lam(d0, b1), a0), a1), b_0.inst(a1), c_0.inst(a1),
        VExpr::app(VExpr::app(VExpr::lam(d0, b1), a0), a1),
        body.instN(a0, 1).instN(a1, 0),
        cod.instN(a0, 1).instN(a1, 0),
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
    requires HasType(env, uvars, ctx, a1, d1.instN(a0, 0))
    requires HasType(env, uvars, ctx, a2, d2.instN(a0, 1).instN(a1, 0))
    requires HasType(env, uvars, Seq::cons(d0, ctx), VExpr::lam(d1, VExpr::lam(d2, body)), VExpr::forallE(d1, VExpr::forallE(d2, cod)))
    requires HasType(env, uvars, Seq::cons(d1.instN(a0, 0), ctx), VExpr::lam(d2.instN(a0, 1), body.instN(a0, 2)), VExpr::forallE(d2.instN(a0, 1), cod.instN(a0, 2)))
    requires HasType(env, uvars, Seq::cons(d2.instN(a0, 1).instN(a1, 0), ctx), body.instN(a0, 2).instN(a1, 1), cod.instN(a0, 2).instN(a1, 1))
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::app(VExpr::app(VExpr::app(VExpr::lam(d0, VExpr::lam(d1, VExpr::lam(d2, body))), a0), a1), a2),
        body.instN(a0, 2).instN(a1, 1).instN(a2, 0),
        cod.instN(a0, 2).instN(a1, 1).instN(a2, 0),
    )
{
    let b1: VExpr = VExpr::lam(d1, VExpr::lam(d2, body));
    let c1: VExpr = VExpr::forallE(d1, VExpr::forallE(d2, cod));
    let d1_0: VExpr = d1.instN(a0, 0);
    let d2_0: VExpr = d2.instN(a0, 1);
    let b_0: VExpr = body.instN(a0, 2);
    let c_0: VExpr = cod.instN(a0, 2);
    whnf_beta_sound(env, uvars, ctx, d0, b1, c1, a0);
    assert(b1.inst(a0) == VExpr::lam(d1_0, VExpr::lam(d2_0, b_0))) by { by crush([VExpr::inst, VExpr::instN]) };
    assert(c1.inst(a0) == VExpr::forallE(d1_0, VExpr::forallE(d2_0, c_0))) by { by crush([VExpr::inst, VExpr::instN]) };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::app(VExpr::lam(d0, b1), a0), b1.inst(a0), c1.inst(a0),
        VExpr::app(VExpr::lam(d0, b1), a0),
        VExpr::lam(d1_0, VExpr::lam(d2_0, b_0)),
        VExpr::forallE(d1_0, VExpr::forallE(d2_0, c_0)),
    );
    app2_head_congr(
        env, uvars, ctx,
        VExpr::app(VExpr::lam(d0, b1), a0),
        VExpr::lam(d1_0, VExpr::lam(d2_0, b_0)),
        d1_0, d2_0, c_0, a1, a2,
    );
    beta2_sound(env, uvars, ctx, d1_0, d2_0, b_0, c_0, a1, a2);
    is_def_eq_trans(
        env, uvars, ctx,
        VExpr::app(VExpr::app(VExpr::app(VExpr::lam(d0, b1), a0), a1), a2),
        VExpr::app(VExpr::app(VExpr::lam(d1_0, VExpr::lam(d2_0, b_0)), a1), a2),
        b_0.instN(a1, 1).instN(a2, 0),
        c_0.instN(a1, 1).instN(a2, 0),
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
    requires HasType(env, uvars, ctx, a1, d1.instN(a0, 0))
    requires HasType(env, uvars, ctx, a2, d2.instN(a0, 1).instN(a1, 0))
    requires HasType(env, uvars, ctx, a3, d3.instN(a0, 2).instN(a1, 1).instN(a2, 0))
    requires HasType(
            env, uvars, Seq::cons(d0, ctx),
            VExpr::lam(d1, VExpr::lam(d2, VExpr::lam(d3, body))),
            VExpr::forallE(d1, VExpr::forallE(d2, VExpr::forallE(d3, cod))),
        )
    requires HasType(
            env, uvars, Seq::cons(d1.instN(a0, 0), ctx),
            VExpr::lam(d2.instN(a0, 1), VExpr::lam(d3.instN(a0, 2), body.instN(a0, 3))),
            VExpr::forallE(d2.instN(a0, 1), VExpr::forallE(d3.instN(a0, 2), cod.instN(a0, 3))),
        )
    requires HasType(
            env, uvars, Seq::cons(d2.instN(a0, 1).instN(a1, 0), ctx),
            VExpr::lam(d3.instN(a0, 2).instN(a1, 1), body.instN(a0, 3).instN(a1, 2)),
            VExpr::forallE(d3.instN(a0, 2).instN(a1, 1), cod.instN(a0, 3).instN(a1, 2)),
        )
    requires HasType(
            env, uvars, Seq::cons(d3.instN(a0, 2).instN(a1, 1).instN(a2, 0), ctx),
            body.instN(a0, 3).instN(a1, 2).instN(a2, 1),
            cod.instN(a0, 3).instN(a1, 2).instN(a2, 1),
        )
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::app(VExpr::app(VExpr::app(VExpr::app(VExpr::lam(d0, VExpr::lam(d1, VExpr::lam(d2, VExpr::lam(d3, body)))), a0), a1), a2), a3),
        body.instN(a0, 3).instN(a1, 2).instN(a2, 1).instN(a3, 0),
        cod.instN(a0, 3).instN(a1, 2).instN(a2, 1).instN(a3, 0),
    )
{
    let b1: VExpr = VExpr::lam(d1, VExpr::lam(d2, VExpr::lam(d3, body)));
    let c1: VExpr = VExpr::forallE(d1, VExpr::forallE(d2, VExpr::forallE(d3, cod)));
    let d1_0: VExpr = d1.instN(a0, 0);
    let d2_0: VExpr = d2.instN(a0, 1);
    let d3_0: VExpr = d3.instN(a0, 2);
    let b_0: VExpr = body.instN(a0, 3);
    let c_0: VExpr = cod.instN(a0, 3);
    whnf_beta_sound(env, uvars, ctx, d0, b1, c1, a0);
    assert(b1.inst(a0) == VExpr::lam(d1_0, VExpr::lam(d2_0, VExpr::lam(d3_0, b_0)))) by {
        by crush([VExpr::inst, VExpr::instN])
    };
    assert(c1.inst(a0) == VExpr::forallE(d1_0, VExpr::forallE(d2_0, VExpr::forallE(d3_0, c_0)))) by {
        by crush([VExpr::inst, VExpr::instN])
    };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::app(VExpr::lam(d0, b1), a0), b1.inst(a0), c1.inst(a0),
        VExpr::app(VExpr::lam(d0, b1), a0),
        VExpr::lam(d1_0, VExpr::lam(d2_0, VExpr::lam(d3_0, b_0))),
        VExpr::forallE(d1_0, VExpr::forallE(d2_0, VExpr::forallE(d3_0, c_0))),
    );
    app3_head_congr(
        env, uvars, ctx,
        VExpr::app(VExpr::lam(d0, b1), a0),
        VExpr::lam(d1_0, VExpr::lam(d2_0, VExpr::lam(d3_0, b_0))),
        d1_0, d2_0, d3_0, c_0, a1, a2, a3,
    );
    beta3_sound(env, uvars, ctx, d1_0, d2_0, d3_0, b_0, c_0, a1, a2, a3);
    is_def_eq_trans(
        env, uvars, ctx,
        VExpr::app(VExpr::app(VExpr::app(VExpr::app(VExpr::lam(d0, b1), a0), a1), a2), a3),
        VExpr::app(VExpr::app(VExpr::app(VExpr::lam(d1_0, VExpr::lam(d2_0, VExpr::lam(d3_0, b_0))), a1), a2), a3),
        b_0.instN(a1, 2).instN(a2, 1).instN(a3, 0),
        c_0.instN(a1, 2).instN(a2, 1).instN(a3, 0),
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
    requires HasType(env, uvars, ctx, a1, d1.instN(a0, 0))
    requires HasType(env, uvars, ctx, a2, d2.instN(a0, 1).instN(a1, 0))
    requires HasType(env, uvars, ctx, a3, d3.instN(a0, 2).instN(a1, 1).instN(a2, 0))
    requires HasType(env, uvars, ctx, a4, d4.instN(a0, 3).instN(a1, 2).instN(a2, 1).instN(a3, 0))
    requires HasType(
            env, uvars, Seq::cons(d0, ctx),
            VExpr::lam(d1, VExpr::lam(d2, VExpr::lam(d3, VExpr::lam(d4, body)))),
            VExpr::forallE(d1, VExpr::forallE(d2, VExpr::forallE(d3, VExpr::forallE(d4, cod)))),
        )
    requires HasType(
            env, uvars, Seq::cons(d1.instN(a0, 0), ctx),
            VExpr::lam(d2.instN(a0, 1), VExpr::lam(d3.instN(a0, 2), VExpr::lam(d4.instN(a0, 3), body.instN(a0, 4)))),
            VExpr::forallE(d2.instN(a0, 1), VExpr::forallE(d3.instN(a0, 2), VExpr::forallE(d4.instN(a0, 3), cod.instN(a0, 4)))),
        )
    requires HasType(
            env, uvars, Seq::cons(d2.instN(a0, 1).instN(a1, 0), ctx),
            VExpr::lam(d3.instN(a0, 2).instN(a1, 1), VExpr::lam(d4.instN(a0, 3).instN(a1, 2), body.instN(a0, 4).instN(a1, 3))),
            VExpr::forallE(d3.instN(a0, 2).instN(a1, 1), VExpr::forallE(d4.instN(a0, 3).instN(a1, 2), cod.instN(a0, 4).instN(a1, 3))),
        )
    requires HasType(
            env, uvars, Seq::cons(d3.instN(a0, 2).instN(a1, 1).instN(a2, 0), ctx),
            VExpr::lam(d4.instN(a0, 3).instN(a1, 2).instN(a2, 1), body.instN(a0, 4).instN(a1, 3).instN(a2, 2)),
            VExpr::forallE(d4.instN(a0, 3).instN(a1, 2).instN(a2, 1), cod.instN(a0, 4).instN(a1, 3).instN(a2, 2)),
        )
    requires HasType(
            env, uvars, Seq::cons(d4.instN(a0, 3).instN(a1, 2).instN(a2, 1).instN(a3, 0), ctx),
            body.instN(a0, 4).instN(a1, 3).instN(a2, 2).instN(a3, 1),
            cod.instN(a0, 4).instN(a1, 3).instN(a2, 2).instN(a3, 1),
        )
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::app(VExpr::app(VExpr::app(VExpr::app(VExpr::app(VExpr::lam(d0, VExpr::lam(d1, VExpr::lam(d2, VExpr::lam(d3, VExpr::lam(d4, body))))), a0), a1), a2), a3), a4),
        body.instN(a0, 4).instN(a1, 3).instN(a2, 2).instN(a3, 1).instN(a4, 0),
        cod.instN(a0, 4).instN(a1, 3).instN(a2, 2).instN(a3, 1).instN(a4, 0),
    )
{
    let b1: VExpr = VExpr::lam(d1, VExpr::lam(d2, VExpr::lam(d3, VExpr::lam(d4, body))));
    let c1: VExpr = VExpr::forallE(d1, VExpr::forallE(d2, VExpr::forallE(d3, VExpr::forallE(d4, cod))));
    let d1_0: VExpr = d1.instN(a0, 0);
    let d2_0: VExpr = d2.instN(a0, 1);
    let d3_0: VExpr = d3.instN(a0, 2);
    let d4_0: VExpr = d4.instN(a0, 3);
    let b_0: VExpr = body.instN(a0, 4);
    let c_0: VExpr = cod.instN(a0, 4);
    whnf_beta_sound(env, uvars, ctx, d0, b1, c1, a0);
    assert(b1.inst(a0) == VExpr::lam(d1_0, VExpr::lam(d2_0, VExpr::lam(d3_0, VExpr::lam(d4_0, b_0))))) by {
        by crush([VExpr::inst, VExpr::instN])
    };
    assert(c1.inst(a0) == VExpr::forallE(d1_0, VExpr::forallE(d2_0, VExpr::forallE(d3_0, VExpr::forallE(d4_0, c_0))))) by {
        by crush([VExpr::inst, VExpr::instN])
    };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::app(VExpr::lam(d0, b1), a0), b1.inst(a0), c1.inst(a0),
        VExpr::app(VExpr::lam(d0, b1), a0),
        VExpr::lam(d1_0, VExpr::lam(d2_0, VExpr::lam(d3_0, VExpr::lam(d4_0, b_0)))),
        VExpr::forallE(d1_0, VExpr::forallE(d2_0, VExpr::forallE(d3_0, VExpr::forallE(d4_0, c_0)))),
    );
    app4_head_congr(
        env, uvars, ctx,
        VExpr::app(VExpr::lam(d0, b1), a0),
        VExpr::lam(d1_0, VExpr::lam(d2_0, VExpr::lam(d3_0, VExpr::lam(d4_0, b_0)))),
        d1_0, d2_0, d3_0, d4_0, c_0, a1, a2, a3, a4,
    );
    beta4_sound(env, uvars, ctx, d1_0, d2_0, d3_0, d4_0, b_0, c_0, a1, a2, a3, a4);
    is_def_eq_trans(
        env, uvars, ctx,
        VExpr::app(VExpr::app(VExpr::app(VExpr::app(VExpr::app(VExpr::lam(d0, b1), a0), a1), a2), a3), a4),
        VExpr::app(VExpr::app(VExpr::app(VExpr::app(VExpr::lam(d1_0, VExpr::lam(d2_0, VExpr::lam(d3_0, VExpr::lam(d4_0, b_0)))), a1), a2), a3), a4),
        b_0.instN(a1, 3).instN(a2, 2).instN(a3, 1).instN(a4, 0),
        c_0.instN(a1, 3).instN(a2, 2).instN(a3, 1).instN(a4, 0),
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
    let b1: VExpr = VExpr::lam(d1, VExpr::lam(d2, VExpr::lam(d3, VExpr::lam(d4, VExpr::lam(d5, body)))));
    let c1: VExpr = VExpr::forallE(d1, VExpr::forallE(d2, VExpr::forallE(d3, VExpr::forallE(d4, VExpr::forallE(d5, cod)))));
    let d1_0: VExpr = d1.instN(a0, 0);
    let d2_0: VExpr = d2.instN(a0, 1);
    let d3_0: VExpr = d3.instN(a0, 2);
    let d4_0: VExpr = d4.instN(a0, 3);
    let d5_0: VExpr = d5.instN(a0, 4);
    let b_0: VExpr = body.instN(a0, 5);
    let c_0: VExpr = cod.instN(a0, 5);
    let l_after: VExpr = VExpr::lam(d1_0, VExpr::lam(d2_0, VExpr::lam(d3_0, VExpr::lam(d4_0, VExpr::lam(d5_0, b_0)))));
    let t_after: VExpr = VExpr::forallE(d1_0, VExpr::forallE(d2_0, VExpr::forallE(d3_0, VExpr::forallE(d4_0, VExpr::forallE(d5_0, c_0)))));
    whnf_beta_sound(env, uvars, ctx, d0, b1, c1, a0);
    assert(b1.inst(a0) == l_after) by { by crush([VExpr::inst, VExpr::instN]) };
    assert(c1.inst(a0) == t_after) by { by crush([VExpr::inst, VExpr::instN]) };
    is_def_eq_rew(
        env, uvars, ctx,
        VExpr::app(VExpr::lam(d0, b1), a0), b1.inst(a0), c1.inst(a0),
        VExpr::app(VExpr::lam(d0, b1), a0), l_after, t_after,
    );
    app5_head_congr(
        env, uvars, ctx,
        VExpr::app(VExpr::lam(d0, b1), a0), l_after,
        d1_0, d2_0, d3_0, d4_0, d5_0, c_0,
        a1, a2, a3, a4, a5,
    );
    beta5_sound(env, uvars, ctx, d1_0, d2_0, d3_0, d4_0, d5_0, b_0, c_0, a1, a2, a3, a4, a5);
    is_def_eq_trans(
        env, uvars, ctx,
        VExpr::app(VExpr::app(VExpr::app(VExpr::app(VExpr::app(VExpr::app(VExpr::lam(d0, b1), a0), a1), a2), a3), a4), a5),
        VExpr::app(VExpr::app(VExpr::app(VExpr::app(VExpr::app(l_after, a1), a2), a3), a4), a5),
        b_0.instN(a1, 4).instN(a2, 3).instN(a3, 2).instN(a4, 1).instN(a5, 0),
        c_0.instN(a1, 4).instN(a2, 3).instN(a3, 2).instN(a4, 1).instN(a5, 0),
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
    ensures e1.instN(arg, k) == e2.instN(arg, k)
    by crush;

law inst_at_bvar_eq(k: Nat, arg: VExpr)
    ensures VExpr::bvar(k).instN(arg, k) == arg.liftN(k, 0)
{
    if k < k {
        by crush
    } else if k == k {
        by crush([VExpr::instN, VExpr::instVar])
    } else {
        by crush
    }
}

law inst_at_bvar_lt(i: Nat, arg: VExpr, k: Nat)
    requires i < k
    ensures VExpr::bvar(i).instN(arg, k) == VExpr::bvar(i)
{
    inst_var_lt(i, arg, k);
    by crush([VExpr::instN])
}

law lift_n_step_inst(a: VExpr, arg: VExpr, n: Nat)
    ensures a.liftN(n + 1, 0).instN(arg, n) == a.liftN(n, 0)
{
    lift_n_succ_inst_at(a, arg, n, 0, n);
    by crush
}

law inst_at_step_chain(e1: VExpr, e2: VExpr, e3: VExpr, arg: VExpr, k: Nat)
    requires e1 == e2
    requires e2.instN(arg, k) == e3
    ensures e1.instN(arg, k) == e3
{
    inst_at_congr_lhs(e1, e2, arg, k);
    eq_trans_expr(e1.instN(arg, k), e2.instN(arg, k), e3);
    by crush
}

law inst_at_lift1_zero(a: VExpr, arg: VExpr)
    ensures a.liftN(1, 0).instN(arg, 0) == a
{
    lift_n_step_inst(a, arg, 0);
    lift_n_zero(a, 0);
    eq_trans_expr(a.liftN(1, 0).instN(arg, 0), a.liftN(0, 0), a);
    by crush
}

law app_congr(f1: VExpr, x1: VExpr, f2: VExpr, x2: VExpr)
    requires f1 == f2
    requires x1 == x2
    ensures VExpr::app(f1, x1) == VExpr::app(f2, x2)
    by crush;

law inst_at_app_step(f: VExpr, x: VExpr, g: VExpr, y: VExpr, arg: VExpr, k: Nat)
    requires f.instN(arg, k) == g
    requires x.instN(arg, k) == y
    ensures VExpr::app(f, x).instN(arg, k) == VExpr::app(g, y)
{
    app_congr(f.instN(arg, k), x.instN(arg, k), g, y);
    by crush([VExpr::instN])
}

law inst_at_app6_step(
    f: VExpr, x0: VExpr, x1: VExpr, x2: VExpr, x3: VExpr, x4: VExpr, x5: VExpr,
    y0: VExpr, y1: VExpr, y2: VExpr, y3: VExpr, y4: VExpr, y5: VExpr,
    g: VExpr, arg: VExpr, k: Nat,
)
    requires f.instN(arg, k) == g
    requires x0.instN(arg, k) == y0
    requires x1.instN(arg, k) == y1
    requires x2.instN(arg, k) == y2
    requires x3.instN(arg, k) == y3
    requires x4.instN(arg, k) == y4
    requires x5.instN(arg, k) == y5
    ensures app6(f, x0, x1, x2, x3, x4, x5).instN(arg, k) == app6(g, y0, y1, y2, y3, y4, y5)
{
    let a0: VExpr = VExpr::app(f, x0);
    let a1: VExpr = VExpr::app(a0, x1);
    let a2: VExpr = VExpr::app(a1, x2);
    let a3: VExpr = VExpr::app(a2, x3);
    let a4: VExpr = VExpr::app(a3, x4);
    let b0: VExpr = VExpr::app(g, y0);
    let b1: VExpr = VExpr::app(b0, y1);
    let b2: VExpr = VExpr::app(b1, y2);
    let b3: VExpr = VExpr::app(b2, y3);
    let b4: VExpr = VExpr::app(b3, y4);
    inst_at_app_step(f, x0, g, y0, arg, k);
    inst_at_app_step(a0, x1, b0, y1, arg, k);
    inst_at_app_step(a1, x2, b1, y2, arg, k);
    inst_at_app_step(a2, x3, b2, y3, arg, k);
    inst_at_app_step(a3, x4, b3, y4, arg, k);
    inst_at_app_step(a4, x5, b4, y5, arg, k);
    by crush([app6])
}

law inst_at_const(c: VName, us: Seq<VLevel>, arg: VExpr, k: Nat)
    ensures VExpr::r#const(c, us).instN(arg, k) == VExpr::r#const(c, us)
    by crush([VExpr::instN]);

law inst_at_quot_mk_step(
    u: VLevel, x0: VExpr, x1: VExpr, x2: VExpr,
    y0: VExpr, y1: VExpr, y2: VExpr,
    arg: VExpr, k: Nat,
)
    requires x0.instN(arg, k) == y0
    requires x1.instN(arg, k) == y1
    requires x2.instN(arg, k) == y2
    ensures quot_mk_app(u, x0, x1, x2).instN(arg, k) == quot_mk_app(u, y0, y1, y2)
{
    let c: VExpr = VExpr::r#const(quot_mk_name(), Seq::singleton(u));
    inst_at_const(quot_mk_name(), Seq::singleton(u), arg, k);
    inst_at_app_step(c, x0, c, y0, arg, k);
    inst_at_app_step(VExpr::app(c, x0), x1, VExpr::app(c, y0), y1, arg, k);
    inst_at_app_step(VExpr::app(VExpr::app(c, x0), x1), x2, VExpr::app(VExpr::app(c, y0), y1), y2, arg, k);
    by crush([quot_mk_app])
}

law inst3_hi_chain(
    e0: VExpr, m5: VExpr, m4: VExpr, m3: VExpr,
    a0: VExpr, a1: VExpr, a2: VExpr,
)
    requires e0.instN(a0, 5) == m5
    requires m5.instN(a1, 4) == m4
    requires m4.instN(a2, 3) == m3
    ensures e0.instN(a0, 5).instN(a1, 4).instN(a2, 3) == m3
{
    inst_at_step_chain(e0.instN(a0, 5), m5, m4, a1, 4);
    inst_at_step_chain(e0.instN(a0, 5).instN(a1, 4), m4, m3, a2, 3);
    by crush
}

law inst3_lo_chain(
    e3: VExpr, m2: VExpr, m1: VExpr, m0: VExpr,
    a3: VExpr, a4: VExpr, a5: VExpr,
)
    requires e3.instN(a3, 2) == m2
    requires m2.instN(a4, 1) == m1
    requires m1.instN(a5, 0) == m0
    ensures e3.instN(a3, 2).instN(a4, 1).instN(a5, 0) == m0
{
    inst_at_step_chain(e3.instN(a3, 2), m2, m1, a4, 1);
    inst_at_step_chain(e3.instN(a3, 2).instN(a4, 1), m1, m0, a5, 0);
    by crush
}

law inst6_chain(
    e0: VExpr, m5: VExpr, m4: VExpr, m3: VExpr, m2: VExpr, m1: VExpr, m0: VExpr,
    a0: VExpr, a1: VExpr, a2: VExpr, a3: VExpr, a4: VExpr, a5: VExpr,
)
    requires e0.instN(a0, 5) == m5
    requires m5.instN(a1, 4) == m4
    requires m4.instN(a2, 3) == m3
    requires m3.instN(a3, 2) == m2
    requires m2.instN(a4, 1) == m1
    requires m1.instN(a5, 0) == m0
    ensures inst6(e0, a0, a1, a2, a3, a4, a5) == m0
{
    let s3: VExpr = e0.instN(a0, 5).instN(a1, 4).instN(a2, 3);
    inst3_hi_chain(e0, m5, m4, m3, a0, a1, a2);
    inst_at_step_chain(s3, m3, m2, a3, 2);
    inst3_lo_chain(s3, m2, m1, m0, a3, a4, a5);
    by crush([inst6])
}

/// Exact `inst6` evaluation on `BVar(3)` (the codomain type `beta` of `Quot.lift`).
pub law inst6_bvar3(a0: VExpr, a1: VExpr, a2: VExpr, a3: VExpr, a4: VExpr, a5: VExpr)
    ensures inst6(VExpr::bvar(3), a0, a1, a2, a3, a4, a5) == a2
{
    inst_at_bvar_lt(3, a0, 5);
    inst_at_bvar_lt(3, a1, 4);
    inst_at_bvar_eq(3, a2);
    lift_n_step_inst(a2, a3, 2);
    lift_n_step_inst(a2, a4, 1);
    inst_at_lift1_zero(a2, a5);
    inst6_chain(
        VExpr::bvar(3), VExpr::bvar(3), VExpr::bvar(3),
        a2.liftN(3, 0), a2.liftN(2, 0), a2.liftN(1, 0), a2,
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
    VExpr::forallE(
        VExpr::bvar(3),
        VExpr::forallE(
            VExpr::bvar(4),
            VExpr::forallE(
                VExpr::app(VExpr::app(VExpr::bvar(4), VExpr::bvar(1)), VExpr::bvar(0)),
                eq_app(v, VExpr::bvar(4), VExpr::app(VExpr::bvar(3), VExpr::bvar(2)), VExpr::app(VExpr::bvar(3), VExpr::bvar(1))),
            ),
        ),
    )
}

/// Open LHS body of `quot_lift_defeq()` instantiated at universe levels `[u, v]`.
pub open(pub) ghost fn quot_lift_lhs_body(u: VLevel, v: VLevel) -> VExpr {
    let mk_a: VExpr = quot_mk_app(u, VExpr::bvar(5), VExpr::bvar(4), VExpr::bvar(0));
    let lift_c: VExpr = VExpr::r#const(quot_lift_name(), levels_pair(u, v));
    app6(lift_c, VExpr::bvar(5), VExpr::bvar(4), VExpr::bvar(3), VExpr::bvar(2), VExpr::bvar(1), mk_a)
}

/// Open RHS body of `quot_lift_defeq()`: `f a` (`App(BVar(2), BVar(0))`).
pub open(pub) ghost fn quot_lift_rhs_body() -> VExpr {
    VExpr::app(VExpr::bvar(2), VExpr::bvar(0))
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
    requires a.WF(uvars)
    requires a == b
    ensures b.WF(uvars)
    by crush;

/// Well-formedness of `[u, v]` from `u.WF(uvars) && v.WF(uvars)`.
pub law levels_wf_pair(u: VLevel, v: VLevel, uvars: Nat)
    requires u.WF(uvars) && v.WF(uvars)
    ensures levels_wf(levels_pair(u, v), uvars) && levels_pair(u, v).len() == 2
{
    let ls: Seq<VLevel> = levels_pair(u, v);
    assert(ls == Seq::cons(u, Seq::cons(v, Seq::empty()))) by { by crush([levels_pair]) };
    assert(ls.len() == 2);
    assert(ls.index_at(0) == u);
    assert(ls.index_at(1) == v);
    assert(forall i: Nat { i < ls.len() ==> ls.index_at(i).WF(uvars) }) by {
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
    requires env.defeqs.contains(quot_lift_defeq()) && u.WF(uvars) && v.WF(uvars)
    ensures IsDefEq(
        env, uvars, ctx,
        quot_lift_defeq().lhs.instL(levels_pair(u, v)),
        quot_lift_defeq().rhs.instL(levels_pair(u, v)),
        quot_lift_defeq().r#type.instL(levels_pair(u, v)),
    )
{
    levels_wf_pair(u, v, uvars);
    is_def_eq_extra(env, uvars, ctx, quot_lift_defeq(), levels_pair(u, v));
    by crush([quot_lift_defeq])
}

/// Empty binder telescope for `lams` returns `body`.
#[simp]
pub law lams_empty(body: VExpr)
    ensures VExpr::wrapLams(Seq::empty(), body) == body
    by crush([VExpr::wrapLams]);

/// Prepending one binder to `lams` wraps an outer `VExpr::lam`.
pub law lams_cons(b: VExpr, rest: Seq<VExpr>, body: VExpr)
    ensures VExpr::wrapLams(Seq::cons(b, rest), body) == VExpr::lam(b, VExpr::wrapLams(rest, body))
    by crush([VExpr::wrapLams]);

/// Empty binder telescope for `foralls` returns `cod`.
#[simp]
pub law foralls_empty(cod: VExpr)
    ensures VExpr::wrapForalls(Seq::empty(), cod) == cod
    by crush([VExpr::wrapForalls]);

/// Prepending one binder to `foralls` wraps an outer `VExpr::forallE`.
pub law foralls_cons(b: VExpr, rest: Seq<VExpr>, cod: VExpr)
    ensures VExpr::wrapForalls(Seq::cons(b, rest), cod) == VExpr::forallE(b, VExpr::wrapForalls(rest, cod))
    by crush([VExpr::wrapForalls]);

/// Unfolds `VExpr::wrapLams(binders, body)` on a 6-element push-constructed binder sequence.
law lams_push6(b0: VExpr, b1: VExpr, b2: VExpr, b3: VExpr, b4: VExpr, b5: VExpr, body: VExpr)
    ensures VExpr::wrapLams(Seq::empty().push(b0).push(b1).push(b2).push(b3).push(b4).push(b5), body)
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

/// Unfolds `VExpr::wrapForalls(binders, body)` on a 6-element push-constructed binder sequence.
law foralls_push6(b0: VExpr, b1: VExpr, b2: VExpr, b3: VExpr, b4: VExpr, b5: VExpr, cod: VExpr)
    ensures VExpr::wrapForalls(Seq::empty().push(b0).push(b1).push(b2).push(b3).push(b4).push(b5), cod)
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
    ensures levels_inst(Seq::singleton(VLevel::param(0)), levels_pair(u, v)) == Seq::singleton(u)
{
    let ls: Seq<VLevel> = levels_pair(u, v);
    let out: Seq<VLevel> = levels_inst(Seq::singleton(VLevel::param(0)), ls);
    assert(out.len() == 1);
    assert(Seq::singleton(u).len() == 1);
    assert(out.index_at(0) == VLevel::param(0).inst(ls));
    assert(VLevel::param(0).inst(ls) == u) by { by crush([levels_pair, VLevel::inst, seq_level_get_or]) };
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
    ensures levels_inst(Seq::singleton(VLevel::param(1)), levels_pair(u, v)) == Seq::singleton(v)
{
    let ls: Seq<VLevel> = levels_pair(u, v);
    let out: Seq<VLevel> = levels_inst(Seq::singleton(VLevel::param(1)), ls);
    assert(out.len() == 1);
    assert(Seq::singleton(v).len() == 1);
    assert(out.index_at(0) == VLevel::param(1).inst(ls));
    assert(VLevel::param(1).inst(ls) == v) by { by crush([levels_pair, VLevel::inst, seq_level_get_or]) };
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
    ensures levels_inst(levels_pair(VLevel::param(0), VLevel::param(1)), levels_pair(u, v)) == levels_pair(u, v)
{
    let ls: Seq<VLevel> = levels_pair(u, v);
    let ps: Seq<VLevel> = levels_pair(VLevel::param(0), VLevel::param(1));
    let out: Seq<VLevel> = levels_inst(ps, ls);
    assert(out.len() == 2 && ls.len() == 2);
    assert(ps.index_at(0) == VLevel::param(0));
    assert(ps.index_at(1) == VLevel::param(1));
    assert(out.index_at(0) == VLevel::param(0).inst(ls));
    assert(out.index_at(1) == VLevel::param(1).inst(ls));
    assert(VLevel::param(0).inst(ls) == u) by { by crush([levels_pair, VLevel::inst, seq_level_get_or]) };
    assert(VLevel::param(1).inst(ls) == v) by { by crush([levels_pair, VLevel::inst, seq_level_get_or]) };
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
    ensures lam6(d0, d1, d2, d3, d4, d5, body).instL(ls)
        == lam6(
            d0.instL(ls), d1.instL(ls), d2.instL(ls),
            d3.instL(ls), d4.instL(ls), d5.instL(ls), body.instL(ls),
        )
    by crush([lam6, VExpr::instL]);

law forall6_inst_l(
    d0: VExpr, d1: VExpr, d2: VExpr, d3: VExpr, d4: VExpr, d5: VExpr, cod: VExpr, ls: Seq<VLevel>,
)
    ensures forall6(d0, d1, d2, d3, d4, d5, cod).instL(ls)
        == forall6(
            d0.instL(ls), d1.instL(ls), d2.instL(ls),
            d3.instL(ls), d4.instL(ls), d5.instL(ls), cod.instL(ls),
        )
    by crush([forall6, VExpr::instL]);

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
    ensures quot_rel().instL(levels_pair(u, v)) == quot_rel()
    by crush([quot_rel, VExpr::instL, VLevel::inst]);

law const_congr(nm: VName, l1: Seq<VLevel>, l2: Seq<VLevel>)
    requires l1 == l2
    ensures VExpr::r#const(nm, l1) == VExpr::r#const(nm, l2)
    by crush;

law forall_congr(d1: VExpr, b1: VExpr, d2: VExpr, b2: VExpr)
    requires d1 == d2
    requires b1 == b2
    ensures VExpr::forallE(d1, b1) == VExpr::forallE(d2, b2)
    by crush;

law inst_l_const_step(nm: VName, l1: Seq<VLevel>, l2: Seq<VLevel>, ls: Seq<VLevel>)
    requires levels_inst(l1, ls) == l2
    ensures VExpr::r#const(nm, l1).instL(ls) == VExpr::r#const(nm, l2)
{
    const_congr(nm, levels_inst(l1, ls), l2);
    by crush([VExpr::instL])
}

law inst_l_bvar(k: Nat, ls: Seq<VLevel>)
    ensures VExpr::bvar(k).instL(ls) == VExpr::bvar(k)
    by crush([VExpr::instL]);

law inst_l_app_step(f: VExpr, x: VExpr, g: VExpr, y: VExpr, ls: Seq<VLevel>)
    requires f.instL(ls) == g
    requires x.instL(ls) == y
    ensures VExpr::app(f, x).instL(ls) == VExpr::app(g, y)
{
    app_congr(f.instL(ls), x.instL(ls), g, y);
    by crush([VExpr::instL])
}

law inst_l_forall_step(d1: VExpr, b1: VExpr, d2: VExpr, b2: VExpr, ls: Seq<VLevel>)
    requires d1.instL(ls) == d2
    requires b1.instL(ls) == b2
    ensures VExpr::forallE(d1, b1).instL(ls) == VExpr::forallE(d2, b2)
{
    forall_congr(d1.instL(ls), b1.instL(ls), d2, b2);
    by crush([VExpr::instL])
}

law eq_app_inst_l_bvars(u: VLevel, v: VLevel)
    ensures eq_app(
            VLevel::param(1), VExpr::bvar(4),
            VExpr::app(VExpr::bvar(3), VExpr::bvar(2)),
            VExpr::app(VExpr::bvar(3), VExpr::bvar(1)),
        ).instL(levels_pair(u, v))
        == eq_app(
            v, VExpr::bvar(4),
            VExpr::app(VExpr::bvar(3), VExpr::bvar(2)),
            VExpr::app(VExpr::bvar(3), VExpr::bvar(1)),
        )
{
    let ls: Seq<VLevel> = levels_pair(u, v);
    let c1: VExpr = VExpr::r#const(eq_name(), Seq::singleton(VLevel::param(1)));
    let c2: VExpr = VExpr::r#const(eq_name(), Seq::singleton(v));
    let a1: VExpr = VExpr::bvar(4);
    let a2: VExpr = VExpr::app(VExpr::bvar(3), VExpr::bvar(2));
    let a3: VExpr = VExpr::app(VExpr::bvar(3), VExpr::bvar(1));
    levels_inst_singleton_param1(u, v);
    inst_l_const_step(eq_name(), Seq::singleton(VLevel::param(1)), Seq::singleton(v), ls);
    inst_l_bvar(4, ls);
    inst_l_bvar(3, ls);
    inst_l_bvar(2, ls);
    inst_l_bvar(1, ls);
    inst_l_app_step(VExpr::bvar(3), VExpr::bvar(2), VExpr::bvar(3), VExpr::bvar(2), ls);
    inst_l_app_step(VExpr::bvar(3), VExpr::bvar(1), VExpr::bvar(3), VExpr::bvar(1), ls);
    inst_l_app_step(c1, a1, c2, a1, ls);
    inst_l_app_step(VExpr::app(c1, a1), a2, VExpr::app(c2, a1), a2, ls);
    inst_l_app_step(VExpr::app(VExpr::app(c1, a1), a2), a3, VExpr::app(VExpr::app(c2, a1), a2), a3, ls);
    by crush([eq_app])
}

law quot_lift_hyp_inst_l(u: VLevel, v: VLevel)
    ensures quot_lift_hyp(VLevel::param(1)).instL(levels_pair(u, v)) == quot_lift_hyp(v)
{
    let ls: Seq<VLevel> = levels_pair(u, v);
    let inner1: VExpr = eq_app(
        VLevel::param(1), VExpr::bvar(4),
        VExpr::app(VExpr::bvar(3), VExpr::bvar(2)),
        VExpr::app(VExpr::bvar(3), VExpr::bvar(1)),
    );
    let inner2: VExpr = eq_app(
        v, VExpr::bvar(4),
        VExpr::app(VExpr::bvar(3), VExpr::bvar(2)),
        VExpr::app(VExpr::bvar(3), VExpr::bvar(1)),
    );
    let rel_app: VExpr = VExpr::app(VExpr::app(VExpr::bvar(4), VExpr::bvar(1)), VExpr::bvar(0));
    eq_app_inst_l_bvars(u, v);
    inst_l_bvar(4, ls);
    inst_l_bvar(3, ls);
    inst_l_bvar(1, ls);
    inst_l_bvar(0, ls);
    inst_l_app_step(VExpr::bvar(4), VExpr::bvar(1), VExpr::bvar(4), VExpr::bvar(1), ls);
    inst_l_app_step(VExpr::app(VExpr::bvar(4), VExpr::bvar(1)), VExpr::bvar(0), VExpr::app(VExpr::bvar(4), VExpr::bvar(1)), VExpr::bvar(0), ls);
    inst_l_forall_step(rel_app, inner1, rel_app, inner2, ls);
    inst_l_forall_step(VExpr::bvar(4), VExpr::forallE(rel_app, inner1), VExpr::bvar(4), VExpr::forallE(rel_app, inner2), ls);
    inst_l_forall_step(
        VExpr::bvar(3), VExpr::forallE(VExpr::bvar(4), VExpr::forallE(rel_app, inner1)),
        VExpr::bvar(3), VExpr::forallE(VExpr::bvar(4), VExpr::forallE(rel_app, inner2)),
        ls,
    );
    by crush([quot_lift_hyp])
}

law quot_lift_lhs_body_inst_l(u: VLevel, v: VLevel)
    ensures quot_lift_lhs_body(VLevel::param(0), VLevel::param(1)).instL(levels_pair(u, v))
        == quot_lift_lhs_body(u, v)
{
    let ls: Seq<VLevel> = levels_pair(u, v);
    let p0: VLevel = VLevel::param(0);
    let p1: VLevel = VLevel::param(1);
    let c_mk1: VExpr = VExpr::r#const(quot_mk_name(), Seq::singleton(p0));
    let c_mk2: VExpr = VExpr::r#const(quot_mk_name(), Seq::singleton(u));
    let c_l1: VExpr = VExpr::r#const(quot_lift_name(), levels_pair(p0, p1));
    let c_l2: VExpr = VExpr::r#const(quot_lift_name(), ls);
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
    inst_l_app_step(c_mk1, VExpr::bvar(5), c_mk2, VExpr::bvar(5), ls);
    inst_l_app_step(VExpr::app(c_mk1, VExpr::bvar(5)), VExpr::bvar(4), VExpr::app(c_mk2, VExpr::bvar(5)), VExpr::bvar(4), ls);
    inst_l_app_step(
        VExpr::app(VExpr::app(c_mk1, VExpr::bvar(5)), VExpr::bvar(4)), VExpr::bvar(0),
        VExpr::app(VExpr::app(c_mk2, VExpr::bvar(5)), VExpr::bvar(4)), VExpr::bvar(0),
        ls,
    );
    let mk1: VExpr = quot_mk_app(p0, VExpr::bvar(5), VExpr::bvar(4), VExpr::bvar(0));
    let mk2: VExpr = quot_mk_app(u, VExpr::bvar(5), VExpr::bvar(4), VExpr::bvar(0));
    assert(mk1.instL(ls) == mk2) by { by crush([quot_mk_app]) };
    inst_l_app_step(c_l1, VExpr::bvar(5), c_l2, VExpr::bvar(5), ls);
    inst_l_app_step(VExpr::app(c_l1, VExpr::bvar(5)), VExpr::bvar(4), VExpr::app(c_l2, VExpr::bvar(5)), VExpr::bvar(4), ls);
    inst_l_app_step(VExpr::app(VExpr::app(c_l1, VExpr::bvar(5)), VExpr::bvar(4)), VExpr::bvar(3), VExpr::app(VExpr::app(c_l2, VExpr::bvar(5)), VExpr::bvar(4)), VExpr::bvar(3), ls);
    inst_l_app_step(VExpr::app(VExpr::app(VExpr::app(c_l1, VExpr::bvar(5)), VExpr::bvar(4)), VExpr::bvar(3)), VExpr::bvar(2), VExpr::app(VExpr::app(VExpr::app(c_l2, VExpr::bvar(5)), VExpr::bvar(4)), VExpr::bvar(3)), VExpr::bvar(2), ls);
    inst_l_app_step(VExpr::app(VExpr::app(VExpr::app(VExpr::app(c_l1, VExpr::bvar(5)), VExpr::bvar(4)), VExpr::bvar(3)), VExpr::bvar(2)), VExpr::bvar(1), VExpr::app(VExpr::app(VExpr::app(VExpr::app(c_l2, VExpr::bvar(5)), VExpr::bvar(4)), VExpr::bvar(3)), VExpr::bvar(2)), VExpr::bvar(1), ls);
    inst_l_app_step(
        VExpr::app(VExpr::app(VExpr::app(VExpr::app(VExpr::app(c_l1, VExpr::bvar(5)), VExpr::bvar(4)), VExpr::bvar(3)), VExpr::bvar(2)), VExpr::bvar(1)), mk1,
        VExpr::app(VExpr::app(VExpr::app(VExpr::app(VExpr::app(c_l2, VExpr::bvar(5)), VExpr::bvar(4)), VExpr::bvar(3)), VExpr::bvar(2)), VExpr::bvar(1)), mk2,
        ls,
    );
    by crush([quot_lift_lhs_body, app6])
}

law quot_lift_rhs_body_inst_l(u: VLevel, v: VLevel)
    ensures quot_lift_rhs_body().instL(levels_pair(u, v)) == quot_lift_rhs_body()
    by crush([quot_lift_rhs_body, VExpr::instL]);

law quot_lift_defeq_lhs_inst_l(u: VLevel, v: VLevel)
    ensures quot_lift_defeq().lhs.instL(levels_pair(u, v))
        == lam6(
            VExpr::sort(u), quot_rel(), VExpr::sort(v),
            VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
            quot_lift_hyp(v), VExpr::bvar(4),
            quot_lift_lhs_body(u, v),
        )
{
    let ls: Seq<VLevel> = levels_pair(u, v);
    let p0: VLevel = VLevel::param(0);
    let p1: VLevel = VLevel::param(1);
    let d3: VExpr = VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1));
    lams_push6(
        VExpr::sort(p0), quot_rel(), VExpr::sort(p1),
        d3, quot_lift_hyp(p1), VExpr::bvar(4),
        quot_lift_lhs_body(p0, p1),
    );
    assert(quot_lift_defeq().lhs == lam6(
        VExpr::sort(p0), quot_rel(), VExpr::sort(p1),
        d3, quot_lift_hyp(p1), VExpr::bvar(4),
        quot_lift_lhs_body(p0, p1),
    )) by {
        by crush([quot_lift_defeq, quot_lift_tele, quot_lift_hyp, quot_lift_lhs_body, app6, levels_pair])
    };
    lam6_inst_l(
        VExpr::sort(p0), quot_rel(), VExpr::sort(p1),
        d3, quot_lift_hyp(p1), VExpr::bvar(4),
        quot_lift_lhs_body(p0, p1), ls,
    );
    quot_rel_inst_l(u, v);
    quot_lift_hyp_inst_l(u, v);
    quot_lift_lhs_body_inst_l(u, v);
    assert(VExpr::sort(p0).instL(ls) == VExpr::sort(u)) by { by crush([levels_pair, VExpr::instL, VLevel::inst, seq_level_get_or]) };
    assert(VExpr::sort(p1).instL(ls) == VExpr::sort(v)) by { by crush([levels_pair, VExpr::instL, VLevel::inst, seq_level_get_or]) };
    assert(d3.instL(ls) == d3) by { by crush([VExpr::instL]) };
    assert(VExpr::bvar(4).instL(ls) == VExpr::bvar(4)) by { by crush([VExpr::instL]) };
    lam6_congr(
        VExpr::sort(p0).instL(ls), quot_rel().instL(ls), VExpr::sort(p1).instL(ls),
        d3.instL(ls), quot_lift_hyp(p1).instL(ls), VExpr::bvar(4).instL(ls),
        quot_lift_lhs_body(p0, p1).instL(ls),
        VExpr::sort(u), quot_rel(), VExpr::sort(v),
        d3, quot_lift_hyp(v), VExpr::bvar(4),
        quot_lift_lhs_body(u, v),
    );
    by crush
}

law quot_lift_defeq_rhs_inst_l(u: VLevel, v: VLevel)
    ensures quot_lift_defeq().rhs.instL(levels_pair(u, v))
        == lam6(
            VExpr::sort(u), quot_rel(), VExpr::sort(v),
            VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
            quot_lift_hyp(v), VExpr::bvar(4),
            quot_lift_rhs_body(),
        )
{
    let ls: Seq<VLevel> = levels_pair(u, v);
    let p0: VLevel = VLevel::param(0);
    let p1: VLevel = VLevel::param(1);
    let d3: VExpr = VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1));
    lams_push6(
        VExpr::sort(p0), quot_rel(), VExpr::sort(p1),
        d3, quot_lift_hyp(p1), VExpr::bvar(4),
        quot_lift_rhs_body(),
    );
    assert(quot_lift_defeq().rhs == lam6(
        VExpr::sort(p0), quot_rel(), VExpr::sort(p1),
        d3, quot_lift_hyp(p1), VExpr::bvar(4),
        quot_lift_rhs_body(),
    )) by {
        by crush([quot_lift_defeq, quot_lift_tele, quot_lift_hyp, quot_lift_rhs_body])
    };
    lam6_inst_l(
        VExpr::sort(p0), quot_rel(), VExpr::sort(p1),
        d3, quot_lift_hyp(p1), VExpr::bvar(4),
        quot_lift_rhs_body(), ls,
    );
    quot_rel_inst_l(u, v);
    quot_lift_hyp_inst_l(u, v);
    quot_lift_rhs_body_inst_l(u, v);
    assert(VExpr::sort(p0).instL(ls) == VExpr::sort(u)) by { by crush([levels_pair, VExpr::instL, VLevel::inst, seq_level_get_or]) };
    assert(VExpr::sort(p1).instL(ls) == VExpr::sort(v)) by { by crush([levels_pair, VExpr::instL, VLevel::inst, seq_level_get_or]) };
    assert(d3.instL(ls) == d3) by { by crush([VExpr::instL]) };
    assert(VExpr::bvar(4).instL(ls) == VExpr::bvar(4)) by { by crush([VExpr::instL]) };
    lam6_congr(
        VExpr::sort(p0).instL(ls), quot_rel().instL(ls), VExpr::sort(p1).instL(ls),
        d3.instL(ls), quot_lift_hyp(p1).instL(ls), VExpr::bvar(4).instL(ls),
        quot_lift_rhs_body().instL(ls),
        VExpr::sort(u), quot_rel(), VExpr::sort(v),
        d3, quot_lift_hyp(v), VExpr::bvar(4),
        quot_lift_rhs_body(),
    );
    by crush
}

law quot_lift_defeq_ty_inst_l(u: VLevel, v: VLevel)
    ensures quot_lift_defeq().r#type.instL(levels_pair(u, v))
        == forall6(
            VExpr::sort(u), quot_rel(), VExpr::sort(v),
            VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
            quot_lift_hyp(v), VExpr::bvar(4),
            VExpr::bvar(3),
        )
{
    let ls: Seq<VLevel> = levels_pair(u, v);
    let p0: VLevel = VLevel::param(0);
    let p1: VLevel = VLevel::param(1);
    let d3: VExpr = VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1));
    foralls_push6(
        VExpr::sort(p0), quot_rel(), VExpr::sort(p1),
        d3, quot_lift_hyp(p1), VExpr::bvar(4),
        VExpr::bvar(3),
    );
    assert(quot_lift_defeq().r#type == forall6(
        VExpr::sort(p0), quot_rel(), VExpr::sort(p1),
        d3, quot_lift_hyp(p1), VExpr::bvar(4),
        VExpr::bvar(3),
    )) by {
        by crush([quot_lift_defeq, quot_lift_tele, quot_lift_hyp])
    };
    forall6_inst_l(
        VExpr::sort(p0), quot_rel(), VExpr::sort(p1),
        d3, quot_lift_hyp(p1), VExpr::bvar(4),
        VExpr::bvar(3), ls,
    );
    quot_rel_inst_l(u, v);
    quot_lift_hyp_inst_l(u, v);
    assert(VExpr::sort(p0).instL(ls) == VExpr::sort(u)) by { by crush([levels_pair, VExpr::instL, VLevel::inst, seq_level_get_or]) };
    assert(VExpr::sort(p1).instL(ls) == VExpr::sort(v)) by { by crush([levels_pair, VExpr::instL, VLevel::inst, seq_level_get_or]) };
    assert(d3.instL(ls) == d3) by { by crush([VExpr::instL]) };
    assert(VExpr::bvar(4).instL(ls) == VExpr::bvar(4)) by { by crush([VExpr::instL]) };
    assert(VExpr::bvar(3).instL(ls) == VExpr::bvar(3)) by { by crush([VExpr::instL]) };
    forall6_congr(
        VExpr::sort(p0).instL(ls), quot_rel().instL(ls), VExpr::sort(p1).instL(ls),
        d3.instL(ls), quot_lift_hyp(p1).instL(ls), VExpr::bvar(4).instL(ls),
        VExpr::bvar(3).instL(ls),
        VExpr::sort(u), quot_rel(), VExpr::sort(v),
        d3, quot_lift_hyp(v), VExpr::bvar(4),
        VExpr::bvar(3),
    );
    by crush
}

/// Exact structural expansion of `quot_lift_defeq()` instantiated at universe levels `[u, v]`.
pub law quot_lift_defeq_inst_l(u: VLevel, v: VLevel)
    ensures quot_lift_defeq().lhs.instL(levels_pair(u, v))
            == lam6(
                VExpr::sort(u), quot_rel(), VExpr::sort(v),
                VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
                quot_lift_hyp(v), VExpr::bvar(4),
                quot_lift_lhs_body(u, v),
            )
        && quot_lift_defeq().rhs.instL(levels_pair(u, v))
            == lam6(
                VExpr::sort(u), quot_rel(), VExpr::sort(v),
                VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
                quot_lift_hyp(v), VExpr::bvar(4),
                quot_lift_rhs_body(),
            )
        && quot_lift_defeq().r#type.instL(levels_pair(u, v))
            == forall6(
                VExpr::sort(u), quot_rel(), VExpr::sort(v),
                VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
                quot_lift_hyp(v), VExpr::bvar(4),
                VExpr::bvar(3),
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
        VExpr::sort(u), quot_rel(), VExpr::sort(v),
        VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
        quot_lift_hyp(v), VExpr::bvar(4),
        alpha, r, beta, f, h, a,
    )
}

/// Beta-body typing obligations for both sides of `quot_lift_defeq().instL([u, v])`.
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
        VExpr::sort(u), quot_rel(), VExpr::sort(v),
        VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
        quot_lift_hyp(v), VExpr::bvar(4),
        quot_lift_lhs_body(u, v), VExpr::bvar(3),
        alpha, r, beta, f, h, a,
    ) && beta6_bodies_typed(
        env, uvars, ctx,
        VExpr::sort(u), quot_rel(), VExpr::sort(v),
        VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
        quot_lift_hyp(v), VExpr::bvar(4),
        quot_lift_rhs_body(), VExpr::bvar(3),
        alpha, r, beta, f, h, a,
    )
}

law quot_lhs_step5(u: VLevel, v: VLevel, alpha: VExpr)
    ensures quot_lift_lhs_body(u, v).instN(alpha, 5)
        == app6(
            VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
            alpha.liftN(5, 0), VExpr::bvar(4), VExpr::bvar(3), VExpr::bvar(2), VExpr::bvar(1),
            quot_mk_app(u, alpha.liftN(5, 0), VExpr::bvar(4), VExpr::bvar(0)),
        )
{
    inst_at_const(quot_lift_name(), levels_pair(u, v), alpha, 5);
    inst_at_bvar_eq(5, alpha);
    inst_at_bvar_lt(4, alpha, 5);
    inst_at_bvar_lt(3, alpha, 5);
    inst_at_bvar_lt(2, alpha, 5);
    inst_at_bvar_lt(1, alpha, 5);
    inst_at_bvar_lt(0, alpha, 5);
    inst_at_quot_mk_step(u, VExpr::bvar(5), VExpr::bvar(4), VExpr::bvar(0), alpha.liftN(5, 0), VExpr::bvar(4), VExpr::bvar(0), alpha, 5);
    inst_at_app6_step(
        VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
        VExpr::bvar(5), VExpr::bvar(4), VExpr::bvar(3), VExpr::bvar(2), VExpr::bvar(1),
        quot_mk_app(u, VExpr::bvar(5), VExpr::bvar(4), VExpr::bvar(0)),
        alpha.liftN(5, 0), VExpr::bvar(4), VExpr::bvar(3), VExpr::bvar(2), VExpr::bvar(1),
        quot_mk_app(u, alpha.liftN(5, 0), VExpr::bvar(4), VExpr::bvar(0)),
        VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
        alpha, 5,
    );
    by crush([quot_lift_lhs_body])
}

law quot_lhs_step4(u: VLevel, v: VLevel, alpha: VExpr, r: VExpr)
    ensures app6(
            VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
            alpha.liftN(5, 0), VExpr::bvar(4), VExpr::bvar(3), VExpr::bvar(2), VExpr::bvar(1),
            quot_mk_app(u, alpha.liftN(5, 0), VExpr::bvar(4), VExpr::bvar(0)),
        ).instN(r, 4)
        == app6(
            VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
            alpha.liftN(4, 0), r.liftN(4, 0), VExpr::bvar(3), VExpr::bvar(2), VExpr::bvar(1),
            quot_mk_app(u, alpha.liftN(4, 0), r.liftN(4, 0), VExpr::bvar(0)),
        )
{
    inst_at_const(quot_lift_name(), levels_pair(u, v), r, 4);
    lift_n_step_inst(alpha, r, 4);
    inst_at_bvar_eq(4, r);
    inst_at_bvar_lt(3, r, 4);
    inst_at_bvar_lt(2, r, 4);
    inst_at_bvar_lt(1, r, 4);
    inst_at_bvar_lt(0, r, 4);
    inst_at_quot_mk_step(u, alpha.liftN(5, 0), VExpr::bvar(4), VExpr::bvar(0), alpha.liftN(4, 0), r.liftN(4, 0), VExpr::bvar(0), r, 4);
    inst_at_app6_step(
        VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
        alpha.liftN(5, 0), VExpr::bvar(4), VExpr::bvar(3), VExpr::bvar(2), VExpr::bvar(1),
        quot_mk_app(u, alpha.liftN(5, 0), VExpr::bvar(4), VExpr::bvar(0)),
        alpha.liftN(4, 0), r.liftN(4, 0), VExpr::bvar(3), VExpr::bvar(2), VExpr::bvar(1),
        quot_mk_app(u, alpha.liftN(4, 0), r.liftN(4, 0), VExpr::bvar(0)),
        VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
        r, 4,
    );
    by crush
}

law quot_lhs_step3(u: VLevel, v: VLevel, alpha: VExpr, r: VExpr, beta: VExpr)
    ensures app6(
            VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
            alpha.liftN(4, 0), r.liftN(4, 0), VExpr::bvar(3), VExpr::bvar(2), VExpr::bvar(1),
            quot_mk_app(u, alpha.liftN(4, 0), r.liftN(4, 0), VExpr::bvar(0)),
        ).instN(beta, 3)
        == app6(
            VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
            alpha.liftN(3, 0), r.liftN(3, 0), beta.liftN(3, 0), VExpr::bvar(2), VExpr::bvar(1),
            quot_mk_app(u, alpha.liftN(3, 0), r.liftN(3, 0), VExpr::bvar(0)),
        )
{
    inst_at_const(quot_lift_name(), levels_pair(u, v), beta, 3);
    lift_n_step_inst(alpha, beta, 3);
    lift_n_step_inst(r, beta, 3);
    inst_at_bvar_eq(3, beta);
    inst_at_bvar_lt(2, beta, 3);
    inst_at_bvar_lt(1, beta, 3);
    inst_at_bvar_lt(0, beta, 3);
    inst_at_quot_mk_step(u, alpha.liftN(4, 0), r.liftN(4, 0), VExpr::bvar(0), alpha.liftN(3, 0), r.liftN(3, 0), VExpr::bvar(0), beta, 3);
    inst_at_app6_step(
        VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
        alpha.liftN(4, 0), r.liftN(4, 0), VExpr::bvar(3), VExpr::bvar(2), VExpr::bvar(1),
        quot_mk_app(u, alpha.liftN(4, 0), r.liftN(4, 0), VExpr::bvar(0)),
        alpha.liftN(3, 0), r.liftN(3, 0), beta.liftN(3, 0), VExpr::bvar(2), VExpr::bvar(1),
        quot_mk_app(u, alpha.liftN(3, 0), r.liftN(3, 0), VExpr::bvar(0)),
        VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
        beta, 3,
    );
    by crush
}

law quot_lhs_step2(u: VLevel, v: VLevel, alpha: VExpr, r: VExpr, beta: VExpr, f: VExpr)
    ensures app6(
            VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
            alpha.liftN(3, 0), r.liftN(3, 0), beta.liftN(3, 0), VExpr::bvar(2), VExpr::bvar(1),
            quot_mk_app(u, alpha.liftN(3, 0), r.liftN(3, 0), VExpr::bvar(0)),
        ).instN(f, 2)
        == app6(
            VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
            alpha.liftN(2, 0), r.liftN(2, 0), beta.liftN(2, 0), f.liftN(2, 0), VExpr::bvar(1),
            quot_mk_app(u, alpha.liftN(2, 0), r.liftN(2, 0), VExpr::bvar(0)),
        )
{
    inst_at_const(quot_lift_name(), levels_pair(u, v), f, 2);
    lift_n_step_inst(alpha, f, 2);
    lift_n_step_inst(r, f, 2);
    lift_n_step_inst(beta, f, 2);
    inst_at_bvar_eq(2, f);
    inst_at_bvar_lt(1, f, 2);
    inst_at_bvar_lt(0, f, 2);
    inst_at_quot_mk_step(u, alpha.liftN(3, 0), r.liftN(3, 0), VExpr::bvar(0), alpha.liftN(2, 0), r.liftN(2, 0), VExpr::bvar(0), f, 2);
    inst_at_app6_step(
        VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
        alpha.liftN(3, 0), r.liftN(3, 0), beta.liftN(3, 0), VExpr::bvar(2), VExpr::bvar(1),
        quot_mk_app(u, alpha.liftN(3, 0), r.liftN(3, 0), VExpr::bvar(0)),
        alpha.liftN(2, 0), r.liftN(2, 0), beta.liftN(2, 0), f.liftN(2, 0), VExpr::bvar(1),
        quot_mk_app(u, alpha.liftN(2, 0), r.liftN(2, 0), VExpr::bvar(0)),
        VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
        f, 2,
    );
    by crush
}

law quot_lhs_step1(u: VLevel, v: VLevel, alpha: VExpr, r: VExpr, beta: VExpr, f: VExpr, h: VExpr)
    ensures app6(
            VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
            alpha.liftN(2, 0), r.liftN(2, 0), beta.liftN(2, 0), f.liftN(2, 0), VExpr::bvar(1),
            quot_mk_app(u, alpha.liftN(2, 0), r.liftN(2, 0), VExpr::bvar(0)),
        ).instN(h, 1)
        == app6(
            VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
            alpha.liftN(1, 0), r.liftN(1, 0), beta.liftN(1, 0), f.liftN(1, 0), h.liftN(1, 0),
            quot_mk_app(u, alpha.liftN(1, 0), r.liftN(1, 0), VExpr::bvar(0)),
        )
{
    inst_at_const(quot_lift_name(), levels_pair(u, v), h, 1);
    lift_n_step_inst(alpha, h, 1);
    lift_n_step_inst(r, h, 1);
    lift_n_step_inst(beta, h, 1);
    lift_n_step_inst(f, h, 1);
    inst_at_bvar_eq(1, h);
    inst_at_bvar_lt(0, h, 1);
    inst_at_quot_mk_step(u, alpha.liftN(2, 0), r.liftN(2, 0), VExpr::bvar(0), alpha.liftN(1, 0), r.liftN(1, 0), VExpr::bvar(0), h, 1);
    inst_at_app6_step(
        VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
        alpha.liftN(2, 0), r.liftN(2, 0), beta.liftN(2, 0), f.liftN(2, 0), VExpr::bvar(1),
        quot_mk_app(u, alpha.liftN(2, 0), r.liftN(2, 0), VExpr::bvar(0)),
        alpha.liftN(1, 0), r.liftN(1, 0), beta.liftN(1, 0), f.liftN(1, 0), h.liftN(1, 0),
        quot_mk_app(u, alpha.liftN(1, 0), r.liftN(1, 0), VExpr::bvar(0)),
        VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
        h, 1,
    );
    by crush
}

law quot_lhs_step0(u: VLevel, v: VLevel, alpha: VExpr, r: VExpr, beta: VExpr, f: VExpr, h: VExpr, a: VExpr)
    ensures app6(
            VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
            alpha.liftN(1, 0), r.liftN(1, 0), beta.liftN(1, 0), f.liftN(1, 0), h.liftN(1, 0),
            quot_mk_app(u, alpha.liftN(1, 0), r.liftN(1, 0), VExpr::bvar(0)),
        ).instN(a, 0)
        == app6(
            VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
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
    eq_trans_expr(VExpr::bvar(0).instN(a, 0), a.liftN(0, 0), a);
    inst_at_quot_mk_step(u, alpha.liftN(1, 0), r.liftN(1, 0), VExpr::bvar(0), alpha, r, a, a, 0);
    inst_at_app6_step(
        VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
        alpha.liftN(1, 0), r.liftN(1, 0), beta.liftN(1, 0), f.liftN(1, 0), h.liftN(1, 0),
        quot_mk_app(u, alpha.liftN(1, 0), r.liftN(1, 0), VExpr::bvar(0)),
        alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a),
        VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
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
            VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
            alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a),
        )
{
    let lift_c: VExpr = VExpr::r#const(quot_lift_name(), levels_pair(u, v));
    let m5: VExpr = app6(lift_c, alpha.liftN(5, 0), VExpr::bvar(4), VExpr::bvar(3), VExpr::bvar(2), VExpr::bvar(1), quot_mk_app(u, alpha.liftN(5, 0), VExpr::bvar(4), VExpr::bvar(0)));
    let m4: VExpr = app6(lift_c, alpha.liftN(4, 0), r.liftN(4, 0), VExpr::bvar(3), VExpr::bvar(2), VExpr::bvar(1), quot_mk_app(u, alpha.liftN(4, 0), r.liftN(4, 0), VExpr::bvar(0)));
    let m3: VExpr = app6(lift_c, alpha.liftN(3, 0), r.liftN(3, 0), beta.liftN(3, 0), VExpr::bvar(2), VExpr::bvar(1), quot_mk_app(u, alpha.liftN(3, 0), r.liftN(3, 0), VExpr::bvar(0)));
    let m2: VExpr = app6(lift_c, alpha.liftN(2, 0), r.liftN(2, 0), beta.liftN(2, 0), f.liftN(2, 0), VExpr::bvar(1), quot_mk_app(u, alpha.liftN(2, 0), r.liftN(2, 0), VExpr::bvar(0)));
    let m1: VExpr = app6(lift_c, alpha.liftN(1, 0), r.liftN(1, 0), beta.liftN(1, 0), f.liftN(1, 0), h.liftN(1, 0), quot_mk_app(u, alpha.liftN(1, 0), r.liftN(1, 0), VExpr::bvar(0)));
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
    ensures VExpr::app(VExpr::bvar(2), VExpr::bvar(0)).instN(arg, k)
        == VExpr::app(VExpr::bvar(2), VExpr::bvar(0))
{
    assert(0 < 2);
    assert(0 < k);
    inst_at_bvar_lt(2, arg, k);
    inst_at_bvar_lt(0, arg, k);
    inst_at_app_step(VExpr::bvar(2), VExpr::bvar(0), VExpr::bvar(2), VExpr::bvar(0), arg, k);
    by crush
}

law quot_rhs_step5(alpha: VExpr)
    ensures quot_lift_rhs_body().instN(alpha, 5) == VExpr::app(VExpr::bvar(2), VExpr::bvar(0))
{
    quot_rhs_step_lt(alpha, 5);
    by crush([quot_lift_rhs_body])
}

law quot_rhs_step2(f: VExpr)
    ensures VExpr::app(VExpr::bvar(2), VExpr::bvar(0)).instN(f, 2)
        == VExpr::app(f.liftN(2, 0), VExpr::bvar(0))
{
    inst_at_bvar_eq(2, f);
    inst_at_bvar_lt(0, f, 2);
    inst_at_app_step(VExpr::bvar(2), VExpr::bvar(0), f.liftN(2, 0), VExpr::bvar(0), f, 2);
    by crush
}

law quot_rhs_step1(f: VExpr, h: VExpr)
    ensures VExpr::app(f.liftN(2, 0), VExpr::bvar(0)).instN(h, 1)
        == VExpr::app(f.liftN(1, 0), VExpr::bvar(0))
{
    lift_n_step_inst(f, h, 1);
    inst_at_bvar_lt(0, h, 1);
    inst_at_app_step(f.liftN(2, 0), VExpr::bvar(0), f.liftN(1, 0), VExpr::bvar(0), h, 1);
    by crush
}

law quot_rhs_step0(f: VExpr, a: VExpr)
    ensures VExpr::app(f.liftN(1, 0), VExpr::bvar(0)).instN(a, 0) == VExpr::app(f, a)
{
    inst_at_lift1_zero(f, a);
    inst_at_bvar_eq(0, a);
    lift_n_zero(a, 0);
    eq_trans_expr(VExpr::bvar(0).instN(a, 0), a.liftN(0, 0), a);
    inst_at_app_step(f.liftN(1, 0), VExpr::bvar(0), f, a, a, 0);
    by crush
}

law quot_lift_rhs_inst6(
    alpha: VExpr, r: VExpr, beta: VExpr, f: VExpr, h: VExpr, a: VExpr,
)
    ensures inst6(quot_lift_rhs_body(), alpha, r, beta, f, h, a) == VExpr::app(f, a)
{
    let base: VExpr = VExpr::app(VExpr::bvar(2), VExpr::bvar(0));
    let m2: VExpr = VExpr::app(f.liftN(2, 0), VExpr::bvar(0));
    let m1: VExpr = VExpr::app(f.liftN(1, 0), VExpr::bvar(0));
    quot_rhs_step5(alpha);
    quot_rhs_step_lt(r, 4);
    quot_rhs_step_lt(beta, 3);
    quot_rhs_step2(f);
    quot_rhs_step1(f, h);
    quot_rhs_step0(f, a);
    inst6_chain(quot_lift_rhs_body(), base, base, base, m2, m1, VExpr::app(f, a), alpha, r, beta, f, h, a);
    by crush
}

law quot_lift_defeq_inst_l_is_def_eq(
    env: VEnv, uvars: Nat, ctx: Seq<VExpr>, u: VLevel, v: VLevel,
)
    requires env.defeqs.contains(quot_lift_defeq())
    requires u.WF(uvars)
    requires v.WF(uvars)
    ensures IsDefEq(
        env, uvars, ctx,
        lam6(
            VExpr::sort(u), quot_rel(), VExpr::sort(v),
            VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
            quot_lift_hyp(v), VExpr::bvar(4), quot_lift_lhs_body(u, v),
        ),
        lam6(
            VExpr::sort(u), quot_rel(), VExpr::sort(v),
            VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
            quot_lift_hyp(v), VExpr::bvar(4), quot_lift_rhs_body(),
        ),
        forall6(
            VExpr::sort(u), quot_rel(), VExpr::sort(v),
            VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
            quot_lift_hyp(v), VExpr::bvar(4), VExpr::bvar(3),
        ),
    )
{
    whnf_quot_lift_sound(env, uvars, ctx, u, v);
    quot_lift_defeq_inst_l(u, v);
    is_def_eq_rew(
        env, uvars, ctx,
        quot_lift_defeq().lhs.instL(levels_pair(u, v)),
        quot_lift_defeq().rhs.instL(levels_pair(u, v)),
        quot_lift_defeq().r#type.instL(levels_pair(u, v)),
        lam6(
            VExpr::sort(u), quot_rel(), VExpr::sort(v),
            VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
            quot_lift_hyp(v), VExpr::bvar(4), quot_lift_lhs_body(u, v),
        ),
        lam6(
            VExpr::sort(u), quot_rel(), VExpr::sort(v),
            VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
            quot_lift_hyp(v), VExpr::bvar(4), quot_lift_rhs_body(),
        ),
        forall6(
            VExpr::sort(u), quot_rel(), VExpr::sort(v),
            VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
            quot_lift_hyp(v), VExpr::bvar(4), VExpr::bvar(3),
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
    requires u.WF(uvars)
    requires v.WF(uvars)
    requires quot_lift_args_typed(env, uvars, ctx, u, v, alpha, r, beta, f, h, a)
    ensures IsDefEq(
        env, uvars, ctx,
        app6(
            lam6(
                VExpr::sort(u), quot_rel(), VExpr::sort(v),
                VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
                quot_lift_hyp(v), VExpr::bvar(4), quot_lift_lhs_body(u, v),
            ),
            alpha, r, beta, f, h, a,
        ),
        app6(
            lam6(
                VExpr::sort(u), quot_rel(), VExpr::sort(v),
                VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
                quot_lift_hyp(v), VExpr::bvar(4), quot_lift_rhs_body(),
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
            VExpr::sort(u), quot_rel(), VExpr::sort(v),
            VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
            quot_lift_hyp(v), VExpr::bvar(4), quot_lift_lhs_body(u, v),
        ),
        lam6(
            VExpr::sort(u), quot_rel(), VExpr::sort(v),
            VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
            quot_lift_hyp(v), VExpr::bvar(4), quot_lift_rhs_body(),
        ),
        VExpr::sort(u), quot_rel(), VExpr::sort(v),
        VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
        quot_lift_hyp(v), VExpr::bvar(4), VExpr::bvar(3),
        alpha, r, beta, f, h, a,
    );
    inst6_bvar3(alpha, r, beta, f, h, a);
    is_def_eq_rew_ty(
        env, uvars, ctx,
        app6(
            lam6(
                VExpr::sort(u), quot_rel(), VExpr::sort(v),
                VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
                quot_lift_hyp(v), VExpr::bvar(4), quot_lift_lhs_body(u, v),
            ),
            alpha, r, beta, f, h, a,
        ),
        app6(
            lam6(
                VExpr::sort(u), quot_rel(), VExpr::sort(v),
                VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
                quot_lift_hyp(v), VExpr::bvar(4), quot_lift_rhs_body(),
            ),
            alpha, r, beta, f, h, a,
        ),
        inst6(VExpr::bvar(3), alpha, r, beta, f, h, a),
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
                VExpr::sort(u), quot_rel(), VExpr::sort(v),
                VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
                quot_lift_hyp(v), VExpr::bvar(4), quot_lift_lhs_body(u, v),
            ),
            alpha, r, beta, f, h, a,
        ),
        app6(
            VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
            alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a),
        ),
        beta,
    )
{
    beta6_sound(
        env, uvars, ctx,
        VExpr::sort(u), quot_rel(), VExpr::sort(v),
        VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
        quot_lift_hyp(v), VExpr::bvar(4), quot_lift_lhs_body(u, v), VExpr::bvar(3),
        alpha, r, beta, f, h, a,
    );
    quot_lift_lhs_inst6(u, v, alpha, r, beta, f, h, a);
    inst6_bvar3(alpha, r, beta, f, h, a);
    is_def_eq_rew_rhs_ty(
        env, uvars, ctx,
        app6(
            lam6(
                VExpr::sort(u), quot_rel(), VExpr::sort(v),
                VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
                quot_lift_hyp(v), VExpr::bvar(4), quot_lift_lhs_body(u, v),
            ),
            alpha, r, beta, f, h, a,
        ),
        inst6(quot_lift_lhs_body(u, v), alpha, r, beta, f, h, a),
        inst6(VExpr::bvar(3), alpha, r, beta, f, h, a),
        app6(
            VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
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
                VExpr::sort(u), quot_rel(), VExpr::sort(v),
                VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
                quot_lift_hyp(v), VExpr::bvar(4), quot_lift_rhs_body(),
            ),
            alpha, r, beta, f, h, a,
        ),
        VExpr::app(f, a),
        beta,
    )
{
    beta6_sound(
        env, uvars, ctx,
        VExpr::sort(u), quot_rel(), VExpr::sort(v),
        VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
        quot_lift_hyp(v), VExpr::bvar(4), quot_lift_rhs_body(), VExpr::bvar(3),
        alpha, r, beta, f, h, a,
    );
    quot_lift_rhs_inst6(alpha, r, beta, f, h, a);
    inst6_bvar3(alpha, r, beta, f, h, a);
    is_def_eq_rew_rhs_ty(
        env, uvars, ctx,
        app6(
            lam6(
                VExpr::sort(u), quot_rel(), VExpr::sort(v),
                VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
                quot_lift_hyp(v), VExpr::bvar(4), quot_lift_rhs_body(),
            ),
            alpha, r, beta, f, h, a,
        ),
        inst6(quot_lift_rhs_body(), alpha, r, beta, f, h, a),
        inst6(VExpr::bvar(3), alpha, r, beta, f, h, a),
        VExpr::app(f, a),
        beta,
    );
    by crush
}

/// Full `Quot.lift` beta-computation soundness (`tc.tl::reduce_quot`):
/// `Quot.lift.{u,v} alpha r beta f h (Quot.mk.{u} alpha r a) ≡ VExpr::app(f, a) : beta`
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
    requires u.WF(uvars)
    requires v.WF(uvars)
    requires quot_lift_args_typed(env, uvars, ctx, u, v, alpha, r, beta, f, h, a)
    requires quot_lift_bodies_typed(env, uvars, ctx, u, v, alpha, r, beta, f, h, a)
    ensures IsDefEq(
        env, uvars, ctx,
        app6(VExpr::r#const(quot_lift_name(), levels_pair(u, v)), alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a)),
        VExpr::app(f, a),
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
                VExpr::sort(u), quot_rel(), VExpr::sort(v),
                VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
                quot_lift_hyp(v), VExpr::bvar(4), quot_lift_lhs_body(u, v),
            ),
            alpha, r, beta, f, h, a,
        ),
        app6(
            VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
            alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a),
        ),
        beta,
    );
    is_def_eq_trans(
        env, uvars, ctx,
        app6(
            VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
            alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a),
        ),
        app6(
            lam6(
                VExpr::sort(u), quot_rel(), VExpr::sort(v),
                VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
                quot_lift_hyp(v), VExpr::bvar(4), quot_lift_lhs_body(u, v),
            ),
            alpha, r, beta, f, h, a,
        ),
        app6(
            lam6(
                VExpr::sort(u), quot_rel(), VExpr::sort(v),
                VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
                quot_lift_hyp(v), VExpr::bvar(4), quot_lift_rhs_body(),
            ),
            alpha, r, beta, f, h, a,
        ),
        beta,
    );
    is_def_eq_trans(
        env, uvars, ctx,
        app6(
            VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
            alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a),
        ),
        app6(
            lam6(
                VExpr::sort(u), quot_rel(), VExpr::sort(v),
                VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1)),
                quot_lift_hyp(v), VExpr::bvar(4), quot_lift_rhs_body(),
            ),
            alpha, r, beta, f, h, a,
        ),
        VExpr::app(f, a),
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
    requires u.WF(uvars)
    requires v.WF(uvars)
    requires quot_lift_args_typed(env, uvars, ctx, u, v, alpha, r, beta, f, h, a)
    requires quot_lift_bodies_typed(env, uvars, ctx, u, v, alpha, r, beta, f, h, a)
    ensures HasType(env, uvars, ctx, VExpr::app(f, a), beta)
{
    whnf_quot_lift_beta_sound(env, uvars, ctx, u, v, alpha, r, beta, f, h, a);
    has_type_of_is_def_eq_rhs(
        env, uvars, ctx,
        app6(VExpr::r#const(quot_lift_name(), levels_pair(u, v)), alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a)),
        VExpr::app(f, a),
        beta,
    );
    by crush
}

// ---- 2f. Projection Reduction (`whnf_proj_sound`, `whnf_proj_app_sound`) ----------------------------

/// Soundness of structure projection reduction (`tc.tl::reduce_proj`) by rule `extra`.
pub law whnf_proj_sound(
    env: VEnv,
    uvars: Nat,
    ctx: Seq<VExpr>,
    df: VDefEq,
    ls: Seq<VLevel>,
)
    requires env.defeqs.contains(df) && levels_wf(ls, uvars) && ls.len() == df.uvars
    ensures IsDefEq(env, uvars, ctx, df.lhs.instL(ls), df.rhs.instL(ls), df.r#type.instL(ls))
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
    requires df.r#type.instL(ls) == VExpr::forallE(dom, body)
    requires HasType(env, uvars, ctx, arg, dom)
    ensures IsDefEq(
        env, uvars, ctx,
        VExpr::app(df.lhs.instL(ls), arg),
        VExpr::app(df.rhs.instL(ls), arg),
        body.inst(arg),
    )
{
    whnf_proj_sound(env, uvars, ctx, df, ls);
    is_def_eq_rew(
        env, uvars, ctx,
        df.lhs.instL(ls), df.rhs.instL(ls), df.r#type.instL(ls),
        df.lhs.instL(ls), df.rhs.instL(ls), VExpr::forallE(dom, body),
    );
    is_def_eq_app_head(
        env, uvars, ctx,
        df.lhs.instL(ls),
        df.rhs.instL(ls),
        arg, dom, body,
    );
    by crush
}

// ---- 2g. `Nat` Literal Acceleration (`tc.tl::reduce_nat_op`) ----------------------------------------
//
// lean4lean's route (`Verify/Primitive.lean`): an operation reflects a function on literals if the
// equations defining it hold, which lean4lean's checker tests when the operation is declared, and
// kernel acceleration is sound where the operations reflect. The tl kernel pins the hashes of the
// declarations instead, so the equations are premises here until the inductive declarations they
// unfold to are specified. They are stated at the reduction's context, where lean4lean gets them
// from the closed ones by weakening.

pub open(pub) ghost fn nat_pred_name() -> VName { VName::str(nat_name(), String::from_str("pred")) }
pub open(pub) ghost fn nat_add_name() -> VName { VName::str(nat_name(), String::from_str("add")) }
pub open(pub) ghost fn nat_sub_name() -> VName { VName::str(nat_name(), String::from_str("sub")) }
pub open(pub) ghost fn nat_mul_name() -> VName { VName::str(nat_name(), String::from_str("mul")) }
pub open(pub) ghost fn nat_div_name() -> VName { VName::str(nat_name(), String::from_str("div")) }
pub open(pub) ghost fn nat_shl_name() -> VName { VName::str(nat_name(), String::from_str("shiftLeft")) }
pub open(pub) ghost fn nat_shr_name() -> VName { VName::str(nat_name(), String::from_str("shiftRight")) }

/// The constant `op`, at no universe levels.
pub open(pub) ghost fn nat_const(op: VName) -> VExpr { VExpr::r#const(op, Seq::empty()) }

/// `f a b`.
pub open(pub) ghost fn nat_app2(f: VExpr, a: VExpr, b: VExpr) -> VExpr { VExpr::app(VExpr::app(f, a), b) }

/// `Nat → Nat` and `Nat → Nat → Nat`.
pub open(pub) ghost fn nat_arrow1() -> VExpr { VExpr::forallE(VExpr::nat(), VExpr::nat()) }
pub open(pub) ghost fn nat_arrow2() -> VExpr { VExpr::forallE(VExpr::nat(), nat_arrow1()) }

/// `Nat : Type`, `Nat.zero : Nat` and `Nat.succ : Nat → Nat` are declared.
pub open(pub) ghost fn nat_declared(env: VEnv) -> Prop {
    env.constants.get(nat_name())
            == Option::Some(VConstant { uvars: 0, r#type: VExpr::sort(VLevel::succ(VLevel::zero)) })
        && env.constants.get(nat_zero_name()) == Option::Some(VConstant { uvars: 0, r#type: VExpr::nat() })
        && env.constants.get(nat_succ_name()) == Option::Some(VConstant { uvars: 0, r#type: nat_arrow1() })
}

// Lean's `Nat` operations (tl's `-` and `/` are partial), and the base and second argument of the
// binary scheme's successor equation.
pub open(pub) ghost fn nat_succ_f(x: Nat) -> Nat { x + 1 }
pub open(pub) ghost fn nat_pred_f(x: Nat) -> Nat { if x == 0 { 0 } else { x - 1 } }
pub open(pub) ghost fn nat_add_f(x: Nat, y: Nat) -> Nat { x + y }
pub open(pub) ghost fn nat_sub_f(x: Nat, y: Nat) -> Nat { if x >= y { x - y } else { 0 } }
pub open(pub) ghost fn nat_mul_f(x: Nat, y: Nat) -> Nat { x * y }
pub open(pub) ghost fn nat_div_f(x: Nat, y: Nat) -> Nat { if y == 0 { 0 } else { x / y } }
pub open(pub) ghost fn nat_shl_f(x: Nat, y: Nat) -> Nat { x * pow2(y) }
pub open(pub) ghost fn nat_shr_f(x: Nat, y: Nat) -> Nat { x / pow2(y) }
pub open(pub) ghost fn nat_zero_f(x: Nat) -> Nat { 0 }
pub open(pub) ghost fn nat_id_f(x: Nat) -> Nat { x }
pub open(pub) ghost fn nat_two_f(x: Nat) -> Nat { 2 }

/// `op` computes `f` on literals, at `(uvars, ctx)`.
pub open(pub) ghost fn nat_reflects(
    env: VEnv, uvars: Nat, ctx: Seq<VExpr>, op: VExpr, f: ghost fn(Nat, Nat) -> Nat,
) -> Prop {
    forall a: Nat, b: Nat {
        IsDefEq(env, uvars, ctx, nat_app2(op, VExpr::natLit(a), VExpr::natLit(b)), VExpr::natLit(f(a, b)), VExpr::nat())
    }
}

/// A literal equation for `res` is one for any number equal to it.
law nat_accel_rew(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, e: VExpr, res: Nat, res2: Nat)
    requires IsDefEq(env, uvars, ctx, e, VExpr::natLit(res), VExpr::nat())
    requires res == res2
    ensures IsDefEq(env, uvars, ctx, e, VExpr::natLit(res2), VExpr::nat())
    by crush;

/// Computing `f` on every pair of literals is `nat_reflects`.
law nat_reflects_of(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, op: VExpr, f: ghost fn(Nat, Nat) -> Nat)
    requires forall a: Nat, b: Nat {
        IsDefEq(env, uvars, ctx, nat_app2(op, VExpr::natLit(a), VExpr::natLit(b)), VExpr::natLit(f(a, b)), VExpr::nat())
    }
    ensures nat_reflects(env, uvars, ctx, op, f)
    by crush([nat_reflects]);

/// A declared constant of no universe parameters has its type in every context.
law nat_const_typed(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, c: VName, ty: VExpr)
    requires env.constants.get(c) == Option::Some(VConstant { uvars: 0, r#type: ty })
    requires ty.instL(Seq::empty()) == ty
    ensures IsDefEq(env, uvars, ctx, nat_const(c), nat_const(c), ty)
{
    assert(levels_wf(Seq::empty(), uvars)) by { by crush([levels_wf]) };
    assert(levels_equiv(Seq::empty(), Seq::empty())) by { by crush([levels_equiv]) };
    let ci: VConstant = VConstant { uvars: 0, r#type: ty };
    IsDefEq::constDF(env, uvars, ctx, c, ci, Seq::empty(), Seq::empty());
    is_def_eq_rew_ty(env, uvars, ctx, nat_const(c), nat_const(c), ci.r#type.instL(Seq::empty()), ty);
    by crush([nat_const])
}

#[simp]
law levels_inst_empty(ls: Seq<VLevel>)
    ensures levels_inst(Seq::empty(), ls) == Seq::empty()
    by crush([levels_inst]);

law nat_types_inst_l()
    ensures VExpr::sort(VLevel::succ(VLevel::zero)).instL(Seq::empty()) == VExpr::sort(VLevel::succ(VLevel::zero))
        && VExpr::nat().instL(Seq::empty()) == VExpr::nat()
        && nat_arrow1().instL(Seq::empty()) == nat_arrow1()
{
    levels_inst_empty(Seq::empty());
    by crush([VExpr::instL, VLevel::inst, VExpr::nat, nat_arrow1])
}

/// `Nat`, `Nat.zero` and `Nat.succ` typed in every context.
law nat_decls_typed(env: VEnv, uvars: Nat, ctx: Seq<VExpr>)
    requires nat_declared(env)
    ensures IsDefEq(env, uvars, ctx, VExpr::nat(), VExpr::nat(), VExpr::sort(VLevel::succ(VLevel::zero)))
        && IsDefEq(env, uvars, ctx, VExpr::natZero(), VExpr::natZero(), VExpr::nat())
        && IsDefEq(env, uvars, ctx, VExpr::natSucc(), VExpr::natSucc(), nat_arrow1())
{
    nat_types_inst_l();
    nat_const_typed(env, uvars, ctx, nat_name(), VExpr::sort(VLevel::succ(VLevel::zero)));
    nat_const_typed(env, uvars, ctx, nat_zero_name(), VExpr::nat());
    nat_const_typed(env, uvars, ctx, nat_succ_name(), nat_arrow1());
    by crush([nat_const, VExpr::nat, VExpr::natZero, VExpr::natSucc])
}

/// Literals are closed.
pub law nat_lit_closed(n: Nat, k: Nat)
    ensures VExpr::natLit(n).ClosedN(k)
    decreases n
{
    if n == 0 {
        by crush([VExpr::natLit, VExpr::natZero, VExpr::ClosedN])
    } else {
        nat_lit_closed(n - 1, k);
        by crush([VExpr::natLit, VExpr::natSucc, VExpr::ClosedN])
    }
}

law nat_lit_inst(n: Nat, a: VExpr, k: Nat)
    ensures VExpr::natLit(n).instN(a, k) == VExpr::natLit(n)
{
    nat_lit_closed(n, 0);
    closed_inst_at_noop(VExpr::natLit(n), a, 0, k);
}

/// `n` is a `Nat` in every context.
pub law nat_lit_typed(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, n: Nat)
    requires nat_declared(env)
    ensures IsDefEq(env, uvars, ctx, VExpr::natLit(n), VExpr::natLit(n), VExpr::nat())
    decreases n
{
    if n == 0 {
        nat_decls_typed(env, uvars, ctx);
        assert(VExpr::natLit(n) == VExpr::natZero()) by { by crush([VExpr::natLit]) };
        is_def_eq_rew(env, uvars, ctx, VExpr::natZero(), VExpr::natZero(), VExpr::nat(),
            VExpr::natLit(n), VExpr::natLit(n), VExpr::nat());
        by crush
    } else {
        nat_decls_typed(env, uvars, ctx);
        nat_lit_typed(env, uvars, ctx, n - 1);
        let p: VExpr = VExpr::natLit(n - 1);
        IsDefEq::appDF(env, uvars, ctx, VExpr::natSucc(), VExpr::natSucc(), VExpr::nat(), VExpr::nat(), p, p);
        assert(VExpr::nat().inst(p) == VExpr::nat()) by { by crush([VExpr::inst, VExpr::instN, VExpr::nat]) };
        assert(VExpr::natLit(n) == VExpr::app(VExpr::natSucc(), p)) by { by crush([VExpr::natLit]) };
        is_def_eq_rew(env, uvars, ctx, VExpr::app(VExpr::natSucc(), p), VExpr::app(VExpr::natSucc(), p),
            VExpr::nat().inst(p), VExpr::natLit(n), VExpr::natLit(n), VExpr::nat());
        by crush
    }
}

/// Substituting a typed argument into an equation under one binder: `lamDF`, `appDF` and `beta`.
pub law is_def_eq_inst_by_beta(
    env: VEnv, uvars: Nat, ctx: Seq<VExpr>, dom: VExpr, u: VLevel, l: VExpr, r: VExpr, ty: VExpr, arg: VExpr,
)
    requires IsDefEq(env, uvars, ctx, dom, dom, VExpr::sort(u))
    requires IsDefEq(env, uvars, Seq::cons(dom, ctx), l, r, ty)
    requires IsDefEq(env, uvars, ctx, arg, arg, dom)
    ensures IsDefEq(env, uvars, ctx, l.inst(arg), r.inst(arg), ty.inst(arg))
{
    let c: Seq<VExpr> = Seq::cons(dom, ctx);
    has_type_of_is_def_eq_lhs(env, uvars, c, l, r, ty);
    has_type_of_is_def_eq_rhs(env, uvars, c, l, r, ty);
    let fl: VExpr = VExpr::lam(dom, l);
    let fr: VExpr = VExpr::lam(dom, r);
    IsDefEq::lamDF(env, uvars, ctx, dom, dom, u, l, r, ty);
    IsDefEq::appDF(env, uvars, ctx, fl, fr, dom, ty, arg, arg);
    IsDefEq::beta(env, uvars, ctx, dom, l, ty, arg);
    IsDefEq::beta(env, uvars, ctx, dom, r, ty, arg);
    let t: VExpr = ty.inst(arg);
    is_def_eq_symm(env, uvars, ctx, VExpr::app(fl, arg), l.inst(arg), t);
    is_def_eq_trans(env, uvars, ctx, l.inst(arg), VExpr::app(fl, arg), VExpr::app(fr, arg), t);
    is_def_eq_trans(env, uvars, ctx, l.inst(arg), VExpr::app(fr, arg), r.inst(arg), t);
}

/// `l ≡ r : Nat` under one `Nat` binder, at the literal `n`.
law nat_inst1(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, l: VExpr, r: VExpr, n: Nat)
    requires nat_declared(env)
    requires IsDefEq(env, uvars, Seq::cons(VExpr::nat(), ctx), l, r, VExpr::nat())
    ensures IsDefEq(env, uvars, ctx, l.inst(VExpr::natLit(n)), r.inst(VExpr::natLit(n)), VExpr::nat())
{
    nat_decls_typed(env, uvars, ctx);
    nat_lit_typed(env, uvars, ctx, n);
    is_def_eq_inst_by_beta(env, uvars, ctx, VExpr::nat(), VLevel::succ(VLevel::zero), l, r, VExpr::nat(),
        VExpr::natLit(n));
    assert(VExpr::nat().inst(VExpr::natLit(n)) == VExpr::nat()) by { by crush([VExpr::inst, VExpr::instN, VExpr::nat]) };
    is_def_eq_rew_ty(env, uvars, ctx, l.inst(VExpr::natLit(n)), r.inst(VExpr::natLit(n)),
        VExpr::nat().inst(VExpr::natLit(n)), VExpr::nat());
}

/// Instantiating the two innermost variables of a closed `f` applied to two terms.
law nat_inst2_app2(f: VExpr, x: VExpr, y: VExpr, s: VExpr, t: VExpr)
    requires f.ClosedN(0)
    ensures nat_app2(f, x, y).inst(s).inst(t) == nat_app2(f, x.inst(s).inst(t), y.inst(s).inst(t))
{
    closed_inst_at_noop(f, s, 0, 0);
    closed_inst_at_noop(f, t, 0, 0);
    by crush([nat_app2, VExpr::inst, VExpr::instN])
}

/// Instantiating the two innermost variables of a closed `g` applied to one term.
law nat_inst2_app1(g: VExpr, x: VExpr, s: VExpr, t: VExpr)
    requires g.ClosedN(0)
    ensures VExpr::app(g, x).inst(s).inst(t) == VExpr::app(g, x.inst(s).inst(t))
{
    closed_inst_at_noop(g, s, 0, 0);
    closed_inst_at_noop(g, t, 0, 0);
    by crush([VExpr::inst, VExpr::instN])
}

law nat_inst2_lit(n: Nat, s: VExpr, t: VExpr)
    ensures VExpr::natLit(n).inst(s).inst(t) == VExpr::natLit(n)
{
    nat_lit_inst(n, s, 0);
    nat_lit_inst(n, t, 0);
    by crush([VExpr::inst])
}

/// The variables of the successor equation, `x` (`bvar 1`) and `y` (`bvar 0`), at the literals
/// `a` and `p`, and `succ y` there.
law nat_inst2_vars(a: Nat, p: Nat)
    ensures VExpr::bvar(1).inst(VExpr::natLit(p)).inst(VExpr::natLit(a)) == VExpr::natLit(a)
        && VExpr::bvar(0).inst(VExpr::natLit(p)).inst(VExpr::natLit(a)) == VExpr::natLit(p)
        && VExpr::app(VExpr::natSucc(), VExpr::bvar(0)).inst(VExpr::natLit(p)).inst(VExpr::natLit(a))
            == VExpr::natLit(p + 1)
{
    lift_n_zero(VExpr::natLit(a), 0);
    lift_n_zero(VExpr::natLit(p), 0);
    nat_lit_inst(p, VExpr::natLit(a), 0);
    assert(VExpr::bvar(1).inst(VExpr::natLit(p)) == VExpr::bvar(0)) by { by crush([VExpr::inst, VExpr::instN, VExpr::instVar]) };
    assert(VExpr::bvar(0).inst(VExpr::natLit(p)) == VExpr::natLit(p)) by { by crush([VExpr::inst, VExpr::instN, VExpr::instVar]) };
    assert(VExpr::bvar(0).inst(VExpr::natLit(a)) == VExpr::natLit(a)) by { by crush([VExpr::inst, VExpr::instN, VExpr::instVar]) };
    assert(VExpr::natSucc().inst(VExpr::natLit(p)) == VExpr::natSucc()
        && VExpr::natSucc().inst(VExpr::natLit(a)) == VExpr::natSucc()) by {
        by crush([VExpr::inst, VExpr::instN, VExpr::natSucc])
    };
    assert(VExpr::natLit(p).inst(VExpr::natLit(a)) == VExpr::natLit(p)) by { by crush([VExpr::inst]) };
    assert(VExpr::natLit(p + 1) == VExpr::app(VExpr::natSucc(), VExpr::natLit(p))) by { by crush([VExpr::natLit]) };
    by crush([VExpr::inst, VExpr::instN])
}

/// The base equation `f x 0 ≡ z` at the literal `a`.
law nat_base_inst(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, f: VExpr, z: VExpr, a: Nat)
    requires nat_declared(env)
    requires f.ClosedN(0)
    requires IsDefEq(env, uvars, Seq::cons(VExpr::nat(), ctx),
        nat_app2(f, VExpr::bvar(0), VExpr::natZero()), z, VExpr::nat())
    ensures IsDefEq(env, uvars, ctx, nat_app2(f, VExpr::natLit(a), VExpr::natLit(0)), z.inst(VExpr::natLit(a)),
        VExpr::nat())
{
    let l: VExpr = nat_app2(f, VExpr::bvar(0), VExpr::natZero());
    let lit_a: VExpr = VExpr::natLit(a);
    nat_inst1(env, uvars, ctx, l, z, a);
    closed_inst_at_noop(f, lit_a, 0, 0);
    lift_n_zero(lit_a, 0);
    assert(VExpr::natLit(0) == VExpr::natZero()) by { by crush([VExpr::natLit]) };
    assert(l.inst(lit_a) == nat_app2(f, lit_a, VExpr::natLit(0))) by {
        by crush([nat_app2, VExpr::inst, VExpr::instN, VExpr::instVar, VExpr::natZero])
    };
    is_def_eq_rew(env, uvars, ctx, l.inst(lit_a), z.inst(lit_a), VExpr::nat(),
        nat_app2(f, lit_a, VExpr::natLit(0)), z.inst(lit_a), VExpr::nat());
}

/// The successor equation `f x (succ y) ≡ r` at the literals `a` and `p`.
law nat_step_inst(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, f: VExpr, r: VExpr, a: Nat, p: Nat)
    requires nat_declared(env)
    requires f.ClosedN(0)
    requires IsDefEq(env, uvars, Seq::cons(VExpr::nat(), Seq::cons(VExpr::nat(), ctx)),
        nat_app2(f, VExpr::bvar(1), VExpr::app(VExpr::natSucc(), VExpr::bvar(0))), r, VExpr::nat())
    ensures IsDefEq(env, uvars, ctx, nat_app2(f, VExpr::natLit(a), VExpr::natLit(p + 1)),
        r.inst(VExpr::natLit(p)).inst(VExpr::natLit(a)), VExpr::nat())
{
    let lit_p: VExpr = VExpr::natLit(p);
    let lit_a: VExpr = VExpr::natLit(a);
    let c1: Seq<VExpr> = Seq::cons(VExpr::nat(), ctx);
    let l: VExpr = nat_app2(f, VExpr::bvar(1), VExpr::app(VExpr::natSucc(), VExpr::bvar(0)));
    nat_inst1(env, uvars, c1, l, r, p);
    nat_inst1(env, uvars, ctx, l.inst(lit_p), r.inst(lit_p), a);
    nat_inst2_app2(f, VExpr::bvar(1), VExpr::app(VExpr::natSucc(), VExpr::bvar(0)), lit_p, lit_a);
    nat_inst2_vars(a, p);
    assert(l.inst(lit_p).inst(lit_a) == nat_app2(f, lit_a, VExpr::natLit(p + 1)));
    is_def_eq_rew(env, uvars, ctx, l.inst(lit_p).inst(lit_a), r.inst(lit_p).inst(lit_a), VExpr::nat(),
        nat_app2(f, lit_a, VExpr::natLit(p + 1)), r.inst(lit_p).inst(lit_a), VExpr::nat());
}

/// Congruence of a unary `Nat` operation.
law nat_cong1(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, g: VExpr, x: VExpr, y: VExpr)
    requires IsDefEq(env, uvars, ctx, g, g, nat_arrow1())
    requires IsDefEq(env, uvars, ctx, x, y, VExpr::nat())
    ensures IsDefEq(env, uvars, ctx, VExpr::app(g, x), VExpr::app(g, y), VExpr::nat())
{
    IsDefEq::appDF(env, uvars, ctx, g, g, VExpr::nat(), VExpr::nat(), x, y);
    assert(VExpr::nat().inst(x) == VExpr::nat()) by { by crush([VExpr::inst, VExpr::instN, VExpr::nat]) };
    is_def_eq_rew_ty(env, uvars, ctx, VExpr::app(g, x), VExpr::app(g, y), VExpr::nat().inst(x), VExpr::nat());
}

/// Congruence of a binary `Nat` operation.
law nat_cong2(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, g: VExpr, x1: VExpr, y1: VExpr, x2: VExpr, y2: VExpr)
    requires IsDefEq(env, uvars, ctx, g, g, nat_arrow2())
    requires IsDefEq(env, uvars, ctx, x1, y1, VExpr::nat())
    requires IsDefEq(env, uvars, ctx, x2, y2, VExpr::nat())
    ensures IsDefEq(env, uvars, ctx, nat_app2(g, x1, x2), nat_app2(g, y1, y2), VExpr::nat())
{
    IsDefEq::appDF(env, uvars, ctx, g, g, VExpr::nat(), nat_arrow1(), x1, y1);
    assert(nat_arrow1().inst(x1) == nat_arrow1()) by {
        by crush([nat_arrow1, VExpr::inst, VExpr::instN, VExpr::nat])
    };
    is_def_eq_rew_ty(env, uvars, ctx, VExpr::app(g, x1), VExpr::app(g, y1), nat_arrow1().inst(x1), nat_arrow1());
    IsDefEq::appDF(env, uvars, ctx, VExpr::app(g, x1), VExpr::app(g, y1), VExpr::nat(), VExpr::nat(), x2, y2);
    assert(VExpr::nat().inst(x2) == VExpr::nat()) by { by crush([VExpr::inst, VExpr::instN, VExpr::nat]) };
    is_def_eq_rew(env, uvars, ctx, VExpr::app(VExpr::app(g, x1), x2), VExpr::app(VExpr::app(g, y1), y2),
        VExpr::nat().inst(x2), nat_app2(g, x1, x2), nat_app2(g, y1, y2), VExpr::nat());
}

/// `Nat.pred`'s equations give its value on literals (lean4lean's `ReflectsNatNat'.of_pred_equations`).
pub law nat_pred_scheme(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, p: VExpr, k: Nat)
    requires nat_declared(env)
    requires p.ClosedN(0)
    requires IsDefEq(env, uvars, ctx, VExpr::app(p, VExpr::natZero()), VExpr::natZero(), VExpr::nat())
    requires IsDefEq(env, uvars, Seq::cons(VExpr::nat(), ctx),
        VExpr::app(p, VExpr::app(VExpr::natSucc(), VExpr::bvar(0))), VExpr::bvar(0), VExpr::nat())
    ensures IsDefEq(env, uvars, ctx, VExpr::app(p, VExpr::natLit(k)), VExpr::natLit(nat_pred_f(k)), VExpr::nat())
{
    if k == 0 {
        assert(VExpr::natLit(k) == VExpr::natZero()) by { by crush([VExpr::natLit]) };
        assert(nat_pred_f(k) == 0) by { by crush([nat_pred_f]) };
        assert(VExpr::natLit(nat_pred_f(k)) == VExpr::natZero()) by { by crush([VExpr::natLit]) };
        is_def_eq_rew(env, uvars, ctx, VExpr::app(p, VExpr::natZero()), VExpr::natZero(), VExpr::nat(),
            VExpr::app(p, VExpr::natLit(k)), VExpr::natLit(nat_pred_f(k)), VExpr::nat());
        by crush
    } else {
        let q: Nat = k - 1;
        let l: VExpr = VExpr::app(p, VExpr::app(VExpr::natSucc(), VExpr::bvar(0)));
        nat_inst1(env, uvars, ctx, l, VExpr::bvar(0), q);
        closed_inst_at_noop(p, VExpr::natLit(q), 0, 0);
        lift_n_zero(VExpr::natLit(q), 0);
        assert(VExpr::natLit(k) == VExpr::app(VExpr::natSucc(), VExpr::natLit(q))) by { by crush([VExpr::natLit]) };
        assert(l.inst(VExpr::natLit(q)) == VExpr::app(p, VExpr::natLit(k))) by {
            by crush([VExpr::inst, VExpr::instN, VExpr::instVar, VExpr::natSucc])
        };
        assert(VExpr::bvar(0).inst(VExpr::natLit(q)) == VExpr::natLit(q)) by {
            by crush([VExpr::inst, VExpr::instN, VExpr::instVar])
        };
        assert(nat_pred_f(k) == q) by { by crush([nat_pred_f]) };
        is_def_eq_rew(env, uvars, ctx, l.inst(VExpr::natLit(q)), VExpr::bvar(0).inst(VExpr::natLit(q)), VExpr::nat(),
            VExpr::app(p, VExpr::natLit(k)), VExpr::natLit(nat_pred_f(k)), VExpr::nat());
        by crush
    }
}

/// One successor step of the unary scheme: from `f a p ≡ v` and `g v ≡ w`, `f a (p + 1) ≡ w`.
law nat_unary_step(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, f: VExpr, g: VExpr, a: Nat, p: Nat, v: Nat, w: Nat)
    requires nat_declared(env)
    requires f.ClosedN(0) && g.ClosedN(0)
    requires IsDefEq(env, uvars, ctx, g, g, nat_arrow1())
    requires IsDefEq(env, uvars, Seq::cons(VExpr::nat(), Seq::cons(VExpr::nat(), ctx)),
        nat_app2(f, VExpr::bvar(1), VExpr::app(VExpr::natSucc(), VExpr::bvar(0))),
        VExpr::app(g, nat_app2(f, VExpr::bvar(1), VExpr::bvar(0))), VExpr::nat())
    requires IsDefEq(env, uvars, ctx, nat_app2(f, VExpr::natLit(a), VExpr::natLit(p)), VExpr::natLit(v), VExpr::nat())
    requires IsDefEq(env, uvars, ctx, VExpr::app(g, VExpr::natLit(v)), VExpr::natLit(w), VExpr::nat())
    ensures IsDefEq(env, uvars, ctx, nat_app2(f, VExpr::natLit(a), VExpr::natLit(p + 1)), VExpr::natLit(w), VExpr::nat())
{
    let lit_a: VExpr = VExpr::natLit(a);
    let lit_p: VExpr = VExpr::natLit(p);
    let inner: VExpr = nat_app2(f, VExpr::bvar(1), VExpr::bvar(0));
    let r: VExpr = VExpr::app(g, inner);
    nat_step_inst(env, uvars, ctx, f, r, a, p);
    let rec: VExpr = nat_app2(f, lit_a, lit_p);
    nat_inst2_app2(f, VExpr::bvar(1), VExpr::bvar(0), lit_p, lit_a);
    nat_inst2_vars(a, p);
    nat_inst2_app1(g, inner, lit_p, lit_a);
    assert(r.inst(lit_p).inst(lit_a) == VExpr::app(g, rec));
    let eq_l: VExpr = nat_app2(f, lit_a, VExpr::natLit(p + 1));
    is_def_eq_rew_rhs_ty(env, uvars, ctx, eq_l, r.inst(lit_p).inst(lit_a), VExpr::nat(),
        VExpr::app(g, rec), VExpr::nat());
    nat_cong1(env, uvars, ctx, g, rec, VExpr::natLit(v));
    is_def_eq_trans(env, uvars, ctx, eq_l, VExpr::app(g, rec), VExpr::app(g, VExpr::natLit(v)), VExpr::nat());
    is_def_eq_trans(env, uvars, ctx, eq_l, VExpr::app(g, VExpr::natLit(v)), VExpr::natLit(w), VExpr::nat());
    by crush
}

/// One successor step of the binary scheme: from `f a p ≡ v` and `g v (E a) ≡ w`, `f a (p + 1) ≡ w`.
law nat_binary_step(
    env: VEnv, uvars: Nat, ctx: Seq<VExpr>, f: VExpr, g: VExpr, e: VExpr, a: Nat, p: Nat, v: Nat, ea: Nat, w: Nat,
)
    requires nat_declared(env)
    requires f.ClosedN(0) && g.ClosedN(0)
    requires IsDefEq(env, uvars, ctx, g, g, nat_arrow2())
    requires e.inst(VExpr::natLit(p)).inst(VExpr::natLit(a)) == VExpr::natLit(ea)
    requires IsDefEq(env, uvars, Seq::cons(VExpr::nat(), Seq::cons(VExpr::nat(), ctx)),
        nat_app2(f, VExpr::bvar(1), VExpr::app(VExpr::natSucc(), VExpr::bvar(0))),
        nat_app2(g, nat_app2(f, VExpr::bvar(1), VExpr::bvar(0)), e), VExpr::nat())
    requires IsDefEq(env, uvars, ctx, nat_app2(f, VExpr::natLit(a), VExpr::natLit(p)), VExpr::natLit(v), VExpr::nat())
    requires IsDefEq(env, uvars, ctx, nat_app2(g, VExpr::natLit(v), VExpr::natLit(ea)), VExpr::natLit(w), VExpr::nat())
    ensures IsDefEq(env, uvars, ctx, nat_app2(f, VExpr::natLit(a), VExpr::natLit(p + 1)), VExpr::natLit(w), VExpr::nat())
{
    let lit_a: VExpr = VExpr::natLit(a);
    let lit_p: VExpr = VExpr::natLit(p);
    let lit_e: VExpr = VExpr::natLit(ea);
    let inner: VExpr = nat_app2(f, VExpr::bvar(1), VExpr::bvar(0));
    let r: VExpr = nat_app2(g, inner, e);
    nat_step_inst(env, uvars, ctx, f, r, a, p);
    let rec: VExpr = nat_app2(f, lit_a, lit_p);
    nat_inst2_app2(f, VExpr::bvar(1), VExpr::bvar(0), lit_p, lit_a);
    nat_inst2_app2(g, inner, e, lit_p, lit_a);
    nat_inst2_vars(a, p);
    let step: VExpr = nat_app2(g, rec, lit_e);
    assert(r.inst(lit_p).inst(lit_a) == step);
    let eq_l: VExpr = nat_app2(f, lit_a, VExpr::natLit(p + 1));
    is_def_eq_rew_rhs_ty(env, uvars, ctx, eq_l, r.inst(lit_p).inst(lit_a), VExpr::nat(), step, VExpr::nat());
    nat_lit_typed(env, uvars, ctx, ea);
    nat_cong2(env, uvars, ctx, g, rec, VExpr::natLit(v), lit_e, lit_e);
    let next: VExpr = nat_app2(g, VExpr::natLit(v), lit_e);
    is_def_eq_trans(env, uvars, ctx, eq_l, step, next, VExpr::nat());
    is_def_eq_trans(env, uvars, ctx, eq_l, next, VExpr::natLit(w), VExpr::nat());
    by crush
}

/// One successor step of the first-argument scheme: from `g C a ≡ m` and `f m p ≡ w`,
/// `f a (p + 1) ≡ w`.
law nat_first_arg_step(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, f: VExpr, g: VExpr, C: Nat, a: Nat, p: Nat, m: Nat, w: Nat)
    requires nat_declared(env)
    requires f.ClosedN(0) && g.ClosedN(0)
    requires IsDefEq(env, uvars, ctx, f, f, nat_arrow2())
    requires IsDefEq(env, uvars, Seq::cons(VExpr::nat(), Seq::cons(VExpr::nat(), ctx)),
        nat_app2(f, VExpr::bvar(1), VExpr::app(VExpr::natSucc(), VExpr::bvar(0))),
        nat_app2(f, nat_app2(g, VExpr::natLit(C), VExpr::bvar(1)), VExpr::bvar(0)), VExpr::nat())
    requires IsDefEq(env, uvars, ctx, nat_app2(g, VExpr::natLit(C), VExpr::natLit(a)), VExpr::natLit(m), VExpr::nat())
    requires IsDefEq(env, uvars, ctx, nat_app2(f, VExpr::natLit(m), VExpr::natLit(p)), VExpr::natLit(w), VExpr::nat())
    ensures IsDefEq(env, uvars, ctx, nat_app2(f, VExpr::natLit(a), VExpr::natLit(p + 1)), VExpr::natLit(w), VExpr::nat())
{
    let lit_a: VExpr = VExpr::natLit(a);
    let lit_p: VExpr = VExpr::natLit(p);
    let lit_c: VExpr = VExpr::natLit(C);
    let first: VExpr = nat_app2(g, lit_c, VExpr::bvar(1));
    let r: VExpr = nat_app2(f, first, VExpr::bvar(0));
    nat_step_inst(env, uvars, ctx, f, r, a, p);
    nat_inst2_app2(f, first, VExpr::bvar(0), lit_p, lit_a);
    nat_inst2_app2(g, lit_c, VExpr::bvar(1), lit_p, lit_a);
    nat_inst2_lit(C, lit_p, lit_a);
    nat_inst2_vars(a, p);
    let x: VExpr = nat_app2(g, lit_c, lit_a);
    let step: VExpr = nat_app2(f, x, lit_p);
    assert(r.inst(lit_p).inst(lit_a) == step);
    let eq_l: VExpr = nat_app2(f, lit_a, VExpr::natLit(p + 1));
    is_def_eq_rew_rhs_ty(env, uvars, ctx, eq_l, r.inst(lit_p).inst(lit_a), VExpr::nat(), step, VExpr::nat());
    nat_lit_typed(env, uvars, ctx, p);
    nat_cong2(env, uvars, ctx, f, x, VExpr::natLit(m), lit_p, lit_p);
    let next: VExpr = nat_app2(f, VExpr::natLit(m), lit_p);
    is_def_eq_trans(env, uvars, ctx, eq_l, step, next, VExpr::nat());
    is_def_eq_trans(env, uvars, ctx, eq_l, next, VExpr::natLit(w), VExpr::nat());
    by crush
}

/// The successor equation applies a unary `g` to the recursive call: `Nat.add` through `Nat.succ`,
/// `Nat.sub` through `Nat.pred` (lean4lean's `ReflectsNatNatNat'.of_unary_step_equations`).
pub law nat_unary_scheme(
    env: VEnv, uvars: Nat, ctx: Seq<VExpr>, f: VExpr, g: VExpr,
    G: ghost fn(Nat) -> Nat, F: ghost fn(Nat, Nat) -> Nat, a: Nat, b: Nat,
)
    requires nat_declared(env)
    requires f.ClosedN(0) && g.ClosedN(0)
    requires IsDefEq(env, uvars, ctx, g, g, nat_arrow1())
    requires forall k: Nat {
        IsDefEq(env, uvars, ctx, VExpr::app(g, VExpr::natLit(k)), VExpr::natLit(G(k)), VExpr::nat())
    }
    requires forall x: Nat { F(x, 0) == x }
    requires forall x: Nat, y: Nat { F(x, y + 1) == G(F(x, y)) }
    requires IsDefEq(env, uvars, Seq::cons(VExpr::nat(), ctx),
        nat_app2(f, VExpr::bvar(0), VExpr::natZero()), VExpr::bvar(0), VExpr::nat())
    requires IsDefEq(env, uvars, Seq::cons(VExpr::nat(), Seq::cons(VExpr::nat(), ctx)),
        nat_app2(f, VExpr::bvar(1), VExpr::app(VExpr::natSucc(), VExpr::bvar(0))),
        VExpr::app(g, nat_app2(f, VExpr::bvar(1), VExpr::bvar(0))), VExpr::nat())
    ensures IsDefEq(env, uvars, ctx, nat_app2(f, VExpr::natLit(a), VExpr::natLit(b)), VExpr::natLit(F(a, b)), VExpr::nat())
    decreases b
{
    if b == 0 {
        let lit_a: VExpr = VExpr::natLit(a);
        nat_base_inst(env, uvars, ctx, f, VExpr::bvar(0), a);
        lift_n_zero(lit_a, 0);
        assert(VExpr::bvar(0).inst(lit_a) == lit_a) by { by crush([VExpr::inst, VExpr::instN, VExpr::instVar]) };
        assert(F(a, 0) == a);
        assert(VExpr::natLit(F(a, b)) == lit_a);
        is_def_eq_rew(env, uvars, ctx, nat_app2(f, lit_a, VExpr::natLit(0)), VExpr::bvar(0).inst(lit_a), VExpr::nat(),
            nat_app2(f, lit_a, VExpr::natLit(b)), VExpr::natLit(F(a, b)), VExpr::nat());
        by crush
    } else {
        let p: Nat = b - 1;
        nat_unary_scheme(env, uvars, ctx, f, g, G, F, a, p);
        let v: Nat = F(a, p);
        let w: Nat = G(v);
        assert(IsDefEq(env, uvars, ctx, VExpr::app(g, VExpr::natLit(v)), VExpr::natLit(G(v)), VExpr::nat()));
        nat_unary_step(env, uvars, ctx, f, g, a, p, v, w);
        assert(F(a, p + 1) == G(F(a, p)));
        assert(p + 1 == b);
        assert(F(a, b) == w);
        is_def_eq_rew(env, uvars, ctx, nat_app2(f, VExpr::natLit(a), VExpr::natLit(p + 1)), VExpr::natLit(w),
            VExpr::nat(), nat_app2(f, VExpr::natLit(a), VExpr::natLit(b)), VExpr::natLit(F(a, b)), VExpr::nat());
        by crush
    }
}

/// The successor equation applies a binary `g` to the recursive call and `e`, over the base `z`:
/// `Nat.mul` through `Nat.add`, `Nat.shiftRight` through `Nat.div` (lean4lean's
/// `ReflectsNatNatNat'.of_binary_step_equations`).
pub law nat_binary_scheme(
    env: VEnv, uvars: Nat, ctx: Seq<VExpr>, f: VExpr, g: VExpr, z: VExpr, e: VExpr,
    G: ghost fn(Nat, Nat) -> Nat, Z: ghost fn(Nat) -> Nat, E: ghost fn(Nat) -> Nat,
    F: ghost fn(Nat, Nat) -> Nat, a: Nat, b: Nat,
)
    requires nat_declared(env)
    requires f.ClosedN(0) && g.ClosedN(0)
    requires IsDefEq(env, uvars, ctx, g, g, nat_arrow2())
    requires nat_reflects(env, uvars, ctx, g, G)
    requires forall x: Nat { z.inst(VExpr::natLit(x)) == VExpr::natLit(Z(x)) }
    requires forall x: Nat, y: Nat { e.inst(VExpr::natLit(y)).inst(VExpr::natLit(x)) == VExpr::natLit(E(x)) }
    requires forall x: Nat { F(x, 0) == Z(x) }
    requires forall x: Nat, y: Nat { F(x, y + 1) == G(F(x, y), E(x)) }
    requires IsDefEq(env, uvars, Seq::cons(VExpr::nat(), ctx),
        nat_app2(f, VExpr::bvar(0), VExpr::natZero()), z, VExpr::nat())
    requires IsDefEq(env, uvars, Seq::cons(VExpr::nat(), Seq::cons(VExpr::nat(), ctx)),
        nat_app2(f, VExpr::bvar(1), VExpr::app(VExpr::natSucc(), VExpr::bvar(0))),
        nat_app2(g, nat_app2(f, VExpr::bvar(1), VExpr::bvar(0)), e), VExpr::nat())
    ensures IsDefEq(env, uvars, ctx, nat_app2(f, VExpr::natLit(a), VExpr::natLit(b)), VExpr::natLit(F(a, b)), VExpr::nat())
    decreases b
{
    if b == 0 {
        let lit_a: VExpr = VExpr::natLit(a);
        nat_base_inst(env, uvars, ctx, f, z, a);
        assert(z.inst(VExpr::natLit(a)) == VExpr::natLit(Z(a)));
        assert(F(a, 0) == Z(a));
        assert(VExpr::natLit(F(a, b)) == VExpr::natLit(Z(a)));
        is_def_eq_rew(env, uvars, ctx, nat_app2(f, lit_a, VExpr::natLit(0)), z.inst(lit_a), VExpr::nat(),
            nat_app2(f, lit_a, VExpr::natLit(b)), VExpr::natLit(F(a, b)), VExpr::nat());
        by crush
    } else {
        let p: Nat = b - 1;
        nat_binary_scheme(env, uvars, ctx, f, g, z, e, G, Z, E, F, a, p);
        let v: Nat = F(a, p);
        let ea: Nat = E(a);
        let w: Nat = G(v, ea);
        assert(e.inst(VExpr::natLit(p)).inst(VExpr::natLit(a)) == VExpr::natLit(E(a)));
        assert(IsDefEq(env, uvars, ctx, nat_app2(g, VExpr::natLit(v), VExpr::natLit(ea)), VExpr::natLit(G(v, ea)),
            VExpr::nat())) by { by crush([nat_reflects]) };
        nat_binary_step(env, uvars, ctx, f, g, e, a, p, v, ea, w);
        assert(F(a, p + 1) == G(F(a, p), E(a)));
        assert(p + 1 == b);
        assert(F(a, b) == w);
        is_def_eq_rew(env, uvars, ctx, nat_app2(f, VExpr::natLit(a), VExpr::natLit(p + 1)), VExpr::natLit(w),
            VExpr::nat(), nat_app2(f, VExpr::natLit(a), VExpr::natLit(b)), VExpr::natLit(F(a, b)), VExpr::nat());
        by crush
    }
}

/// The successor equation recurses with a changed first argument: `Nat.shiftLeft`, where
/// `shl x (succ y) ≡ shl (2 * x) y` (lean4lean's `ReflectsNatNatNat'.of_first_arg_step_equations`).
pub law nat_first_arg_scheme(
    env: VEnv, uvars: Nat, ctx: Seq<VExpr>, f: VExpr, g: VExpr, C: Nat,
    G: ghost fn(Nat, Nat) -> Nat, F: ghost fn(Nat, Nat) -> Nat, a: Nat, b: Nat,
)
    requires nat_declared(env)
    requires f.ClosedN(0) && g.ClosedN(0)
    requires IsDefEq(env, uvars, ctx, f, f, nat_arrow2())
    requires nat_reflects(env, uvars, ctx, g, G)
    requires forall x: Nat { F(x, 0) == x }
    requires forall x: Nat, y: Nat { F(x, y + 1) == F(G(C, x), y) }
    requires IsDefEq(env, uvars, Seq::cons(VExpr::nat(), ctx),
        nat_app2(f, VExpr::bvar(0), VExpr::natZero()), VExpr::bvar(0), VExpr::nat())
    requires IsDefEq(env, uvars, Seq::cons(VExpr::nat(), Seq::cons(VExpr::nat(), ctx)),
        nat_app2(f, VExpr::bvar(1), VExpr::app(VExpr::natSucc(), VExpr::bvar(0))),
        nat_app2(f, nat_app2(g, VExpr::natLit(C), VExpr::bvar(1)), VExpr::bvar(0)), VExpr::nat())
    ensures IsDefEq(env, uvars, ctx, nat_app2(f, VExpr::natLit(a), VExpr::natLit(b)), VExpr::natLit(F(a, b)), VExpr::nat())
    decreases b
{
    if b == 0 {
        let lit_a: VExpr = VExpr::natLit(a);
        nat_base_inst(env, uvars, ctx, f, VExpr::bvar(0), a);
        lift_n_zero(lit_a, 0);
        assert(VExpr::bvar(0).inst(lit_a) == lit_a) by { by crush([VExpr::inst, VExpr::instN, VExpr::instVar]) };
        assert(F(a, 0) == a);
        assert(VExpr::natLit(F(a, b)) == lit_a);
        is_def_eq_rew(env, uvars, ctx, nat_app2(f, lit_a, VExpr::natLit(0)), VExpr::bvar(0).inst(lit_a), VExpr::nat(),
            nat_app2(f, lit_a, VExpr::natLit(b)), VExpr::natLit(F(a, b)), VExpr::nat());
        by crush
    } else {
        let p: Nat = b - 1;
        let m: Nat = G(C, a);
        nat_first_arg_scheme(env, uvars, ctx, f, g, C, G, F, m, p);
        let w: Nat = F(m, p);
        assert(IsDefEq(env, uvars, ctx, nat_app2(g, VExpr::natLit(C), VExpr::natLit(a)), VExpr::natLit(G(C, a)),
            VExpr::nat())) by { by crush([nat_reflects]) };
        nat_first_arg_step(env, uvars, ctx, f, g, C, a, p, m, w);
        assert(F(a, p + 1) == F(G(C, a), p));
        assert(p + 1 == b);
        assert(F(a, b) == w);
        is_def_eq_rew(env, uvars, ctx, nat_app2(f, VExpr::natLit(a), VExpr::natLit(p + 1)), VExpr::natLit(w),
            VExpr::nat(), nat_app2(f, VExpr::natLit(a), VExpr::natLit(b)), VExpr::natLit(F(a, b)), VExpr::nat());
        by crush
    }
}

/// A typed equation is one at some type. (The witness is the parameter `ty`, which the prover
/// offers for the existential.)
law is_def_eq_u(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, e1: VExpr, e2: VExpr, ty: VExpr)
    requires IsDefEq(env, uvars, ctx, e1, e2, ty)
    ensures IsDefEqU(env, uvars, ctx, e1, e2)
    by crush([IsDefEqU]);

/// At level context `0` in the empty context, a typed `op` that computes `f` on literals reflects it,
/// in lean4lean's sense.
pub law nat_reflects_term(env: VEnv, op: VExpr, f: ghost fn(Nat, Nat) -> Nat)
    requires HasType(env, 0, Seq::empty(), op, nat_arrow2())
    requires nat_reflects(env, 0, Seq::empty(), op, f)
    ensures env.ReflectsNatNatNatTerm(op, f)
{
    assert(forall a: Nat, b: Nat {
        IsDefEqU(env, 0, Seq::empty(), VExpr::app(VExpr::app(op, VExpr::natLit(a)), VExpr::natLit(b)),
            VExpr::natLit(f(a, b)))
    }) by {
        forall a: Nat, b: Nat {
            assert(IsDefEq(env, 0, Seq::empty(), nat_app2(op, VExpr::natLit(a), VExpr::natLit(b)),
                VExpr::natLit(f(a, b)), VExpr::nat())) by { by crush([nat_reflects]) };
            assert(nat_app2(op, VExpr::natLit(a), VExpr::natLit(b))
                == VExpr::app(VExpr::app(op, VExpr::natLit(a)), VExpr::natLit(b))) by { by crush([nat_app2]) };
            is_def_eq_u(env, 0, Seq::empty(), nat_app2(op, VExpr::natLit(a), VExpr::natLit(b)), VExpr::natLit(f(a, b)),
                VExpr::nat());
            by crush
        }
    };
    assert(nat_arrow2() == VExpr::forallE(VExpr::nat(), VExpr::forallE(VExpr::nat(), VExpr::nat()))) by {
        by crush([nat_arrow1, nat_arrow2])
    };
    by crush([VEnv::ReflectsNatNatNatTerm])
}

/// `Nat.add`'s defining equations, `x + 0 ≡ x` and `x + succ y ≡ succ (x + y)`.
pub open(pub) ghost fn nat_add_equations(env: VEnv, uvars: Nat, ctx: Seq<VExpr>) -> Prop {
    let add: VExpr = nat_const(nat_add_name());
    nat_declared(env)
        && IsDefEq(env, uvars, Seq::cons(VExpr::nat(), ctx),
            nat_app2(add, VExpr::bvar(0), VExpr::natZero()), VExpr::bvar(0), VExpr::nat())
        && IsDefEq(env, uvars, Seq::cons(VExpr::nat(), Seq::cons(VExpr::nat(), ctx)),
            nat_app2(add, VExpr::bvar(1), VExpr::app(VExpr::natSucc(), VExpr::bvar(0))),
            VExpr::app(VExpr::natSucc(), nat_app2(add, VExpr::bvar(1), VExpr::bvar(0))), VExpr::nat())
}

/// `Nat.sub`'s defining equations, `x - 0 ≡ x` and `x - succ y ≡ pred (x - y)`, and `Nat.pred`'s.
pub open(pub) ghost fn nat_sub_equations(env: VEnv, uvars: Nat, ctx: Seq<VExpr>) -> Prop {
    let sub: VExpr = nat_const(nat_sub_name());
    let pred: VExpr = nat_const(nat_pred_name());
    nat_declared(env)
        && IsDefEq(env, uvars, ctx, pred, pred, nat_arrow1())
        && IsDefEq(env, uvars, ctx, VExpr::app(pred, VExpr::natZero()), VExpr::natZero(), VExpr::nat())
        && IsDefEq(env, uvars, Seq::cons(VExpr::nat(), ctx),
            VExpr::app(pred, VExpr::app(VExpr::natSucc(), VExpr::bvar(0))), VExpr::bvar(0), VExpr::nat())
        && IsDefEq(env, uvars, Seq::cons(VExpr::nat(), ctx),
            nat_app2(sub, VExpr::bvar(0), VExpr::natZero()), VExpr::bvar(0), VExpr::nat())
        && IsDefEq(env, uvars, Seq::cons(VExpr::nat(), Seq::cons(VExpr::nat(), ctx)),
            nat_app2(sub, VExpr::bvar(1), VExpr::app(VExpr::natSucc(), VExpr::bvar(0))),
            VExpr::app(pred, nat_app2(sub, VExpr::bvar(1), VExpr::bvar(0))), VExpr::nat())
}

/// `Nat.mul`'s defining equations, `x * 0 ≡ 0` and `x * succ y ≡ x * y + x`, over `Nat.add`'s.
pub open(pub) ghost fn nat_mul_equations(env: VEnv, uvars: Nat, ctx: Seq<VExpr>) -> Prop {
    let add: VExpr = nat_const(nat_add_name());
    let mul: VExpr = nat_const(nat_mul_name());
    nat_add_equations(env, uvars, ctx)
        && IsDefEq(env, uvars, ctx, add, add, nat_arrow2())
        && IsDefEq(env, uvars, Seq::cons(VExpr::nat(), ctx),
            nat_app2(mul, VExpr::bvar(0), VExpr::natZero()), VExpr::natZero(), VExpr::nat())
        && IsDefEq(env, uvars, Seq::cons(VExpr::nat(), Seq::cons(VExpr::nat(), ctx)),
            nat_app2(mul, VExpr::bvar(1), VExpr::app(VExpr::natSucc(), VExpr::bvar(0))),
            nat_app2(add, nat_app2(mul, VExpr::bvar(1), VExpr::bvar(0)), VExpr::bvar(1)), VExpr::nat())
}

/// `Nat.shiftRight`'s defining equations, `x >>> 0 ≡ x` and `x >>> succ y ≡ (x >>> y) / 2`, and
/// `Nat.div`'s values on literals (its definition by well-founded recursion is not unfolded here).
pub open(pub) ghost fn nat_shr_equations(env: VEnv, uvars: Nat, ctx: Seq<VExpr>) -> Prop {
    let shr: VExpr = nat_const(nat_shr_name());
    let div: VExpr = nat_const(nat_div_name());
    nat_declared(env)
        && IsDefEq(env, uvars, ctx, div, div, nat_arrow2())
        && nat_reflects(env, uvars, ctx, div, nat_div_f)
        && IsDefEq(env, uvars, Seq::cons(VExpr::nat(), ctx),
            nat_app2(shr, VExpr::bvar(0), VExpr::natZero()), VExpr::bvar(0), VExpr::nat())
        && IsDefEq(env, uvars, Seq::cons(VExpr::nat(), Seq::cons(VExpr::nat(), ctx)),
            nat_app2(shr, VExpr::bvar(1), VExpr::app(VExpr::natSucc(), VExpr::bvar(0))),
            nat_app2(div, nat_app2(shr, VExpr::bvar(1), VExpr::bvar(0)), VExpr::natLit(2)), VExpr::nat())
}

/// `Nat.shiftLeft`'s defining equations, `x <<< 0 ≡ x` and `x <<< succ y ≡ (2 * x) <<< y`, over
/// `Nat.mul`'s.
pub open(pub) ghost fn nat_shl_equations(env: VEnv, uvars: Nat, ctx: Seq<VExpr>) -> Prop {
    let shl: VExpr = nat_const(nat_shl_name());
    let mul: VExpr = nat_const(nat_mul_name());
    nat_mul_equations(env, uvars, ctx)
        && IsDefEq(env, uvars, ctx, shl, shl, nat_arrow2())
        && IsDefEq(env, uvars, Seq::cons(VExpr::nat(), ctx),
            nat_app2(shl, VExpr::bvar(0), VExpr::natZero()), VExpr::bvar(0), VExpr::nat())
        && IsDefEq(env, uvars, Seq::cons(VExpr::nat(), Seq::cons(VExpr::nat(), ctx)),
            nat_app2(shl, VExpr::bvar(1), VExpr::app(VExpr::natSucc(), VExpr::bvar(0))),
            nat_app2(shl, nat_app2(mul, VExpr::natLit(2), VExpr::bvar(1)), VExpr::bvar(0)), VExpr::nat())
}

pub law nat_add_reflects(env: VEnv, uvars: Nat, ctx: Seq<VExpr>)
    requires nat_add_equations(env, uvars, ctx)
    ensures nat_reflects(env, uvars, ctx, nat_const(nat_add_name()), nat_add_f)
{
    let add: VExpr = nat_const(nat_add_name());
    assert(nat_declared(env)) by { by crush([nat_add_equations]) };
    assert(IsDefEq(env, uvars, Seq::cons(VExpr::nat(), ctx),
        nat_app2(add, VExpr::bvar(0), VExpr::natZero()), VExpr::bvar(0), VExpr::nat())) by { by crush([nat_add_equations]) };
    assert(IsDefEq(env, uvars, Seq::cons(VExpr::nat(), Seq::cons(VExpr::nat(), ctx)),
        nat_app2(add, VExpr::bvar(1), VExpr::app(VExpr::natSucc(), VExpr::bvar(0))),
        VExpr::app(VExpr::natSucc(), nat_app2(add, VExpr::bvar(1), VExpr::bvar(0))), VExpr::nat())) by {
        by crush([nat_add_equations])
    };
    nat_decls_typed(env, uvars, ctx);
    assert(add.ClosedN(0) && VExpr::natSucc().ClosedN(0)) by { by crush([nat_const, VExpr::natSucc, VExpr::ClosedN]) };
    assert(forall k: Nat {
        IsDefEq(env, uvars, ctx, VExpr::app(VExpr::natSucc(), VExpr::natLit(k)), VExpr::natLit(nat_succ_f(k)), VExpr::nat())
    }) by {
        forall k: Nat {
            nat_lit_typed(env, uvars, ctx, k + 1);
            assert(VExpr::natLit(k + 1) == VExpr::app(VExpr::natSucc(), VExpr::natLit(k))) by {
                by crush([VExpr::natLit])
            };
            assert(nat_succ_f(k) == k + 1) by { by crush([nat_succ_f]) };
            is_def_eq_rew(env, uvars, ctx, VExpr::natLit(k + 1), VExpr::natLit(k + 1), VExpr::nat(),
                VExpr::app(VExpr::natSucc(), VExpr::natLit(k)), VExpr::natLit(nat_succ_f(k)), VExpr::nat());
            by crush
        }
    };
    assert(forall x: Nat { nat_add_f(x, 0) == x }) by { forall x: Nat { by crush([nat_add_f]) } };
    assert(forall x: Nat, y: Nat { nat_add_f(x, y + 1) == nat_succ_f(nat_add_f(x, y)) }) by {
        forall x: Nat, y: Nat { by crush([nat_add_f, nat_succ_f]) }
    };
    assert(forall a: Nat, b: Nat {
        IsDefEq(env, uvars, ctx, nat_app2(add, VExpr::natLit(a), VExpr::natLit(b)), VExpr::natLit(nat_add_f(a, b)),
            VExpr::nat())
    }) by {
        forall a: Nat, b: Nat {
            nat_unary_scheme(env, uvars, ctx, add, VExpr::natSucc(), nat_succ_f, nat_add_f, a, b);
            by crush
        }
    };
    nat_reflects_of(env, uvars, ctx, add, nat_add_f);
}

law nat_sub_zero(x: Nat)
    ensures nat_sub_f(x, 0) == x
{
    assert(x - 0 == x);
    by crush([nat_sub_f])
}

law nat_le_add1(y: Nat)
    ensures y <= y + 1
    by crush;

law nat_add_add1_swap(e: Nat, y: Nat)
    ensures e + (y + 1) == (e + 1) + y
    by crush;

/// `x - k == e` from `x == e + k`. Crush rewrites under `-` only from this side.
law nat_sub_of_sum(x: Nat, k: Nat, e: Nat)
    requires x == e + k
    ensures x - k == e
{
    nat_add_sub_cancel(e, k);
    by crush
}

law nat_sub_succ(x: Nat, y: Nat)
    ensures nat_sub_f(x, y + 1) == nat_pred_f(nat_sub_f(x, y))
{
    if x >= y + 1 {
        nat_le_add1(y);
        nat_le_trans(y, y + 1, x);
        nat_sub_add_cancel(x, y);
        let d: Nat = x - y;
        assert(1 <= d);
        nat_sub1_add1(d);
        let e: Nat = d - 1;
        nat_add_add1_swap(e, y);
        assert(e + 1 == d);
        assert((e + 1) + y == x);
        assert(e + (y + 1) == x);
        assert(x == e + (y + 1));
        nat_sub_of_sum(x, y + 1, e);
        assert(nat_sub_f(x, y + 1) == e) by { by crush([nat_sub_f]) };
        assert(nat_sub_f(x, y) == d) by { by crush([nat_sub_f]) };
        assert(nat_pred_f(d) == e) by { by crush([nat_pred_f]) };
        by crush
    } else {
        assert(nat_sub_f(x, y + 1) == 0) by { by crush([nat_sub_f]) };
        if x >= y {
            nat_sub_add_cancel(x, y);
            let d0: Nat = x - y;
            assert(d0 == 0);
            assert(nat_sub_f(x, y) == d0) by { by crush([nat_sub_f]) };
            assert(nat_sub_f(x, y) == 0);
            by crush([nat_pred_f])
        } else {
            assert(nat_sub_f(x, y) == 0) by { by crush([nat_sub_f]) };
            by crush([nat_pred_f])
        }
    }
}

pub law nat_sub_reflects(env: VEnv, uvars: Nat, ctx: Seq<VExpr>)
    requires nat_sub_equations(env, uvars, ctx)
    ensures nat_reflects(env, uvars, ctx, nat_const(nat_sub_name()), nat_sub_f)
{
    let sub: VExpr = nat_const(nat_sub_name());
    let pred: VExpr = nat_const(nat_pred_name());
    assert(nat_declared(env)) by { by crush([nat_sub_equations]) };
    assert(IsDefEq(env, uvars, ctx, pred, pred, nat_arrow1())) by { by crush([nat_sub_equations]) };
    assert(IsDefEq(env, uvars, ctx, VExpr::app(pred, VExpr::natZero()), VExpr::natZero(), VExpr::nat())) by {
        by crush([nat_sub_equations])
    };
    assert(IsDefEq(env, uvars, Seq::cons(VExpr::nat(), ctx),
        VExpr::app(pred, VExpr::app(VExpr::natSucc(), VExpr::bvar(0))), VExpr::bvar(0), VExpr::nat())) by {
        by crush([nat_sub_equations])
    };
    assert(IsDefEq(env, uvars, Seq::cons(VExpr::nat(), ctx),
        nat_app2(sub, VExpr::bvar(0), VExpr::natZero()), VExpr::bvar(0), VExpr::nat())) by { by crush([nat_sub_equations]) };
    assert(IsDefEq(env, uvars, Seq::cons(VExpr::nat(), Seq::cons(VExpr::nat(), ctx)),
        nat_app2(sub, VExpr::bvar(1), VExpr::app(VExpr::natSucc(), VExpr::bvar(0))),
        VExpr::app(pred, nat_app2(sub, VExpr::bvar(1), VExpr::bvar(0))), VExpr::nat())) by {
        by crush([nat_sub_equations])
    };
    assert(sub.ClosedN(0)) by { by crush([nat_const, VExpr::ClosedN]) };
    assert(pred.ClosedN(0)) by { by crush([nat_const, VExpr::ClosedN]) };
    assert(forall k: Nat {
        IsDefEq(env, uvars, ctx, VExpr::app(pred, VExpr::natLit(k)), VExpr::natLit(nat_pred_f(k)), VExpr::nat())
    }) by {
        forall k: Nat {
            nat_pred_scheme(env, uvars, ctx, pred, k);
            by crush
        }
    };
    assert(forall x: Nat { nat_sub_f(x, 0) == x }) by {
        forall x: Nat { nat_sub_zero(x); }
    };
    assert(forall x: Nat, y: Nat { nat_sub_f(x, y + 1) == nat_pred_f(nat_sub_f(x, y)) }) by {
        forall x: Nat, y: Nat { nat_sub_succ(x, y); }
    };
    assert(forall a: Nat, b: Nat {
        IsDefEq(env, uvars, ctx, nat_app2(sub, VExpr::natLit(a), VExpr::natLit(b)), VExpr::natLit(nat_sub_f(a, b)),
            VExpr::nat())
    }) by {
        forall a: Nat, b: Nat {
            nat_unary_scheme(env, uvars, ctx, sub, pred, nat_pred_f, nat_sub_f, a, b);
            by crush
        }
    };
    nat_reflects_of(env, uvars, ctx, sub, nat_sub_f);
}

pub law nat_mul_reflects(env: VEnv, uvars: Nat, ctx: Seq<VExpr>)
    requires nat_mul_equations(env, uvars, ctx)
    ensures nat_reflects(env, uvars, ctx, nat_const(nat_mul_name()), nat_mul_f)
{
    let add: VExpr = nat_const(nat_add_name());
    let mul: VExpr = nat_const(nat_mul_name());
    assert(nat_add_equations(env, uvars, ctx)) by { by crush([nat_mul_equations]) };
    assert(nat_declared(env)) by { by crush([nat_add_equations]) };
    assert(IsDefEq(env, uvars, ctx, add, add, nat_arrow2())) by { by crush([nat_mul_equations]) };
    assert(IsDefEq(env, uvars, Seq::cons(VExpr::nat(), ctx),
        nat_app2(mul, VExpr::bvar(0), VExpr::natZero()), VExpr::natZero(), VExpr::nat())) by { by crush([nat_mul_equations]) };
    assert(IsDefEq(env, uvars, Seq::cons(VExpr::nat(), Seq::cons(VExpr::nat(), ctx)),
        nat_app2(mul, VExpr::bvar(1), VExpr::app(VExpr::natSucc(), VExpr::bvar(0))),
        nat_app2(add, nat_app2(mul, VExpr::bvar(1), VExpr::bvar(0)), VExpr::bvar(1)), VExpr::nat())) by {
        by crush([nat_mul_equations])
    };
    nat_add_reflects(env, uvars, ctx);
    assert(mul.ClosedN(0) && add.ClosedN(0)) by { by crush([nat_const, VExpr::ClosedN]) };
    assert(forall x: Nat { VExpr::natZero().inst(VExpr::natLit(x)) == VExpr::natLit(nat_zero_f(x)) }) by {
        forall x: Nat {
            assert(nat_zero_f(x) == 0) by { by crush([nat_zero_f]) };
            by crush([VExpr::natLit, VExpr::inst, VExpr::instN, VExpr::natZero])
        }
    };
    assert(forall x: Nat, y: Nat {
        VExpr::bvar(1).inst(VExpr::natLit(y)).inst(VExpr::natLit(x)) == VExpr::natLit(nat_id_f(x))
    }) by {
        forall x: Nat, y: Nat {
            nat_inst2_vars(x, y);
            assert(nat_id_f(x) == x) by { by crush([nat_id_f]) };
            by crush
        }
    };
    assert(forall x: Nat { nat_mul_f(x, 0) == nat_zero_f(x) }) by {
        forall x: Nat { by crush([nat_mul_f, nat_zero_f]) }
    };
    assert(forall x: Nat, y: Nat { nat_mul_f(x, y + 1) == nat_add_f(nat_mul_f(x, y), nat_id_f(x)) }) by {
        forall x: Nat, y: Nat {
            assert(x * (y + 1) == x * y + x);
            by crush([nat_mul_f, nat_add_f, nat_id_f])
        }
    };
    assert(forall a: Nat, b: Nat {
        IsDefEq(env, uvars, ctx, nat_app2(mul, VExpr::natLit(a), VExpr::natLit(b)), VExpr::natLit(nat_mul_f(a, b)),
            VExpr::nat())
    }) by {
        forall a: Nat, b: Nat {
            nat_binary_scheme(env, uvars, ctx, mul, add, VExpr::natZero(), VExpr::bvar(1),
                nat_add_f, nat_zero_f, nat_id_f, nat_mul_f, a, b);
            by crush
        }
    };
    nat_reflects_of(env, uvars, ctx, mul, nat_mul_f);
}

law nat_shr_zero(x: Nat)
    ensures nat_shr_f(x, 0) == nat_id_f(x)
{
    nat_div_one(x);
    assert(pow2(0) == 1) by { by crush([pow2]) };
    assert(nat_shr_f(x, 0) == x) by { by crush([nat_shr_f]) };
    by crush([nat_id_f])
}

law nat_shr_succ(x: Nat, y: Nat)
    ensures nat_shr_f(x, y + 1) == nat_div_f(nat_shr_f(x, y), nat_two_f(x))
{
    assert(pow2(y + 1) == pow2(y) * 2) by { by crush([pow2]) };
    let p: Nat = pow2(y);
    assert((x / p) / 2 == x / (p * 2));
    assert(nat_shr_f(x, y) == x / p) by { by crush([nat_shr_f]) };
    assert(nat_shr_f(x, y + 1) == x / (p * 2)) by { by crush([nat_shr_f]) };
    assert(nat_two_f(x) == 2) by { by crush([nat_two_f]) };
    by crush([nat_div_f])
}

pub law nat_shr_reflects(env: VEnv, uvars: Nat, ctx: Seq<VExpr>)
    requires nat_shr_equations(env, uvars, ctx)
    ensures nat_reflects(env, uvars, ctx, nat_const(nat_shr_name()), nat_shr_f)
{
    let shr: VExpr = nat_const(nat_shr_name());
    let div: VExpr = nat_const(nat_div_name());
    let two: VExpr = VExpr::natLit(2);
    assert(nat_declared(env)) by { by crush([nat_shr_equations]) };
    assert(IsDefEq(env, uvars, ctx, div, div, nat_arrow2())) by { by crush([nat_shr_equations]) };
    assert(nat_reflects(env, uvars, ctx, div, nat_div_f)) by { by crush([nat_shr_equations]) };
    assert(IsDefEq(env, uvars, Seq::cons(VExpr::nat(), ctx),
        nat_app2(shr, VExpr::bvar(0), VExpr::natZero()), VExpr::bvar(0), VExpr::nat())) by { by crush([nat_shr_equations]) };
    assert(IsDefEq(env, uvars, Seq::cons(VExpr::nat(), Seq::cons(VExpr::nat(), ctx)),
        nat_app2(shr, VExpr::bvar(1), VExpr::app(VExpr::natSucc(), VExpr::bvar(0))),
        nat_app2(div, nat_app2(shr, VExpr::bvar(1), VExpr::bvar(0)), two), VExpr::nat())) by {
        by crush([nat_shr_equations])
    };
    assert(shr.ClosedN(0) && div.ClosedN(0)) by { by crush([nat_const, VExpr::ClosedN]) };
    assert(forall x: Nat { VExpr::bvar(0).inst(VExpr::natLit(x)) == VExpr::natLit(nat_id_f(x)) }) by {
        forall x: Nat {
            lift_n_zero(VExpr::natLit(x), 0);
            assert(nat_id_f(x) == x) by { by crush([nat_id_f]) };
            by crush([VExpr::inst, VExpr::instN, VExpr::instVar])
        }
    };
    assert(forall x: Nat, y: Nat { two.inst(VExpr::natLit(y)).inst(VExpr::natLit(x)) == VExpr::natLit(nat_two_f(x)) }) by {
        forall x: Nat, y: Nat {
            nat_inst2_lit(2, VExpr::natLit(y), VExpr::natLit(x));
            assert(nat_two_f(x) == 2) by { by crush([nat_two_f]) };
            by crush
        }
    };
    assert(forall x: Nat { nat_shr_f(x, 0) == nat_id_f(x) }) by {
        forall x: Nat { nat_shr_zero(x); }
    };
    assert(forall x: Nat, y: Nat { nat_shr_f(x, y + 1) == nat_div_f(nat_shr_f(x, y), nat_two_f(x)) }) by {
        forall x: Nat, y: Nat { nat_shr_succ(x, y); }
    };
    assert(forall a: Nat, b: Nat {
        IsDefEq(env, uvars, ctx, nat_app2(shr, VExpr::natLit(a), VExpr::natLit(b)), VExpr::natLit(nat_shr_f(a, b)),
            VExpr::nat())
    }) by {
        forall a: Nat, b: Nat {
            nat_binary_scheme(env, uvars, ctx, shr, div, VExpr::bvar(0), two,
                nat_div_f, nat_id_f, nat_two_f, nat_shr_f, a, b);
            by crush
        }
    };
    nat_reflects_of(env, uvars, ctx, shr, nat_shr_f);
}

pub law nat_shl_reflects(env: VEnv, uvars: Nat, ctx: Seq<VExpr>)
    requires nat_shl_equations(env, uvars, ctx)
    ensures nat_reflects(env, uvars, ctx, nat_const(nat_shl_name()), nat_shl_f)
{
    let shl: VExpr = nat_const(nat_shl_name());
    let mul: VExpr = nat_const(nat_mul_name());
    assert(nat_mul_equations(env, uvars, ctx)) by { by crush([nat_shl_equations]) };
    assert(nat_add_equations(env, uvars, ctx)) by { by crush([nat_mul_equations]) };
    assert(nat_declared(env)) by { by crush([nat_add_equations]) };
    assert(IsDefEq(env, uvars, ctx, shl, shl, nat_arrow2())) by { by crush([nat_shl_equations]) };
    assert(IsDefEq(env, uvars, Seq::cons(VExpr::nat(), ctx),
        nat_app2(shl, VExpr::bvar(0), VExpr::natZero()), VExpr::bvar(0), VExpr::nat())) by { by crush([nat_shl_equations]) };
    assert(IsDefEq(env, uvars, Seq::cons(VExpr::nat(), Seq::cons(VExpr::nat(), ctx)),
        nat_app2(shl, VExpr::bvar(1), VExpr::app(VExpr::natSucc(), VExpr::bvar(0))),
        nat_app2(shl, nat_app2(mul, VExpr::natLit(2), VExpr::bvar(1)), VExpr::bvar(0)), VExpr::nat())) by {
        by crush([nat_shl_equations])
    };
    nat_mul_reflects(env, uvars, ctx);
    assert(shl.ClosedN(0) && mul.ClosedN(0)) by { by crush([nat_const, VExpr::ClosedN]) };
    assert(forall x: Nat { nat_shl_f(x, 0) == x }) by {
        forall x: Nat { by crush([nat_shl_f, pow2]) }
    };
    assert(forall x: Nat, y: Nat { nat_shl_f(x, y + 1) == nat_shl_f(nat_mul_f(2, x), y) }) by {
        forall x: Nat, y: Nat {
            assert(pow2(y + 1) == 2 * pow2(y)) by { by crush([pow2]) };
            assert(x * (2 * pow2(y)) == (2 * x) * pow2(y));
            by crush([nat_shl_f, nat_mul_f])
        }
    };
    assert(forall a: Nat, b: Nat {
        IsDefEq(env, uvars, ctx, nat_app2(shl, VExpr::natLit(a), VExpr::natLit(b)), VExpr::natLit(nat_shl_f(a, b)),
            VExpr::nat())
    }) by {
        forall a: Nat, b: Nat {
            nat_first_arg_scheme(env, uvars, ctx, shl, mul, 2, nat_mul_f, nat_shl_f, a, b);
            by crush
        }
    };
    nat_reflects_of(env, uvars, ctx, shl, nat_shl_f);
}

/// Soundness of `BigNat`-accelerated `Nat.add` reduction (`tc.tl::reduce_nat_op` + `bignat_add_sound`).
pub law whnf_nat_add_sound(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, a: BigNat, b: BigNat)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(b))
        && nat_add_equations(env, uvars, ctx)
    ensures IsDefEq(
            env, uvars, ctx,
            nat_app2(nat_const(nat_add_name()), VExpr::natLit(bignat_denote(a)), VExpr::natLit(bignat_denote(b))),
            VExpr::natLit(limbs_denote(limbs_add(bignat_limbs(a), bignat_limbs(b)))),
            VExpr::nat(),
        )
        && bignat_wf(limbs_add(bignat_limbs(a), bignat_limbs(b)))
{
    let x: Nat = bignat_denote(a);
    let y: Nat = bignat_denote(b);
    let res: Nat = limbs_denote(limbs_add(bignat_limbs(a), bignat_limbs(b)));
    let e: VExpr = nat_app2(nat_const(nat_add_name()), VExpr::natLit(x), VExpr::natLit(y));
    bignat_add_sound(a, b);
    nat_add_reflects(env, uvars, ctx);
    assert(IsDefEq(env, uvars, ctx, e, VExpr::natLit(nat_add_f(x, y)), VExpr::nat())) by { by crush([nat_reflects]) };
    assert(nat_add_f(x, y) == res) by { by crush([nat_add_f]) };
    nat_accel_rew(env, uvars, ctx, e, nat_add_f(x, y), res);
    by crush
}

/// Soundness of `BigNat`-accelerated `Nat.sub` reduction (`tc.tl::reduce_nat_op` + `bignat_sub_sound`).
pub law whnf_nat_sub_sound(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, a: BigNat, b: BigNat)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(b))
        && nat_sub_equations(env, uvars, ctx)
    ensures IsDefEq(
            env, uvars, ctx,
            nat_app2(nat_const(nat_sub_name()), VExpr::natLit(bignat_denote(a)), VExpr::natLit(bignat_denote(b))),
            VExpr::natLit(limbs_denote(limbs_sub(bignat_limbs(a), bignat_limbs(b)))),
            VExpr::nat(),
        )
        && bignat_wf(limbs_sub(bignat_limbs(a), bignat_limbs(b)))
{
    let x: Nat = bignat_denote(a);
    let y: Nat = bignat_denote(b);
    let res: Nat = limbs_denote(limbs_sub(bignat_limbs(a), bignat_limbs(b)));
    let e: VExpr = nat_app2(nat_const(nat_sub_name()), VExpr::natLit(x), VExpr::natLit(y));
    bignat_sub_sound(a, b);
    nat_sub_reflects(env, uvars, ctx);
    assert(IsDefEq(env, uvars, ctx, e, VExpr::natLit(nat_sub_f(x, y)), VExpr::nat())) by { by crush([nat_reflects]) };
    assert(res == (if x <= y { 0 } else { x - y }));
    assert(nat_sub_f(x, y) == res) by {
        if x == y { nat_sub_self(x); by crush([nat_sub_f]) }
        else { by crush([nat_sub_f]) }
    };
    nat_accel_rew(env, uvars, ctx, e, nat_sub_f(x, y), res);
    by crush
}

/// The kernel computes `a - b` as zero for every `a <= b` (`BigNat::sub`).
pub law whnf_nat_sub_zero_sound(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, a: BigNat, b: BigNat)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(b))
        && bignat_denote(a) <= bignat_denote(b)
        && nat_sub_equations(env, uvars, ctx)
    ensures IsDefEq(
            env, uvars, ctx,
            nat_app2(nat_const(nat_sub_name()), VExpr::natLit(bignat_denote(a)), VExpr::natLit(bignat_denote(b))),
            VExpr::natLit(0),
            VExpr::nat(),
        )
{
    let e: VExpr = nat_app2(nat_const(nat_sub_name()), VExpr::natLit(bignat_denote(a)), VExpr::natLit(bignat_denote(b)));
    let res: Nat = limbs_denote(limbs_sub(bignat_limbs(a), bignat_limbs(b)));
    whnf_nat_sub_sound(env, uvars, ctx, a, b);
    bignat_sub_sound(a, b);
    assert(res == 0);
    nat_accel_rew(env, uvars, ctx, e, res, 0);
    by crush
}

/// Soundness of `BigNat`-accelerated `Nat.mul` reduction (`tc.tl::reduce_nat_op` + `bignat_mul_sound`).
pub law whnf_nat_mul_sound(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, a: BigNat, b: BigNat)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(b))
        && nat_mul_equations(env, uvars, ctx)
    ensures IsDefEq(
            env, uvars, ctx,
            nat_app2(nat_const(nat_mul_name()), VExpr::natLit(bignat_denote(a)), VExpr::natLit(bignat_denote(b))),
            VExpr::natLit(limbs_denote(limbs_mul(bignat_limbs(a), bignat_limbs(b)))),
            VExpr::nat(),
        )
        && bignat_wf(limbs_mul(bignat_limbs(a), bignat_limbs(b)))
{
    let x: Nat = bignat_denote(a);
    let y: Nat = bignat_denote(b);
    let res: Nat = limbs_denote(limbs_mul(bignat_limbs(a), bignat_limbs(b)));
    let e: VExpr = nat_app2(nat_const(nat_mul_name()), VExpr::natLit(x), VExpr::natLit(y));
    bignat_mul_sound(a, b);
    nat_mul_reflects(env, uvars, ctx);
    assert(IsDefEq(env, uvars, ctx, e, VExpr::natLit(nat_mul_f(x, y)), VExpr::nat())) by { by crush([nat_reflects]) };
    assert(nat_mul_f(x, y) == res) by { by crush([nat_mul_f]) };
    nat_accel_rew(env, uvars, ctx, e, nat_mul_f(x, y), res);
    by crush
}

/// Soundness of `BigNat`-accelerated `Nat.shiftLeft` reduction (`tc.tl::reduce_nat_op` + `bignat_shl_sound`).
/// No bound on the shift: the kernel refuses some of a nonzero `a`, none of zero.
pub law whnf_nat_shl_sound(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, a: BigNat, shift: BigNat)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(shift))
        && nat_shl_equations(env, uvars, ctx)
    ensures IsDefEq(
            env, uvars, ctx,
            nat_app2(nat_const(nat_shl_name()), VExpr::natLit(bignat_denote(a)), VExpr::natLit(bignat_denote(shift))),
            VExpr::natLit(limbs_denote(limbs_shl(bignat_limbs(a), bignat_denote(shift)))),
            VExpr::nat(),
        )
        && bignat_wf(limbs_shl(bignat_limbs(a), bignat_denote(shift)))
{
    let x: Nat = bignat_denote(a);
    let k: Nat = bignat_denote(shift);
    let res: Nat = limbs_denote(limbs_shl(bignat_limbs(a), k));
    let e: VExpr = nat_app2(nat_const(nat_shl_name()), VExpr::natLit(x), VExpr::natLit(k));
    bignat_shl_sound(a, shift);
    nat_shl_reflects(env, uvars, ctx);
    assert(IsDefEq(env, uvars, ctx, e, VExpr::natLit(nat_shl_f(x, k)), VExpr::nat())) by { by crush([nat_reflects]) };
    assert(nat_shl_f(x, k) == res) by { by crush([nat_shl_f]) };
    nat_accel_rew(env, uvars, ctx, e, nat_shl_f(x, k), res);
    by crush
}

/// Zero shifted by any count is zero, past `MAX_SHIFT_BITS` too (`BigNat::shl`).
pub(crate) law whnf_nat_shl_zero_far_sound(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, a: BigNat, shift: BigNat)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(shift))
        && bignat_denote(a) == 0 && bignat_denote(shift) > (MAX_SHIFT_BITS as Nat)
        && nat_shl_equations(env, uvars, ctx)
    ensures IsDefEq(
            env, uvars, ctx,
            nat_app2(nat_const(nat_shl_name()), VExpr::natLit(bignat_denote(a)), VExpr::natLit(bignat_denote(shift))),
            VExpr::natLit(0),
            VExpr::nat(),
        )
{
    let k: Nat = bignat_denote(shift);
    let e: VExpr = nat_app2(nat_const(nat_shl_name()), VExpr::natLit(bignat_denote(a)), VExpr::natLit(k));
    let res: Nat = limbs_denote(limbs_shl(bignat_limbs(a), k));
    whnf_nat_shl_sound(env, uvars, ctx, a, shift);
    bignat_shl_sound(a, shift);
    assert(res == 0 * pow2(k));
    assert(res == 0);
    nat_accel_rew(env, uvars, ctx, e, res, 0);
    by crush
}

/// Soundness of `BigNat`-accelerated `Nat.shiftRight` reduction (`tc.tl::reduce_nat_op` + `bignat_shr_sound`).
pub law whnf_nat_shr_sound(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, a: BigNat, shift: BigNat)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(shift))
        && nat_shr_equations(env, uvars, ctx)
    ensures IsDefEq(
            env, uvars, ctx,
            nat_app2(nat_const(nat_shr_name()), VExpr::natLit(bignat_denote(a)), VExpr::natLit(bignat_denote(shift))),
            VExpr::natLit(limbs_denote(limbs_shr(bignat_limbs(a), bignat_denote(shift)))),
            VExpr::nat(),
        )
        && bignat_wf(limbs_shr(bignat_limbs(a), bignat_denote(shift)))
{
    let x: Nat = bignat_denote(a);
    let k: Nat = bignat_denote(shift);
    let res: Nat = limbs_denote(limbs_shr(bignat_limbs(a), k));
    let e: VExpr = nat_app2(nat_const(nat_shr_name()), VExpr::natLit(x), VExpr::natLit(k));
    bignat_shr_sound(a, shift);
    nat_shr_reflects(env, uvars, ctx);
    assert(IsDefEq(env, uvars, ctx, e, VExpr::natLit(nat_shr_f(x, k)), VExpr::nat())) by { by crush([nat_reflects]) };
    assert(nat_shr_f(x, k) == res) by { by crush([nat_shr_f]) };
    nat_accel_rew(env, uvars, ctx, e, nat_shr_f(x, k), res);
    by crush
}

/// Large-shift specialization (`shift >= 65536`) of `Nat.shiftRight` reduction via `bignat_shr_gt_65536_sound`.
pub law whnf_nat_shr_gt_65536_sound(env: VEnv, uvars: Nat, ctx: Seq<VExpr>, a: BigNat, shift: BigNat)
    requires bignat_wf(bignat_limbs(a)) && bignat_wf(bignat_limbs(shift))
        && bignat_denote(shift) >= 65536
        && nat_shr_equations(env, uvars, ctx)
    ensures IsDefEq(
            env, uvars, ctx,
            nat_app2(nat_const(nat_shr_name()), VExpr::natLit(bignat_denote(a)), VExpr::natLit(bignat_denote(shift))),
            VExpr::natLit(limbs_denote(limbs_shr(bignat_limbs(a), bignat_denote(shift)))),
            VExpr::nat(),
        )
        && bignat_wf(limbs_shr(bignat_limbs(a), bignat_denote(shift)))
        && (bignat_denote(shift) >= 32 * bignat_limbs(a).len()
            ==> limbs_shr(bignat_limbs(a), bignat_denote(shift)).len() == 0)
{
    bignat_shr_gt_65536_sound(a, shift);
    whnf_nat_shr_sound(env, uvars, ctx, a, shift);
    by crush
}

// ---- Section 3: Multi-Step `whnf` Reduction Soundness (`WhnfStep`, `WhnfSteps`, Cache Monotonicity) -

/// `typeName.index` of the structure's constructor applied to `args`, the redex of `projIota`.
pub open(pub) ghost fn proj_of_ctor(
    typeName: VName,
    info: VProjectionInfo,
    index: Nat,
    levels: Seq<VLevel>,
    args: Seq<VExpr>,
) -> VExpr {
    VExpr::proj(typeName, index, VExpr::mkApps(VExpr::r#const(info.ctorName, levels), args))
}

/// Single-step weak-head reduction witness covering every reduction rule in `tc.tl::{whnf_core, whnf}`.
pub ghost enum WhnfStep {
    Refl,
    Beta(VExpr, VExpr, VExpr, VExpr),
    Delta(VDefVal, Seq<VLevel>),
    QuotLift(VLevel, VLevel, VExpr, VExpr, VExpr, VExpr, VExpr, VExpr),
    Proj(VDefEq, Seq<VLevel>),
    /// lean4lean's `projIota`: type name, structure info, field index, constructor levels and
    /// arguments, field type, field.
    ProjIota(VName, VProjectionInfo, Nat, Seq<VLevel>, Seq<VExpr>, VExpr, VExpr),
    /// lean4lean's `pat`: the registered rule (pattern, reduct, side conditions), the match (head
    /// levels and hole values), the typed side conditions, the redex and its type.
    Pat(Pattern, PatRHS, PatCheck, Seq<VLevel>, ghost fn(PatPath) -> Option<VExpr>, Seq<VPatCheck>, VExpr, VExpr),
    /// An accelerated `Nat` operation: the constant, the function it computes on literals
    /// (`nat_reflects`), and the two numbers.
    NatAccel(VName, ghost fn(Nat, Nat) -> Nat, Nat, Nat),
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
            (e1 == VExpr::app(VExpr::lam(dom, body), arg)
                && e2 == body.inst(arg))
                && (ty == cod.inst(arg)
                    && (HasType(env, uvars, Seq::cons(dom, ctx), body, cod)
                        && HasType(env, uvars, ctx, arg, dom))),
        WhnfStep::Delta(dv, ls) =>
            ((env.defeqs.contains(dv.toDefEq())
                && levels_wf(ls, uvars))
                && ls.len() == dv.toVConstVal.toVConstant.uvars)
                && ((e1 == VExpr::r#const(dv.toVConstVal.name, ls)
                    && e2 == dv.value.instL(ls))
                    && ty == dv.toVConstVal.toVConstant.r#type.instL(ls)),
        WhnfStep::QuotLift(u, v, alpha, r, beta, f, h, a) =>
            ((env.defeqs.contains(quot_lift_defeq())
                && (u.WF(uvars) && v.WF(uvars)))
                && (quot_lift_args_typed(env, uvars, ctx, u, v, alpha, r, beta, f, h, a)
                    && quot_lift_bodies_typed(env, uvars, ctx, u, v, alpha, r, beta, f, h, a)))
                && ((e1 == app6(
                    VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
                    alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a),
                )
                    && e2 == VExpr::app(f, a))
                    && ty == beta),
        WhnfStep::Proj(df, ls) =>
            ((env.defeqs.contains(df)
                && levels_wf(ls, uvars))
                && ls.len() == df.uvars)
                && ((e1 == df.lhs.instL(ls)
                    && e2 == df.rhs.instL(ls))
                    && ty == df.r#type.instL(ls)),
        WhnfStep::ProjIota(typeName, info, index, levels, args, fieldType, field) =>
            env.projections.contains(VProjectionEntry { typeName: typeName, info: info })
                && IsDefEq(env, uvars, ctx,
                    proj_of_ctor(typeName, info, index, levels, args), proj_of_ctor(typeName, info, index, levels, args), fieldType)
                && info.nparams + index < args.len()
                && args.index_at(info.nparams + index) == field
                && IsDefEq(env, uvars, ctx, field, field, fieldType)
                && e1 == proj_of_ctor(typeName, info, index, levels, args)
                && e2 == field
                && ty == fieldType,
        WhnfStep::Pat(p, rhs, check, m1, m2, chk, redex, a) =>
            env.pats.contains(VPatRule { pattern: p, rhs: rhs, check: check })
                && Matches(p, redex, m1, m2)
                && IsDefEq(env, uvars, ctx, redex, redex, a)
                && IsDefEq(env, uvars, ctx, rhs.apply(m1, m2), rhs.apply(m1, m2), a)
                && check.Realizes(m1, m2, chk)
                && (forall i: Nat {
                    i < chk.len() ==>
                        IsDefEq(env, uvars, ctx, chk.index_at(i).lhs, chk.index_at(i).rhs, chk.index_at(i).ty)
                })
                && e1 == redex
                && e2 == rhs.apply(m1, m2)
                && ty == a,
        WhnfStep::NatAccel(op, f, a, b) =>
            nat_reflects(env, uvars, ctx, nat_const(op), f)
                && e1 == nat_app2(nat_const(op), VExpr::natLit(a), VExpr::natLit(b))
                && e2 == VExpr::natLit(f(a, b))
                && ty == VExpr::nat(),
        WhnfStep::AppHead(f1, f2, arg, dom, body, sub) =>
            (e1 == VExpr::app(f1, arg)
                && e2 == VExpr::app(f2, arg))
                && (ty == body.inst(arg)
                    && (HasType(env, uvars, ctx, arg, dom)
                        && whnf_step_valid(sub, env, uvars, ctx, f1, f2, VExpr::forallE(dom, body)))),
        WhnfStep::Conv(ty1, ty2, u, sub) =>
            ty == ty2
                && IsDefEq(env, uvars, ctx, ty1, ty2, VExpr::sort(u))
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
            assert((e1 == VExpr::app(VExpr::lam(dom, body), arg)
                && e2 == body.inst(arg))
                && (ty == cod.inst(arg)
                    && (HasType(env, uvars, Seq::cons(dom, ctx), body, cod)
                        && HasType(env, uvars, ctx, arg, dom)))) by {
                by crush([whnf_step_valid])
            };
            whnf_beta_sound(env, uvars, ctx, dom, body, cod, arg);
            is_def_eq_rew(
                env, uvars, ctx,
                VExpr::app(VExpr::lam(dom, body), arg), body.inst(arg), cod.inst(arg),
                e1, e2, ty,
            );
            by crush
        }
        WhnfStep::Delta(dv, ls) => {
            assert(((env.defeqs.contains(dv.toDefEq())
                && levels_wf(ls, uvars))
                && ls.len() == dv.toVConstVal.toVConstant.uvars)
                && ((e1 == VExpr::r#const(dv.toVConstVal.name, ls)
                    && e2 == dv.value.instL(ls))
                    && ty == dv.toVConstVal.toVConstant.r#type.instL(ls))) by {
                by crush([whnf_step_valid])
            };
            whnf_delta_sound(env, uvars, ctx, dv, ls);
            is_def_eq_rew(
                env, uvars, ctx,
                VExpr::r#const(dv.toVConstVal.name, ls), dv.value.instL(ls), dv.toVConstVal.toVConstant.r#type.instL(ls),
                e1, e2, ty,
            );
            by crush
        }
        WhnfStep::QuotLift(u, v, alpha, r, beta, f, h, a) => {
            assert(((env.defeqs.contains(quot_lift_defeq())
                && (u.WF(uvars) && v.WF(uvars)))
                && (quot_lift_args_typed(env, uvars, ctx, u, v, alpha, r, beta, f, h, a)
                    && quot_lift_bodies_typed(env, uvars, ctx, u, v, alpha, r, beta, f, h, a)))
                && ((e1 == app6(
                    VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
                    alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a),
                )
                    && e2 == VExpr::app(f, a))
                    && ty == beta)) by {
                by crush([whnf_step_valid])
            };
            whnf_quot_lift_beta_sound(env, uvars, ctx, u, v, alpha, r, beta, f, h, a);
            is_def_eq_rew(
                env, uvars, ctx,
                app6(
                    VExpr::r#const(quot_lift_name(), levels_pair(u, v)),
                    alpha, r, beta, f, h, quot_mk_app(u, alpha, r, a),
                ),
                VExpr::app(f, a), beta,
                e1, e2, ty,
            );
            by crush
        }
        WhnfStep::Proj(df, ls) => {
            assert(((env.defeqs.contains(df)
                && levels_wf(ls, uvars))
                && ls.len() == df.uvars)
                && ((e1 == df.lhs.instL(ls)
                    && e2 == df.rhs.instL(ls))
                    && ty == df.r#type.instL(ls))) by {
                by crush([whnf_step_valid])
            };
            whnf_proj_sound(env, uvars, ctx, df, ls);
            is_def_eq_rew(
                env, uvars, ctx,
                df.lhs.instL(ls), df.rhs.instL(ls), df.r#type.instL(ls),
                e1, e2, ty,
            );
            by crush
        }
        WhnfStep::ProjIota(typeName, info, index, levels, args, fieldType, field) => {
            assert(env.projections.contains(VProjectionEntry { typeName: typeName, info: info })
                && IsDefEq(env, uvars, ctx,
                    proj_of_ctor(typeName, info, index, levels, args), proj_of_ctor(typeName, info, index, levels, args), fieldType)
                && info.nparams + index < args.len()
                && args.index_at(info.nparams + index) == field
                && IsDefEq(env, uvars, ctx, field, field, fieldType)
                && e1 == proj_of_ctor(typeName, info, index, levels, args)
                && e2 == field
                && ty == fieldType) by {
                by crush([whnf_step_valid])
            };
            IsDefEq::projIota(env, uvars, ctx, typeName, info, index, levels, args, fieldType, field);
            is_def_eq_rew(
                env, uvars, ctx,
                proj_of_ctor(typeName, info, index, levels, args), field, fieldType,
                e1, e2, ty,
            );
            by crush
        }
        WhnfStep::Pat(p, rhs, check, m1, m2, chk, redex, a) => {
            assert(env.pats.contains(VPatRule { pattern: p, rhs: rhs, check: check })
                && Matches(p, redex, m1, m2)
                && IsDefEq(env, uvars, ctx, redex, redex, a)
                && IsDefEq(env, uvars, ctx, rhs.apply(m1, m2), rhs.apply(m1, m2), a)
                && check.Realizes(m1, m2, chk)
                && (forall i: Nat {
                    i < chk.len() ==>
                        IsDefEq(env, uvars, ctx, chk.index_at(i).lhs, chk.index_at(i).rhs, chk.index_at(i).ty)
                })
                && e1 == redex
                && e2 == rhs.apply(m1, m2)
                && ty == a) by {
                by crush([whnf_step_valid])
            };
            IsDefEq::pat(env, uvars, ctx, p, rhs, check, m1, m2, chk, redex, a);
            is_def_eq_rew(env, uvars, ctx, redex, rhs.apply(m1, m2), a, e1, e2, ty);
            by crush
        }
        WhnfStep::NatAccel(op, f, a, b) => {
            let redex: VExpr = nat_app2(nat_const(op), VExpr::natLit(a), VExpr::natLit(b));
            assert(nat_reflects(env, uvars, ctx, nat_const(op), f)
                && e1 == redex
                && e2 == VExpr::natLit(f(a, b))
                && ty == VExpr::nat()) by {
                by crush([whnf_step_valid])
            };
            assert(IsDefEq(env, uvars, ctx, redex, VExpr::natLit(f(a, b)), VExpr::nat())) by {
                by crush([nat_reflects])
            };
            is_def_eq_rew(env, uvars, ctx, redex, VExpr::natLit(f(a, b)), VExpr::nat(), e1, e2, ty);
            by crush
        }
        WhnfStep::AppHead(f1, f2, arg, dom, body, sub) => {
            assert((e1 == VExpr::app(f1, arg)
                && e2 == VExpr::app(f2, arg))
                && (ty == body.inst(arg)
                    && (HasType(env, uvars, ctx, arg, dom)
                        && whnf_step_valid(sub, env, uvars, ctx, f1, f2, VExpr::forallE(dom, body))))) by {
                by crush([whnf_step_valid])
            };
            whnf_step_sound(sub, env, uvars, ctx, f1, f2, VExpr::forallE(dom, body));
            is_def_eq_app_head(env, uvars, ctx, f1, f2, arg, dom, body);
            is_def_eq_rew(
                env, uvars, ctx,
                VExpr::app(f1, arg), VExpr::app(f2, arg), body.inst(arg),
                e1, e2, ty,
            );
            by crush
        }
        WhnfStep::Conv(ty1, ty2, u, sub) => {
            assert(ty == ty2
                && IsDefEq(env, uvars, ctx, ty1, ty2, VExpr::sort(u))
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
    ensures IsDefEq(env, uvars, ctx, VExpr::mkApps(f1, args), VExpr::mkApps(f2, args), out_ty)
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
