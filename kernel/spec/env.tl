//! Declarative `lean4lean` specification of kernel environments, declarations, quotient
//! constants, and the strict two-axiom structured-name allowlist (`kernel/spec/env.tl`).
//!
//! Pure ghost metatheory corresponding to `Lean4Lean/Theory/{VEnv,VDecl,Quot}.lean`.

use crate::spec::expr::{VExpr, foralls, lams};
use crate::spec::level::{VLevel, VName, level_params};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::{Nat, Prop};
use lang::int::u8;
use lang::option::Option;
use lang::seq::Seq;
use std::spec::map::Map;
use std::spec::set::Set;
use tactics_api::attrs::simp;

/// Typed constant entry in the abstract environment.
pub ghost struct VConstant {
    pub uvars: Nat,
    pub ty: VExpr,
}

impl Copy for VConstant {
    open(pub) fn copy(&self) -> (r: VConstant) ensures r == *self { *self }
}

/// Closed definitional-equality axiom in the environment (`lhs ≡ rhs : ty` under `uvars` levels).
pub ghost struct VDefEq {
    pub uvars: Nat,
    pub lhs: VExpr,
    pub rhs: VExpr,
    pub ty: VExpr,
}

impl Copy for VDefEq {
    open(pub) fn copy(&self) -> (r: VDefEq) ensures r == *self { *self }
}

impl VDefEq {
    /// Constructive structural equality on definitional equations.
    pub open(pub) ghost fn beq(self, other: VDefEq) -> bool {
        self.uvars == other.uvars
            && self.lhs.beq(other.lhs)
            && self.rhs.beq(other.rhs)
            && self.ty.beq(other.ty)
    }
}

impl Eq for VDefEq {
    open(pub) fn eq(&self, other: &VDefEq) -> bool { self.beq(*other) }
    law eq_spec(a, b) by crush([Self::eq, VDefEq::beq]);
}

/// Abstract Lean 4 environment (`Lean4Lean.VEnv`): constant table + definitional equations.
pub ghost struct VEnv {
    pub constants: Map<VName, VConstant>,
    pub defeqs: Set<VDefEq>,
}

impl Copy for VEnv {
    open(pub) fn copy(&self) -> (r: VEnv) ensures r == *self { *self }
}

impl VEnv {
    /// Empty kernel environment.
    pub open(pub) ghost fn empty() -> VEnv {
        VEnv { constants: Map::empty(), defeqs: Set::empty() }
    }

    /// Propositional membership of a constant declaration name in `self`.
    pub open(pub) ghost fn contains(self, name: VName) -> Prop {
        self.constants.contains_key(name)
    }

    /// Adds a fresh constant (fails with `Option::None` on duplicate name).
    pub open(pub) ghost fn add_const(self, name: VName, ci: VConstant) -> Option<VEnv> {
        match self.constants.get(name) {
            Option::Some(_) => Option::None,
            Option::None => Option::Some(VEnv {
                constants: self.constants.insert(name, ci),
                defeqs: self.defeqs,
            }),
        }
    }

    /// Adjoins a definitional equation (`def` unfolding, recursor `iota`, or `Quot.lift`).
    pub open(pub) ghost fn add_defeq(self, df: VDefEq) -> VEnv {
        VEnv { constants: self.constants, defeqs: self.defeqs.insert(df) }
    }

    /// Monotone environment extension (`self <= other`).
    pub open(pub) ghost fn le(self, other: VEnv) -> Prop {
        (forall n: VName, ci: VConstant {
            self.constants.get(n) == Option::Some(ci) ==> other.constants.get(n) == Option::Some(ci)
        }) && self.defeqs.subset(other.defeqs)
    }
}

// ---- Kernel declarations (`Lean4Lean/Theory/VDecl.lean`) --------------------------------------------

pub ghost struct VConstVal {
    pub name: VName,
    pub uvars: Nat,
    pub ty: VExpr,
}

impl VConstVal {
    pub open(pub) ghost fn to_constant(self) -> VConstant { VConstant { uvars: self.uvars, ty: self.ty } }
}

pub ghost struct VDefVal {
    pub name: VName,
    pub uvars: Nat,
    pub ty: VExpr,
    pub value: VExpr,
}

impl VDefVal {
    pub open(pub) ghost fn to_const_val(self) -> VConstVal {
        VConstVal { name: self.name, uvars: self.uvars, ty: self.ty }
    }

    pub open(pub) ghost fn to_defeq(self) -> VDefEq {
        VDefEq {
            uvars: self.uvars,
            lhs: VExpr::Const(self.name, level_params(self.uvars)),
            rhs: self.value,
            ty: self.ty,
        }
    }
}

/// Recursor computation rule (`R ps Cs ms idx (K ps fs) ≡ rhs ps Cs ms fs`).
pub ghost struct VRecRule {
    pub ctor: VName,
    pub nfields: Nat,
    pub rhs: VExpr,
    pub eq_lhs: VExpr,
    pub eq_rhs: VExpr,
    pub eq_ty: VExpr,
}

impl VRecRule {
    pub open(pub) ghost fn to_defeq(self, uvars: Nat) -> VDefEq {
        VDefEq { uvars: uvars, lhs: self.eq_lhs, rhs: self.eq_rhs, ty: self.eq_ty }
    }
}

pub ghost struct VInductiveType {
    pub ind: VConstVal,
    pub ctors: Seq<VConstVal>,
    pub rec_val: VConstVal,
    pub rec_rules: Seq<VRecRule>,
}

pub ghost struct VInductDecl {
    pub uvars: Nat,
    pub nparams: Nat,
    pub types: Seq<VInductiveType>,
}

/// Top-level kernel declaration stream entry (`Lean4Lean.VDecl`).
pub ghost enum VDecl {
    Axiom(VConstVal),
    Def(VDefVal),
    Opaque(VDefVal),
    Example(VDefVal),
    Quot,
    Induct(VInductDecl),
}

// ---- Concrete Quotient names, constants & strict two-axiom allowlist --------------------------------

pub open(pub) ghost fn bytes_eq() -> Seq<u8> { Seq::from::<2usize>([69u8, 113u8]) }
pub open(pub) ghost fn bytes_quot() -> Seq<u8> { Seq::from::<4usize>([81u8, 117u8, 111u8, 116u8]) }
pub open(pub) ghost fn bytes_mk() -> Seq<u8> { Seq::from::<2usize>([109u8, 107u8]) }
pub open(pub) ghost fn bytes_lift() -> Seq<u8> { Seq::from::<4usize>([108u8, 105u8, 102u8, 116u8]) }
pub open(pub) ghost fn bytes_ind() -> Seq<u8> { Seq::from::<3usize>([105u8, 110u8, 100u8]) }
pub open(pub) ghost fn bytes_sound() -> Seq<u8> { Seq::from::<5usize>([115u8, 111u8, 117u8, 110u8, 100u8]) }
pub open(pub) ghost fn bytes_propext() -> Seq<u8> { Seq::from::<7usize>([112u8, 114u8, 111u8, 112u8, 101u8, 120u8, 116u8]) }
pub open(pub) ghost fn bytes_flat_quot_sound() -> Seq<u8> { Seq::from::<10usize>([81u8, 117u8, 111u8, 116u8, 46u8, 115u8, 111u8, 117u8, 110u8, 100u8]) }

pub open(pub) ghost fn eq_name() -> VName { VName::Str(VName::Anon, bytes_eq()) }
pub open(pub) ghost fn quot_name() -> VName { VName::Str(VName::Anon, bytes_quot()) }
pub open(pub) ghost fn quot_mk_name() -> VName { VName::Str(VName::Str(VName::Anon, bytes_quot()), bytes_mk()) }
pub open(pub) ghost fn quot_lift_name() -> VName { VName::Str(VName::Str(VName::Anon, bytes_quot()), bytes_lift()) }
pub open(pub) ghost fn quot_ind_name() -> VName { VName::Str(VName::Str(VName::Anon, bytes_quot()), bytes_ind()) }
pub open(pub) ghost fn quot_sound_name() -> VName { VName::Str(VName::Str(VName::Anon, bytes_quot()), bytes_sound()) }
pub open(pub) ghost fn propext_name() -> VName { VName::Str(VName::Anon, bytes_propext()) }

/// Strict structured-name two-axiom allowlist: only `{propext, Quot.sound}` are permitted.
pub open(pub) ghost fn AllowedAxiomName(n: VName) -> Prop {
    n == propext_name() || n == quot_sound_name()
}

pub open(pub) ghost fn quot_rel() -> VExpr {
    VExpr::ForallE(VExpr::BVar(0), VExpr::ForallE(VExpr::BVar(1), VExpr::Sort(VLevel::Zero)))
}

pub open(pub) ghost fn quot_app(u: VLevel, alpha: VExpr, r: VExpr) -> VExpr {
    VExpr::App(VExpr::App(VExpr::Const(quot_name(), Seq::singleton(u)), alpha), r)
}

pub open(pub) ghost fn quot_mk_app(u: VLevel, alpha: VExpr, r: VExpr, a: VExpr) -> VExpr {
    VExpr::App(VExpr::App(VExpr::App(VExpr::Const(quot_mk_name(), Seq::singleton(u)), alpha), r), a)
}

pub open(pub) ghost fn eq_app(v: VLevel, beta: VExpr, x: VExpr, y: VExpr) -> VExpr {
    VExpr::App(VExpr::App(VExpr::App(VExpr::Const(eq_name(), Seq::singleton(v)), beta), x), y)
}

pub open(pub) ghost fn quot_const() -> VConstant {
    let u = VLevel::Param(0);
    VConstant { uvars: 1, ty: VExpr::ForallE(VExpr::Sort(u), VExpr::ForallE(quot_rel(), VExpr::Sort(u))) }
}

pub open(pub) ghost fn quot_mk_const() -> VConstant {
    let u = VLevel::Param(0);
    VConstant {
        uvars: 1,
        ty: VExpr::ForallE(VExpr::Sort(u), VExpr::ForallE(quot_rel(), VExpr::ForallE(VExpr::BVar(1), quot_app(u, VExpr::BVar(2), VExpr::BVar(1))))),
    }
}

pub open(pub) ghost fn quot_lift_tele(u: VLevel, v: VLevel) -> Seq<VExpr> {
    let hyp = VExpr::ForallE(
        VExpr::BVar(3),
        VExpr::ForallE(
            VExpr::BVar(4),
            VExpr::ForallE(
                VExpr::App(VExpr::App(VExpr::BVar(4), VExpr::BVar(1)), VExpr::BVar(0)),
                eq_app(v, VExpr::BVar(4), VExpr::App(VExpr::BVar(3), VExpr::BVar(2)), VExpr::App(VExpr::BVar(3), VExpr::BVar(1))),
            ),
        ),
    );
    Seq::empty().push(VExpr::Sort(u)).push(quot_rel()).push(VExpr::Sort(v)).push(VExpr::ForallE(VExpr::BVar(2), VExpr::BVar(1))).push(hyp)
}

pub open(pub) ghost fn quot_lift_const() -> VConstant {
    let (u, v) = (VLevel::Param(0), VLevel::Param(1));
    VConstant { uvars: 2, ty: foralls(quot_lift_tele(u, v).push(quot_app(u, VExpr::BVar(4), VExpr::BVar(3))), VExpr::BVar(3)) }
}

pub open(pub) ghost fn quot_ind_const() -> VConstant {
    let u = VLevel::Param(0);
    let ind_hyp = VExpr::ForallE(VExpr::BVar(2), VExpr::App(VExpr::BVar(1), quot_mk_app(u, VExpr::BVar(3), VExpr::BVar(2), VExpr::BVar(0))));
    let tele = Seq::empty()
        .push(VExpr::Sort(u))
        .push(quot_rel())
        .push(VExpr::ForallE(quot_app(u, VExpr::BVar(1), VExpr::BVar(0)), VExpr::Sort(VLevel::Zero)))
        .push(ind_hyp)
        .push(quot_app(u, VExpr::BVar(3), VExpr::BVar(2)));
    VConstant { uvars: 1, ty: foralls(tele, VExpr::App(VExpr::BVar(2), VExpr::BVar(0))) }
}

/// Closed `Quot.lift` computation equation:
/// `fun α r β f c a => Quot.lift α r β f c (Quot.mk α r a)  ≡  fun α r β f c a => f a`.
pub open(pub) ghost fn quot_lift_defeq() -> VDefEq {
    let (u, v) = (VLevel::Param(0), VLevel::Param(1));
    let binders = quot_lift_tele(u, v).push(VExpr::BVar(4));
    let mk_a = quot_mk_app(u, VExpr::BVar(5), VExpr::BVar(4), VExpr::BVar(0));
    let lift_c = VExpr::Const(quot_lift_name(), Seq::empty().push(u).push(v));
    let lhs_body = VExpr::App(VExpr::App(VExpr::App(VExpr::App(VExpr::App(VExpr::App(lift_c, VExpr::BVar(5)), VExpr::BVar(4)), VExpr::BVar(3)), VExpr::BVar(2)), VExpr::BVar(1)), mk_a);
    VDefEq { uvars: 2, lhs: lams(binders, lhs_body), rhs: lams(binders, VExpr::App(VExpr::BVar(2), VExpr::BVar(0))), ty: foralls(binders, VExpr::BVar(3)) }
}

/// Quotient readiness: `Eq` is declared with 1 universe parameter and all 4 `Quot*` names are fresh.
pub open(pub) ghost fn quot_ready(env: VEnv) -> Prop {
    (exists ty: VExpr { env.constants.get(eq_name()) == Option::Some(VConstant { uvars: 1, ty: ty }) })
        && !env.contains(quot_name()) && !env.contains(quot_mk_name())
        && !env.contains(quot_lift_name()) && !env.contains(quot_ind_name())
}

/// Inserts `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, and `quot_lift_defeq` into `env`.
pub open(pub) ghost fn add_quot(env: VEnv) -> Option<VEnv> {
    match env.add_const(quot_name(), quot_const()) {
        Option::None => Option::None,
        Option::Some(e1) => match e1.add_const(quot_mk_name(), quot_mk_const()) {
            Option::None => Option::None,
            Option::Some(e2) => match e2.add_const(quot_lift_name(), quot_lift_const()) {
                Option::None => Option::None,
                Option::Some(e3) => match e3.add_const(quot_ind_name(), quot_ind_const()) {
                    Option::None => Option::None,
                    Option::Some(e4) => Option::Some(e4.add_defeq(quot_lift_defeq())),
                },
            },
        },
    }
}

/// Inserts a sequence of `VConstVal` constants into `env` (failing on duplicate name).
pub open(pub) ghost fn add_const_vals(env: VEnv, cvs: Seq<VConstVal>) -> Option<VEnv> {
    cvs.fold(Option::Some(env), |acc, cv| match acc {
        Option::None => Option::None,
        Option::Some(e) => e.add_const(cv.name, cv.to_constant()),
    })
}

/// Inserts a single inductive type (type former, ctors, recursor, and iota equations).
pub open(pub) ghost fn add_induct_type(env: VEnv, uvars: Nat, it: VInductiveType) -> Option<VEnv> {
    match env.add_const(it.ind.name, it.ind.to_constant()) {
        Option::None => Option::None,
        Option::Some(e1) => match add_const_vals(e1, it.ctors) {
            Option::None => Option::None,
            Option::Some(e2) => match e2.add_const(it.rec_val.name, it.rec_val.to_constant()) {
                Option::None => Option::None,
                Option::Some(e3) => Option::Some(it.rec_rules.fold(e3, |e, r| e.add_defeq(r.to_defeq(uvars)))),
            },
        },
    }
}

/// Inserts a mutual inductive declaration block into `env`.
pub open(pub) ghost fn add_induct(env: VEnv, decl: VInductDecl) -> Option<VEnv> {
    decl.types.fold(Option::Some(env), |acc, it| match acc {
        Option::None => Option::None,
        Option::Some(e) => add_induct_type(e, decl.uvars, it),
    })
}

// ---- Environment & strict-axiom laws (3 laws) -------------------------------------------------------

#[simp]
pub law env_le_refl(env: VEnv)
    ensures env.le(env)
    by crush([VEnv::le, Set::subset_refl]);

pub law env_le_trans(e1: VEnv, e2: VEnv, e3: VEnv)
    requires e1.le(e2) && e2.le(e3)
    ensures e1.le(e3)
    by crush([VEnv::le, Set::subset_trans]);

/// 1-segment spoofed `"Quot.sound"` (`Str(Anon, b"Quot.sound")`) is strictly rejected.
pub law allowed_axiom_rejects_flat_spoof()
    ensures !AllowedAxiomName(VName::Str(VName::Anon, bytes_flat_quot_sound()))
    by crush([
        AllowedAxiomName, propext_name, quot_sound_name,
        bytes_propext, bytes_quot, bytes_sound, bytes_flat_quot_sound,
    ]);
