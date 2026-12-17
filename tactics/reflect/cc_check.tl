//! Reflective congruence closure (`Cc`) checker and soundness proof (`tactics/reflect/cc_check.tl`).
//!
//! Implements `door::api::Reflect` for `Cc<T>`:
//! - Reified term DAG (`CcProblem`) and proof-producing congruence-closure DAG (`CcCert`) derive
//!   `Quote` and store every indexed table (`nodes`, `hyps`, `steps`) in `ir::dialect::Radix`
//!   (literal 16-way `pcb::radix::Radix` trees under the kernel data rules, zero linear `List` lookup).
//! - Single-source total `open(pub) ghost fn check` verifies proof steps in a single bottom-up pass
//!   `0..=c.root`, caching each verified step's derived endpoint pair `(u32, u32)` in a 16-way
//!   `pcb::radix::Radix<(u32, u32)>` so shared subproofs never duplicate work.
//! - Supports reflexivity, hypothesis lookup, symmetry, transitivity, and congruence for unary,
//!   binary, and ternary function symbols (`App1`, `App2`, `App3`) over any carrier type `T`.

use derive::copy::derive;
use door::api::{Quote, Reflect};
use ir::dialect::Radix;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, usize};
use lang::option::Option;
use pcb::radix::{
    Radix as GhostRadix, radix_bounded_tier_empty, radix_bounded_tier_put, radix_get_empty,
    radix_get_put_ne, radix_get_put_self, radix_le_pow_tier_for, radix_tier_for,
};
use std::alloc::alloc::Alloc;
use std::clone::Clone;
use tactics_api::attrs::simp;

// ---- Reified Congruence-Closure Problem & Proof DAG (`#[derive(Quote)]`) ---------------------

/// One term node in a congruence-closure DAG (`CcProblem.nodes`).
///
/// Argument indices are strictly smaller than the parent node's index (`x < i`), guaranteeing
/// structural termination of `cc_eval`.
#[derive(Copy, Clone, Eq, Quote)]
pub enum CcNode {
    /// Opaque atom value `env.atoms[a]` (defaulting to `env.default_val` if absent).
    Atom(u32),
    /// Unary uninterpreted function application `env.ops1[fn_id](eval(x))` (`x < i`).
    App1(u32, u32),
    /// Binary uninterpreted function application `env.ops2[fn_id](eval(x), eval(y))` (`x < i && y < i`).
    App2(u32, u32, u32),
    /// Ternary uninterpreted function application `env.ops3[fn_id](eval(x), eval(y), eval(z))`.
    App3(u32, u32, u32, u32),
}

/// One equality pair `eval(lhs) == eval(rhs)` referenced as a hypothesis or goal target.
#[derive(Copy, Clone, Eq, Quote)]
pub struct CcEq {
    /// Left-hand term node index in `CcProblem.nodes`.
    pub lhs: u32,
    /// Right-hand term node index in `CcProblem.nodes`.
    pub rhs: u32,
}

/// Reified congruence-closure problem (`hyps ==> (goal_lhs == goal_rhs)`).
///
/// Both `nodes` and `hyps` use `ir::dialect::Radix`, quoting directly to 16-way `pcb::radix::Radix`
/// literals under the kernel data rules.
#[derive(Clone, Eq, Quote)]
pub struct CcProblem {
    /// Topological term DAG (`children < parent`), quoted as a 16-way `Radix` literal.
    pub nodes: Radix<CcNode>,
    /// Indexed table of equality hypotheses `lhs == rhs`, quoted as a 16-way `Radix` literal.
    pub hyps: Radix<CcEq>,
    /// Number of active hypothesis entries in `hyps` (`0 .. hyp_count`).
    pub hyp_count: u32,
    /// Left-hand target term node index.
    pub goal_lhs: u32,
    /// Right-hand target term node index.
    pub goal_rhs: u32,
}

impl Drop for CcProblem {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CcProblem { nodes, hyps, hyp_count: _, goal_lhs: _, goal_rhs: _ } = self;
        let _ = (nodes, hyps);
    }
}

/// One step in a topological congruence-closure proof DAG (`CcCert.steps`).
///
/// Earlier-step references `s`, `s1`, `s2`, `sx`, `sy`, `sz` must be strictly smaller than the
/// current step's index `k`, so verification runs in one linear bottom-up pass with DAG sharing.
#[derive(Copy, Clone, Eq, Quote)]
pub enum CcStep {
    /// Reflexivity: derives `(x, x)`.
    Refl(u32),
    /// Hypothesis lookup at `h < hyp_count`: derives `(hyps[h].lhs, hyps[h].rhs)`.
    Hyp(u32),
    /// Symmetry on earlier step `s < k` proving `(a, b)`: derives `(b, a)`.
    Sym(u32),
    /// Transitivity on earlier steps `s1 < k` (`(a, b)`) and `s2 < k` (`(b, c)`): derives `(a, c)`.
    Trans(u32, u32),
    /// Unary congruence for `n1 = App1(f, x1)` and `n2 = App1(f, x2)` given `sx < k` proving `(x1, x2)`.
    Cong1(u32, u32, u32),
    /// Binary congruence for `n1 = App2(f, x1, y1)` and `n2 = App2(f, x2, y2)` given `sx, sy < k`.
    Cong2(u32, u32, u32, u32),
    /// Ternary congruence for `n1 = App3(f, x1, y1, z1)` and `n2 = App3(f, x2, y2, z2)` given `sx, sy, sz < k`.
    Cong3(u32, u32, u32, u32, u32),
}

/// Proof-producing congruence-closure certificate.
#[derive(Clone, Eq, Quote)]
pub struct CcCert {
    /// Topological proof-step DAG (`refs < step_idx`), quoted as a 16-way `Radix` literal.
    pub steps: Radix<CcStep>,
    /// Index of the final proof step deriving `(d.goal_lhs, d.goal_rhs)`.
    pub root: u32,
}

impl Drop for CcCert {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CcCert { steps, root: _ } = self;
        let _ = steps;
    }
}

// ---- Ghost Interpretation Environment (`CcEnv<T>`) & Semantics (`open(pub)`) ------------------------

/// Ghost atom and uninterpreted-function environment for `Cc<T>` over carrier type `T`.
///
/// All symbol maps live in 16-way `pcb::radix::Radix` trees (zero linear list lookup).
pub ghost struct CcEnv<T> {
    /// Fallback value returned for out-of-range atoms or unknown function symbols.
    pub default_val: T,
    /// Map from atom index `a` to carrier value `T`.
    pub atoms: GhostRadix<T>,
    /// Map from unary function symbol ID to pure ghost function `T -> T`.
    pub ops1: GhostRadix<ghost fn(T) -> T>,
    /// Map from binary function symbol ID to pure ghost function `(T, T) -> T`.
    pub ops2: GhostRadix<ghost fn(T, T) -> T>,
    /// Map from ternary function symbol ID to pure ghost function `(T, T, T) -> T`.
    pub ops3: GhostRadix<ghost fn(T, T, T) -> T>,
}

/// Reads term node `i` from `p.nodes` via O(log_16 N) radix lookup.
pub open(pub) ghost fn cc_node_at(p: &CcProblem, i: u32) -> Option<CcNode> {
    match p.nodes.get(i as usize) {
        Option::Some(n) => Option::Some(*n),
        Option::None => Option::None,
    }
}

/// Reads hypothesis equality `h` from `p.hyps` via O(log_16 N) radix lookup.
pub open(pub) ghost fn cc_hyp_at(p: &CcProblem, h: u32) -> Option<CcEq> {
    if h < p.hyp_count {
        match p.hyps.get(h as usize) {
            Option::Some(eq) => Option::Some(*eq),
            Option::None => Option::None,
        }
    } else {
        Option::None
    }
}

/// Reads proof step `k` from `c.steps` via O(log_16 N) radix lookup.
pub open(pub) ghost fn cc_step_at(c: &CcCert, k: u32) -> Option<CcStep> {
    match c.steps.get(k as usize) {
        Option::Some(st) => Option::Some(*st),
        Option::None => Option::None,
    }
}

/// Evaluates term node `i` of `p` in environment `env`, yielding a value of carrier type `T`.
pub open(pub) ghost fn cc_eval<T>(p: &CcProblem, i: u32, env: &CcEnv<T>) -> T
    decreases i
{
    match cc_node_at(p, i) {
        Option::Some(CcNode::Atom(a)) => match env.atoms.get(a as Nat) {
            Option::Some(v) => v,
            Option::None => env.default_val,
        },
        Option::Some(CcNode::App1(fn_id, x)) if x < i => match env.ops1.get(fn_id as Nat) {
            Option::Some(f) => f(cc_eval(p, x, env)),
            Option::None => env.default_val,
        },
        Option::Some(CcNode::App2(fn_id, x, y)) if x < i && y < i => {
            match env.ops2.get(fn_id as Nat) {
                Option::Some(f) => f(cc_eval(p, x, env), cc_eval(p, y, env)),
                Option::None => env.default_val,
            }
        }
        Option::Some(CcNode::App3(fn_id, x, y, z)) if x < i && y < i && z < i => {
            match env.ops3.get(fn_id as Nat) {
                Option::Some(f) => {
                    f(cc_eval(p, x, env), cc_eval(p, y, env), cc_eval(p, z, env))
                }
                Option::None => env.default_val,
            }
        }
        _ => env.default_val,
    }
}

/// Propositional conjunction of all active equality hypotheses `0 .. p.hyp_count` in `p`.
pub open(pub) ghost fn cc_hyps_hold<T>(p: &CcProblem, env: &CcEnv<T>) -> Prop {
    forall h: u32 {
        match cc_hyp_at(p, h) {
            Option::Some(eq) => cc_eval(p, eq.lhs, env) == cc_eval(p, eq.rhs, env),
            Option::None => true,
        }
    }
}

// ---- Single-Source Bottom-Up Proof DAG Checker (`open(pub)`) ---------------------------------

/// Checks one congruence-closure proof step at index `k` against already-verified table `derived`,
/// returning `Option::Some((lhs, rhs))` on success.
pub open(pub) ghost fn cc_verify_step(
    d: &CcProblem,
    step: CcStep,
    k: u32,
    derived: GhostRadix<(u32, u32)>,
) -> Option<(u32, u32)> {
    match step {
        CcStep::Refl(x) => Option::Some((x, x)),
        CcStep::Hyp(h) => match cc_hyp_at(d, h) {
            Option::Some(eq) => Option::Some((eq.lhs, eq.rhs)),
            Option::None => Option::None,
        },
        CcStep::Sym(s) if s < k => match derived.get(s as Nat) {
            Option::Some((a, b)) => Option::Some((b, a)),
            Option::None => Option::None,
        },
        CcStep::Trans(s1, s2) if s1 < k && s2 < k => {
            match (derived.get(s1 as Nat), derived.get(s2 as Nat)) {
                (Option::Some((a, b1)), Option::Some((b2, c))) => {
                    if b1 == b2 { Option::Some((a, c)) } else { Option::None }
                }
                _ => Option::None,
            }
        }
        CcStep::Cong1(n1, n2, sx) if sx < k => {
            match (cc_node_at(d, n1), cc_node_at(d, n2), derived.get(sx as Nat)) {
                (
                    Option::Some(CcNode::App1(f1, x1)),
                    Option::Some(CcNode::App1(f2, x2)),
                    Option::Some((px1, px2)),
                ) => {
                    if f1 == f2 && x1 < n1 && x2 < n2 && px1 == x1 && px2 == x2 {
                        Option::Some((n1, n2))
                    } else {
                        Option::None
                    }
                }
                _ => Option::None,
            }
        }
        CcStep::Cong2(n1, n2, sx, sy) if sx < k && sy < k => {
            match (
                cc_node_at(d, n1),
                cc_node_at(d, n2),
                derived.get(sx as Nat),
                derived.get(sy as Nat),
            ) {
                (
                    Option::Some(CcNode::App2(f1, x1, y1)),
                    Option::Some(CcNode::App2(f2, x2, y2)),
                    Option::Some((px1, px2)),
                    Option::Some((py1, py2)),
                ) => {
                    if f1 == f2
                        && x1 < n1
                        && y1 < n1
                        && x2 < n2
                        && y2 < n2
                        && px1 == x1
                        && px2 == x2
                        && py1 == y1
                        && py2 == y2
                    {
                        Option::Some((n1, n2))
                    } else {
                        Option::None
                    }
                }
                _ => Option::None,
            }
        }
        CcStep::Cong3(n1, n2, sx, sy, sz) if sx < k && sy < k && sz < k => {
            match (
                cc_node_at(d, n1),
                cc_node_at(d, n2),
                derived.get(sx as Nat),
                derived.get(sy as Nat),
                derived.get(sz as Nat),
            ) {
                (
                    Option::Some(CcNode::App3(f1, x1, y1, z1)),
                    Option::Some(CcNode::App3(f2, x2, y2, z2)),
                    Option::Some((px1, px2)),
                    Option::Some((py1, py2)),
                    Option::Some((pz1, pz2)),
                ) => {
                    if f1 == f2
                        && x1 < n1
                        && y1 < n1
                        && z1 < n1
                        && x2 < n2
                        && y2 < n2
                        && z2 < n2
                        && px1 == x1
                        && px2 == x2
                        && py1 == y1
                        && py2 == y2
                        && pz1 == z1
                        && pz2 == z2
                    {
                        Option::Some((n1, n2))
                    } else {
                        Option::None
                    }
                }
                _ => Option::None,
            }
        }
        _ => Option::None,
    }
}

/// Evaluates proof steps `0 ..= k` bottom-up, inserting each verified `(lhs, rhs)` pair into
/// the 16-way `GhostRadix<(u32, u32)>` table at fixed height `tier`.
pub open(pub) ghost fn cc_run_upto(
    d: &CcProblem,
    c: &CcCert,
    tier: Nat,
    k: u32,
) -> Option<GhostRadix<(u32, u32)>>
    decreases k
{
    let prev_opt = if k == 0u32 {
        Option::Some(GhostRadix::Empty)
    } else {
        cc_run_upto(d, c, tier, k - 1u32)
    };
    match prev_opt {
        Option::None => Option::None,
        Option::Some(derived) => match cc_step_at(c, k) {
            Option::None => Option::None,
            Option::Some(step) => match cc_verify_step(d, step, k, derived) {
                Option::None => Option::None,
                Option::Some(pair) => Option::Some(derived.put(tier, k as Nat, pair)),
            },
        },
    }
}

// ---- Soundness Invariant & Proof (Module-Private Ghost Specs & Laws) --------------------------------

/// Invariant asserting that every derived entry `(a, b)` in `derived` holds under `env`.
ghost fn derived_sound<T>(d: CcProblem, env: CcEnv<T>, derived: GhostRadix<(u32, u32)>) -> Prop {
    forall idx: Nat, a: u32, b: u32 {
        derived.get(idx) == Option::Some((a, b)) ==> cc_eval(&d, a, &env) == cc_eval(&d, b, &env)
    }
}

law cc_verify_step_sound<T>(
    d: CcProblem,
    env: CcEnv<T>,
    step: CcStep,
    k: u32,
    derived: GhostRadix<(u32, u32)>,
    a: u32,
    b: u32,
)
    requires cc_hyps_hold(&d, &env)
        && derived_sound(d, env, derived)
        && cc_verify_step(&d, step, k, derived) == Option::Some((a, b))
    ensures cc_eval(&d, a, &env) == cc_eval(&d, b, &env)
{
    match step {
        CcStep::Refl(_) => by crush([cc_verify_step]),
        CcStep::Hyp(_) => by crush([cc_verify_step, cc_hyps_hold]),
        CcStep::Sym(_) => by crush([cc_verify_step, derived_sound]),
        CcStep::Trans(_, _) => by crush([cc_verify_step, derived_sound]),
        CcStep::Cong1(_, _, _) => by crush([cc_verify_step, derived_sound, cc_eval]),
        CcStep::Cong2(_, _, _, _) => by crush([cc_verify_step, derived_sound, cc_eval]),
        CcStep::Cong3(_, _, _, _, _) => by crush([cc_verify_step, derived_sound, cc_eval]),
    }
}

law cc_run_upto_sound<T>(
    d: CcProblem,
    c: CcCert,
    env: CcEnv<T>,
    tier: Nat,
    k: u32,
    derived: GhostRadix<(u32, u32)>,
)
    requires cc_hyps_hold(&d, &env)
        && (k as Nat) < (16 as Nat).pow(tier)
        && cc_run_upto(&d, &c, tier, k) == Option::Some(derived)
    ensures GhostRadix::bounded_tier(tier, derived) && derived_sound(d, env, derived)
    decreases k
{
    if k == 0u32 {
        radix_bounded_tier_empty::<(u32, u32)>(tier);
        assert empty_ok: derived_sound(d, env, GhostRadix::Empty)
            by crush([derived_sound, radix_get_empty]);
        let Option::Some(step) = cc_step_at(&c, 0u32) else {
            by crush([cc_run_upto])
        };
        let Option::Some((a, b)) = cc_verify_step(&d, step, 0u32, GhostRadix::Empty) else {
            by crush([cc_run_upto])
        };
        cc_verify_step_sound(d, env, step, 0u32, GhostRadix::Empty, a, b);
        radix_bounded_tier_put(tier, GhostRadix::Empty, 0, (a, b));
        assert all_ok: derived_sound(d, env, GhostRadix::Empty.put(tier, 0, (a, b))) by {
            forall idx: Nat, pa: u32, pb: u32 {
                if idx == 0 {
                    radix_get_put_self(tier, GhostRadix::Empty, 0, (a, b));
                    by crush([GhostRadix::put])
                } else {
                    radix_get_put_ne(tier, GhostRadix::Empty, 0, idx, (a, b));
                    by crush([GhostRadix::put, empty_ok, derived_sound])
                }
            }
        };
        by crush([cc_run_upto, all_ok])
    } else {
        let Option::Some(prev_derived) = cc_run_upto(&d, &c, tier, k - 1u32) else {
            by crush([cc_run_upto])
        };
        cc_run_upto_sound(d, c, env, tier, k - 1u32, prev_derived);
        let Option::Some(step) = cc_step_at(&c, k) else {
            by crush([cc_run_upto])
        };
        let Option::Some((a, b)) = cc_verify_step(&d, step, k, prev_derived) else {
            by crush([cc_run_upto])
        };
        cc_verify_step_sound(d, env, step, k, prev_derived, a, b);
        radix_bounded_tier_put(tier, prev_derived, k as Nat, (a, b));
        assert all_ok: derived_sound(d, env, prev_derived.put(tier, k as Nat, (a, b))) by {
            forall idx: Nat, pa: u32, pb: u32 {
                if idx == (k as Nat) {
                    radix_get_put_self(tier, prev_derived, k as Nat, (a, b));
                    by crush([GhostRadix::put])
                } else {
                    radix_get_put_ne(tier, prev_derived, k as Nat, idx, (a, b));
                    by crush([GhostRadix::put, derived_sound])
                }
            }
        };
        by crush([cc_run_upto, all_ok])
    }
}

// ---- `Cc<T>` Implementation of `door::api::Reflect` -------------------------------------------------

/// Reflective congruence closure decision procedure over carrier type `T` (`by cc`).
pub struct Cc<T>;

law cc_sound_under_hyps<T>(d: CcProblem, c: CcCert, env: CcEnv<T>)
    requires ok: Cc::<T>::check(&d, &c)
    requires hyps: cc_hyps_hold(&d, &env)
    ensures cc_eval(&d, d.goal_lhs, &env) == cc_eval(&d, d.goal_rhs, &env)
{
    let tier = radix_tier_for((c.root as Nat) + 1);
    radix_le_pow_tier_for((c.root as Nat) + 1);
    let Option::Some(derived) = cc_run_upto(&d, &c, tier, c.root) else {
        by crush([ok, Cc::<T>::check])
    };
    cc_run_upto_sound(d, c, env, tier, c.root, derived);
    by crush([ok, hyps, Cc::<T>::check, derived_sound])
}

impl<T> Reflect for Cc<T> {
    type Data = CcProblem;
    type Cert = CcCert;
    ghost type Env = CcEnv<T>;

    /// Under any atom and uninterpreted-function environment `env`, the equality hypotheses imply
    /// `cc_eval(d, d.goal_lhs, env) == cc_eval(d, d.goal_rhs, env)`.
    open(pub) ghost fn denote(d: &CcProblem, env: &CcEnv<T>) -> Prop {
        cc_hyps_hold(d, env) ==> (cc_eval(d, d.goal_lhs, env) == cc_eval(d, d.goal_rhs, env))
    }

    /// Total proof-DAG checker: verifies steps `0..=c.root` in one bottom-up pass into a
    /// 16-way `Radix` and confirms that step `c.root` derives `(d.goal_lhs, d.goal_rhs)`.
    open(pub) ghost fn check(d: &CcProblem, c: &CcCert) -> bool {
        let tier = radix_tier_for((c.root as Nat) + 1);
        match cc_run_upto(d, c, tier, c.root) {
            Option::Some(derived) => match derived.get(c.root as Nat) {
                Option::Some((lhs, rhs)) => lhs == d.goal_lhs && rhs == d.goal_rhs,
                Option::None => false,
            },
            Option::None => false,
        }
    }

    law sound(d, c, env) {
        by crush([ok, Cc::<T>::denote, cc_sound_under_hyps::<T>])
    }
}

/// Reflexivity step `CcStep::Refl(x)` always verifies to `Option::Some((x, x))`.
#[simp]
pub law cc_verify_refl(d: CcProblem, x: u32, k: u32, derived: GhostRadix<(u32, u32)>)
    ensures cc_verify_step(&d, CcStep::Refl(x), k, derived) == Option::Some((x, x))
    by simp([cc_verify_step]);
