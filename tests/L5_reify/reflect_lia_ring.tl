//! L5_reify: user-defined single-source `door::api::Reflect` decision procedure plus built-in
//! reflective `lia` (including machine-word normalization) and `ring` (including additive
//! symbolic exponents) goals.

#![oracle(pass)]
#![run(0)]

use derive::copy::derive;
use door::api::{Goal, Prover, Quote, Reflect, TacFail, TacResult, TermId, reflect};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::{Int, Nat, Prop};
use lang::int::{u8, u32, u64};
use lang::option::Option;
use lang::result::Result;
use std::clone::Clone;

// ---- User-Defined `Reflect` Decision Procedure ------------------------------------------------------

/// Reified linear parity problem: `coeff_a * x + coeff_b * y` is even for every `(x, y)`.
#[derive(Copy, Clone, Eq, Quote)]
pub struct ParityProb {
    pub coeff_a: u32,
    pub coeff_b: u32,
}

/// Witness certificate supplying exact halves `(half_a, half_b)` of `(coeff_a, coeff_b)`.
#[derive(Copy, Clone, Eq, Quote)]
pub struct ParityCert {
    pub half_a: u32,
    pub half_b: u32,
}

/// Ghost interpretation environment mapping the two opaque integer variables `x` and `y`.
pub ghost struct ParityEnv {
    pub x: Int,
    pub y: Int,
}

/// Marker type implementing `door::api::Reflect` for linear even-combination goals.
pub struct ParityReflect;

impl Reflect for ParityReflect {
    type Data = ParityProb;
    type Cert = ParityCert;
    ghost type Env = ParityEnv;

    /// Propositional meaning: `coeff_a * x + coeff_b * y` equals `2 * k` for some integer `k`.
    open(pub) ghost fn denote(d: &ParityProb, env: &ParityEnv) -> Prop {
        ((d.coeff_a as Int) * env.x + (d.coeff_b as Int) * env.y) % 2 == 0
    }

    /// Single-source total kernel-evaluated checker (zero exec twin).
    open(pub) ghost fn check(d: &ParityProb, c: &ParityCert) -> bool {
        (c.half_a as Nat) * 2 == (d.coeff_a as Nat)
            && (c.half_b as Nat) * 2 == (d.coeff_b as Nat)
    }

    /// Soundness proof: whenever `check(d, c)` returns `true`, `denote(d, env)` holds.
    law sound(d, c, env) {
        assert ha: (d.coeff_a as Int) == 2 * (c.half_a as Int)
            by crush([ParityReflect::check, ok]);
        assert hb: (d.coeff_b as Int) == 2 * (c.half_b as Int)
            by crush([ParityReflect::check, ok]);
        assert factored: (d.coeff_a as Int) * env.x + (d.coeff_b as Int) * env.y
            == 2 * ((c.half_a as Int) * env.x + (c.half_b as Int) * env.y)
            by ring;
        by crush([ParityReflect::denote, factored])
    }
}

/// Userland `#[tactic]` closing a parity goal via `door::reflect::close::<ParityReflect>` with
/// an explicitly constructed `ParityEnv` kernel `TermId` (verifying arbitrary userland `R::Env`).
#[tactic]
pub fn parity_even_tac(g: &Goal) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    let prob = ParityProb { coeff_a: 6u32, coeff_b: 14u32 };
    let cert = ParityCert { half_a: 3u32, half_b: 7u32 };
    match reflect::eval_check::<ParityReflect>(&prob, &cert) {
        Option::Some(true) => {}
        Option::Some(false) => {
            return Result::Err(TacFail::ReflectCheckFailed {
                checker: reflect::check_decl_hash::<ParityReflect>(),
            });
        }
        Option::None => return Result::Err(TacFail::Budget),
    }
    let hyps = g.hyps();
    if hyps.len() < 2usize {
        return Result::Err(TacFail::Shape("parity_even_tac expects two Int parameters"));
    }
    let env_atoms: [TermId; 2] = [hyps[0usize].ty(), hyps[1usize].ty()];
    let env_term = reflect::build_radix_env(env_atoms.as_slice());
    reflect::close::<ParityReflect>(g, &prob, &cert, env_term, &[], &[])
}

/// Direct reflective invocation of `ParityReflect::sound` on a concrete certificate.
pub law parity_reflect_instance(x: Int, y: Int)
    ensures (6 * x + 14 * y) % 2 == 0
{
    let prob = ParityProb { coeff_a: 6u32, coeff_b: 14u32 };
    let cert = ParityCert { half_a: 3u32, half_b: 7u32 };
    let env = ParityEnv { x, y };
    assert chk: ParityReflect::check(&prob, &cert) by eval([ParityReflect::check]);
    ParityReflect::sound(prob, cert, env);
    by simp([ParityReflect::denote])
}

/// Userland `#[tactic]` reflective goal closed end-to-end via `door::reflect::close::<ParityReflect>`.
pub law parity_reflect_via_tactic(x: Int, y: Int)
    ensures (6 * x + 14 * y) % 2 == 0
    by parity_even_tac;

// ---- Reflective `lia` Goals (Exact `Int` & Machine-Word Normalization) ------------------------------

/// Exact `Int` Farkas inequality closed directly by reflective `by lia`.
pub law lia_exact_triangle(a: Int, b: Int, c: Int)
    requires a <= b && b <= c && c <= a + 10
    ensures 2 * b <= a + c + 10
    by lia;

/// machine-word comparison normalization in `lia`: fixed-width `u64` bounds and linear half-step
/// bounds discharge midpoint ordering and `u64::MAX` overflow without manual casts.
pub law lia_u64_midpoint_bounds(lo: u64, hi: u64, half: u64)
    requires lo <= hi
    requires 2 * (half as Int) <= (hi as Int) - (lo as Int)
    ensures (lo as Int) <= (lo as Int) + (half as Int)
        && (lo as Int) + (half as Int) <= (hi as Int)
        && (lo as Int) + (half as Int) <= (u64::MAX as Int)
    by lia;

// ---- Reflective `ring` Goals (`Int`, `Nat`, and Additive Symbolic Exponents) ------------------------

/// Commutative `Int` ring difference-of-squares identity closed by reflective `by ring`.
pub law ring_int_diff_squares(a: Int, b: Int)
    ensures (a + b) * (a - b) == a * a - b * b
    by ring;

/// Commutative `Nat` semiring binomial square identity closed by reflective `by ring`.
pub law ring_nat_binomial_sq(x: Nat, y: Nat)
    ensures (x + y).pow(2) == x * x + 2 * x * y + y * y
    by ring;

/// additive symbolic exponent normalization for bignum limb-radix polynomials (`by ring`).
pub law ring_limb_radix_shift(b: Nat, m: Nat, n: Nat, hi: Nat, lo: Nat)
    ensures b.pow(m + n + 1) * hi + b.pow(m + n) * lo == b.pow(m) * b.pow(n) * (b * hi + lo)
    by ring;

/// Executable sanity check verifying midpoint and difference-of-squares on concrete `u64` values.
pub fn main() -> u8 {
    let lo: u64 = 100u64;
    let hi: u64 = 250u64;
    let mid: u64 = lo + (hi - lo) / 2u64;

    let a: u64 = 19u64;
    let b: u64 = 7u64;
    let lhs: u64 = (a + b) * (a - b);
    let rhs: u64 = a * a - b * b;

    if mid == 175u64 && lhs == rhs {
        0u8
    } else {
        1u8
    }
}

pub law main_returns_run()
    ensures main() == 0u8
    by eval([main::body]);
