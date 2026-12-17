//! Userland reflective linear-bound tactic `bound` (`examples/bound_tactic/bound.tl`).
//!
//! Demonstrates:
//! - Declaring a deterministic userland `#[tactic] pub fn` over `door::Prover` (no `World` or
//!   `Diag`, executed in an OS-sandboxed tactic worker under deterministic `Steps`);
//! - Reifying linear arithmetic goals (`tactics::lia::reify_lia_goal`), synthesizing Farkas
//!   certificates (`tactics::farkas::solve_farkas`), pre-checking via `door::reflect::eval_check::<Lia>`,
//!   and closing the goal via `door::reflect::close::<Lia>`;
//! - Exposing a parameterized variant `bound_with_pivots(g: &Goal, max_pivots: u32)` showing
//!   comptime-typed tactic arguments.

use door::{Goal, Prover, TacFail, TacResult, reflect};
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use std::effect::Steps;
use tactics::farkas::{FarkasConfig, solve_farkas};
use tactics::lia::{lia_with_config, reify_lia_goal};
use tactics::reflect::lia_check::Lia;

/// Closes a linear integer arithmetic bound goal by reflective Farkas certification.
///
/// Reifies `g` into `Lia::Data` (`LiaProblem`), searches for a non-negative `FarkasCert`, pre-checks
/// `Lia::check` through `KernelView::eval_bool` (`door::reflect::eval_check::<Lia>`), and closes
/// `g` via `door::reflect::close::<Lia>`.
#[tactic]
pub fn bound(g: &Goal) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    bound_with_pivots(g, 1024u32)
}

/// Parameterized reflective linear-bound tactic capping dual-Simplex pivots at `max_pivots`.
#[tactic]
pub fn bound_with_pivots(g: &Goal, max_pivots: u32) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    let mut cfg = FarkasConfig::default_lia();
    if max_pivots > 0u32 && max_pivots < cfg.max_pivots {
        cfg.max_pivots = max_pivots;
    }

    let lin = reify_lia_goal(g)?;
    if lin.word_bridges.len() > 0usize {
        return lia_with_config(g, &cfg);
    }

    let Option::Some(cert) = solve_farkas(&lin.prob, &cfg)? else {
        return Result::Err(TacFail::NoCertificate);
    };

    match reflect::eval_check::<Lia>(&lin.prob, &cert) {
        Option::Some(true) => {}
        Option::Some(false) => {
            return Result::Err(TacFail::ReflectCheckFailed {
                checker: reflect::check_decl_hash::<Lia>(),
            });
        }
        Option::None => return Result::Err(TacFail::Budget),
    }

    let env_term = reflect::build_radix_env(lin.atoms.as_slice());
    reflect::close::<Lia>(
        g,
        &lin.prob,
        &cert,
        env_term,
        &[],
        lin.hyps.as_slice(),
    )
}
