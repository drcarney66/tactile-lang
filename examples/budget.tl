//! Resumable or aborting `Budget` control effect and handler.
//!
//! Demonstrates:
//! - `ctl fn tick()` whose handler arm chooses per branch whether to decrement and `resume` or
//!   exit early with `Option::None`;
//! - `handle Option::Some(body()) invariant left <= n with { .. }` wrapping the normal return
//!   directly instead of a separate value arm;
//! - effect-polymorphic higher-order handler `with_budget<T, effect E, F: FnOnce() -> T with Budget + E>`.

use lang::fnops::FnOnce;
use lang::int::{u8, u64};
use lang::option::Option;

/// Cooperative budget control effect: the handler resumes while budget remains or exits cleanly.
pub effect Budget {
    /// Consumes one unit of budget; the handler arm either resumes or aborts to `Option::None`.
    ctl fn tick();
}

/// Runs `body` under a budget of `n` ticks, returning `Some(v)` on normal completion or `None`
/// if `body` exhausts the budget.
pub fn with_budget<T, effect E, F: FnOnce() -> T with Budget + E>(n: u64, body: F) -> Option<T> with E
    requires body.requires()
{
    let mut left: u64 = n;
    handle Option::Some(body())
        invariant left <= n
        with {
            Budget::tick() => if left == 0u64 { Option::None } else { left -= 1u64; resume },
        }
}

/// Sample cooperative workload that performs `Budget::tick()` once per step.
pub fn count_steps(steps: u64) -> (done: u64) with Budget
    ensures done == steps
{
    let mut i: u64 = 0u64;
    while i < steps
        invariant i <= steps
        decreases steps - i
    {
        Budget::tick();
        i += 1u64;
    }
    i
}

/// A pure closure never ticks, so `with_budget` always returns `Option::Some(v)`.
pub law with_budget_pure<T>(n: u64, v: T)
    ensures with_budget(n, || v) == Option::Some(v)
    by crush([with_budget::body]);

/// Completing 3 steps within a budget of 5 succeeds with `Option::Some(3u64)`.
pub law count_steps_within_budget()
    ensures with_budget(5u64, || count_steps(3u64)) == Option::Some(3u64)
    by eval([with_budget::body, count_steps::body]);

/// Requesting 5 steps with a budget of 2 exits cleanly with `Option::None`.
pub law count_steps_over_budget()
    ensures with_budget(2u64, || count_steps(5u64)) == Option::None
    by eval([with_budget::body, count_steps::body]);

/// Exercises both resuming and early-exiting paths of `with_budget`.
pub fn main() -> u8 {
    let ok = with_budget(5u64, || count_steps(3u64));
    let out = with_budget(2u64, || count_steps(5u64));
    match (ok, out) {
        (Some(3u64), None) => 0u8,
        _ => 1u8,
    }
}

/// Confirms `main` exits with `0u8`.
pub law main_ok()
    ensures main() == 0u8
    by eval([main::body, with_budget::body, count_steps::body]);
