//! L3_proof Stage 2 negative oracle: `--check` refuses unfolding closed or module-only `open`
//! definitions outside their `open(..)` scope (`error[closed-body-unfold]`; `compiler/front/hir.tl` `FrontDiagCode::ClosedBodyUnfold`).
#![oracle(check_err("closed-body-unfold"))]

use lang::ghost_num::Nat;
use lang::int::u64;

/// Child module exporting functions with strictly narrower `open` scopes than their visibility.
mod secret {
    use lang::ghost_num::Nat;
    use lang::int::u64;

    /// Opaque by default (`OpenScope::Closed`): callers outside may see only its contract.
    pub fn closed_double(x: u64) -> (r: u64)
        requires x <= 1000u64
        ensures r >= x
    {
        x + x
    }

    /// Module-open (`OpenScope::Module`): body is visible inside `mod secret`, opaque outside.
    pub open fn mod_only_inc(x: u64) -> (r: u64)
        requires x < u64::MAX
        ensures r > x
    {
        x + 1u64
    }

    /// Ghost function without `open(crate)` or `open(pub)`: open to `mod secret` by default,
    /// opaque to outer modules.
    pub ghost fn mod_only_spec(x: Nat) -> (r: Nat)
        ensures r >= x
    {
        x + 1
    }

    /// Valid inside `mod secret`: `mod_only_inc` and `mod_only_spec` are both open here.
    law inside_module_ok(x: u64)
        requires x < u64::MAX
        ensures mod_only_inc(x) == x + 1 && mod_only_spec(x as Nat) == (x as Nat) + 1
        by crush([mod_only_inc, mod_only_spec]);
}

/// Refused with `error[closed-body-unfold]`: `secret::closed_double` is closed (opaque) here,
/// and the hint omits `secret::closed_double::body`.
pub law bad_unfold_closed(x: u64)
    requires x <= 1000u64
    ensures secret::closed_double(x) == x + x
    by crush([secret::closed_double]);

/// Refused with `error[closed-body-unfold]`: `secret::mod_only_inc` is `open` only inside
/// `mod secret`, not `open(crate)` or `open(pub)`.
pub law bad_unfold_mod_open(x: u64)
    requires x < u64::MAX
    ensures secret::mod_only_inc(x) == x + 1
    by crush([secret::mod_only_inc]);

/// Refused with `error[closed-body-unfold]`: `secret::mod_only_spec` is module-open by default
/// and lacks `open(crate)` / `open(pub)`.
pub law bad_unfold_ghost_default(x: Nat)
    ensures secret::mod_only_spec(x) == x + 1
    by crush([secret::mod_only_spec]);
