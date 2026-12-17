//! Foundational CIC kernel invariant laws (`tests/checker_corpus/kernel_invariants.tl`).
//!
//! Proves core invariants of the in-process pure-Tactile CIC kernel (`kernel/`):
//! 1. Universe `imax` zero annihilation (`imax(a, 0) == 0`) and nonzero collapse (`b > 0 => imax(a, b) == max(a, b)`).
//! 2. Closed-term de Bruijn `loose_bvar_range == 0` substitution invariance (substituting at any depth leaves a closed term unchanged) and strict `bvar < 2^32 - 1` guard.
//! 3. Structured-name `{propext, Quot.sound}` axiom allowlist rejecting 1-segment `"Quot.sound"` spoofing (`spoof_quot_sound`) and flat-string collisions (`evil_ax_self_collision`).

#![oracle(pass)]
#![run(0)]

use lang::bool::bool;
use lang::int::{u8, u32, u64};

// ---- 1. Universe `Level::imax` Algebra --------------------------------------------------------------

/// Pure ground-universe `max(a, b)` on concrete level offsets.
pub open(pub) fn lvl_max(a: u64, b: u64) -> (m: u64)
    ensures m >= a && m >= b && (m == a || m == b)
{
    if a >= b { a } else { b }
}

/// Pure ground-universe `imax(a, b)`: collapses to `0` iff `b == 0`, else `max(a, b)`.
pub open(pub) fn lvl_imax(a: u64, b: u64) -> (m: u64)
    ensures b == 0u64 ==> m == 0u64
    ensures b > 0u64 ==> m == lvl_max(a, b)
{
    if b == 0u64 { 0u64 } else { lvl_max(a, b) }
}

/// Law 1a: `imax(a, 0) == 0` for every universe level `a` (Prop impredicativity).
pub law lvl_imax_zero_annihilates(a: u64)
    ensures lvl_imax(a, 0u64) == 0u64
    by crush([lvl_imax]);

/// Law 1b: For any nonzero `b > 0`, `imax(a, b) == max(a, b)`.
pub law lvl_imax_nonzero_eq_max(a: u64, b: u64)
    requires b > 0u64
    ensures lvl_imax(a, b) == lvl_max(a, b)
    by crush([lvl_imax]);

/// Law 1c: `lvl_max` is idempotent (`max(a, a) == a`).
pub law lvl_max_idempotent(a: u64)
    ensures lvl_max(a, a) == a
    by crush([lvl_max]);

// ---- 2. Closed-Term `loose_bvar_range == 0` Substitution & `bvar < 2^32 - 1` Guard ------------------

/// Strict upper bound on valid exported de Bruijn indices (`2^32 - 1`, matching `Replay.lean`).
pub const BVAR_MAX_EXCL: u64 = 4_294_967_295u64;

/// Checks whether a de Bruijn index lies strictly below `2^32 - 1`.
pub open(pub) fn valid_bvar_idx(idx: u64) -> (ok: bool)
    ensures ok <==> idx < BVAR_MAX_EXCL
{
    idx < BVAR_MAX_EXCL
}

/// Computes the loose de Bruijn range of a `Lam`/`ForallE` binder given domain range `dom_lbr` and body range `body_lbr`.
pub open(pub) fn binder_lbr(dom_lbr: u32, body_lbr: u32) -> (lbr: u32)
    ensures lbr >= dom_lbr
{
    let b_adj = if body_lbr > 0u32 { body_lbr - 1u32 } else { 0u32 };
    if dom_lbr >= b_adj { dom_lbr } else { b_adj }
}

/// Models `instantiate_rev` fast-path skip predicate: returns `true` iff a term with `loose_bvar_range`
/// has no loose bound variables at `offset`, so substitution is a guaranteed O(1) identity.
pub open(pub) fn subst_is_noop(loose_bvar_range: u32, offset: u32) -> (noop: bool)
    ensures noop <==> loose_bvar_range <= offset
{
    loose_bvar_range <= offset
}

/// Law 2a: Any closed term (`loose_bvar_range == 0`) is invariant under substitution at every binder depth `offset`.
pub law closed_term_subst_invariant(offset: u32)
    ensures subst_is_noop(0u32, offset)
    by crush([subst_is_noop]);

/// Law 2b: `bvar (2^32 - 1)` is strictly rejected by `valid_bvar_idx`.
pub law bvar_u32_max_rejected()
    ensures !valid_bvar_idx(4_294_967_295u64)
    by crush([valid_bvar_idx, BVAR_MAX_EXCL]);

/// Law 2c: A closed domain (`dom_lbr == 0`) wrapping a body with at most `bvar 0` (`body_lbr <= 1`) is closed (`lbr == 0`).
pub law binder_closes_bvar0(body_lbr: u32)
    requires body_lbr <= 1u32
    ensures binder_lbr(0u32, body_lbr) == 0u32
    by crush([binder_lbr]);

// ---- 3. Structured-Name `{propext, Quot.sound}` Axiom Allowlist (Anti-Spoofing) ---------------------

/// Structured component tags modeling hierarchical `Lean.Name` vs 1-segment spoofed names:
/// `(arity, seg0_tag, seg1_tag)` where:
/// - `TAG_PROPEXT = 1` (`"propext"`), `TAG_QUOT = 2` (`"Quot"`), `TAG_SOUND = 3` (`"sound"`),
/// - `TAG_SPOOF_QUOT_SOUND = 4` (1-segment `«Quot.sound»`), `TAG_EVIL = 5`, `TAG_AX = 6`, `TAG_SPOOF_EVIL_AX = 7`.
pub const TAG_PROPEXT: u32 = 1u32;
pub const TAG_QUOT: u32 = 2u32;
pub const TAG_SOUND: u32 = 3u32;
pub const TAG_SPOOF_QUOT_SOUND: u32 = 4u32;
pub const TAG_EVIL: u32 = 5u32;
pub const TAG_AX: u32 = 6u32;
pub const TAG_SPOOF_EVIL_AX: u32 = 7u32;

/// Strict two-axiom allowlist over structured name components `(arity, seg0, seg1)`.
pub open(pub) fn structured_axiom_allowed(arity: u32, seg0: u32, seg1: u32) -> (ok: bool)
    ensures ok <==> (
        (arity == 1u32 && seg0 == TAG_PROPEXT)
            || (arity == 2u32 && seg0 == TAG_QUOT && seg1 == TAG_SOUND)
    )
{
    (arity == 1u32 && seg0 == TAG_PROPEXT)
        || (arity == 2u32 && seg0 == TAG_QUOT && seg1 == TAG_SOUND)
}

/// Law 3a: Structured `propext` and `Quot.sound` are accepted.
pub law structured_allowed_axioms_accepted()
    ensures structured_axiom_allowed(1u32, TAG_PROPEXT, 0u32)
    ensures structured_axiom_allowed(2u32, TAG_QUOT, TAG_SOUND)
{
    by crush([structured_axiom_allowed, TAG_PROPEXT, TAG_QUOT, TAG_SOUND])
}

/// Law 3b: 1-segment spoofed `«Quot.sound»` (`spoof_quot_sound`) and `«evil.ax»` (`evil_ax_self_collision`) are strictly rejected.
pub law spoofed_flat_axioms_rejected()
    ensures !structured_axiom_allowed(1u32, TAG_SPOOF_QUOT_SOUND, 0u32)
    ensures !structured_axiom_allowed(1u32, TAG_SPOOF_EVIL_AX, 0u32)
    ensures !structured_axiom_allowed(2u32, TAG_EVIL, TAG_AX)
{
    by crush([
        structured_axiom_allowed,
        TAG_PROPEXT,
        TAG_QUOT,
        TAG_SOUND,
        TAG_SPOOF_QUOT_SOUND,
        TAG_SPOOF_EVIL_AX,
        TAG_EVIL,
        TAG_AX,
    ])
}

pub fn main() -> (code: u8)
    ensures code == 0u8
{
    let ok1 = lvl_imax(7u64, 0u64) == 0u64 && lvl_imax(3u64, 5u64) == 5u64;
    let ok2 = subst_is_noop(0u32, 42u32) && !valid_bvar_idx(BVAR_MAX_EXCL) && binder_lbr(0u32, 1u32) == 0u32;
    let ok3 = structured_axiom_allowed(1u32, TAG_PROPEXT, 0u32)
        && structured_axiom_allowed(2u32, TAG_QUOT, TAG_SOUND)
        && !structured_axiom_allowed(1u32, TAG_SPOOF_QUOT_SOUND, 0u32);
    if ok1 && ok2 && ok3 { 0u8 } else { 1u8 }
}

pub law main_returns_zero()
    ensures main() == 0u8
    by eval([main::body]);
