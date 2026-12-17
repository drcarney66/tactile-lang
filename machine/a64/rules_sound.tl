//! Kernel-verified A64 instruction-selection and algebraic rewrite rule soundness theorems
//! (`machine/a64/rules_sound.tl`).
//!
//! Binds every machine-checked theorem in `machine/lean/Rules.lean` (`{propext, Quot.sound}`
//! only, 0 `sorry`, `numNested == 0`) 1-to-1 via `#[kernel("Machine...")]` (`machine/lock.toml` `[theorems] rules`).
//!
//! 100% ghost-only: zero executable items.

use crate::a64::rules::{
    a64_rule_library, a64_sym_env, clz_rec, eval_a64_adds_trap, eval_a64_subs_trap, k_clz_nat,
    k_crc32_nat, k_crc32c_nat, k_rbit_nat, rule_add_comm, rule_add_zero, rule_addr_off_sel,
    rule_addr_scaled_sel, rule_addr_zero_fold, rule_adds32_sel, rule_adds64_sel, rule_and_comm,
    rule_and_self, rule_bic32_sel, rule_bic64_sel, rule_eon64_sel, rule_lshr_zero, rule_madd32_sel,
    rule_madd64_sel, rule_msub32_sel, rule_msub64_sel, rule_mul_comm, rule_mul_one,
    rule_mul_pow2_is_shl, rule_mul_zero, rule_or_comm, rule_orn64_sel, rule_sel_clz32,
    rule_sel_clz64, rule_sel_crc32, rule_sel_crc32c, rule_sel_rbit32, rule_sel_rbit64,
    rule_shl_zero, rule_sub_self, rule_sub_zero, rule_subs32_sel, rule_subs64_sel,
    rule_udiv_pow2_is_lshr, rule_urem_pow2_is_and, rule_xor_comm, rule_xor_self,
};
use lang::ghost_num::Nat;
use pcb::corelang::trace::CoreTrace;
use pcb::corelang::val::{Bin, Sg, W};
use pcb::dialect::Step;
use pcb::sim::corr_core::eval_chk_bin;
use pcb::sim::rule::{Rule, rule_valid};

// ---- Extension-Op Value Bounds (`Rules.lean`) -------------------------------------------------------

/// `clz_rec(v, bit) <= bit` (`Machine.clzRec_le`).
#[kernel("Machine.clzRec_le")]
pub law clz_rec_le(v: Nat, bit: Nat)
    ensures clz_rec(v, bit) <= bit;

/// `clz_rec(0, bit) == bit` (`Machine.clzRec_zero`).
#[kernel("Machine.clzRec_zero")]
pub law clz_rec_zero(bit: Nat)
    ensures clz_rec(0, bit) == bit;

/// `k_clz_nat(w, x) <= w.bits()` (`Machine.k_clz_le_bits`).
#[kernel("Machine.k_clz_le_bits")]
pub law k_clz_le_bits(w: W, x: Nat)
    ensures k_clz_nat(w, x) <= w.bits();

/// `k_clz_nat(w, 0) == w.bits()` (`Machine.k_clz_zero`).
#[kernel("Machine.k_clz_zero")]
pub law k_clz_zero(w: W)
    ensures k_clz_nat(w, 0) == w.bits();

/// `k_rbit_nat(w, x) < w.modulus()` (`Machine.k_rbit_lt_modulus`).
#[kernel("Machine.k_rbit_lt_modulus")]
pub law k_rbit_lt_modulus(w: W, x: Nat)
    ensures k_rbit_nat(w, x) < w.modulus();

/// `k_crc32_nat(w, crc, data) < W::W32.modulus()` (`Machine.k_crc32_lt_u32`).
#[kernel("Machine.k_crc32_lt_u32")]
pub law k_crc32_lt_u32(w: W, crc: Nat, data: Nat)
    ensures k_crc32_nat(w, crc, data) < W::W32.modulus();

/// `k_crc32c_nat(w, crc, data) < W::W32.modulus()` (`Machine.k_crc32c_lt_u32`).
#[kernel("Machine.k_crc32c_lt_u32")]
pub law k_crc32c_lt_u32(w: W, crc: Nat, data: Nat)
    ensures k_crc32c_nat(w, crc, data) < W::W32.modulus();

// ---- Arithmetic Selection & Algebraic Rules (`Rules.lean`) ------------------------------------------

/// Validity of `rule_add_comm(w)` (`Machine.rule_add_comm_valid`).
#[kernel("Machine.rule_add_comm_valid")]
pub law rule_add_comm_valid(w: W)
    ensures rule_valid(&a64_sym_env(), &rule_add_comm(w));

/// Validity of `rule_mul_comm(w)` (`Machine.rule_mul_comm_valid`).
#[kernel("Machine.rule_mul_comm_valid")]
pub law rule_mul_comm_valid(w: W)
    ensures rule_valid(&a64_sym_env(), &rule_mul_comm(w));

/// Validity of `rule_sub_self(w)` (`Machine.rule_sub_self_valid`).
#[kernel("Machine.rule_sub_self_valid")]
pub law rule_sub_self_valid(w: W)
    ensures rule_valid(&a64_sym_env(), &rule_sub_self(w));

/// Validity of `rule_mul_zero(w)` (`Machine.rule_mul_zero_valid`).
#[kernel("Machine.rule_mul_zero_valid")]
pub law rule_mul_zero_valid(w: W)
    ensures rule_valid(&a64_sym_env(), &rule_mul_zero(w));

/// Validity of `rule_add_zero(w)` (`Machine.rule_add_zero_valid`).
#[kernel("Machine.rule_add_zero_valid")]
pub law rule_add_zero_valid(w: W)
    ensures rule_valid(&a64_sym_env(), &rule_add_zero(w));

/// Validity of `rule_sub_zero(w)` (`Machine.rule_sub_zero_valid`).
#[kernel("Machine.rule_sub_zero_valid")]
pub law rule_sub_zero_valid(w: W)
    ensures rule_valid(&a64_sym_env(), &rule_sub_zero(w));

/// Validity of `rule_mul_one(w)` (`Machine.rule_mul_one_valid`).
#[kernel("Machine.rule_mul_one_valid")]
pub law rule_mul_one_valid(w: W)
    ensures rule_valid(&a64_sym_env(), &rule_mul_one(w));

/// Validity of `rule_mul_pow2_is_shl(w, k)` for `k < w.bits()` (`Machine.rule_mul_pow2_is_shl_valid`).
#[kernel("Machine.rule_mul_pow2_is_shl_valid")]
pub law rule_mul_pow2_is_shl_valid(w: W, k: Nat)
    requires k < w.bits()
    ensures rule_valid(&a64_sym_env(), &rule_mul_pow2_is_shl(w, k));

/// Validity of 64-bit `madd` fusion rule (`Machine.rule_madd64_sel_valid`).
#[kernel("Machine.rule_madd64_sel_valid")]
pub law rule_madd64_sel_valid()
    ensures rule_valid(&a64_sym_env(), &rule_madd64_sel());

/// Validity of 64-bit `msub` fusion rule (`Machine.rule_msub64_sel_valid`).
#[kernel("Machine.rule_msub64_sel_valid")]
pub law rule_msub64_sel_valid()
    ensures rule_valid(&a64_sym_env(), &rule_msub64_sel());

/// Validity of 32-bit `madd` fusion rule (`Machine.rule_madd32_sel_valid`).
#[kernel("Machine.rule_madd32_sel_valid")]
pub law rule_madd32_sel_valid()
    ensures rule_valid(&a64_sym_env(), &rule_madd32_sel());

/// Validity of 32-bit `msub` fusion rule (`Machine.rule_msub32_sel_valid`).
#[kernel("Machine.rule_msub32_sel_valid")]
pub law rule_msub32_sel_valid()
    ensures rule_valid(&a64_sym_env(), &rule_msub32_sel());

// ---- Bitwise & Shift Rules (`Rules.lean`) -----------------------------------------------------------

/// Validity of `rule_and_comm(w)` (`Machine.rule_and_comm_valid`).
#[kernel("Machine.rule_and_comm_valid")]
pub law rule_and_comm_valid(w: W)
    ensures rule_valid(&a64_sym_env(), &rule_and_comm(w));

/// Validity of `rule_or_comm(w)` (`Machine.rule_or_comm_valid`).
#[kernel("Machine.rule_or_comm_valid")]
pub law rule_or_comm_valid(w: W)
    ensures rule_valid(&a64_sym_env(), &rule_or_comm(w));

/// Validity of `rule_xor_comm(w)` (`Machine.rule_xor_comm_valid`).
#[kernel("Machine.rule_xor_comm_valid")]
pub law rule_xor_comm_valid(w: W)
    ensures rule_valid(&a64_sym_env(), &rule_xor_comm(w));

/// Validity of `rule_xor_self(w)` (`Machine.rule_xor_self_valid`).
#[kernel("Machine.rule_xor_self_valid")]
pub law rule_xor_self_valid(w: W)
    ensures rule_valid(&a64_sym_env(), &rule_xor_self(w));

/// Validity of `rule_and_self(w)` (`Machine.rule_and_self_valid`).
#[kernel("Machine.rule_and_self_valid")]
pub law rule_and_self_valid(w: W)
    ensures rule_valid(&a64_sym_env(), &rule_and_self(w));

/// Validity of 64-bit `bic` selection rule (`Machine.rule_bic64_sel_valid`).
#[kernel("Machine.rule_bic64_sel_valid")]
pub law rule_bic64_sel_valid()
    ensures rule_valid(&a64_sym_env(), &rule_bic64_sel());

/// Validity of 64-bit `orn` selection rule (`Machine.rule_orn64_sel_valid`).
#[kernel("Machine.rule_orn64_sel_valid")]
pub law rule_orn64_sel_valid()
    ensures rule_valid(&a64_sym_env(), &rule_orn64_sel());

/// Validity of 64-bit `eon` selection rule (`Machine.rule_eon64_sel_valid`).
#[kernel("Machine.rule_eon64_sel_valid")]
pub law rule_eon64_sel_valid()
    ensures rule_valid(&a64_sym_env(), &rule_eon64_sel());

/// Validity of 32-bit `bic` selection rule (`Machine.rule_bic32_sel_valid`).
#[kernel("Machine.rule_bic32_sel_valid")]
pub law rule_bic32_sel_valid()
    ensures rule_valid(&a64_sym_env(), &rule_bic32_sel());

/// Validity of `rule_shl_zero(w)` (`Machine.rule_shl_zero_valid`).
#[kernel("Machine.rule_shl_zero_valid")]
pub law rule_shl_zero_valid(w: W)
    ensures rule_valid(&a64_sym_env(), &rule_shl_zero(w));

/// Validity of `rule_lshr_zero(w)` (`Machine.rule_lshr_zero_valid`).
#[kernel("Machine.rule_lshr_zero_valid")]
pub law rule_lshr_zero_valid(w: W)
    ensures rule_valid(&a64_sym_env(), &rule_lshr_zero(w));

/// Validity of `rule_udiv_pow2_is_lshr(w, k)` (`Machine.rule_udiv_pow2_is_lshr_valid`).
#[kernel("Machine.rule_udiv_pow2_is_lshr_valid")]
pub law rule_udiv_pow2_is_lshr_valid(w: W, k: Nat)
    requires k < w.bits()
    ensures rule_valid(&a64_sym_env(), &rule_udiv_pow2_is_lshr(w, k));

/// Validity of `rule_urem_pow2_is_and(w, k)` (`Machine.rule_urem_pow2_is_and_valid`).
#[kernel("Machine.rule_urem_pow2_is_and_valid")]
pub law rule_urem_pow2_is_and_valid(w: W, k: Nat)
    requires k < w.bits()
    ensures rule_valid(&a64_sym_env(), &rule_urem_pow2_is_and(w, k));

// ---- Checked `adds`/`subs` + `b.cond` Trap Equivalence & Addressing Rules (`Rules.lean`) ------------

/// **Checked Unsigned `adds` + `b.cs` Soundness (`Machine.a64_adds_u_bcs_sound`):**
/// A64 `adds` + `b.cs trap_stub` agrees identically with Core `eval_chk_bin(Bin::Add, Sg::U, w)`.
#[kernel("Machine.a64_adds_u_bcs_sound")]
pub law a64_adds_u_bcs_sound(w: W, x: Nat, y: Nat, s: CoreTrace)
    ensures eval_a64_adds_trap(Sg::U, w, x, y, s)
        == eval_chk_bin(Bin::Add, Sg::U, w, x, y, Step::Stuck, s);

/// **Checked Signed `adds` + `b.vs` Soundness (`Machine.a64_adds_s_bvs_sound`):**
/// A64 `adds` + `b.vs trap_stub` agrees identically with Core `eval_chk_bin(Bin::Add, Sg::S, w)`.
#[kernel("Machine.a64_adds_s_bvs_sound")]
pub law a64_adds_s_bvs_sound(w: W, x: Nat, y: Nat, s: CoreTrace)
    ensures eval_a64_adds_trap(Sg::S, w, x, y, s)
        == eval_chk_bin(Bin::Add, Sg::S, w, x, y, Step::Stuck, s);

/// **Checked Unsigned `subs` + `b.cc` Soundness (`Machine.a64_subs_u_bcc_sound`):**
/// A64 `subs` + `b.cc trap_stub` agrees identically with Core `eval_chk_bin(Bin::Sub, Sg::U, w)`.
#[kernel("Machine.a64_subs_u_bcc_sound")]
pub law a64_subs_u_bcc_sound(w: W, x: Nat, y: Nat, s: CoreTrace)
    ensures eval_a64_subs_trap(Sg::U, w, x, y, s)
        == eval_chk_bin(Bin::Sub, Sg::U, w, x, y, Step::Stuck, s);

/// **Checked Signed `subs` + `b.vs` Soundness (`Machine.a64_subs_s_bvs_sound`):**
/// A64 `subs` + `b.vs trap_stub` agrees identically with Core `eval_chk_bin(Bin::Sub, Sg::S, w)`.
#[kernel("Machine.a64_subs_s_bvs_sound")]
pub law a64_subs_s_bvs_sound(w: W, x: Nat, y: Nat, s: CoreTrace)
    ensures eval_a64_subs_trap(Sg::S, w, x, y, s)
        == eval_chk_bin(Bin::Sub, Sg::S, w, x, y, Step::Stuck, s);

/// Validity of 64-bit `adds` value selection (`Machine.rule_adds64_sel_valid`).
#[kernel("Machine.rule_adds64_sel_valid")]
pub law rule_adds64_sel_valid()
    ensures rule_valid(&a64_sym_env(), &rule_adds64_sel());

/// Validity of 64-bit `subs` value selection (`Machine.rule_subs64_sel_valid`).
#[kernel("Machine.rule_subs64_sel_valid")]
pub law rule_subs64_sel_valid()
    ensures rule_valid(&a64_sym_env(), &rule_subs64_sel());

/// Validity of 32-bit `adds` value selection (`Machine.rule_adds32_sel_valid`).
#[kernel("Machine.rule_adds32_sel_valid")]
pub law rule_adds32_sel_valid()
    ensures rule_valid(&a64_sym_env(), &rule_adds32_sel());

/// Validity of 32-bit `subs` value selection (`Machine.rule_subs32_sel_valid`).
#[kernel("Machine.rule_subs32_sel_valid")]
pub law rule_subs32_sel_valid()
    ensures rule_valid(&a64_sym_env(), &rule_subs32_sel());

/// Validity of `[base, #off]` addressing selection (`Machine.rule_addr_off_sel_valid`).
#[kernel("Machine.rule_addr_off_sel_valid")]
pub law rule_addr_off_sel_valid()
    ensures rule_valid(&a64_sym_env(), &rule_addr_off_sel());

/// Validity of `[base, idx, lsl #scale]` addressing selection (`Machine.rule_addr_scaled_sel_valid`).
#[kernel("Machine.rule_addr_scaled_sel_valid")]
pub law rule_addr_scaled_sel_valid()
    ensures rule_valid(&a64_sym_env(), &rule_addr_scaled_sel());

/// Validity of zero-offset addressing fold (`Machine.rule_addr_zero_fold_valid`).
#[kernel("Machine.rule_addr_zero_fold_valid")]
pub law rule_addr_zero_fold_valid()
    ensures rule_valid(&a64_sym_env(), &rule_addr_zero_fold());

// ---- `#[ext_op]` Selection Rules & Full Library Soundness (`Rules.lean`) ----------------------------

/// Validity of 64-bit `clz` selection rule (`Machine.rule_sel_clz64_valid`).
#[kernel("Machine.rule_sel_clz64_valid")]
pub law rule_sel_clz64_valid()
    ensures rule_valid(&a64_sym_env(), &rule_sel_clz64());

/// Validity of 32-bit `clz` selection rule (`Machine.rule_sel_clz32_valid`).
#[kernel("Machine.rule_sel_clz32_valid")]
pub law rule_sel_clz32_valid()
    ensures rule_valid(&a64_sym_env(), &rule_sel_clz32());

/// Validity of 64-bit `rbit` selection rule (`Machine.rule_sel_rbit64_valid`).
#[kernel("Machine.rule_sel_rbit64_valid")]
pub law rule_sel_rbit64_valid()
    ensures rule_valid(&a64_sym_env(), &rule_sel_rbit64());

/// Validity of 32-bit `rbit` selection rule (`Machine.rule_sel_rbit32_valid`).
#[kernel("Machine.rule_sel_rbit32_valid")]
pub law rule_sel_rbit32_valid()
    ensures rule_valid(&a64_sym_env(), &rule_sel_rbit32());

/// Validity of IEEE 802.3 `crc32{b,h,w,x}` selection rule (`Machine.rule_sel_crc32_valid`).
#[kernel("Machine.rule_sel_crc32_valid")]
pub law rule_sel_crc32_valid(w: W)
    ensures rule_valid(&a64_sym_env(), &rule_sel_crc32(w));

/// Validity of Castagnoli `crc32c{b,h,w,x}` selection rule (`Machine.rule_sel_crc32c_valid`).
#[kernel("Machine.rule_sel_crc32c_valid")]
pub law rule_sel_crc32c_valid(w: W)
    ensures rule_valid(&a64_sym_env(), &rule_sel_crc32c(w));

/// **Bundled A64 Rule Library Soundness (`Machine.a64RuleLibrary_all_valid`):**
/// Every rule in `a64_rule_library()` is machine-checked `rule_valid(&a64_sym_env(), &r)`.
#[kernel("Machine.a64RuleLibrary_all_valid")]
pub law a64_rule_library_all_valid(r: Rule)
    requires exists i: Nat {
        i < a64_rule_library().len() && a64_rule_library().index_at(i) == r
    }
    ensures rule_valid(&a64_sym_env(), &r);
