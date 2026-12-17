//! Read-set & name-keyed rule cache invalidation (`tests/store/read_set_invalidation.tl`).
//!
//! Verifies:
//! - A cached `DeclReceipt` hits under `kernel::receipts::verify_read_set_hit` when every logged
//!   `ReadSetEntry` (`ConstType`, `ConstValue`, `InductiveData`, including `ReadOutcome::Missing`)
//!   returns the identical outcome AND every `FiredRule` matches its pinned `well_known_entry`.
//! - Changing a constant in a receipt's logged read set forces a `ReadSetMiss::EntryChanged` miss.
//! - Adding a constant that was previously observed as `ReadOutcome::Missing` forces a
//!   `ReadSetMiss::EntryChanged` miss.
//! - Modifying or spoofing a fired name-keyed `Nat` operation (`Nat.add`, `Nat.shiftRight`) against
//!   the pinned `def_hash` forces a `ReadSetMiss::FiredRuleChanged` miss, blocking the
//!   `Nat.add 2 3 = 6` vs `Nat.mul 2 3 = 6` statement-aliasing soundness hole.
//! - Structured constant names (`["Nat", "add"]` vs `["Nat", "mul"]`) remain strictly distinct in
//!   `StructuredName::canonical_digest()`.

#![oracle(pass)]
#![run(0)]

use export::prelude::StructuredName;
use kernel::receipts::{
    DeclReceipt, FiredRule, LookupKind, ReadOutcome, ReadSetEntry, ReadSetMiss, ReceiptDeclKind,
    check_fired_rule_pin, verify_read_set_hit,
};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::int::{u8, u64, usize};
use lang::result::Result;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::tools::blake3::{Digest, hash as blake3_hash};
use tcb::spec::prims::{
    WellKnown, d256, digest256_eq, digest256_is_nonzero, well_known_entry,
};

// ---- Helpers Constructing Realistic `DeclReceipt`s ----------------------------------------

/// Builds a pinned `FiredRule` for `WellKnown::NatAdd` matching the exact `def_hash`.
pub fn pinned_nat_add_rule() -> (r: FiredRule) with Alloc
    ensures digest256_eq(&r.pinned_def_hash, &well_known_entry(&WellKnown::NatAdd).def_hash)
{
    let entry = well_known_entry(&WellKnown::NatAdd);
    FiredRule {
        rule_name: StructuredName::from_str2("Nat", "add"),
        well_known: WellKnown::NatAdd,
        pinned_def_hash: entry.def_hash,
    }
}

/// Builds a tampered `FiredRule` for `WellKnown::NatShiftRight` with 1 bit flipped in `def_hash`,
/// simulating a redefined accelerated `Nat` op (`Nat.shiftRight := fun a b => a`).
pub fn tampered_nat_shr_rule() -> (r: FiredRule) with Alloc
    ensures !digest256_eq(&r.pinned_def_hash, &well_known_entry(&WellKnown::NatShiftRight).def_hash)
{
    let entry = well_known_entry(&WellKnown::NatShiftRight);
    let bad_hash = d256(
        entry.def_hash.w0 ^ 1u64,
        entry.def_hash.w1,
        entry.def_hash.w2,
        entry.def_hash.w3,
    );
    FiredRule {
        rule_name: StructuredName::from_str2("Nat", "shiftRight"),
        well_known: WellKnown::NatShiftRight,
        pinned_def_hash: bad_hash,
    }
}

/// Constructs a `DeclReceipt` recording three read-set entries (`ConstType`, `ConstValue`,
/// and a `ReadOutcome::Missing` lookup) plus one fired name-keyed `Nat.add` rule.
pub fn build_sample_decl_receipt(
    h_type: Digest,
    h_value: Digest,
    rule: FiredRule,
) -> (d: DeclReceipt) with Alloc
    ensures d.read_set.len() == 3usize && d.fired_rules.len() == 1usize
{
    let mut read_set = Vec::<ReadSetEntry>::with_capacity(3usize);
    read_set.push(ReadSetEntry {
        const_name: StructuredName::from_str2("Demo", "helper"),
        kind: LookupKind::ConstType,
        outcome: ReadOutcome::Found(h_type),
    });
    read_set.push(ReadSetEntry {
        const_name: StructuredName::from_str2("Demo", "open_def"),
        kind: LookupKind::ConstValue,
        outcome: ReadOutcome::Found(h_value),
    });
    read_set.push(ReadSetEntry {
        const_name: StructuredName::from_str2("Demo", "absent_override"),
        kind: LookupKind::ConstType,
        outcome: ReadOutcome::Missing,
    });

    let mut fired_rules = Vec::<FiredRule>::with_capacity(1usize);
    fired_rules.push(rule);

    DeclReceipt {
        name: StructuredName::from_str2("Demo", "thm_sum"),
        kind: ReceiptDeclKind::Thm,
        checker_key: blake3_hash(b"key:Demo.thm_sum"),
        axioms: Vec::<StructuredName>::new(),
        read_set,
        fired_rules,
        enter_steps: 42u64,
    }
}

// ---- Main Entry Point Exercising All Four Cases -------------------------------------------

/// Runs four verification cases over `verify_read_set_hit`:
/// 1. Clean environment -> `Result::Ok(())`;
/// 2. Mutated `ConstValue` in read set -> `Result::Err(ReadSetMiss::EntryChanged { entry_index: 1 })`;
/// 3. Previously `Missing` constant now `Found` -> `Result::Err(ReadSetMiss::EntryChanged { entry_index: 2 })`;
/// 4. Tampered accelerated `Nat.shiftRight` `FiredRule` -> `Result::Err(ReadSetMiss::FiredRuleChanged { rule_index: 0 })`.
pub fn main() -> u8 with Alloc {
    let h_type = blake3_hash(b"type:Demo.helper");
    let h_val_v1 = blake3_hash(b"val:Demo.open_def:v1");
    let h_val_v2 = blake3_hash(b"val:Demo.open_def:v2");
    let h_new_const = blake3_hash(b"type:Demo.absent_override:added");

    let name_helper = StructuredName::from_str2("Demo", "helper");
    let name_open = StructuredName::from_str2("Demo", "open_def");
    let name_absent = StructuredName::from_str2("Demo", "absent_override");

    let decl_clean = build_sample_decl_receipt(h_type, h_val_v1, pinned_nat_add_rule());

    // Case 1: Identical environment -> cache HIT.
    let probe_clean = |n: &StructuredName, k: LookupKind| -> ReadOutcome {
        if n.eq(&name_helper) && k == LookupKind::ConstType {
            ReadOutcome::Found(h_type)
        } else if n.eq(&name_open) && k == LookupKind::ConstValue {
            ReadOutcome::Found(h_val_v1)
        } else {
            ReadOutcome::Missing
        }
    };
    match verify_read_set_hit(&decl_clean, &probe_clean) {
        Result::Ok(()) => {}
        Result::Err(_) => return 1u8,
    }

    // Case 2: Logged `ConstValue` changed -> MUST MISS at `entry_index == 1`.
    let probe_val_changed = |n: &StructuredName, k: LookupKind| -> ReadOutcome {
        if n.eq(&name_helper) && k == LookupKind::ConstType {
            ReadOutcome::Found(h_type)
        } else if n.eq(&name_open) && k == LookupKind::ConstValue {
            ReadOutcome::Found(h_val_v2)
        } else {
            ReadOutcome::Missing
        }
    };
    match verify_read_set_hit(&decl_clean, &probe_val_changed) {
        Result::Err(ReadSetMiss::EntryChanged { entry_index }) => {
            if entry_index != 1usize {
                return 2u8;
            }
        }
        _ => return 3u8,
    }

    // Case 3: Previously `ReadOutcome::Missing` constant added -> MUST MISS at `entry_index == 2`.
    let probe_missing_added = |n: &StructuredName, k: LookupKind| -> ReadOutcome {
        if n.eq(&name_helper) && k == LookupKind::ConstType {
            ReadOutcome::Found(h_type)
        } else if n.eq(&name_open) && k == LookupKind::ConstValue {
            ReadOutcome::Found(h_val_v1)
        } else if n.eq(&name_absent) && k == LookupKind::ConstType {
            ReadOutcome::Found(h_new_const)
        } else {
            ReadOutcome::Missing
        }
    };
    match verify_read_set_hit(&decl_clean, &probe_missing_added) {
        Result::Err(ReadSetMiss::EntryChanged { entry_index }) => {
            if entry_index != 2usize {
                return 4u8;
            }
        }
        _ => return 5u8,
    }

    // Case 4: Fired name-keyed `Nat` op hash mismatch -> MUST MISS with `FiredRuleChanged`.
    let decl_bad_nat = build_sample_decl_receipt(h_type, h_val_v1, tampered_nat_shr_rule());
    match verify_read_set_hit(&decl_bad_nat, &probe_clean) {
        Result::Err(ReadSetMiss::FiredRuleChanged { rule_index }) => {
            if rule_index != 0usize {
                return 6u8;
            }
        }
        _ => return 7u8,
    }

    // Case 5: Structured names `Nat.add` and `Nat.mul` never collide in Merkle keys.
    let nat_add = StructuredName::from_str2("Nat", "add");
    let nat_mul = StructuredName::from_str2("Nat", "mul");
    if nat_add.canonical_digest().eq(&nat_mul.canonical_digest()) {
        return 8u8;
    }

    0u8
}

// ---- Formal Invalidation Laws -----------------------------------------------------------------------

/// A `FiredRule` carrying an all-zero `pinned_def_hash` is always rejected by
/// `check_fired_rule_pin`'s public postcondition (`ok ==> digest256_is_nonzero(&rule.pinned_def_hash)`).
pub law zero_hash_rejected_by_pin(rule_name: StructuredName, wk: WellKnown)
    ensures !check_fired_rule_pin(&FiredRule {
        rule_name,
        well_known: wk,
        pinned_def_hash: d256(0u64, 0u64, 0u64, 0u64),
    })
    by crush([
        check_fired_rule_pin::ensures(&FiredRule {
            rule_name,
            well_known: wk,
            pinned_def_hash: d256(0u64, 0u64, 0u64, 0u64),
        }),
        digest256_is_nonzero,
        d256,
    ]);

/// Flipping bit 0 of any `well_known_entry` definition hash always breaks `digest256_eq`.
pub law bitflip_breaks_def_hash_pin(wk: WellKnown)
    ensures {
        let e = well_known_entry(&wk).def_hash;
        !digest256_eq(&d256(e.w0 ^ 1u64, e.w1, e.w2, e.w3), &e)
    }
    by crush([digest256_eq, d256]);

/// `ReadOutcome::Missing` and `ReadOutcome::Found(d)` are strictly unequal, so adding a constant
/// that was absent during checking always invalidates a cached receipt.
pub law missing_vs_found_always_misses(d: Digest)
    ensures ReadOutcome::Missing != ReadOutcome::Found(d)
    by crush([ReadOutcome::eq_spec]);

/// `main()` agrees with `#![run(0)]`.
pub law main_returns_run() with Alloc
    ensures main() == 0u8
    by eval([main::body, pinned_nat_add_rule::body, tampered_nat_shr_rule::body, build_sample_decl_receipt::body]);
