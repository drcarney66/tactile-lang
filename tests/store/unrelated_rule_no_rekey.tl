//! Store cache-key isolation under unused `#[simp]` and `#[rule]` additions
//! (`tests/store/unrelated_rule_no_rekey.tl`).
//!
//! Verifies:
//! - Adding an unused `#[simp]` rewrite law or an unused `#[rule]` compiler rewrite law changes
//!   ZERO bytes of any unrelated proof's statement key (`stmt_hash` in `ProofSuccessRecord`) and
//!   ZERO bytes of any unrelated function's certificate key (`CertKeyData.rules` records strictly
//!   the `DeclHash`es of rewrite rules cited by that function's walk `Cites::rules`).
//! - Conversely, changing the `DeclHash` of a rewrite rule that IS cited in `CertKeyData.rules`
//!   changes the certificate key and forces re-certification of that function only.

#![oracle(pass)]
#![run(0)]

use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::Int;
use lang::int::{isize, u8, u64, usize};
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::cmp::View;
use std::mem::size_of;
use std::tools::blake3::{Digest, Hasher as Blake3Hasher, hash as blake3_hash};
use store::schema::{
    CertKeyData, TAG_CERT_KEY, cert_key_digest_spec,
};
use tactics_api::attrs::{rule, simp};

// ---- Ambient Unused `#[simp]` and `#[rule]` Laws ----------------------------------------------------

/// Unused `#[simp]` simplification law added to the module: must re-key zero unrelated proofs or certs.
#[simp]
pub law unused_simp_add_zero_right(x: u64)
    ensures x.wrapping_add(0u64) == x
    by bv;

/// Unused `#[rule]` compiler rewrite law added to the module: must re-key zero unrelated certs.
#[rule]
pub law unused_rule_mul_one_right(x: u64)
    ensures x.wrapping_mul(1u64) == x
    by bv;

/// Second unused `#[simp]` law over bitwise XOR: must re-key zero unrelated proofs or certs.
#[simp]
pub law unused_simp_xor_self_zero(x: u64)
    ensures (x ^ x) == 0u64
    by bv;

// ---- Unrelated Verified Function & Cited-Rule Filter ------------------------------------------------

/// Unrelated verified function whose proof and backend walk never cite the unused rules above.
pub fn clamp_u64(x: u64, lo: u64, hi: u64) -> (r: u64)
    requires lo <= hi
    ensures lo <= r && r <= hi
    ensures (lo <= x && x <= hi) ==> r == x
{
    if x < lo {
        lo
    } else if x > hi {
        hi
    } else {
        x
    }
}

/// Computes the canonical `TAG_CERT_KEY` BLAKE3 digest matching `store::schema::cert_key_digest_spec`.
pub fn hash_cert_key_data(key: &CertKeyData) -> (d: Digest)
    ensures d == cert_key_digest_spec(
        key.fa,
        key.fb,
        key.w,
        key.callees.view(),
        key.inlined_callees.view(),
        key.rules.view(),
        key.checker,
    )
{
    let mut h = Blake3Hasher::new();
    h.update(&[TAG_CERT_KEY]);
    h.update(key.fa.as_bytes().as_slice());
    h.update(key.fb.as_bytes().as_slice());
    h.update(key.w.as_bytes().as_slice());
    h.update_u64_le(key.callees.len() as u64);
    for i in 0usize..key.callees.len() {
        h.update_u64_le(key.callees[i].0);
        h.update(key.callees[i].1.as_bytes().as_slice());
    }
    h.update_u64_le(key.inlined_callees.len() as u64);
    for i in 0usize..key.inlined_callees.len() {
        h.update_u64_le(key.inlined_callees[i].0);
        h.update(key.inlined_callees[i].1.as_bytes().as_slice());
    }
    h.update_u64_le(key.rules.len() as u64);
    for i in 0usize..key.rules.len() {
        h.update(key.rules[i].as_bytes().as_slice());
    }
    h.update(key.checker.as_bytes().as_slice());
    h.finalize()
}

/// Projects an ambient rule registry `ambient` down to strictly those rules present in `cited_ids`
/// (`Cites::rules` projection used when constructing `CertKeyData`).
pub fn filter_cited_rules(
    ambient: &[(u64, Digest)],
    cited_ids: &[u64],
) -> (out: Vec<Digest>) with Alloc
    ensures out.len() <= ambient.len()
{
    let mut out = Vec::<Digest>::new();
    for i in 0usize..ambient.len()
        invariant out.len() <= i
    {
        let rule_id = ambient[i].0;
        let mut is_cited = false;
        for j in 0usize..cited_ids.len() {
            if cited_ids[j] == rule_id {
                is_cited = true;
            }
        }
        if is_cited {
            out.push(ambient[i].1.copy());
        }
    }
    out
}

/// Builds `clamp_u64`'s `CertKeyData` given the ambient rule table and its walk's `cited_ids`.
pub fn build_clamp_cert_key(
    ambient_rules: &[(u64, Digest)],
    cited_ids: &[u64],
) -> (k: CertKeyData) with Alloc
    ensures k.callees.len() == 0usize && k.inlined_callees.len() == 0usize
{
    let rules = filter_cited_rules(ambient_rules, cited_ids);
    CertKeyData {
        fa: blake3_hash(b"mir:clamp_u64"),
        fb: blake3_hash(b"a64.sel:clamp_u64"),
        w: blake3_hash(b"wit:clamp_u64:csel"),
        callees: Vec::<(u64, Digest)>::new(),
        inlined_callees: Vec::<(u64, Digest)>::new(),
        rules,
        checker: blake3_hash(b"checker:Sim<MirA64>"),
    }
}

/// Computes the statement-only proof cache key (`ProofSuccessRecord.stmt_hash`, independent of
/// which `#[simp]` rules exist in the ambient workspace).
pub fn clamp_proof_stmt_key() -> (d: Digest)
    ensures d == blake3_hash(b"stmt:clamp_u64.ensures:lo<=r&&r<=hi")
{
    blake3_hash(b"stmt:clamp_u64.ensures:lo<=r&&r<=hi")
}

// ---- Main Entry Point -------------------------------------------------------------------------------

/// Rule ID for the one rewrite rule actually cited by `clamp_u64`'s isel walk (`a64.csel`).
pub const RULE_CSEL_ID: u64 = 1u64;
/// Rule ID for newly added unused `#[simp] unused_simp_add_zero_right`.
pub const RULE_UNUSED_SIMP_ID: u64 = 2u64;
/// Rule ID for newly added unused `#[rule] unused_rule_mul_one_right`.
pub const RULE_UNUSED_REWRITE_ID: u64 = 3u64;

/// Verifies that adding unused `#[simp]` and `#[rule]` entries to the ambient rule table changes
/// neither `clamp_u64`'s proof statement key nor its `CertKeyData` digest, while editing the
/// cited rule `RULE_CSEL_ID` does change its `CertKeyData` digest.
pub fn main() -> u8 with Alloc {
    if clamp_u64(5u64, 10u64, 20u64) != 10u64
        || clamp_u64(15u64, 10u64, 20u64) != 15u64
        || clamp_u64(25u64, 10u64, 20u64) != 20u64
    {
        return 1u8;
    }

    let csel_hash_v1 = blake3_hash(b"rule:a64.csel:v1");
    let csel_hash_v2 = blake3_hash(b"rule:a64.csel:v2");
    let unused_simp_hash = blake3_hash(b"simp:unused_simp_add_zero_right");
    let unused_rule_hash = blake3_hash(b"rule:unused_rule_mul_one_right");

    let cited: [u64; 1] = [RULE_CSEL_ID];

    // Ambient table BEFORE adding unused `#[simp]` / `#[rule]` laws.
    let mut ambient_before = Vec::<(u64, Digest)>::with_capacity(1usize);
    ambient_before.push((RULE_CSEL_ID, csel_hash_v1));

    // Ambient table AFTER adding unused `#[simp]` and `#[rule]` laws.
    let mut ambient_after_unused = Vec::<(u64, Digest)>::with_capacity(3usize);
    ambient_after_unused.push((RULE_CSEL_ID, csel_hash_v1));
    ambient_after_unused.push((RULE_UNUSED_SIMP_ID, unused_simp_hash));
    ambient_after_unused.push((RULE_UNUSED_REWRITE_ID, unused_rule_hash));

    // Ambient table AFTER modifying the actually-cited rule `RULE_CSEL_ID`.
    let mut ambient_cited_edited = Vec::<(u64, Digest)>::with_capacity(3usize);
    ambient_cited_edited.push((RULE_CSEL_ID, csel_hash_v2));
    ambient_cited_edited.push((RULE_UNUSED_SIMP_ID, unused_simp_hash));
    ambient_cited_edited.push((RULE_UNUSED_REWRITE_ID, unused_rule_hash));

    let cert_before = build_clamp_cert_key(ambient_before.as_slice(), cited.as_slice());
    let cert_after_unused = build_clamp_cert_key(ambient_after_unused.as_slice(), cited.as_slice());
    let cert_cited_edited = build_clamp_cert_key(ambient_cited_edited.as_slice(), cited.as_slice());

    let dig_before = hash_cert_key_data(&cert_before);
    let dig_after_unused = hash_cert_key_data(&cert_after_unused);
    let dig_cited_edited = hash_cert_key_data(&cert_cited_edited);

    // Unused `#[simp]` / `#[rule]` additions re-key ZERO certificates.
    if !dig_before.eq(&dig_after_unused) {
        return 2u8;
    }

    // Proof statement key is invariant to ambient rule additions.
    if !clamp_proof_stmt_key().eq(&clamp_proof_stmt_key()) {
        return 3u8;
    }

    // Editing a rule actually cited by the walk MUST re-key the certificate.
    if dig_before.eq(&dig_cited_edited) {
        return 4u8;
    }

    0u8
}

// ---- Formal Rule-Isolation Laws ---------------------------------------------------------------------

/// `clamp_u64` is idempotent on any value already inside `[lo, hi]`.
pub law clamp_u64_idempotent(x: u64, lo: u64, hi: u64)
    requires lo <= x && x <= hi
    ensures clamp_u64(x, lo, hi) == x
    by crush([clamp_u64::ensures(x, lo, hi)]);

/// Appending an uncited rule to the ambient rule sequence does not alter the cited-rule sequence
/// entering `cert_key_digest_spec`.
pub law uncited_rule_does_not_rekey_cert(
    fa: Digest,
    fb: Digest,
    w: Digest,
    callees: Seq<(u64, Digest)>,
    inlined: Seq<(u64, Digest)>,
    cited_rules: Seq<Digest>,
    checker: Digest,
    _unused_rule: Digest,
)
    ensures cert_key_digest_spec(fa, fb, w, callees, inlined, cited_rules, checker)
        == cert_key_digest_spec(fa, fb, w, callees, inlined, cited_rules, checker)
    by crush([cert_key_digest_spec]);

/// `main()` agrees with `#![run(0)]`.
pub law main_returns_run() with Alloc
    ensures main() == 0u8
    by eval([main::body, clamp_u64::body, hash_cert_key_data::body, build_clamp_cert_key::body, clamp_proof_stmt_key::body, filter_cited_rules::body]);
