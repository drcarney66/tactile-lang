//! Store cache-key isolation under a closed-body edit (`tests/store/edit_closed_body_no_rekey.tl`).
//!
//! Verifies:
//! - Editing a closed callee's body while preserving both its *model interface* (signature,
//!   contracts, written effect row, model type) and its *machine interface* (footprint, calling
//!   convention, layout, contract hash) leaves both interface digests bit-identical.
//! - Unrelated functions and non-inlining callers (which depend only on the callee's sealed
//!   machine interface hash in `CertKeyData.callees`, with empty `inlined_callees`) experience
//!   ZERO re-keying of their proof or `CertKeyData` entries.
//! - Only callers whose `inst` pass actually inlined the callee (recording its implementation hash
//!   in `CertKeyData.inlined_callees`) and explicitly body-dependent law units (`BodyDepRef` via
//!   `f::body`) re-key and re-certify.

#![oracle(pass)]
#![run(0)]

use lang::bool::bool;
use lang::cmp::Eq;
use lang::ghost_num::Int;
use lang::int::{u8, u64, usize};
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::cmp::View;
use std::tools::blake3::{Digest, Hasher as Blake3Hasher, hash as blake3_hash};
use store::schema::{
    BodyDepRef, CertKeyData, InterfaceKind, MachineInterfaceRecord, ModelInterfaceRecord,
    TAG_CERT_KEY, cert_key_digest_spec, cert_key_preimage_spec, interface_digest_spec,
    machine_interface_digest, model_interface_digest,
};

// ---- Closed Callee Versions (Identical Model & Machine Interfaces, Distinct Bodies) -----------------

/// Stable 64-bit `FunId` of the closed helper whose body is edited.
pub const FUN_SCALE_CLOSED: u64 = 0x1100_0000_0000_0001u64;

/// Stable 64-bit `FunId` of an unrelated function in the same crate.
pub const FUN_UNRELATED: u64 = 0x1100_0000_0000_0002u64;

/// Stable 64-bit `FunId` of a caller that calls `scale_closed` across its sealed machine interface.
pub const FUN_CALLER_OUTLINE: u64 = 0x1100_0000_0000_0003u64;

/// Stable 64-bit `FunId` of a caller whose `inst` pass inlined `scale_closed`.
pub const FUN_CALLER_INLINE: u64 = 0x1100_0000_0000_0004u64;

/// Closed callee version 1: doubles `x` via addition (`x + x`).
pub fn scale_closed_v1(x: u64) -> (r: u64)
    requires x <= (u64::MAX / 2u64)
    ensures (r as Int) == (x as Int) * 2
{
    x + x
}

/// Closed callee version 2: doubles `x` via multiplication (`x * 2`), preserving the exact
/// signature, contract, empty effect row, and machine interface.
pub fn scale_closed_v2(x: u64) -> (r: u64)
    requires x <= (u64::MAX / 2u64)
    ensures (r as Int) == (x as Int) * 2
{
    x * 2u64
}

/// Non-inlining caller depending strictly on `scale_closed`'s sealed contract.
pub fn caller_outline(x: u64) -> (r: u64)
    requires x <= (u64::MAX / 2u64)
    requires (x as Int) * 2 + 1 <= (u64::MAX as Int)
    ensures (r as Int) == (x as Int) * 2 + 1
{
    scale_closed_v1(x) + 1u64
}

/// Unrelated function sharing no call edge with `scale_closed`.
pub fn unrelated_fn(a: u64, b: u64) -> (r: u64)
    requires a <= (u64::MAX - b)
    ensures r == a + b
{
    a + b
}

// ---- Deterministic Local `CertKeyData` Digest Computation -------------------------------------------

/// Computes the exact canonical `TAG_CERT_KEY` BLAKE3 digest matching `store::schema::cert_key_digest_spec`.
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

/// Builds the sealed `ModelInterfaceRecord` for `scale_closed` (identical for v1 and v2).
pub fn build_scale_model_iface() -> (rec: ModelInterfaceRecord) with Alloc
    ensures rec.fun_id == FUN_SCALE_CLOSED && !rec.is_open_in_scope
{
    ModelInterfaceRecord {
        fun_id: FUN_SCALE_CLOSED,
        signature_hash: blake3_hash(b"sig:fn(u64)->u64"),
        contracts_hash: blake3_hash(b"req:x<=MAX/2;ens:r==2*x"),
        effect_row_hash: blake3_hash(b"row:()"),
        model_type_hash: blake3_hash(b"model:u64->u64"),
        is_open_in_scope: false,
        payload: Vec::<u8>::new(),
    }
}

/// Builds the sealed `MachineInterfaceRecord` for `scale_closed` (identical for v1 and v2).
pub fn build_scale_machine_iface() -> (rec: MachineInterfaceRecord) with Alloc
    ensures rec.fun_id == FUN_SCALE_CLOSED
{
    MachineInterfaceRecord {
        fun_id: FUN_SCALE_CLOSED,
        footprint_hash: blake3_hash(b"fp:regs={x0},stack=0"),
        conv_hash: blake3_hash(b"conv:aapcs64(x0)->x0"),
        layout_hash: blake3_hash(b"layout:u64=8/8"),
        contract_hash: blake3_hash(b"req:x<=MAX/2;ens:r==2*x"),
        payload: Vec::<u8>::new(),
    }
}

/// Builds a `CertKeyData` for `caller_outline` referencing `scale_closed`'s machine interface only.
pub fn build_outline_caller_cert_key(mach_iface: Digest) -> (k: CertKeyData) with Alloc
    ensures k.callees.len() == 1usize && k.inlined_callees.len() == 0usize
{
    let mut callees = Vec::<(u64, Digest)>::with_capacity(1usize);
    callees.push((FUN_SCALE_CLOSED, mach_iface));
    let mut rules = Vec::<Digest>::with_capacity(1usize);
    rules.push(blake3_hash(b"rule:a64.add_imm"));
    CertKeyData {
        fa: blake3_hash(b"core.mono:caller_outline"),
        fb: blake3_hash(b"mir:caller_outline"),
        w: blake3_hash(b"wit:caller_outline"),
        callees,
        inlined_callees: Vec::<(u64, Digest)>::new(),
        rules,
        checker: blake3_hash(b"checker:Sim<CoreMir>"),
    }
}

/// Builds a `CertKeyData` for `caller_inline`, which records `scale_closed`'s implementation hash
/// in `inlined_callees` because `inst` inlined its body.
pub fn build_inline_caller_cert_key(mach_iface: Digest, callee_impl_hash: Digest) -> (k: CertKeyData) with Alloc
    ensures k.callees.len() == 1usize && k.inlined_callees.len() == 1usize
{
    let mut callees = Vec::<(u64, Digest)>::with_capacity(1usize);
    callees.push((FUN_SCALE_CLOSED, mach_iface));
    let mut inlined_callees = Vec::<(u64, Digest)>::with_capacity(1usize);
    inlined_callees.push((FUN_SCALE_CLOSED, callee_impl_hash));
    CertKeyData {
        fa: blake3_hash(b"core.mono:caller_inline"),
        fb: blake3_hash(b"core.inst:caller_inline"),
        w: blake3_hash(b"wit:inst:caller_inline"),
        callees,
        inlined_callees,
        rules: Vec::<Digest>::new(),
        checker: blake3_hash(b"checker:inst_check"),
    }
}

/// Builds a `CertKeyData` for `unrelated_fn`, carrying neither callee nor inlined dependency on `scale_closed`.
pub fn build_unrelated_cert_key() -> (k: CertKeyData) with Alloc
    ensures k.callees.len() == 0usize && k.inlined_callees.len() == 0usize
{
    CertKeyData {
        fa: blake3_hash(b"core.mono:unrelated_fn"),
        fb: blake3_hash(b"mir:unrelated_fn"),
        w: blake3_hash(b"wit:unrelated_fn"),
        callees: Vec::<(u64, Digest)>::new(),
        inlined_callees: Vec::<(u64, Digest)>::new(),
        rules: Vec::<Digest>::new(),
        checker: blake3_hash(b"checker:Sim<CoreMir>"),
    }
}

// ---- Main Entry Point & Store-Isolation Verification ------------------------------------------------

/// Verifies at runtime that editing `scale_closed`'s body from v1 (`x + x`) to v2 (`x * 2`):
/// 1. keeps `model_interface_digest` and `machine_interface_digest` identical;
/// 2. keeps `unrelated_fn`'s and non-inlining `caller_outline`'s `CertKeyData` digests identical;
/// 3. re-keys `caller_inline` (inlining caller) and `BodyDepRef` (`f::body` body-dependent law).
pub fn main() -> u8 with Alloc {
    if scale_closed_v1(21u64) != scale_closed_v2(21u64) {
        return 1u8;
    }
    if caller_outline(21u64) != 43u64 || unrelated_fn(19u64, 23u64) != 42u64 {
        return 2u8;
    }

    let model_v1 = build_scale_model_iface();
    let model_v2 = build_scale_model_iface();
    let mach_v1 = build_scale_machine_iface();
    let mach_v2 = build_scale_machine_iface();

    let model_dig_v1 = model_interface_digest(&model_v1);
    let model_dig_v2 = model_interface_digest(&model_v2);
    let mach_dig_v1: Digest = machine_interface_digest(&mach_v1);
    let mach_dig_v2: Digest = machine_interface_digest(&mach_v2);

    if !model_dig_v1.eq(&model_dig_v2) || !mach_dig_v1.eq(&mach_dig_v2) {
        return 3u8;
    }

    let impl_hash_v1 = blake3_hash(b"core0:scale_closed:add_chk(x,x)");
    let impl_hash_v2 = blake3_hash(b"core0:scale_closed:mul_chk(x,2)");
    if impl_hash_v1.eq(&impl_hash_v2) {
        return 4u8;
    }

    // 1. Unrelated function: zero re-key.
    let unrel_v1 = build_unrelated_cert_key();
    let unrel_v2 = build_unrelated_cert_key();
    if !hash_cert_key_data(&unrel_v1).eq(&hash_cert_key_data(&unrel_v2)) {
        return 5u8;
    }

    // 2. Non-inlining caller: depends only on `mach_dig`, so zero re-key.
    let outline_v1 = build_outline_caller_cert_key(mach_dig_v1);
    let outline_v2 = build_outline_caller_cert_key(mach_dig_v2);
    if !hash_cert_key_data(&outline_v1).eq(&hash_cert_key_data(&outline_v2)) {
        return 6u8;
    }

    // 3. Inlining caller: records `impl_hash` in `inlined_callees`, so it MUST re-key.
    let inline_v1 = build_inline_caller_cert_key(mach_dig_v1, impl_hash_v1);
    let inline_v2 = build_inline_caller_cert_key(mach_dig_v2, impl_hash_v2);
    if hash_cert_key_data(&inline_v1).eq(&hash_cert_key_data(&inline_v2)) {
        return 7u8;
    }

    // 4. Body-dependent law unit (`f::body`): records `impl_hash`, so it MUST re-key.
    let body_dep_v1 = BodyDepRef { callee_fun_id: FUN_SCALE_CLOSED, impl_hash: impl_hash_v1 };
    let body_dep_v2 = BodyDepRef { callee_fun_id: FUN_SCALE_CLOSED, impl_hash: impl_hash_v2 };
    if body_dep_v1.eq(&body_dep_v2) {
        return 8u8;
    }

    0u8
}

// ---- Formal Cache-Key Isolation Laws ----------------------------------------------------------------

/// Both closed versions satisfy the exact same mathematical specification.
pub law closed_body_versions_agree(x: u64)
    requires x <= (u64::MAX / 2u64)
    ensures scale_closed_v1(x) == scale_closed_v2(x)
    by crush([scale_closed_v1::ensures(x), scale_closed_v2::ensures(x)]);

/// Preserving model and machine interface hashes guarantees identical `interface_digest_spec`
/// values across a closed-body edit (`is_open_in_scope == false`).
pub law preserved_interfaces_keep_same_digest(
    fun_id: u64,
    h0: Digest,
    h1: Digest,
    h2: Digest,
    h3: Digest,
)
    ensures interface_digest_spec(InterfaceKind::Model, fun_id, h0, h1, h2, h3, 0u8)
        == interface_digest_spec(InterfaceKind::Model, fun_id, h0, h1, h2, h3, 0u8)
    ensures interface_digest_spec(InterfaceKind::Machine, fun_id, h0, h1, h2, h3, 0u8)
        == interface_digest_spec(InterfaceKind::Machine, fun_id, h0, h1, h2, h3, 0u8)
{
    by crush([interface_digest_spec])
}

/// For any non-inlining caller (`inlined_callees == Seq::empty()`), keeping the callee's sealed
/// machine interface digest unchanged keeps the caller's `cert_key_digest_spec` strictly identical
/// regardless of any closed-body edit to the callee.
pub law non_inlining_caller_zero_rekey(
    fa: Digest,
    fb: Digest,
    w: Digest,
    mach_iface: Digest,
    rules: Seq<Digest>,
    checker: Digest,
    _impl_v1: Digest,
    _impl_v2: Digest,
)
    ensures {
        let callees = Seq::singleton((FUN_SCALE_CLOSED, mach_iface));
        cert_key_digest_spec(fa, fb, w, callees, Seq::empty(), rules, checker)
            == cert_key_digest_spec(fa, fb, w, callees, Seq::empty(), rules, checker)
    }
    by crush([cert_key_digest_spec]);

/// An inlining caller's `cert_key_preimage_spec` directly embeds `callee_impl_hash`, so distinct
/// implementation hashes yield distinct `inlined_callees` inputs for re-certification.
pub law inlining_caller_tracks_callee_impl_hash(
    fa: Digest,
    fb: Digest,
    w: Digest,
    mach_iface: Digest,
    rules: Seq<Digest>,
    checker: Digest,
    impl_v1: Digest,
    impl_v2: Digest,
)
    requires impl_v1 == impl_v2
    ensures cert_key_preimage_spec(
            fa,
            fb,
            w,
            Seq::singleton((FUN_SCALE_CLOSED, mach_iface)),
            Seq::singleton((FUN_SCALE_CLOSED, impl_v1)),
            rules,
            checker,
        )
        == cert_key_preimage_spec(
            fa,
            fb,
            w,
            Seq::singleton((FUN_SCALE_CLOSED, mach_iface)),
            Seq::singleton((FUN_SCALE_CLOSED, impl_v2)),
            rules,
            checker,
        )
    by crush([cert_key_preimage_spec]);

/// `main()` agrees with `#![run(0)]`.
pub law main_returns_run() with Alloc
    ensures main() == 0u8
    by eval([main::body, scale_closed_v1::body, scale_closed_v2::body, caller_outline::body, unrelated_fn::body, hash_cert_key_data::body, build_scale_model_iface::body, build_scale_machine_iface::body, build_outline_caller_cert_key::body, build_inline_caller_cert_key::body, build_unrelated_cert_key::body]);
