//! Pure-Tactile Lean 4.35 kernel declaration checker, definition-hash pin enforcement & Tarjan SCC axiom closure (`kernel/checker.tl`).
//!
//! Zero explicit lifetime parameters, zero FFI, zero upward crate edges (`lang`, `std`,
//! `tcb`, `crate::*` only). Matches `tcb/replay/Replay.lean` admission rules, definition-hash
//! enforcement, quotient group verification, and structured-name Tarjan SCC axiom closure.

use crate::expr::{
    AxiomVal, ConstantInfo, DefSafety, DefnVal, NAME_ANON, NameArena, OpaqueVal, ParsedDecl,
    ExprNode, ParsedStream, QuotKind, QuotVal, ThmVal, constant_closure_hash, constant_def_hash,
    parse_ndjson_stream, verify_pin_hash_if_well_known,
};
use crate::inductive::{check_and_add_inductive_block, derive_quot_val, quot_val_matches};
use crate::tc::KernelEnv;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::str::from_utf8;
use tcb::checker::precheck::sha256_bytes;
use tcb::spec::prims::{
    Digest256, KernelName, NameSeg, WELL_KNOWN_COUNT, WellKnown, d256, digest256_eq, well_known_at,
    well_known_entry,
};

// ---- Section 1: Public Report & Compact Helpers -----------------------------------------------------

/// Summary metrics for one pure-Tactile kernel replay pass.
#[derive(Copy, Clone, Eq)]
pub struct KernelCheckReport {
    pub decl_records: u64,
    pub base_consts: usize,
    pub unit_consts: usize,
    pub total_lines: u64,
    pub check_us: u64,
}

fn err_prefix(label: &str, msg: &str) -> String with Alloc {
    let mut s = String::with_capacity(label.len() + msg.len() + 2usize);
    s.push_str(label); s.push_str(": "); s.push_str(msg); s
}

fn err_name(label: &str, pre: &str, names: &NameArena, nid: u32, post: &str) -> String with Alloc {
    let nm = names.format_name(nid);
    let mut s = String::with_capacity(label.len() + pre.len() + nm.len() + post.len() + 2usize);
    s.push_str(label); s.push_str(": "); s.push_str(pre); s.push_str(nm.as_str()); s.push_str(post); s
}

fn err_kernel(label: &str, names: &NameArena, nid: u32, reason: &str) -> String with Alloc {
    let nm = names.format_name(nid);
    let mut s = String::with_capacity(label.len() + nm.len() + reason.len() + 24usize);
    s.push_str(label); s.push_str(": kernel rejected `"); s.push_str(nm.as_str()); s.push_str("`: "); s.push_str(reason); s
}

fn err_axiom_policy(label: &str, names: &NameArena, root: u32, ax: u32) -> String with Alloc {
    let (rnm, anm) = (names.format_name(root), names.format_name(ax));
    let mut s = String::with_capacity(label.len() + rnm.len() + anm.len() + 64usize);
    s.push_str(label); s.push_str(": axiom policy violation on `"); s.push_str(rnm.as_str());
    s.push_str("`: reaches disallowed axiom `"); s.push_str(anm.as_str()); s.push_str("`"); s
}

fn clone_axiom(v: &AxiomVal) -> AxiomVal with Alloc {
    AxiomVal { name: v.name, level_params: v.level_params.clone(), ty: v.ty, is_unsafe: v.is_unsafe }
}
fn clone_defn(v: &DefnVal) -> DefnVal with Alloc {
    DefnVal { name: v.name, level_params: v.level_params.clone(), ty: v.ty, value: v.value, hints: v.hints, safety: v.safety, all: v.all.clone() }
}
fn clone_thm(v: &ThmVal) -> ThmVal with Alloc {
    ThmVal { name: v.name, level_params: v.level_params.clone(), ty: v.ty, value: v.value, all: v.all.clone() }
}
fn clone_opaque(v: &OpaqueVal) -> OpaqueVal with Alloc {
    OpaqueVal { name: v.name, level_params: v.level_params.clone(), ty: v.ty, value: v.value, is_unsafe: v.is_unsafe, all: v.all.clone() }
}
fn clone_quot(v: &QuotVal) -> QuotVal with Alloc {
    QuotVal { name: v.name, level_params: v.level_params.clone(), ty: v.ty, kind: v.kind }
}

fn vec_contains(xs: &[u32], target: u32) -> bool {
    for i in 0usize..xs.len() { if xs[i] == target { return true; } }
    false
}

fn vec_nodup(xs: &[u32]) -> bool with Alloc {
    let n = xs.len();
    if n <= 1usize { return true; }
    if n <= 32usize {
        for i in 0usize..n { for j in (i + 1usize)..n { if xs[i] == xs[j] { return false; } } }
        return true;
    }
    let mut seen: HashMap<u32, bool> = HashMap::with_capacity(n);
    for i in 0usize..n { if seen.contains_key(&xs[i]) { return false; } let _ = seen.insert(xs[i], true); }
    true
}

fn push_unique_u32(dst: &mut Vec<u32>, val: u32) with Alloc {
    for i in 0usize..dst.len() { if dst[i] == val { return; } }
    dst.push(val);
}

// ---- Section 2: Declaration Preconditions, Verification & Quotient Helpers -----------------------

fn check_fresh_name(env: &KernelEnv, label: &str, is_base: bool, nid: u32) -> Result<(), String> with Alloc {
    if nid == NAME_ANON { return Result::Err(err_prefix(label, "anonymous declaration name refused")); }
    if !is_base && env.base_names.contains_key(&nid) {
        return Result::Err(err_name(label, "unit redeclares pinned base constant `", &env.names, nid, "`"));
    }
    if env.has_decl(nid) { return Result::Err(err_name(label, "duplicate declaration `", &env.names, nid, "`")); }
    Result::Ok(())
}

fn record_name(env: &mut KernelEnv, is_base: bool, nid: u32) with Alloc {
    if is_base { let _ = env.base_names.insert(nid, true); env.base_order.push(nid); }
    else { let _ = env.unit_names.insert(nid, true); env.unit_order.push(nid); }
    env.decl_order.push(nid);
}

fn bump_decl_records(env: &mut KernelEnv, is_base: bool) {
    if is_base { env.base_decl_records += 1u64; } else { env.unit_decl_records += 1u64; }
}

fn check_lparams_nodup(label: &str, names: &NameArena, nid: u32, lparams: &[u32]) -> Result<(), String> with Alloc {
    if !vec_nodup(lparams) { return Result::Err(err_kernel(label, names, nid, "duplicateLevelParam")); }
    Result::Ok(())
}

fn check_closed(env: &KernelEnv, label: &str, nid: u32, e: u32) -> Result<(), String> with Alloc {
    if (e as usize) >= env.exprs.meta.len() { return Result::Err(err_kernel(label, &env.names, nid, "invalidExprId")); }
    let m = env.exprs.meta[e as usize];
    if m.has_fvar { return Result::Err(err_kernel(label, &env.names, nid, "declHasFVars")); }
    if m.loose_bvar_range != 0u32 { return Result::Err(err_kernel(label, &env.names, nid, "unexpected loose bvar")); }
    Result::Ok(())
}

fn check_type_is_sort(env: &mut KernelEnv, label: &str, nid: u32, ty: u32) -> Result<u32, String> with Alloc + div {
    check_closed(env, label, nid, ty)?;
    let s = match env.infer_type(ty, true) {
        Result::Ok(t) => t,
        Result::Err(e) => return Result::Err(err_kernel(label, &env.names, nid, e.as_str())),
    };
    match env.ensure_sort(s) {
        Result::Ok(u) => Result::Ok(u),
        Result::Err(e) => Result::Err(err_kernel(label, &env.names, nid, e.as_str())),
    }
}

fn check_value_has_type(env: &mut KernelEnv, label: &str, nid: u32, val: u32, ty: u32) -> Result<(), String> with Alloc + div {
    check_closed(env, label, nid, val)?;
    let val_ty = match env.infer_type(val, true) {
        Result::Ok(t) => t,
        Result::Err(e) => return Result::Err(err_kernel(label, &env.names, nid, e.as_str())),
    };
    match env.is_def_eq(val_ty, ty) {
        Result::Ok(true) => Result::Ok(()),
        Result::Ok(false) => Result::Err(err_kernel(label, &env.names, nid, "declTypeMismatch")),
        Result::Err(e) => Result::Err(err_kernel(label, &env.names, nid, e.as_str())),
    }
}

// ---- Pinned Dependency Closures ---------------------------------------------------------------------

/// The kernel trusts the accelerated `Nat` operations and `propext` by name. A definition hash covers
/// a constant's own type and value and only names the rest, so for these everything they depend on
/// is pinned too: a changed helper would make unfolding disagree with the literal arithmetic, and a
/// weaker `Iff` would let `propext` prove `False`. The digests are those of the pinned base.
fn pinned_closure(env: &KernelEnv, nid: u32) -> Option<Digest256> {
    if nid == env.wk.nat_add { return Option::Some(d256(0x9a186c2582e9806du64, 0x7354ac0acfcf8066u64, 0x513bcf6b3a44ac39u64, 0xec02c7f32a873ca9u64)); }
    if nid == env.wk.nat_sub { return Option::Some(d256(0xc4cf5f64da9e3e02u64, 0x206f70286d656670u64, 0x98bf72cc96790d40u64, 0xf5b60d35b4e28564u64)); }
    if nid == env.wk.nat_mul { return Option::Some(d256(0xb1cc74c8c6becf8bu64, 0x35656bd8750387a5u64, 0xf062b5f74d5bc31au64, 0xaaa1b785665e4c84u64)); }
    if nid == env.wk.nat_div { return Option::Some(d256(0x5a49b224e7a42bfdu64, 0xc179160ef25e0638u64, 0x8459b0ca57f4c074u64, 0xa93cbb12aa47f113u64)); }
    if nid == env.wk.nat_mod { return Option::Some(d256(0x5fa83653c5071ef1u64, 0x9ba15e3420e3bc97u64, 0x0471f873e37c9797u64, 0x8bdecbc1bb5a3b95u64)); }
    if nid == env.wk.nat_pow { return Option::Some(d256(0x023a688c1ea8037du64, 0xf98270dbead26907u64, 0xb8a20fe2e500d36cu64, 0x38cd3af4e874bc19u64)); }
    if nid == env.wk.nat_gcd { return Option::Some(d256(0x510967b519e8b0e1u64, 0x440e8419e8a7bf84u64, 0x120a7ad3a1ed6ce8u64, 0xc5c5aab0dba46f8cu64)); }
    if nid == env.wk.nat_beq { return Option::Some(d256(0x6e4f04d0ac2a36ecu64, 0x030b8361be2eb80du64, 0x93b104f4b5c3758fu64, 0xe9cb9cfeb34f6052u64)); }
    if nid == env.wk.nat_ble { return Option::Some(d256(0x986f3f23fb5f7e76u64, 0xfe359bb7935f8c04u64, 0xd2258b377e091c97u64, 0x29001563740fd960u64)); }
    if nid == env.wk.nat_land { return Option::Some(d256(0x38d1c6497e12588bu64, 0xf335f895eeb91a40u64, 0xbbb4598037e1dfbfu64, 0xc6f7aa321352ed31u64)); }
    if nid == env.wk.nat_lor { return Option::Some(d256(0x098a9591559717cfu64, 0x40e46612b8268766u64, 0x8d10a8bc513bf5b7u64, 0x191dc8daa40884afu64)); }
    if nid == env.wk.nat_xor { return Option::Some(d256(0x3f5c68e23eb9c933u64, 0x667294b1a2de79fcu64, 0xf48b2b9746cdff94u64, 0xc5921cf8186ec6adu64)); }
    if nid == env.wk.nat_shl { return Option::Some(d256(0x367ce8e38514a612u64, 0x3480ef497ee3e847u64, 0xdc8b61b241c80bb0u64, 0x523d9b63db0e4a89u64)); }
    if nid == env.wk.nat_shr { return Option::Some(d256(0x33daa93e1ccc1441u64, 0x095ee949f4d573d4u64, 0x015226072cdd7704u64, 0x67315f45b6563c2du64)); }
    if nid == env.wk.propext { return Option::Some(d256(0x32d020179e355887u64, 0x23189c1b77bf1353u64, 0xa2ed6e6a5fb7bc1du64, 0xd778d03123122172u64)); }
    Option::None
}

/// Pushes the constants `root` names, a literal standing for the constants it expands to.
fn push_named_constants(env: &KernelEnv, root: u32, seen: &mut HashMap<u32, bool>, out: &mut Vec<u32>) with Alloc + div {
    let mut stack: Vec<u32> = Vec::new();
    stack.push(root);
    loop {
        let cur = match stack.pop() { Option::Some(v) => v, Option::None => return };
        if seen.contains_key(&cur) || (cur as usize) >= env.exprs.nodes.len() { continue; }
        let _ = seen.insert(cur, true);
        match &env.exprs.nodes[cur as usize] {
            ExprNode::Const(n, _) => out.push(*n),
            ExprNode::App(f, a) => { stack.push(*a); stack.push(*f); }
            ExprNode::Lam(_, ty, b, _) | ExprNode::ForallE(_, ty, b, _) => { stack.push(*b); stack.push(*ty); }
            ExprNode::LetE(_, ty, v, b, _) => { stack.push(*b); stack.push(*v); stack.push(*ty); }
            ExprNode::MData(inner) => stack.push(*inner),
            ExprNode::Proj(tn, _, s) => { out.push(*tn); stack.push(*s); }
            ExprNode::LitNat(_) => out.push(env.wk.nat),
            ExprNode::LitStr(_) => { out.push(env.wk.string_of_list); out.push(env.wk.char_of_nat); }
            _ => {}
        }
    }
}

/// SHA-256 over the definition hashes of `root` and of everything it depends on, in the order a
/// depth-first walk of their types and definitions meets them.
fn dependency_closure_digest(env: &mut KernelEnv, label: &str, root: u32) -> Result<Digest256, String> with Alloc + div {
    let (mut done, mut seen): (HashMap<u32, bool>, HashMap<u32, bool>) = (HashMap::new(), HashMap::new());
    let (mut todo, mut buf): (Vec<u32>, Vec<u8>) = (Vec::new(), Vec::new());
    todo.push(root);
    loop {
        let n = match todo.pop() { Option::Some(v) => v, Option::None => break };
        if done.contains_key(&n) { continue; }
        let _ = done.insert(n, true);
        let ci = match env.decls.get(&n) {
            Option::Some(c) => c,
            Option::None => return Result::Err(err_name(label, "missing constant `", &env.names, n, "` in a pinned closure")),
        };
        let memo = match env.closure_hashes.get(&n) { Option::Some(h) => Option::Some(d256(h.w0, h.w1, h.w2, h.w3)), Option::None => Option::None };
        let h = match memo {
            Option::Some(h) => h,
            Option::None => {
                let h = constant_closure_hash(&env.names, &env.lvls, &env.exprs, ci);
                if env.base_names.contains_key(&n) { let _ = env.closure_hashes.insert(n, d256(h.w0, h.w1, h.w2, h.w3)); }
                h
            }
        };
        let words: [u64; 4] = [h.w0, h.w1, h.w2, h.w3];
        for i in 0usize..4usize {
            let w = words[i];
            for k in 0u32..8u32 { buf.push(u8::truncate(w >> (k * 8u32))); }
        }
        push_named_constants(env, ci.ty(), &mut seen, &mut todo);
        match ci {
            ConstantInfo::Defn(v) => push_named_constants(env, v.value, &mut seen, &mut todo),
            ConstantInfo::Opaque(v) => push_named_constants(env, v.value, &mut seen, &mut todo),
            ConstantInfo::Induct(v) => {
                for i in 0usize..v.all.len() { todo.push(v.all[i]); }
                for i in 0usize..v.ctors.len() { todo.push(v.ctors[i]); }
            }
            ConstantInfo::Ctor(v) => todo.push(v.induct),
            ConstantInfo::Rec(v) => { for i in 0usize..v.all.len() { todo.push(v.all[i]); } }
            _ => {}
        }
    }
    Result::Ok(sha256_bytes(buf.as_slice()))
}

fn verify_pin_after_insert(env: &mut KernelEnv, label: &str, nid: u32) -> Result<(), String> with Alloc + div {
    match env.decls.get(&nid) {
        Option::Some(ci) => if let Result::Err(e) = verify_pin_hash_if_well_known(&env.names, &env.lvls, &env.exprs, ci) {
            return Result::Err(err_prefix(label, e.as_str()));
        },
        Option::None => return Result::Err(err_name(label, "missing constant `", &env.names, nid, "`")),
    }
    if let Option::Some(want) = pinned_closure(env, nid) {
        let got = dependency_closure_digest(env, label, nid)?;
        if !digest256_eq(&got, &want) {
            return Result::Err(err_name(label, "pinned dependency closure mismatch for `", &env.names, nid, "`"));
        }
    }
    Result::Ok(())
}

fn intern_kernel_name(names: &mut NameArena, kn: &KernelName) -> u32 with Alloc {
    let (mut cur, n) = (NAME_ANON, kn.len as usize);
    for i in 0usize..n {
        match &kn.segs[i] {
            NameSeg::Str(bs) => match from_utf8(*bs) {
                Result::Ok(s) => { cur = names.mk_str(cur, s); }
                Result::Err(_) => return NAME_ANON,
            },
            NameSeg::Num(num) => { cur = names.mk_num(cur, *num); }
        }
    }
    cur
}

fn verify_pin_one_present(env: &mut KernelEnv, label: &str, wk: &WellKnown) -> Result<(), String> with Alloc + div {
    let entry = well_known_entry(wk);
    let nid = intern_kernel_name(&mut env.names, &entry.kernel_name);
    match env.decls.get(&nid) {
        Option::None => Result::Err(err_name(label, "missing required base constant `", &env.names, nid, "`")),
        Option::Some(ci) => {
            let actual = constant_def_hash(&env.names, &env.lvls, &env.exprs, ci);
            if !digest256_eq(&actual, &entry.def_hash) {
                return Result::Err(err_name(label, "well-known definition-hash mismatch for `", &env.names, nid, "`"));
            }
            Result::Ok(())
        }
    }
}

fn is_quot_canon_name(env: &KernelEnv, nid: u32) -> bool {
    nid == env.wk.quot || nid == env.wk.quot_mk || nid == env.wk.quot_lift || nid == env.wk.quot_ind
}

fn cleanup_unrecorded_quot(env: &mut KernelEnv) with Alloc {
    let qns: [u32; 4] = [env.wk.quot, env.wk.quot_mk, env.wk.quot_lift, env.wk.quot_ind];
    for i in 0usize..4usize {
        let qn = qns[i];
        if !env.base_names.contains_key(&qn) && !env.unit_names.contains_key(&qn) { let _ = env.decls.remove(&qn); }
    }
}

fn derive_and_install_all_quot(env: &mut KernelEnv, label: &str) -> Result<(), String> with Alloc + div {
    if !env.has_decl(env.wk.eq) {
        return Result::Err(err_prefix(label, "kernel rejected quotient derivation: unknownConstant `Eq`"));
    }
    let qns: [u32; 4] = [env.wk.quot, env.wk.quot_mk, env.wk.quot_lift, env.wk.quot_ind];
    for i in 0usize..4usize {
        if env.has_decl(qns[i]) {
            return Result::Err(err_name(label, "duplicate quotient declaration `", &env.names, qns[i], "`"));
        }
    }
    let kinds: [QuotKind; 4] = [QuotKind::Type, QuotKind::Ctor, QuotKind::Lift, QuotKind::Ind];
    for i in 0usize..4usize {
        let qv = match derive_quot_val(env, kinds[i]) {
            Result::Ok(v) => v,
            Result::Err(e) => {
                cleanup_unrecorded_quot(env);
                let mut msg = String::from_str("kernel rejected quotient derivation: ");
                msg.push_str(e.as_str());
                return Result::Err(err_prefix(label, msg.as_str()));
            }
        };
        let _ = env.decls.insert(qv.name, ConstantInfo::Quot(qv));
    }
    Result::Ok(())
}

// ---- Section 3: Sequential Declaration Checking (`replay_parsed_stream`) ----------------------------

fn begin_decl(env: &mut KernelEnv, label: &str, is_base: bool, nid: u32, lparams: &[u32], ty: u32) -> Result<u32, String> with Alloc + div {
    check_fresh_name(env, label, is_base, nid)?;
    check_lparams_nodup(label, &env.names, nid, lparams)?;
    env.reset_tc_state(lparams);
    check_type_is_sort(env, label, nid, ty)
}

fn commit_decl(env: &mut KernelEnv, label: &str, is_base: bool, nid: u32, ci: ConstantInfo) -> Result<(), String> with Alloc + div {
    let _ = env.decls.insert(nid, ci);
    record_name(env, is_base, nid);
    bump_decl_records(env, is_base);
    verify_pin_after_insert(env, label, nid)
}

fn replay_parsed_stream_inner(
    env: &mut KernelEnv, label: &str, is_base: bool, require_full_pins: bool, ps: &ParsedStream, quot_triggered: &mut bool,
) -> Result<(), String> with Alloc + div {
    let mut quot_seen_here: HashMap<u32, bool> = HashMap::new();
    let scope_suffix = if is_base { "` refused in base" } else { "` refused in unit" };
    for di in 0usize..ps.decls.len() {
        match &ps.decls[di] {
            ParsedDecl::AxiomD(v) => {
                if v.is_unsafe { return Result::Err(err_name(label, "unsafe axiom `", &env.names, v.name, "` refused")); }
                if !is_base { return Result::Err(err_name(label, "declared axiom `", &env.names, v.name, "` refused in unit (0 axioms allowed in units)")); }
                if !env.names.is_allowed_axiom_name(v.name, env.wk.propext, env.wk.quot_sound) {
                    return Result::Err(err_name(label, "disallowed axiom `", &env.names, v.name, "` in base (only structured propext and Quot.sound allowed)"));
                }
                let _ = begin_decl(env, label, is_base, v.name, v.level_params.as_slice(), v.ty)?;
                commit_decl(env, label, is_base, v.name, ConstantInfo::Axiom(clone_axiom(v)))?;
            }
            ParsedDecl::DefnD(v) => {
                match v.safety {
                    DefSafety::Safe => {}
                    DefSafety::Unsafe => return Result::Err(err_name(label, "unsafe definition `", &env.names, v.name, scope_suffix)),
                    DefSafety::Partial => return Result::Err(err_name(label, "partial definition `", &env.names, v.name, scope_suffix)),
                }
                if !vec_contains(v.all.as_slice(), v.name) || !vec_nodup(v.all.as_slice()) {
                    return Result::Err(err_name(label, "safe definition `", &env.names, v.name, "` has invalid mutual `all` list"));
                }
                let _ = begin_decl(env, label, is_base, v.name, v.level_params.as_slice(), v.ty)?;
                check_value_has_type(env, label, v.name, v.value, v.ty)?;
                commit_decl(env, label, is_base, v.name, ConstantInfo::Defn(clone_defn(v)))?;
            }
            ParsedDecl::ThmD(v) => {
                if v.all.len() != 1usize || v.all[0usize] != v.name {
                    return Result::Err(err_name(label, "theorem `", &env.names, v.name, "` has invalid `all` list"));
                }
                let u = begin_decl(env, label, is_base, v.name, v.level_params.as_slice(), v.ty)?;
                if !env.lvls.is_zero(u) { return Result::Err(err_kernel(label, &env.names, v.name, "thmTypeIsNotProp")); }
                check_value_has_type(env, label, v.name, v.value, v.ty)?;
                commit_decl(env, label, is_base, v.name, ConstantInfo::Thm(clone_thm(v)))?;
            }
            ParsedDecl::OpaqueD(v) => {
                if v.is_unsafe { return Result::Err(err_name(label, "unsafe opaque `", &env.names, v.name, scope_suffix)); }
                if v.all.len() != 1usize || v.all[0usize] != v.name {
                    return Result::Err(err_name(label, "opaque `", &env.names, v.name, "` has invalid `all` list"));
                }
                let _ = begin_decl(env, label, is_base, v.name, v.level_params.as_slice(), v.ty)?;
                check_value_has_type(env, label, v.name, v.value, v.ty)?;
                commit_decl(env, label, is_base, v.name, ConstantInfo::Opaque(clone_opaque(v)))?;
            }
            ParsedDecl::QuotD(v) => {
                if !is_quot_canon_name(env, v.name) {
                    return Result::Err(err_name(label, "forged quotient constant `", &env.names, v.name, "` (not a kernel quotient)"));
                }
                if !is_base && env.base_names.contains_key(&v.name) {
                    return Result::Err(err_name(label, "unit redeclares pinned base quotient `", &env.names, v.name, "`"));
                }
                if quot_seen_here.contains_key(&v.name) || (!*quot_triggered && env.has_decl(v.name)) {
                    return Result::Err(err_name(label, "duplicate quotient declaration `", &env.names, v.name, "`"));
                }
                if !*quot_triggered { derive_and_install_all_quot(env, label)?; *quot_triggered = true; }
                let derived = match env.decls.get(&v.name) {
                    Option::Some(ConstantInfo::Quot(qv)) => clone_quot(qv),
                    _ => return Result::Err(err_name(label, "missing derived quotient `", &env.names, v.name, "`")),
                };
                if !quot_val_matches(env, &derived, v) {
                    return Result::Err(err_name(label, "forged quotient `", &env.names, v.name, "` disagrees with kernel-derived QuotVal"));
                }
                let _ = quot_seen_here.insert(v.name, true);
                record_name(env, is_base, v.name); bump_decl_records(env, is_base);
                verify_pin_after_insert(env, label, v.name)?;
            }
            ParsedDecl::InductBlock(types, ctors, recs) => {
                if types.is_empty() { return Result::Err(err_prefix(label, "inductive block with empty `types`")); }
                let (first_name, mut any_unsafe) = (types[0usize].name, false);
                let mut all_names: Vec<u32> = Vec::with_capacity(types.len() + ctors.len() + recs.len());
                for i in 0usize..types.len() { if types[i].is_unsafe { any_unsafe = true; } all_names.push(types[i].name); }
                for i in 0usize..ctors.len() { if ctors[i].is_unsafe { any_unsafe = true; } all_names.push(ctors[i].name); }
                for i in 0usize..recs.len() { if recs[i].is_unsafe { any_unsafe = true; } all_names.push(recs[i].name); }
                if any_unsafe { return Result::Err(err_name(label, "unsafe inductive block `", &env.names, first_name, scope_suffix)); }
                if !vec_nodup(all_names.as_slice()) {
                    return Result::Err(err_name(label, "duplicate constant name inside inductive block `", &env.names, first_name, "`"));
                }
                for i in 0usize..all_names.len() { check_fresh_name(env, label, is_base, all_names[i])?; }
                let block_names = check_and_add_inductive_block(
                    env, label, is_base, types.as_slice(), ctors.as_slice(), recs.as_slice(),
                )?;
                bump_decl_records(env, is_base);
                for i in 0usize..block_names.len() { record_name(env, is_base, block_names[i]); }
                for i in 0usize..block_names.len() { verify_pin_after_insert(env, label, block_names[i])?; }
            }
        }
    }
    if *quot_triggered {
        let qns: [u32; 4] = [env.wk.quot, env.wk.quot_mk, env.wk.quot_lift, env.wk.quot_ind];
        for i in 0usize..4usize {
            if !quot_seen_here.contains_key(&qns[i]) {
                return Result::Err(err_name(label, "incomplete quotient group (missing `", &env.names, qns[i], "`)"));
            }
        }
    }
    if ps.saw_nat_lit {
        verify_pin_one_present(env, label, &WellKnown::Nat)?;
        verify_pin_one_present(env, label, &WellKnown::NatZero)?;
        verify_pin_one_present(env, label, &WellKnown::NatSucc)?;
        verify_pin_one_present(env, label, &WellKnown::NatRec)?;
    }
    if ps.saw_str_lit {
        verify_pin_one_present(env, label, &WellKnown::String)?;
        verify_pin_one_present(env, label, &WellKnown::StringOfList)?;
        verify_pin_one_present(env, label, &WellKnown::Char)?;
        verify_pin_one_present(env, label, &WellKnown::CharOfNat)?;
        verify_pin_one_present(env, label, &WellKnown::List)?;
        verify_pin_one_present(env, label, &WellKnown::ListNil)?;
        verify_pin_one_present(env, label, &WellKnown::ListCons)?;
    }
    if require_full_pins {
        for idx in 0usize..WELL_KNOWN_COUNT {
            let wk = well_known_at(idx);
            verify_pin_one_present(env, label, &wk)?;
        }
    }
    Result::Ok(())
}

/// Sequentially checks and admits every declaration in `ps` into `env` with full definition-hash pin enforcement.
pub fn replay_parsed_stream(
    env: &mut KernelEnv, label: &str, is_base: bool, require_full_pins: bool, ps: &ParsedStream,
) -> Result<(), String> with Alloc + div {
    let mut quot_triggered = false;
    let res = replay_parsed_stream_inner(env, label, is_base, require_full_pins, ps, &mut quot_triggered);
    if res.is_err() && quot_triggered { cleanup_unrecorded_quot(env); }
    res
}

// ---- Section 4: Iterative Tarjan SCC Transitive Axiom & Safety Closure ------------------------------

fn is_unsafe_decl(ci: &ConstantInfo) -> bool {
    match ci {
        ConstantInfo::Axiom(v) => v.is_unsafe,
        ConstantInfo::Defn(v) => match v.safety { DefSafety::Safe => false, _ => true },
        ConstantInfo::Opaque(v) => v.is_unsafe,
        ConstantInfo::Induct(v) => v.is_unsafe,
        ConstantInfo::Ctor(v) => v.is_unsafe,
        ConstantInfo::Rec(v) => v.is_unsafe,
        ConstantInfo::Thm(_) | ConstantInfo::Quot(_) => false,
    }
}

fn push_ref_seen(nid: u32, out: &mut Vec<u32>, seen: &mut HashMap<u32, bool>) with Alloc {
    if !seen.contains_key(&nid) { let _ = seen.insert(nid, true); out.push(nid); }
}

fn direct_refs_of(env: &KernelEnv, ci: &ConstantInfo) -> Vec<u32> with Alloc + div {
    let (mut out, mut seen): (Vec<u32>, HashMap<u32, bool>) = (Vec::new(), HashMap::new());
    env.exprs.collect_used_consts(ci.ty(), &mut out, &mut seen);
    match ci {
        ConstantInfo::Axiom(_) => {}
        ConstantInfo::Defn(v) => env.exprs.collect_used_consts(v.value, &mut out, &mut seen),
        ConstantInfo::Thm(v) => env.exprs.collect_used_consts(v.value, &mut out, &mut seen),
        ConstantInfo::Opaque(v) => env.exprs.collect_used_consts(v.value, &mut out, &mut seen),
        ConstantInfo::Quot(_) => {
            let qds: [u32; 5] = [env.wk.eq, env.wk.quot, env.wk.quot_mk, env.wk.quot_lift, env.wk.quot_ind];
            for i in 0usize..5usize { if env.has_decl(qds[i]) { push_ref_seen(qds[i], &mut out, &mut seen); } }
        }
        ConstantInfo::Induct(v) => {
            for i in 0usize..v.all.len() { push_ref_seen(v.all[i], &mut out, &mut seen); }
            for i in 0usize..v.ctors.len() { push_ref_seen(v.ctors[i], &mut out, &mut seen); }
        }
        ConstantInfo::Ctor(v) => push_ref_seen(v.induct, &mut out, &mut seen),
        ConstantInfo::Rec(v) => {
            for i in 0usize..v.all.len() { push_ref_seen(v.all[i], &mut out, &mut seen); }
            for i in 0usize..v.rules.len() {
                push_ref_seen(v.rules[i].ctor, &mut out, &mut seen);
                env.exprs.collect_used_consts(v.rules[i].rhs, &mut out, &mut seen);
            }
        }
    }
    out
}

/// Iterative Tarjan SCC transitive structured-name axiom closure & safety verification.
pub fn verify_transitive_axioms(env: &KernelEnv, unit_only: bool) -> Result<(), String> with Alloc + div {
    let roots: &[u32] = if unit_only { env.unit_order.as_slice() } else { env.decl_order.as_slice() };
    let (mut nodes, mut idx_of): (Vec<u32>, HashMap<u32, usize>) = (Vec::with_capacity(roots.len()), HashMap::with_capacity(roots.len()));
    let (mut is_ax_node, mut raw_refs): (Vec<bool>, Vec<Vec<u32>>) = (Vec::with_capacity(roots.len()), Vec::with_capacity(roots.len()));
    let mut disc_queue: Vec<u32> = Vec::with_capacity(roots.len());
    for i in 0usize..roots.len() { disc_queue.push(roots[i]); }
    loop {
        let nid = match disc_queue.pop() { Option::Some(v) => v, Option::None => break };
        if idx_of.contains_key(&nid) { continue; }
        let ci = match env.decls.get(&nid) {
            Option::Some(c) => c,
            Option::None => return Result::Err(err_name("axiom-guard", "axiom closure encountered unknown constant `", &env.names, nid, "`")),
        };
        if is_unsafe_decl(ci) {
            return Result::Err(err_name("axiom-guard", "axiom closure encountered unsafe constant `", &env.names, nid, "`"));
        }
        let is_ax = match ci { ConstantInfo::Axiom(_) => true, _ => false };
        let refs = direct_refs_of(env, ci);
        let _ = idx_of.insert(nid, nodes.len());
        nodes.push(nid); is_ax_node.push(is_ax);
        for i in 0usize..refs.len() { if !idx_of.contains_key(&refs[i]) { disc_queue.push(refs[i]); } }
        raw_refs.push(refs);
    }
    let num_nodes = nodes.len();
    let mut edges: Vec<Vec<usize>> = Vec::with_capacity(num_nodes);
    for i in 0usize..num_nodes {
        let mut adj: Vec<usize> = Vec::with_capacity(raw_refs[i].len());
        for k in 0usize..raw_refs[i].len() { if let Option::Some(j) = idx_of.get(&raw_refs[i][k]) { adj.push(*j); } }
        edges.push(adj);
    }
    let unvisited = num_nodes + 1usize;
    let (mut dfn, mut low): (Vec<usize>, Vec<usize>) = (Vec::filled(num_nodes, unvisited), Vec::filled(num_nodes, unvisited));
    let (mut on_stack, mut tarjan_stack): (Vec<bool>, Vec<usize>) = (Vec::filled(num_nodes, false), Vec::with_capacity(num_nodes));
    let (mut scc_id_of, mut sccs): (Vec<usize>, Vec<Vec<usize>>) = (Vec::filled(num_nodes, 0usize), Vec::new());
    let (mut call_stack, mut timer): (Vec<(usize, usize)>, usize) = (Vec::with_capacity(64usize), 0usize);
    for root in 0usize..num_nodes {
        if dfn[root] != unvisited { continue; }
        let t0 = timer; dfn.update(root, |x| *x = t0); low.update(root, |x| *x = t0); timer += 1usize;
        on_stack.update(root, |x| *x = true); tarjan_stack.push(root); call_stack.push((root, 0usize));
        loop {
            let (v, ei) = match call_stack.pop() { Option::Some(p) => p, Option::None => break };
            if ei < edges[v].len() {
                call_stack.push((v, ei + 1usize));
                let w = edges[v][ei];
                if dfn[w] == unvisited {
                    let tw = timer; dfn.update(w, |x| *x = tw); low.update(w, |x| *x = tw); timer += 1usize;
                    on_stack.update(w, |x| *x = true); tarjan_stack.push(w); call_stack.push((w, 0usize));
                } else if on_stack[w] && dfn[w] < low[v] { let dw = dfn[w]; low.update(v, |x| *x = dw); }
            } else {
                if call_stack.len() > 0usize {
                    let parent = call_stack[call_stack.len() - 1usize].0;
                    if low[v] < low[parent] { let lv = low[v]; low.update(parent, |x| *x = lv); }
                }
                if low[v] == dfn[v] {
                    let (cid, mut comp): (usize, Vec<usize>) = (sccs.len(), Vec::new());
                    loop {
                        let node = match tarjan_stack.pop() { Option::Some(x) => x, Option::None => break };
                        on_stack.update(node, |x| *x = false); scc_id_of.update(node, |x| *x = cid); comp.push(node);
                        if node == v { break; }
                    }
                    sccs.push(comp);
                }
            }
        }
    }
    let mut scc_axioms: Vec<Vec<u32>> = Vec::with_capacity(sccs.len());
    for cid in 0usize..sccs.len() {
        let mut axs: Vec<u32> = Vec::new();
        for k in 0usize..sccs[cid].len() {
            let v = sccs[cid][k];
            if is_ax_node[v] { push_unique_u32(&mut axs, nodes[v]); }
            for e_i in 0usize..edges[v].len() {
                let w_cid = scc_id_of[edges[v][e_i]];
                if w_cid != cid {
                    for a_i in 0usize..scc_axioms[w_cid].len() { push_unique_u32(&mut axs, scc_axioms[w_cid][a_i]); }
                }
            }
        }
        scc_axioms.push(axs);
    }
    for i in 0usize..roots.len() {
        let root_nid = roots[i];
        let idx = match idx_of.get(&root_nid) {
            Option::Some(v) => *v,
            Option::None => return Result::Err(err_name("axiom-guard", "missing axiom footprint for `", &env.names, root_nid, "`")),
        };
        let cid = scc_id_of[idx];
        for a_i in 0usize..scc_axioms[cid].len() {
            let ax = scc_axioms[cid][a_i];
            if !env.names.is_allowed_axiom_name(ax, env.wk.propext, env.wk.quot_sound) {
                return Result::Err(err_axiom_policy("axiom-guard", &env.names, root_nid, ax));
            }
        }
    }
    Result::Ok(())
}

// ---- Section 5: Top-Level Fast Kernel Entrypoints ---------------------------------------------------

/// Parses and verifies a base NDJSON stream into a reusable in-memory `KernelEnv`.
pub fn kernel_load_base(base_bytes: &[u8], require_full_pins: bool) -> Result<(KernelEnv, KernelCheckReport), String> with Alloc + div {
    let mut env = KernelEnv::new();
    env.exprs.enable_sharing();
    let ps = parse_ndjson_stream(base_bytes, &mut env.names, &mut env.lvls, &mut env.exprs)?;
    replay_parsed_stream(&mut env, "base", true, require_full_pins, &ps)?;
    verify_transitive_axioms(&env, false)?;
    let report = KernelCheckReport {
        decl_records: env.base_decl_records, base_consts: env.base_order.len(),
        unit_consts: 0usize, total_lines: ps.total_lines, check_us: 0u64,
    };
    Result::Ok((env, report))
}

/// Checks one unit NDJSON stream against an already-loaded base `KernelEnv`, rolling back cleanly on exit.
pub fn kernel_check_unit_on_env(env: &mut KernelEnv, unit_bytes: &[u8]) -> Result<KernelCheckReport, String> with Alloc + div {
    env.rollback_unit();
    let ps = match parse_ndjson_stream(unit_bytes, &mut env.names, &mut env.lvls, &mut env.exprs) {
        Result::Ok(p) => p,
        Result::Err(e) => { env.rollback_unit(); return Result::Err(e); }
    };
    if let Result::Err(e) = replay_parsed_stream(env, "unit", false, false, &ps) {
        env.rollback_unit(); return Result::Err(e);
    }
    if let Result::Err(e) = verify_transitive_axioms(env, true) {
        env.rollback_unit(); return Result::Err(e);
    }
    let report = KernelCheckReport {
        decl_records: env.unit_decl_records, base_consts: env.base_order.len(),
        unit_consts: env.unit_order.len(), total_lines: ps.total_lines, check_us: 0u64,
    };
    env.rollback_unit();
    Result::Ok(report)
}

/// Checks a standalone closed-stream NDJSON file (`is_base = true, require_full_pins = false`).
pub fn kernel_check_closed_stream(bytes: &[u8]) -> Result<KernelCheckReport, String> with Alloc + div {
    let mut env = KernelEnv::new();
    env.exprs.enable_sharing();
    let ps = parse_ndjson_stream(bytes, &mut env.names, &mut env.lvls, &mut env.exprs)?;
    replay_parsed_stream(&mut env, "closed-stream", true, false, &ps)?;
    verify_transitive_axioms(&env, false)?;
    Result::Ok(KernelCheckReport {
        decl_records: env.base_decl_records, base_consts: env.base_order.len(),
        unit_consts: env.base_order.len(), total_lines: ps.total_lines, check_us: 0u64,
    })
}

/// Loads a base NDJSON stream (with full definition-hash pin verification) and checks one unit stream against it.
pub fn kernel_check_unit_with_base(base_bytes: &[u8], unit_bytes: &[u8]) -> Result<KernelCheckReport, String> with Alloc + div {
    let (mut env, _base_report) = kernel_load_base(base_bytes, true)?;
    kernel_check_unit_on_env(&mut env, unit_bytes)
}
