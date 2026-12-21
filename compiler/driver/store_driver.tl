//! Disk-backed Content-Addressed Merkle Proof & Certificate Store Driver
//! (`compiler/driver/store_driver.tl`).
//!
//! Wires real `store/{schema,objects}` (`ModelInterfaceRecord`, `MachineInterfaceRecord`,
//! `CertKeyData`, `model_interface_digest`, `machine_interface_digest`, `cert_key_digest`)
//! + `std::tools::blake3` + `std::os::fs` to `--store <dir>`:
//! - Keys every `fn` and `law` item by content-addressed Merkle digests over its canonical
//!   signature, contracts, effect row, own body, pinned `Init` base digest, and exact `read_set`
//!   (closed callees contribute ONLY their sealed `model_interface_digest` &
//!   `machine_interface_digest`; `open fn` callees & `f::body` deps also contribute their body
//!   digest; unrelated items never enter the key).
//! - Persists BLAKE3-addressed proof blobs under `<dir>/objects/<hex>` and receipts under
//!   `<dir>/receipts/<key_hex>`, verifying BLAKE3 integrity on every warm read and immediately
//!   evicting any corrupted/tampered entry.
//! - Splices warm-hit NDJSON proof blobs into both `unit.ndjson` and `merged.ndjson` via a
//!   linear O(bytes) `lean4export 3.1.0` ID-shifter (`in`, `il`, `ie`) so any mix of warm hits
//!   and cold misses passes strict external kernel replay (`Replay.lean`, `lean-gen`, `nanoda`).

use crate::prove_synth::name_to_string;
use compiler::front::hir::{
    ClauseKind, EffectAtom, HirArena, HirClauseId, HirExprId, HirExprKind, HirItemId, HirItemKind,
    HirMode, HirStmtKind, HirType, IntKind, OpenScope,
};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use lang::world::World;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::os::fs::{create_dir_all, read as fs_read, remove_file, write as fs_write};
use std::tools::blake3::{Digest, Hasher as Blake3Hasher, hash as blake3_hash};
use store::schema::{
    CertKeyData, MachineInterfaceRecord, ModelInterfaceRecord, cert_key_digest,
    machine_interface_digest, model_interface_digest,
};

// ---- Hex & Little-Endian Encoding Helpers -----------------------------------------------------------

fn hex_nibble(n: u8) -> u8 {
    if n < 10u8 { 48u8 + n } else { 87u8 + n }
}

pub fn digest_to_hex(d: &Digest) -> String with Alloc {
    let bs = d.as_bytes();
    let mut out: Vec<u8> = Vec::with_capacity(64usize);
    for i in 0usize..32usize {
        let b = bs[i];
        out.push(hex_nibble((b >> 4u32) & 0xfu8));
        out.push(hex_nibble(b & 0xfu8));
    }
    match String::from_utf8(out) {
        Result::Ok(s) => s,
        Result::Err(_) => String::new(),
    }
}

fn push_u32_le(out: &mut Vec<u8>, v: u32) with Alloc {
    out.push(u8::truncate(v & 0xffu32));
    out.push(u8::truncate((v >> 8u32) & 0xffu32));
    out.push(u8::truncate((v >> 16u32) & 0xffu32));
    out.push(u8::truncate((v >> 24u32) & 0xffu32));
}

fn read_u32_le(bs: &[u8], off: usize) -> u32 {
    (bs[off] as u32)
        | ((bs[off + 1usize] as u32) << 8u32)
        | ((bs[off + 2usize] as u32) << 16u32)
        | ((bs[off + 3usize] as u32) << 24u32)
}

fn read_digest_32(bs: &[u8], off: usize) -> Digest {
    let mut arr: [u8; 32] = [0u8; 32];
    for i in 0usize..32usize {
        arr[i] = bs[off + i];
    }
    Digest::from_bytes(arr)
}

pub fn push_u32_dec_bytes(out: &mut Vec<u8>, mut v: u32) with Alloc {
    if v == 0u32 {
        out.push(48u8);
        return;
    }
    let mut tmp: [u8; 12] = [0u8; 12];
    let mut n: usize = 0usize;
    while v > 0u32
        decreases v
    {
        tmp[n] = 48u8 + u8::truncate(v % 10u32);
        v = v / 10u32;
        n += 1usize;
    }
    while n > 0usize
        decreases n
    {
        n -= 1usize;
        out.push(tmp[n]);
    }
}

// ---- Canonical Source-Slice Normalization & Per-Item Merkle Interface Hashing -----------------------

/// Feeds bytes of `src[lo..hi]` into `h`, normalizing runs of ASCII whitespace so formatting-only
/// edits outside tokens never spuriously churn hashes.
fn hash_norm_span(h: &mut Blake3Hasher, src: &[u8], lo: usize, hi: usize) {
    if lo >= hi || hi > src.len() {
        return;
    }
    let mut i = lo;
    let mut in_ws = false;
    while i < hi
        decreases hi - i
    {
        let b = src[i];
        let is_ws = b == 32u8 || b == 9u8 || b == 10u8 || b == 13u8;
        if is_ws {
            if !in_ws {
                let sp: [u8; 1] = [32u8];
                h.update(sp.as_slice());
                in_ws = true;
            }
        } else {
            let one: [u8; 1] = [b];
            h.update(one.as_slice());
            in_ws = false;
        }
        i += 1usize;
    }
}

fn hash_hir_type(h: &mut Blake3Hasher, hir: &HirArena, tid: compiler::front::hir::HirTyId, fuel: u32) with Alloc
    decreases fuel
{
    if fuel == 0u32 || (tid.index() as usize) >= hir.types.len() {
        h.update_u32_le(0xffu32);
        return;
    }
    let next = fuel - 1u32;
    match hir.ty(tid) {
        HirType::Unit => h.update_u32_le(1u32),
        HirType::Never => h.update_u32_le(2u32),
        HirType::Bool => h.update_u32_le(3u32),
        HirType::Char => h.update_u32_le(4u32),
        HirType::Str => h.update_u32_le(5u32),
        HirType::Int(ik) => {
            h.update_u32_le(6u32);
            let tag: u32 = match ik {
                IntKind::U8 => 1u32,
                IntKind::U16 => 2u32,
                IntKind::U32 => 3u32,
                IntKind::U64 => 4u32,
                IntKind::Usize => 5u32,
                IntKind::I8 => 6u32,
                IntKind::I16 => 7u32,
                IntKind::I32 => 8u32,
                IntKind::I64 => 9u32,
                IntKind::Isize => 10u32,
                IntKind::Nat => 11u32,
                IntKind::Int => 12u32,
            };
            h.update_u32_le(tag);
        }
        HirType::Ref { inner, loan_set: _ } => {
            h.update_u32_le(10u32);
            hash_hir_type(h, hir, *inner, next);
        }
        HirType::MutRef(inner) => {
            h.update_u32_le(11u32);
            hash_hir_type(h, hir, *inner, next);
        }
        HirType::RawPtr { mutable, inner } => {
            h.update_u32_le(if *mutable { 12u32 } else { 13u32 });
            hash_hir_type(h, hir, *inner, next);
        }
        HirType::Slice(elem) => {
            h.update_u32_le(14u32);
            hash_hir_type(h, hir, *elem, next);
        }
        HirType::Array { elem, len } => {
            h.update_u32_le(15u32);
            h.update_u64_le(*len);
            hash_hir_type(h, hir, *elem, next);
        }
        HirType::Tuple(elems) => {
            h.update_u32_le(16u32);
            h.update_u32_le(u32::truncate(elems.len()));
            for i in 0usize..elems.len() {
                hash_hir_type(h, hir, elems[i], next);
            }
        }
        HirType::Adt { item, args } => {
            h.update_u32_le(17u32);
            if (item.index() as usize) < hir.items.len() {
                let nm = name_to_string(&hir.item(*item).name);
                h.update(nm.as_bytes());
            }
            h.update_u32_le(u32::truncate(args.len()));
            for i in 0usize..args.len() {
                hash_hir_type(h, hir, args[i], next);
            }
        }
        HirType::GenericParam(gid) => {
            h.update_u32_le(18u32);
            h.update_u32_le(gid.index());
        }
        _ => h.update_u32_le(19u32),
    }
}

fn hash_effect_row(h: &mut Blake3Hasher, hir: &HirArena, row: compiler::front::hir::HirRowId) with Alloc {
    if (row.index() as usize) >= hir.rows.len() {
        h.update_u32_le(0u32);
        return;
    }
    let hr = hir.row(row);
    h.update_u32_le(u32::truncate(hr.atoms.len()));
    for i in 0usize..hr.atoms.len() {
        match &hr.atoms[i] {
            EffectAtom::Div => h.update_u32_le(1u32),
            EffectAtom::Trap => h.update_u32_le(2u32),
            EffectAtom::Named { effect_id, args: _ } => {
                h.update_u32_le(3u32);
                if (effect_id.index() as usize) < hir.items.len() {
                    let nm = name_to_string(&hir.item(*effect_id).name);
                    h.update(nm.as_bytes());
                }
            }
            EffectAtom::RowVar(v) => {
                h.update_u32_le(4u32);
                h.update_u32_le(v.index());
            }
            EffectAtom::AssocEffect { .. } => h.update_u32_le(5u32),
            EffectAtom::DropOf(_) => h.update_u32_le(6u32),
        }
    }
}

fn hash_clauses(h: &mut Blake3Hasher, hir: &HirArena, src: &[u8], clauses: &[HirClauseId]) {
    h.update_u32_le(u32::truncate(clauses.len()));
    for i in 0usize..clauses.len() {
        let cid = clauses[i];
        if (cid.index() as usize) < hir.clauses.len() {
            let cl = hir.clause(cid);
            let ctag: u32 = match cl.kind {
                ClauseKind::Requires => 1u32,
                ClauseKind::Ensures => 2u32,
                ClauseKind::OkIf => 3u32,
                ClauseKind::Exits => 4u32,
                ClauseKind::Decreases => 5u32,
                ClauseKind::Invariant => 6u32,
            };
            h.update_u32_le(ctag);
            let ex = hir.expr(cl.expr);
            let lo = ex.span.col as usize;
            let hi = lo + (ex.span.len as usize);
            hash_norm_span(h, src, lo, hi);
        }
    }
}

fn collect_expr_callees(
    hir: &HirArena,
    eid: HirExprId,
    out: &mut Vec<usize>,
    fuel: u32,
) with Alloc
    decreases fuel
{
    if fuel == 0u32 || (eid.index() as usize) >= hir.exprs.len() {
        return;
    }
    let next = fuel - 1u32;
    match &hir.expr(eid).kind {
        HirExprKind::ItemRef { item, .. } => {
            let idx = item.index() as usize;
            if idx < hir.items.len() {
                out.push(idx);
            }
        }
        HirExprKind::Call { callee, args, .. } => {
            let idx = callee.index() as usize;
            if idx < hir.items.len() {
                out.push(idx);
            }
            for i in 0usize..args.len() {
                collect_expr_callees(hir, args[i].0, out, next);
            }
        }
        HirExprKind::Perform { args, .. } => {
            for i in 0usize..args.len() {
                collect_expr_callees(hir, args[i].0, out, next);
            }
        }
        HirExprKind::CallValue { callee_expr, args } => {
            collect_expr_callees(hir, *callee_expr, out, next);
            for i in 0usize..args.len() {
                collect_expr_callees(hir, args[i].0, out, next);
            }
        }
        HirExprKind::Binary { lhs, rhs, .. } => {
            collect_expr_callees(hir, *lhs, out, next);
            collect_expr_callees(hir, *rhs, out, next);
        }
        HirExprKind::Unary { operand, .. } => collect_expr_callees(hir, *operand, out, next),
        HirExprKind::Cast { expr, .. } | HirExprKind::GhostBlock(expr) | HirExprKind::Field { base: expr, .. } => {
            collect_expr_callees(hir, *expr, out, next);
        }
        HirExprKind::Index { base, index } => {
            collect_expr_callees(hir, *base, out, next);
            collect_expr_callees(hir, *index, out, next);
        }
        HirExprKind::StructLit { fields, .. } => {
            for i in 0usize..fields.len() {
                collect_expr_callees(hir, fields[i].1, out, next);
            }
        }
        HirExprKind::TupleLit(es) | HirExprKind::ArrayLit(es) => {
            for i in 0usize..es.len() {
                collect_expr_callees(hir, es[i], out, next);
            }
        }
        HirExprKind::Block { stmts, tail } => {
            for i in 0usize..stmts.len() {
                let sid = stmts[i];
                if (sid.index() as usize) < hir.stmts.len() {
                    match &hir.stmt(sid).kind {
                        HirStmtKind::Let { init, .. } => {
                            collect_expr_callees(hir, *init, out, next);
                        }
                        HirStmtKind::Expr { expr: e, .. }
                        | HirStmtKind::Assert { prop: e, .. }
                        | HirStmtKind::GhostStmt(e)
                        | HirStmtKind::Defer(e) => {
                            collect_expr_callees(hir, *e, out, next);
                        }
                        _ => {}
                    }
                }
            }
            if let Option::Some(te) = tail {
                collect_expr_callees(hir, *te, out, next);
            }
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            collect_expr_callees(hir, *cond, out, next);
            collect_expr_callees(hir, *then_branch, out, next);
            if let Option::Some(ee) = else_branch {
                collect_expr_callees(hir, *ee, out, next);
            }
        }
        HirExprKind::Match { scrutinee, arms } => {
            collect_expr_callees(hir, *scrutinee, out, next);
            for i in 0usize..arms.len() {
                collect_expr_callees(hir, arms[i].body, out, next);
            }
        }
        HirExprKind::While { cond, body, invariants, .. } => {
            collect_expr_callees(hir, *cond, out, next);
            collect_expr_callees(hir, *body, out, next);
            for i in 0usize..invariants.len() {
                let cid = invariants[i];
                if (cid.index() as usize) < hir.clauses.len() {
                    collect_expr_callees(hir, hir.clause(cid).expr, out, next);
                }
            }
        }
        HirExprKind::Loop { body, invariants, .. } => {
            collect_expr_callees(hir, *body, out, next);
            for i in 0usize..invariants.len() {
                let cid = invariants[i];
                if (cid.index() as usize) < hir.clauses.len() {
                    collect_expr_callees(hir, hir.clause(cid).expr, out, next);
                }
            }
        }
        HirExprKind::For { iter_expr, body, invariants, .. } => {
            collect_expr_callees(hir, *iter_expr, out, next);
            collect_expr_callees(hir, *body, out, next);
            for i in 0usize..invariants.len() {
                let cid = invariants[i];
                if (cid.index() as usize) < hir.clauses.len() {
                    collect_expr_callees(hir, hir.clause(cid).expr, out, next);
                }
            }
        }
        HirExprKind::Return { value: Option::Some(e) } | HirExprKind::Break { value: Option::Some(e), .. } => {
            collect_expr_callees(hir, *e, out, next);
        }
        HirExprKind::Quant { body, .. } => collect_expr_callees(hir, *body, out, next),
        HirExprKind::Returns { call, expected, .. } => {
            collect_expr_callees(hir, *call, out, next);
            collect_expr_callees(hir, *expected, out, next);
        }
        HirExprKind::Handle { scrutinee, arms, .. } => {
            collect_expr_callees(hir, *scrutinee, out, next);
            for i in 0usize..arms.len() {
                collect_expr_callees(hir, arms[i].body, out, next);
            }
        }
        _ => {}
    }
}

/// Also scan ASCII identifiers inside a clause/body span against known `hir.items` names so
/// references in `by crush([f::body])` or unresolved spec calls are faithfully captured in `read_set`.
fn scan_span_item_refs(
    hir: &HirArena,
    src: &[u8],
    lo: usize,
    hi: usize,
    self_idx: usize,
    out_refs: &mut Vec<usize>,
    out_body_deps: &mut Vec<usize>,
) with Alloc {
    if lo >= hi || hi > src.len() {
        return;
    }
    let mut i = lo;
    while i < hi
        decreases hi - i
    {
        let b = src[i];
        let is_start = (65u8 <= b && b <= 90u8) || (97u8 <= b && b <= 122u8) || b == 95u8;
        if is_start {
            let start = i;
            i += 1usize;
            while i < hi
                decreases hi - i
            {
                let c = src[i];
                let ok = (48u8 <= c && c <= 57u8) || (65u8 <= c && c <= 90u8) || (97u8 <= c && c <= 122u8) || c == 95u8;
                if ok { i += 1usize; } else { break; }
            }
            let ident_len = i - start;
            let is_body_dep = (i + 6usize <= hi)
                && src[i] == 58u8 && src[i + 1usize] == 58u8
                && src[i + 2usize] == 98u8 && src[i + 3usize] == 111u8
                && src[i + 4usize] == 100u8 && src[i + 5usize] == 121u8;
            // Match against other `fn` items in this module
            for k in 0usize..hir.items.len() {
                if k == self_idx {
                    continue;
                }
                match &hir.items[k].kind {
                    HirItemKind::Fn { .. } => {
                        let kn = name_to_string(&hir.items[k].name);
                        let kb = kn.as_bytes();
                        if kb.len() == ident_len {
                            let mut eq = true;
                            for j in 0usize..ident_len {
                                if kb[j] != src[start + j] {
                                    eq = false;
                                    break;
                                }
                            }
                            if eq {
                                out_refs.push(k);
                                if is_body_dep {
                                    out_body_deps.push(k);
                                }
                                break;
                            }
                        }
                    }
                    _ => {}
                }
            }
        } else {
            i += 1usize;
        }
    }
}

fn vec_contains_usize(xs: &[usize], v: usize) -> bool {
    for i in 0usize..xs.len() {
        if xs[i] == v {
            return true;
        }
    }
    false
}

/// Content-addressed Merkle summary for one `HirItem` (`fn` or `law`).
pub struct ItemMerkleInfo {
    pub item_idx: usize,
    pub item_name: String,
    pub stable_id: u64,
    pub is_open: bool,
    pub model_iface_digest: Digest,
    pub mach_iface_digest: Digest,
    pub body_digest: Digest,
    pub proof_key: Digest,
}

impl Drop for ItemMerkleInfo {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ItemMerkleInfo {
            item_idx: _,
            item_name,
            stable_id: _,
            is_open: _,
            model_iface_digest: _,
            mach_iface_digest: _,
            body_digest: _,
            proof_key: _,
        } = self;
        let _ = item_name;
    }
}

fn stable_fun_id_from_name(unit_ns: &str, item_name: &str) -> u64 {
    let mut h = Blake3Hasher::new();
    h.update(unit_ns.as_bytes());
    h.update(b"::");
    h.update(item_name.as_bytes());
    let d = h.finalize();
    let bs = d.as_bytes();
    (bs[0usize] as u64)
        | ((bs[1usize] as u64) << 8u32)
        | ((bs[2usize] as u64) << 16u32)
        | ((bs[3usize] as u64) << 24u32)
        | ((bs[4usize] as u64) << 32u32)
        | ((bs[5usize] as u64) << 40u32)
        | ((bs[6usize] as u64) << 48u32)
        | ((bs[7usize] as u64) << 56u32)
}

/// Computes content-addressed `ModelInterfaceRecord`, `MachineInterfaceRecord`, and `CertKeyData`
/// digests (using real `store::schema::{model_interface_digest, machine_interface_digest,
/// cert_key_digest}`) for every item in `hir`.
pub fn compute_unit_merkle_keys(
    unit_ns: &str,
    hir: &HirArena,
    src: &[u8],
    base_digest: &Digest,
) -> Vec<ItemMerkleInfo> with Alloc {
    let n = hir.items.len();
    let mut infos: Vec<ItemMerkleInfo> = Vec::with_capacity(n);

    // Pass 1: Compute per-item sealed `ModelInterfaceRecord`, `MachineInterfaceRecord`, and `body_digest`.
    for i in 0usize..n {
        let it = &hir.items[i];
        let iname = name_to_string(&it.name);
        let sid = stable_fun_id_from_name(unit_ns, iname.as_str());
        let mut sig_h = Blake3Hasher::new();
        let mut ctr_h = Blake3Hasher::new();
        let mut row_h = Blake3Hasher::new();
        let mut mod_h = Blake3Hasher::new();
        let mut body_h = Blake3Hasher::new();
        let mut is_open = false;

        sig_h.update(iname.as_bytes());
        match &it.kind {
            HirItemKind::Fn { mode, open_scope, params, ret_ty, row, clauses, body, parent_impl, .. } => {
                sig_h.update(b":fn:");
                if let Option::Some(pid) = parent_impl {
                    sig_h.update_u32_le(pid.index());
                }
                let mtag: u32 = match mode { HirMode::Exec => 1u32, HirMode::Ghost => 2u32 };
                sig_h.update_u32_le(mtag);
                is_open = *open_scope != OpenScope::Closed;
                sig_h.update_u32_le(u32::truncate(params.len()));
                for pi in 0usize..params.len() {
                    let lid = params[pi];
                    if (lid.index() as usize) < hir.locals.len() {
                        hash_hir_type(&mut sig_h, hir, hir.local(lid).ty, 16u32);
                    }
                }
                hash_hir_type(&mut sig_h, hir, *ret_ty, 16u32);
                hash_clauses(&mut ctr_h, hir, src, clauses.as_slice());
                hash_effect_row(&mut row_h, hir, *row);
                mod_h.update_u32_le(mtag);
                hash_hir_type(&mut mod_h, hir, *ret_ty, 16u32);
                if let Option::Some(bid) = body {
                    if (bid.index() as usize) < hir.bodies.len() {
                        let root = hir.body(*bid).root;
                        if (root.index() as usize) < hir.exprs.len() {
                            let sp = hir.expr(root).span;
                            let lo = sp.col as usize;
                            let hi = lo + (sp.len as usize);
                            hash_norm_span(&mut body_h, src, lo, hi);
                        }
                    }
                }
            }
            HirItemKind::Law { params, row, clauses, body, .. } => {
                sig_h.update(b":law:");
                sig_h.update_u32_le(u32::truncate(params.len()));
                for pi in 0usize..params.len() {
                    let lid = params[pi];
                    if (lid.index() as usize) < hir.locals.len() {
                        hash_hir_type(&mut sig_h, hir, hir.local(lid).ty, 16u32);
                    }
                }
                hash_clauses(&mut ctr_h, hir, src, clauses.as_slice());
                hash_effect_row(&mut row_h, hir, *row);
                mod_h.update(b"law_prop");
                if let Option::Some(bid) = body {
                    if (bid.index() as usize) < hir.bodies.len() {
                        let root = hir.body(*bid).root;
                        if (root.index() as usize) < hir.exprs.len() {
                            let sp = hir.expr(root).span;
                            let lo = sp.col as usize;
                            let hi = lo + (sp.len as usize);
                            hash_norm_span(&mut body_h, src, lo, hi);
                        }
                    }
                }
            }
            _ => {
                sig_h.update(b":other");
            }
        }

        let sig_d = sig_h.finalize();
        let ctr_d = ctr_h.finalize();
        let row_d = row_h.finalize();
        let mod_d = mod_h.finalize();
        let body_d = body_h.finalize();

        let model_rec = ModelInterfaceRecord {
            fun_id: sid,
            signature_hash: sig_d.copy(),
            contracts_hash: ctr_d.copy(),
            effect_row_hash: row_d.copy(),
            model_type_hash: mod_d.copy(),
            is_open_in_scope: is_open,
            payload: Vec::new(),
        };
        let mach_rec = MachineInterfaceRecord {
            fun_id: sid,
            footprint_hash: row_d.copy(),
            conv_hash: sig_d.copy(),
            layout_hash: mod_d.copy(),
            contract_hash: ctr_d.copy(),
            payload: Vec::new(),
        };
        let m_dig = model_interface_digest(&model_rec);
        let mach_dig = machine_interface_digest(&mach_rec);

        infos.push(ItemMerkleInfo {
            item_idx: i,
            item_name: iname,
            stable_id: sid,
            is_open,
            model_iface_digest: m_dig,
            mach_iface_digest: mach_dig,
            body_digest: body_d,
            proof_key: Digest::ZERO,
        });
    }

    // Pass 2: Compute each item's `CertKeyData` -> `store::schema::cert_key_digest` using its exact `read_set`!
    for i in 0usize..n {
        let it = &hir.items[i];
        let mut refs: Vec<usize> = Vec::new();
        let mut body_deps: Vec<usize> = Vec::new();
        match &it.kind {
            HirItemKind::Fn { clauses, body, .. } => {
                for ci in 0usize..clauses.len() {
                    let cid = clauses[ci];
                    if (cid.index() as usize) < hir.clauses.len() {
                        let e = hir.clause(cid).expr;
                        collect_expr_callees(hir, e, &mut refs, 64u32);
                        let sp = hir.expr(e).span;
                        let lo = sp.col as usize;
                        let hi = lo + (sp.len as usize);
                        scan_span_item_refs(hir, src, lo, hi, i, &mut refs, &mut body_deps);
                    }
                }
                if let Option::Some(bid) = body {
                    if (bid.index() as usize) < hir.bodies.len() {
                        let e = hir.body(*bid).root;
                        collect_expr_callees(hir, e, &mut refs, 64u32);
                        let sp = hir.expr(e).span;
                        let lo = sp.col as usize;
                        let hi = lo + (sp.len as usize);
                        scan_span_item_refs(hir, src, lo, hi, i, &mut refs, &mut body_deps);
                    }
                }
            }
            HirItemKind::Law { clauses, body, body_dep_targets, .. } => {
                for bi in 0usize..body_dep_targets.len() {
                    let bidx = body_dep_targets[bi].index() as usize;
                    if bidx < n && bidx != i {
                        refs.push(bidx);
                        body_deps.push(bidx);
                    }
                }
                for ci in 0usize..clauses.len() {
                    let cid = clauses[ci];
                    if (cid.index() as usize) < hir.clauses.len() {
                        let e = hir.clause(cid).expr;
                        collect_expr_callees(hir, e, &mut refs, 64u32);
                        let sp = hir.expr(e).span;
                        let lo = sp.col as usize;
                        let hi = lo + (sp.len as usize);
                        scan_span_item_refs(hir, src, lo, hi, i, &mut refs, &mut body_deps);
                    }
                }
                if let Option::Some(bid) = body {
                    if (bid.index() as usize) < hir.bodies.len() {
                        let e = hir.body(*bid).root;
                        collect_expr_callees(hir, e, &mut refs, 64u32);
                        let sp = hir.expr(e).span;
                        let lo = sp.col as usize;
                        let hi = lo + (sp.len as usize);
                        scan_span_item_refs(hir, src, lo, hi, i, &mut refs, &mut body_deps);
                    }
                }
            }
            _ => {}
        }

        // Deduplicate & sort callee dependencies by `stable_id` (canonical Merkle order)
        let mut uniq_refs: Vec<usize> = Vec::new();
        for ri in 0usize..refs.len() {
            let r = refs[ri];
            if r != i && r < n && !vec_contains_usize(uniq_refs.as_slice(), r) {
                uniq_refs.push(r);
            }
        }
        for a in 1usize..uniq_refs.len() {
            let key_idx = uniq_refs[a];
            let key_sid = infos[key_idx].stable_id;
            let mut b = a;
            while b > 0usize && infos[uniq_refs[b - 1usize]].stable_id > key_sid
                decreases b
            {
                let prev = uniq_refs[b - 1usize];
                uniq_refs.update(b, |slot| *slot = prev);
                b -= 1usize;
            }
            uniq_refs.update(b, |slot| *slot = key_idx);
        }

        let mut callees: Vec<(u64, Digest)> = Vec::new();
        let mut inlined_callees: Vec<(u64, Digest)> = Vec::new();
        let mut rules: Vec<Digest> = Vec::new();
        for ui in 0usize..uniq_refs.len() {
            let ci = uniq_refs[ui];
            // Closed callees contribute ONLY sealed `mach_iface_digest` + `model_iface_digest`!
            callees.push((infos[ci].stable_id, infos[ci].mach_iface_digest.copy()));
            rules.push(infos[ci].model_iface_digest.copy());
            // Open callees or explicit `f::body` deps ALSO contribute `body_digest`!
            if infos[ci].is_open || vec_contains_usize(body_deps.as_slice(), ci) {
                inlined_callees.push((infos[ci].stable_id, infos[ci].body_digest.copy()));
            }
        }

        let mut ch_h = Blake3Hasher::new();
        ch_h.update(b"tactile-merkle-store-v1:");
        ch_h.update(unit_ns.as_bytes());
        ch_h.update(base_digest.as_bytes().as_slice());
        let checker_d = ch_h.finalize();

        let ck = CertKeyData {
            fa: infos[i].model_iface_digest.copy(),
            fb: infos[i].body_digest.copy(),
            w: infos[i].mach_iface_digest.copy(),
            callees,
            inlined_callees,
            rules,
            checker: checker_d,
        };
        let pkey = cert_key_digest(&ck);
        infos.update(i, |slot| { slot.proof_key = pkey; });
    }

    infos
}

// ---- Proof Blob & Receipt Serialization + Disk-Backed Integrity-Verified Store ----------------------

pub struct CachedItemProof {
    pub base_in: u32,
    pub base_il: u32,
    pub base_ie: u32,
    pub obs_count: u32,
    pub laws_count: u32,
    pub thms_count: u32,
    pub unit_records: Vec<u8>,
    pub merged_suffix: Vec<u8>,
}

impl Drop for CachedItemProof {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CachedItemProof {
            base_in: _,
            base_il: _,
            base_ie: _,
            obs_count: _,
            laws_count: _,
            thms_count: _,
            unit_records,
            merged_suffix,
        } = self;
        let _ = (unit_records, merged_suffix);
    }
}

pub enum StoreLookup {
    Hit(CachedItemProof),
    Miss,
    Tampered,
}

impl Drop for StoreLookup {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            StoreLookup::Hit(p) => { let _ = p; }
            StoreLookup::Miss | StoreLookup::Tampered => {}
        }
    }
}

pub fn strip_meta_line(ndjson: &[u8]) -> &[u8] {
    if ndjson.len() >= 8usize && ndjson[0usize] == 123u8 && ndjson[1usize] == 34u8 && ndjson[2usize] == 109u8 {
        // Starts with `{"m` (`{"meta":...}`) — advance past first `\n`
        for i in 0usize..ndjson.len() {
            if ndjson[i] == 10u8 {
                return &ndjson[(i + 1usize)..ndjson.len()];
            }
        }
    }
    ndjson
}

pub fn write_ndjson_meta_header(out: &mut Vec<u8>) with Alloc {
    out.extend_from_slice(
        b"{\"meta\":{\"exporter\":{\"name\":\"tactile-export\",\"version\":\"2.0.0\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"4.35.0\",\"version\":\"4.35.0\"}}}\n",
    );
}

fn encode_proof_blob(
    base_in: u32,
    base_il: u32,
    base_ie: u32,
    obs_count: u32,
    laws_count: u32,
    thms_count: u32,
    unit_ndjson: &[u8],
    merged_suffix: &[u8],
) -> Vec<u8> with Alloc {
    let unit_body = strip_meta_line(unit_ndjson);
    let mut out: Vec<u8> = Vec::with_capacity(36usize + unit_body.len() + merged_suffix.len());
    out.extend_from_slice(b"TLMS");
    push_u32_le(&mut out, base_in);
    push_u32_le(&mut out, base_il);
    push_u32_le(&mut out, base_ie);
    push_u32_le(&mut out, obs_count);
    push_u32_le(&mut out, laws_count);
    push_u32_le(&mut out, thms_count);
    push_u32_le(&mut out, u32::truncate(unit_body.len()));
    push_u32_le(&mut out, u32::truncate(merged_suffix.len()));
    out.extend_from_slice(unit_body);
    out.extend_from_slice(merged_suffix);
    out
}

fn decode_proof_blob(bs: &[u8]) -> Option<CachedItemProof> with Alloc {
    if bs.len() < 36usize {
        return Option::None;
    }
    if bs[0usize] != 84u8 || bs[1usize] != 76u8 || bs[2usize] != 77u8 || bs[3usize] != 83u8 {
        return Option::None;
    }
    let base_in = read_u32_le(bs, 4usize);
    let base_il = read_u32_le(bs, 8usize);
    let base_ie = read_u32_le(bs, 12usize);
    let obs_count = read_u32_le(bs, 16usize);
    let laws_count = read_u32_le(bs, 20usize);
    let thms_count = read_u32_le(bs, 24usize);
    let ulen = read_u32_le(bs, 28usize) as usize;
    let mlen = read_u32_le(bs, 32usize) as usize;
    if 36usize + ulen + mlen != bs.len() {
        return Option::None;
    }
    let mut unit_records: Vec<u8> = Vec::with_capacity(ulen);
    unit_records.extend_from_slice(&bs[36usize..(36usize + ulen)]);
    let mut merged_suffix: Vec<u8> = Vec::with_capacity(mlen);
    merged_suffix.extend_from_slice(&bs[(36usize + ulen)..bs.len()]);
    Option::Some(CachedItemProof {
        base_in,
        base_il,
        base_ie,
        obs_count,
        laws_count,
        thms_count,
        unit_records,
        merged_suffix,
    })
}

fn encode_receipt(
    item_key: &Digest,
    blob_digest: &Digest,
    base_digest: &Digest,
    obs_count: u32,
    laws_count: u32,
    thms_count: u32,
) -> Vec<u8> with Alloc {
    let mut out: Vec<u8> = Vec::with_capacity(112usize);
    out.extend_from_slice(b"TLRC");
    out.extend_from_slice(item_key.as_bytes().as_slice());
    out.extend_from_slice(blob_digest.as_bytes().as_slice());
    out.extend_from_slice(base_digest.as_bytes().as_slice());
    push_u32_le(&mut out, obs_count);
    push_u32_le(&mut out, laws_count);
    push_u32_le(&mut out, thms_count);
    out
}

fn store_path_join(dir: &str, sub: &str, hex: &str) -> String with Alloc {
    let mut p = String::from_str(dir);
    p.push('/');
    p.push_str(sub);
    p.push('/');
    p.push_str(hex);
    p
}

pub fn ensure_store_dirs(store_dir: &str) with Alloc + World {
    let mut objs = String::from_str(store_dir);
    objs.push_str("/objects");
    let mut rcps = String::from_str(store_dir);
    rcps.push_str("/receipts");
    let _ = create_dir_all(objs.as_str());
    let _ = create_dir_all(rcps.as_str());
}

/// Looks up `item_key` in `<store_dir>/receipts/<key_hex>` and verifies the BLAKE3 digest of
/// `<store_dir>/objects/<blob_hex>` on read. On tamper/mismatch, immediately evicts the corrupted
/// files and returns `StoreLookup::Tampered`.
pub fn store_lookup_item(
    store_dir: &str,
    item_key: &Digest,
    base_digest: &Digest,
) -> StoreLookup with Alloc + div + World {
    let khex = digest_to_hex(item_key);
    let rpath = store_path_join(store_dir, "receipts", khex.as_str());
    let rbytes = match fs_read(rpath.as_str()) {
        Result::Ok(b) => b,
        Result::Err(_) => return StoreLookup::Miss,
    };
    if rbytes.len() != 112usize
        || rbytes[0usize] != 84u8 || rbytes[1usize] != 76u8 || rbytes[2usize] != 82u8 || rbytes[3usize] != 67u8
    {
        let _ = remove_file(rpath.as_str());
        return StoreLookup::Tampered;
    }
    let rec_key = read_digest_32(rbytes.as_slice(), 4usize);
    let blob_dig = read_digest_32(rbytes.as_slice(), 36usize);
    let rec_base = read_digest_32(rbytes.as_slice(), 68usize);
    if !rec_key.eq(item_key) || !rec_base.eq(base_digest) {
        let _ = remove_file(rpath.as_str());
        return StoreLookup::Tampered;
    }
    let bhex = digest_to_hex(&blob_dig);
    let opath = store_path_join(store_dir, "objects", bhex.as_str());
    let obytes = match fs_read(opath.as_str()) {
        Result::Ok(b) => b,
        Result::Err(_) => {
            let _ = remove_file(rpath.as_str());
            return StoreLookup::Miss;
        }
    };
    // Strict BLAKE3 content-addressing integrity check on read!
    let actual_dig = blake3_hash(obytes.as_slice());
    if !actual_dig.eq(&blob_dig) {
        let _ = remove_file(opath.as_str());
        let _ = remove_file(rpath.as_str());
        return StoreLookup::Tampered;
    }
    match decode_proof_blob(obytes.as_slice()) {
        Option::Some(proof) => StoreLookup::Hit(proof),
        Option::None => {
            let _ = remove_file(opath.as_str());
            let _ = remove_file(rpath.as_str());
            StoreLookup::Tampered
        }
    }
}

/// Persists a BLAKE3-verified proof blob and receipt to `<store_dir>/{objects,receipts}`.
pub fn store_put_item(
    store_dir: &str,
    item_key: &Digest,
    base_digest: &Digest,
    base_in: u32,
    base_il: u32,
    base_ie: u32,
    obs_count: u32,
    laws_count: u32,
    thms_count: u32,
    unit_ndjson: &[u8],
    merged_suffix: &[u8],
) with Alloc + div + World {
    let blob = encode_proof_blob(
        base_in, base_il, base_ie, obs_count, laws_count, thms_count, unit_ndjson, merged_suffix,
    );
    let blob_dig = blake3_hash(blob.as_slice());
    let bhex = digest_to_hex(&blob_dig);
    let opath = store_path_join(store_dir, "objects", bhex.as_str());
    let _ = fs_write(opath.as_str(), blob.as_slice());

    let rec = encode_receipt(item_key, &blob_dig, base_digest, obs_count, laws_count, thms_count);
    let khex = digest_to_hex(item_key);
    let rpath = store_path_join(store_dir, "receipts", khex.as_str());
    let _ = fs_write(rpath.as_str(), rec.as_slice());
}

// ---- Hash-Consed Deduplicating `lean4export 3.1.0` NDJSON ID-Shifting Splicer -----------------------

/// Tracks dense `in`, `il`, `ie` watermarks and canonical hash-cons tables across spliced NDJSON
/// fragments so `unit.ndjson` and `merged.ndjson` never emit duplicate `Name`, `Level`, or `Expr`
/// records (required by `nanoda_bin`, `lean-gen`, and `Replay.lean`).
pub struct NdjsonDedupSplicer {
    pub cur_in: u32,
    pub cur_il: u32,
    pub cur_ie: u32,
    pub in_dedup: HashMap<Digest, u32>,
    pub il_dedup: HashMap<Digest, u32>,
    pub ie_dedup: HashMap<Digest, u32>,
    pub decl_dedup: HashMap<Digest, bool>,
}

impl Drop for NdjsonDedupSplicer {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let NdjsonDedupSplicer { cur_in: _, cur_il: _, cur_ie: _, in_dedup, il_dedup, ie_dedup, decl_dedup } = self;
        let _ = (in_dedup, il_dedup, ie_dedup, decl_dedup);
    }
}

impl NdjsonDedupSplicer {
    pub fn new(start_in: u32, start_il: u32, start_ie: u32) -> NdjsonDedupSplicer with Alloc {
        NdjsonDedupSplicer {
            cur_in: start_in,
            cur_il: start_il,
            cur_ie: start_ie,
            in_dedup: HashMap::<Digest, u32>::new(),
            il_dedup: HashMap::<Digest, u32>::new(),
            ie_dedup: HashMap::<Digest, u32>::new(),
            decl_dedup: HashMap::<Digest, bool>::new(),
        }
    }
}

fn bytes_eq_lit(bs: &[u8], lo: usize, hi: usize, lit: &[u8]) -> bool {
    if hi - lo != lit.len() {
        return false;
    }
    for i in 0usize..lit.len() {
        if bs[lo + i] != lit[i] {
            return false;
        }
    }
    true
}

/// Classifies a JSON object key into ID namespace: `1 = in`, `2 = il`, `3 = ie`, `0 = non-ID`.
fn classify_ndjson_key(bs: &[u8], lo: usize, hi: usize) -> u8 {
    if bytes_eq_lit(bs, lo, hi, b"in")
        || bytes_eq_lit(bs, lo, hi, b"pre")
        || bytes_eq_lit(bs, lo, hi, b"param")
        || bytes_eq_lit(bs, lo, hi, b"name")
        || bytes_eq_lit(bs, lo, hi, b"typeName")
        || bytes_eq_lit(bs, lo, hi, b"levelParams")
        || bytes_eq_lit(bs, lo, hi, b"all")
        || bytes_eq_lit(bs, lo, hi, b"induct")
        || bytes_eq_lit(bs, lo, hi, b"ctor")
        || bytes_eq_lit(bs, lo, hi, b"ctors")
    {
        return 1u8;
    }
    if bytes_eq_lit(bs, lo, hi, b"il")
        || bytes_eq_lit(bs, lo, hi, b"succ")
        || bytes_eq_lit(bs, lo, hi, b"sort")
        || bytes_eq_lit(bs, lo, hi, b"max")
        || bytes_eq_lit(bs, lo, hi, b"imax")
        || bytes_eq_lit(bs, lo, hi, b"us")
    {
        return 2u8;
    }
    if bytes_eq_lit(bs, lo, hi, b"ie")
        || bytes_eq_lit(bs, lo, hi, b"fn")
        || bytes_eq_lit(bs, lo, hi, b"arg")
        || bytes_eq_lit(bs, lo, hi, b"type")
        || bytes_eq_lit(bs, lo, hi, b"body")
        || bytes_eq_lit(bs, lo, hi, b"value")
        || bytes_eq_lit(bs, lo, hi, b"struct")
        || bytes_eq_lit(bs, lo, hi, b"rhs")
    {
        return 3u8;
    }
    0u8
}

pub fn remap_id(val: u32, kind: u8, base_in: u32, base_il: u32, base_ie: u32, in_map: &HashMap<u32, u32>, il_map: &HashMap<u32, u32>, ie_map: &HashMap<u32, u32>) -> u32 {
    if kind == 1u8 {
        if val > 0u32 && val >= base_in {
            if let Option::Some(m) = in_map.get(&val) { return *m; }
        }
        return val;
    }
    if kind == 2u8 {
        if val > 0u32 && val >= base_il {
            if let Option::Some(m) = il_map.get(&val) { return *m; }
        }
        return val;
    }
    if kind == 3u8 {
        if val >= base_ie {
            if let Option::Some(m) = ie_map.get(&val) { return *m; }
        }
        return val;
    }
    val
}

pub fn rewrite_json_segment_remapped(
    out: &mut Vec<u8>,
    seg: &[u8],
    base_in: u32,
    base_il: u32,
    base_ie: u32,
    in_map: &HashMap<u32, u32>,
    il_map: &HashMap<u32, u32>,
    ie_map: &HashMap<u32, u32>,
) with Alloc {
    let n = seg.len();
    let mut i: usize = 0usize;
    let mut cur_key_kind: u8 = 0u8;
    let mut in_array = false;
    while i < n
        decreases n - i
    {
        let b = seg[i];
        if b == 34u8 {
            let start = i + 1usize;
            out.push(34u8);
            i += 1usize;
            while i < n
                decreases n - i
            {
                let c = seg[i];
                out.push(c);
                i += 1usize;
                if c == 92u8 && i < n {
                    out.push(seg[i]);
                    i += 1usize;
                } else if c == 34u8 {
                    break;
                }
            }
            let end = if i > 0usize { i - 1usize } else { start };
            let mut k_col = i;
            while k_col < n && seg[k_col] == 32u8
                decreases n - k_col
            {
                k_col += 1usize;
            }
            if k_col < n && seg[k_col] == 58u8 {
                cur_key_kind = classify_ndjson_key(seg, start, end);
                in_array = false;
            }
        } else if b == 91u8 {
            in_array = true;
            out.push(b);
            i += 1usize;
        } else if b == 93u8 {
            in_array = false;
            cur_key_kind = 0u8;
            out.push(b);
            i += 1usize;
        } else if b == 123u8 || b == 125u8 || b == 10u8 {
            cur_key_kind = 0u8;
            in_array = false;
            out.push(b);
            i += 1usize;
        } else if b == 44u8 {
            if !in_array {
                cur_key_kind = 0u8;
            }
            out.push(b);
            i += 1usize;
        } else if 48u8 <= b && b <= 57u8 {
            let mut val: u32 = 0u32;
            let num_start = i;
            while i < n && 48u8 <= seg[i] && seg[i] <= 57u8
                decreases n - i
            {
                val = val * 10u32 + ((seg[i] - 48u8) as u32);
                i += 1usize;
            }
            if cur_key_kind != 0u8 {
                let mapped = remap_id(val, cur_key_kind, base_in, base_il, base_ie, in_map, il_map, ie_map);
                push_u32_dec_bytes(out, mapped);
            } else {
                out.extend_from_slice(&seg[num_start..i]);
            }
        } else {
            out.push(b);
            i += 1usize;
        }
    }
}

fn parse_u32_prefix(bs: &[u8], lo: usize, hi: usize) -> u32 {
    let mut v: u32 = 0u32;
    for i in lo..hi {
        let b = bs[i];
        if 48u8 <= b && b <= 57u8 {
            v = v * 10u32 + ((b - 48u8) as u32);
        }
    }
    v
}

/// Splices a `lean4export 3.1.0` NDJSON record block (exported starting at `base_in/base_il/base_ie`)
/// into `out` with full hash-consed deduplication & ID remapping across `in`, `il`, and `ie`.
pub fn splice_ndjson_dedup(
    out: &mut Vec<u8>,
    records: &[u8],
    base_in: u32,
    base_il: u32,
    base_ie: u32,
    splicer: &mut NdjsonDedupSplicer,
) with Alloc {
    if records.len() == 0usize {
        return;
    }
    let mut in_map = HashMap::<u32, u32>::new();
    let mut il_map = HashMap::<u32, u32>::new();
    let mut ie_map = HashMap::<u32, u32>::new();
    let mut rest_buf: Vec<u8> = Vec::with_capacity(256usize);

    let n = records.len();
    let mut pos: usize = 0usize;
    while pos < n
        decreases n - pos
    {
        let line_start = pos;
        while pos < n && records[pos] != 10u8
            decreases n - pos
        {
            pos += 1usize;
        }
        let line_end = pos;
        if pos < n && records[pos] == 10u8 {
            pos += 1usize;
        }
        if line_end <= line_start + 6usize {
            continue;
        }
        let line = &records[line_start..line_end];
        // Classify record head emitted by `export/ndjson.tl`: `{"in":`, `{"il":`, `{"ie":`, or decl (`{"thm":` etc.)
        let is_in = line[0usize] == 123u8 && line[1usize] == 34u8 && line[2usize] == 105u8
            && line[3usize] == 110u8 && line[4usize] == 34u8 && line[5usize] == 58u8;
        let is_il = line[0usize] == 123u8 && line[1usize] == 34u8 && line[2usize] == 105u8
            && line[3usize] == 108u8 && line[4usize] == 34u8 && line[5usize] == 58u8;
        let is_ie = line[0usize] == 123u8 && line[1usize] == 34u8 && line[2usize] == 105u8
            && line[3usize] == 101u8 && line[4usize] == 34u8 && line[5usize] == 58u8;

        if is_in || is_il || is_ie {
            let mut comma: usize = 6usize;
            while comma < line.len() && line[comma] != 44u8
                decreases line.len() - comma
            {
                comma += 1usize;
            }
            if comma >= line.len() {
                continue;
            }
            let local_id = parse_u32_prefix(line, 6usize, comma);
            rest_buf.clear();
            rewrite_json_segment_remapped(
                &mut rest_buf,
                &line[(comma + 1usize)..line.len()],
                base_in,
                base_il,
                base_ie,
                &in_map,
                &il_map,
                &ie_map,
            );
            let rest_dig = blake3_hash(rest_buf.as_slice());
            if is_in {
                if let Option::Some(existing) = splicer.in_dedup.get(&rest_dig) {
                    let _ = in_map.insert(local_id, *existing);
                } else {
                    let nid = splicer.cur_in;
                    splicer.cur_in += 1u32;
                    let _ = splicer.in_dedup.insert(rest_dig, nid);
                    let _ = in_map.insert(local_id, nid);
                    out.extend_from_slice(b"{\"in\":");
                    push_u32_dec_bytes(out, nid);
                    out.push(44u8);
                    out.extend_from_slice(rest_buf.as_slice());
                    out.push(10u8);
                }
            } else if is_il {
                if let Option::Some(existing) = splicer.il_dedup.get(&rest_dig) {
                    let _ = il_map.insert(local_id, *existing);
                } else {
                    let nid = splicer.cur_il;
                    splicer.cur_il += 1u32;
                    let _ = splicer.il_dedup.insert(rest_dig, nid);
                    let _ = il_map.insert(local_id, nid);
                    out.extend_from_slice(b"{\"il\":");
                    push_u32_dec_bytes(out, nid);
                    out.push(44u8);
                    out.extend_from_slice(rest_buf.as_slice());
                    out.push(10u8);
                }
            } else {
                if let Option::Some(existing) = splicer.ie_dedup.get(&rest_dig) {
                    let _ = ie_map.insert(local_id, *existing);
                } else {
                    let nid = splicer.cur_ie;
                    splicer.cur_ie += 1u32;
                    let _ = splicer.ie_dedup.insert(rest_dig, nid);
                    let _ = ie_map.insert(local_id, nid);
                    out.extend_from_slice(b"{\"ie\":");
                    push_u32_dec_bytes(out, nid);
                    out.push(44u8);
                    out.extend_from_slice(rest_buf.as_slice());
                    out.push(10u8);
                }
            }
        } else {
            // Declaration line (`{"thm":...}` / `{"def":...}`): remap all IDs and deduplicate by declaration name!
            rest_buf.clear();
            rewrite_json_segment_remapped(
                &mut rest_buf,
                line,
                base_in,
                base_il,
                base_ie,
                &in_map,
                &il_map,
                &ie_map,
            );
            // Extract `"name":<digits>` slice as canonical declaration key so no duplicate decl is ever emitted
            let mut dkey_start: usize = 0usize;
            let mut dkey_end: usize = rest_buf.len();
            if rest_buf.len() > 16usize {
                for j in 0usize..(rest_buf.len() - 7usize) {
                    if rest_buf[j] == 34u8 && rest_buf[j + 1usize] == 110u8 && rest_buf[j + 2usize] == 97u8
                        && rest_buf[j + 3usize] == 109u8 && rest_buf[j + 4usize] == 101u8
                        && rest_buf[j + 5usize] == 34u8 && rest_buf[j + 6usize] == 58u8
                    {
                        dkey_start = j + 7usize;
                        let mut k = dkey_start;
                        while k < rest_buf.len() && 48u8 <= rest_buf[k] && rest_buf[k] <= 57u8
                            decreases rest_buf.len() - k
                        {
                            k += 1usize;
                        }
                        dkey_end = k;
                        break;
                    }
                }
            }
            let dkey = blake3_hash(&rest_buf.as_slice()[dkey_start..dkey_end]);
            if !splicer.decl_dedup.contains_key(&dkey) {
                let _ = splicer.decl_dedup.insert(dkey, true);
                out.extend_from_slice(rest_buf.as_slice());
                out.push(10u8);
            }
        }
    }
}
