//! Structured `NameArena`, indexed `ExprArena`, kernel declaration types, exact definition
//! hashing (`encodeConstantInfo`), and strict `lean4export 3.1.0` NDJSON parser (`kernel/expr.tl`).
//!
//! Zero explicit lifetime parameters, zero FFI, zero upward crate edges (`lang`, `std`, `tcb`,
//! `crate::*` only). All deep expression traversals are stack-safe iterative heap-workstack DAG
//! algorithms immune to stack overflow and exponential sharing blowup.

use crate::bignat::BigNat;
use crate::level::{LVL_ZERO, LevelArena, LevelNode};
use crate::pins::{
    kernel_name_len, kernel_name_seg_is_num, kernel_name_seg_is_str, pin_def_hash, pin_kernel_name,
};
use lang::bool::bool;
use lang::char::char;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Nat;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::str::validate_utf8;
use tcb::checker::precheck::sha256_bytes;
use tcb::spec::prims::{
    Digest256, KernelName, WELL_KNOWN_COUNT, bytes_eq, digest256_eq, well_known_at,
    well_known_entry,
};

// ---- Small scalar & formatting helpers --------------------------------------------------------------

fn expr_max_u32(a: u32, b: u32) -> (r: u32)
    ensures (r as Nat) == crate::spec::level::nat_max(a as Nat, b as Nat)
{ if a >= b { a } else { b } }
fn sat_sub_u32(a: u32, b: u32) -> (r: u32)
    ensures (r as Nat) == crate::proofs::expr_sound::nat_sat_sub(a as Nat, b as Nat)
{ if a >= b { a - b } else { 0u32 } }
fn pack_u32_pair(a: u32, b: u32) -> u64 {
    let lo = a ^ b.wrapping_mul(0x9e37_79b9u32);
    ((b as u64) << 32u32) | (lo as u64)
}
fn push_u32_le(out: &mut Vec<u8>, v: u32) with Alloc {
    out.push(u8::truncate(v)); out.push(u8::truncate(v >> 8u32));
    out.push(u8::truncate(v >> 16u32)); out.push(u8::truncate(v >> 24u32));
}
fn push_u64_le(out: &mut Vec<u8>, v: u64) with Alloc { push_u32_le(out, u32::truncate(v)); push_u32_le(out, u32::truncate(v >> 32u32)); }
fn push_len_bytes(out: &mut Vec<u8>, bs: &[u8]) with Alloc { push_u32_le(out, u32::truncate(bs.len())); out.extend_from_slice(bs); }
fn push_u64_dec(out: &mut String, v: u64) with Alloc {
    if v == 0u64 { out.push_str("0"); return; }
    let (mut tmp, mut n, mut x) = ([0u8; 20], 0usize, v);
    while x > 0u64 decreases x { tmp[n] = u8::truncate(x % 10u64) + b'0'; n += 1usize; x = x / 10u64; }
    while n > 0usize decreases n { n -= 1usize; if let Option::Some(ch) = char::from_u32(tmp[n] as u32) { out.push(ch); } }
}
fn err_line(line: u64, msg: &str) -> String with Alloc {
    let mut s = String::from_str("line "); push_u64_dec(&mut s, line); s.push_str(": "); s.push_str(msg); s
}
fn err_line_id(line: u64, prefix: &str, id: u64, suffix: &str) -> String with Alloc {
    let mut s = err_line(line, prefix); push_u64_dec(&mut s, id); s.push_str(suffix); s
}

// ---- Section 1: Structured `NameArena` (O(1) u32 Name Equality) -------------------------------------

pub const NAME_ANON: u32 = 0u32;

pub enum NameNode { Anon, Str(u32, String), Num(u32, u64) }
impl Drop for NameNode {
    effect E = Alloc;
    fn drop(self) with Alloc { match self { NameNode::Str(_, s) => { let _ = s; } _ => {} } }
}

pub struct NameArena { pub nodes: Vec<NameNode>, intern_str: HashMap<String, u32>, intern_num: HashMap<String, u32> }
impl Drop for NameArena {
    effect E = Alloc;
    fn drop(self) with Alloc { let NameArena { nodes, intern_str, intern_num } = self; let _ = (nodes, intern_str, intern_num); }
}

impl NameArena {
    pub fn new() -> NameArena with Alloc {
        let mut nodes: Vec<NameNode> = Vec::with_capacity(64usize); nodes.push(NameNode::Anon);
        NameArena { nodes, intern_str: HashMap::new(), intern_num: HashMap::new() }
    }
    pub fn mk_str(&mut self, pre: u32, s: &str) -> u32 with Alloc {
        let mut key = String::with_capacity(s.len() + 12usize);
        push_u64_dec(&mut key, pre as u64); key.push_str("|"); key.push_str(s);
        if let Option::Some(id) = self.intern_str.get(&key) { return *id; }
        let id = u32::truncate(self.nodes.len());
        self.nodes.push(NameNode::Str(pre, String::from_str(s)));
        let _ = self.intern_str.insert(key, id);
        id
    }
    pub fn mk_num(&mut self, pre: u32, i: u64) -> u32 with Alloc {
        let mut key = String::with_capacity(32usize);
        push_u64_dec(&mut key, pre as u64); key.push_str("#"); push_u64_dec(&mut key, i);
        if let Option::Some(id) = self.intern_num.get(&key) { return *id; }
        let id = u32::truncate(self.nodes.len());
        self.nodes.push(NameNode::Num(pre, i));
        let _ = self.intern_num.insert(key, id);
        id
    }
    pub fn mk_path1(&mut self, a: &str) -> u32 with Alloc { self.mk_str(NAME_ANON, a) }
    pub fn mk_path2(&mut self, a: &str, b: &str) -> u32 with Alloc { let p = self.mk_str(NAME_ANON, a); self.mk_str(p, b) }
    pub fn format_name(&self, id: u32) -> String with Alloc {
        let (mut chain, mut cur): (Vec<u32>, u32) = (Vec::new(), id);
        for _ in 0usize..self.nodes.len() {
            if cur == NAME_ANON || (cur as usize) >= self.nodes.len() { break; }
            chain.push(cur);
            cur = match &self.nodes[cur as usize] { NameNode::Anon => NAME_ANON, NameNode::Str(p, _) | NameNode::Num(p, _) => *p };
        }
        if chain.is_empty() { return String::from_str("[anonymous]"); }
        let (mut out, mut i) = (String::new(), chain.len());
        while i > 0usize decreases i {
            i -= 1usize;
            if !out.is_empty() { out.push_str("."); }
            match &self.nodes[chain[i] as usize] { NameNode::Anon => {} NameNode::Str(_, s) => out.push_str(s.as_str()), NameNode::Num(_, n) => push_u64_dec(&mut out, *n) }
        }
        out
    }
    pub fn is_allowed_axiom_name(&self, id: u32, nid_propext: u32, nid_quot_sound: u32) -> (r: bool)
        ensures r <==> (id == nid_propext || id == nid_quot_sound)
    { if id == nid_propext || id == nid_quot_sound { true } else { false } }
    pub fn matches_kernel_name(&self, id: u32, target: &KernelName) -> bool {
        let (mut rem, mut cur) = (kernel_name_len(target) as usize, id);
        if rem == 0usize || rem > 4usize || (cur as usize) >= self.nodes.len() { return false; }
        while rem > 0usize decreases rem {
            if cur == NAME_ANON || (cur as usize) >= self.nodes.len() { return false; }
            rem -= 1usize;
            let (ok, pre) = match &self.nodes[cur as usize] {
                NameNode::Str(p, s) => (kernel_name_seg_is_str(target, rem, s.as_bytes()), *p),
                NameNode::Num(p, n) => (kernel_name_seg_is_num(target, rem, *n), *p),
                NameNode::Anon => (false, NAME_ANON),
            };
            if !ok { return false; }
            cur = pre;
        }
        cur == NAME_ANON
    }
    /// Exact byte-for-byte match with `Replay.lean` `encodeName` (stack-safe iterative).
    pub fn encode_name_pin(&self, id: u32, out: &mut Vec<u8>) with Alloc {
        let (mut chain, mut cur): (Vec<u32>, u32) = (Vec::new(), id);
        for _ in 0usize..self.nodes.len() {
            if cur == NAME_ANON || (cur as usize) >= self.nodes.len() { break; }
            chain.push(cur);
            cur = match &self.nodes[cur as usize] {
                NameNode::Anon => NAME_ANON,
                NameNode::Str(p, _) => { out.push(0x01u8); *p }
                NameNode::Num(p, _) => { out.push(0x02u8); *p }
            };
        }
        out.push(0x00u8);
        let mut i = chain.len();
        while i > 0usize decreases i {
            i -= 1usize;
            match &self.nodes[chain[i] as usize] { NameNode::Anon => {} NameNode::Str(_, s) => push_len_bytes(out, s.as_bytes()), NameNode::Num(_, n) => push_u64_le(out, *n) }
        }
    }
}

// ---- Section 2: Compact Indexed `ExprArena` + Stack-Safe Iterative DAG Operations -------------------

pub const BVAR_MAX_EXCLUSIVE: u32 = 4294967295u32;
pub const BI_DEFAULT: u8 = 0u8;
pub const BI_IMPLICIT: u8 = 1u8;
pub const BI_STRICT_IMPLICIT: u8 = 2u8;
pub const BI_INST_IMPLICIT: u8 = 3u8;

pub enum ExprNode {
    BVar(u32), FVar(u32), Sort(u32), Const(u32, Vec<u32>), App(u32, u32),
    Lam(u32, u32, u32, u8), ForallE(u32, u32, u32, u8), LetE(u32, u32, u32, u32, bool),
    LitNat(BigNat), LitStr(String), MData(u32), Proj(u32, u32, u32),
}
impl Drop for ExprNode {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self { ExprNode::Const(_, us) => { let _ = us; } ExprNode::LitNat(n) => { let _ = n; } ExprNode::LitStr(s) => { let _ = s; } _ => {} }
    }
}

pub struct ExprMeta { pub loose_bvar_range: u32, pub has_fvar: bool, pub has_lvl_param: bool }
impl Copy for ExprMeta { fn copy(&self) -> ExprMeta { ExprMeta { loose_bvar_range: self.loose_bvar_range, has_fvar: self.has_fvar, has_lvl_param: self.has_lvl_param } } }
impl Clone for ExprMeta { fn clone(&self) -> (c: ExprMeta) ensures c == *self { *self } }

struct WorkFrame { e: u32, off: u32, post: bool }
impl Copy for WorkFrame { fn copy(&self) -> WorkFrame { WorkFrame { e: self.e, off: self.off, post: self.post } } }
impl Clone for WorkFrame { fn clone(&self) -> (c: WorkFrame) ensures c == *self { *self } }

/// SplitMix64's finalizer.
fn mix_u64(x: u64) -> u64 {
    let mut z = x.wrapping_add(0x9e37_79b9_7f4a_7c15u64);
    z = (z ^ (z >> 30u32)).wrapping_mul(0xbf58_476d_1ce4_e5b9u64);
    z = (z ^ (z >> 27u32)).wrapping_mul(0x94d0_49bb_1331_11ebu64);
    z ^ (z >> 31u32)
}
fn hash_pair(h: u64, a: u32, b: u32) -> u64 { mix_u64(h ^ (((a as u64) << 32u32) | (b as u64))) }

/// Hash of a node over every field, its children by id.
fn node_hash(n: &ExprNode) -> u64 {
    match n {
        ExprNode::BVar(i) => hash_pair(1u64, *i, 0u32),
        ExprNode::FVar(i) => hash_pair(2u64, *i, 0u32),
        ExprNode::Sort(l) => hash_pair(3u64, *l, 0u32),
        ExprNode::Const(c, us) => {
            let mut h = hash_pair(4u64, *c, u32::truncate(us.len()));
            for i in 0usize..us.len() { h = hash_pair(h, us[i], 0u32); }
            h
        }
        ExprNode::App(f, a) => hash_pair(5u64, *f, *a),
        ExprNode::Lam(nm, t, b, bi) => hash_pair(hash_pair(6u64, *nm, *bi as u32), *t, *b),
        ExprNode::ForallE(nm, t, b, bi) => hash_pair(hash_pair(7u64, *nm, *bi as u32), *t, *b),
        ExprNode::LetE(nm, t, v, b, nd) => hash_pair(hash_pair(hash_pair(8u64, *nm, if *nd { 1u32 } else { 0u32 }), *t, *v), *b, 0u32),
        ExprNode::LitNat(v) => {
            let mut h = mix_u64(9u64);
            for i in 0usize..v.limbs.len() { h = hash_pair(h, v.limbs[i], 0u32); }
            h
        }
        ExprNode::LitStr(s) => {
            let (bs, mut h) = (s.as_bytes(), mix_u64(10u64));
            for i in 0usize..bs.len() { h = mix_u64(h ^ (bs[i] as u64)); }
            h
        }
        ExprNode::MData(i) => hash_pair(11u64, *i, 0u32),
        ExprNode::Proj(t, i, s) => hash_pair(hash_pair(12u64, *t, *i), *s, 0u32),
    }
}

/// Whether two nodes agree in every field: binder names and infos, levels as written and children
/// by id, so that one may stand for the other wherever it occurs.
fn node_same(x: &ExprNode, y: &ExprNode) -> bool {
    match (x, y) {
        (ExprNode::BVar(i), ExprNode::BVar(j)) | (ExprNode::FVar(i), ExprNode::FVar(j))
        | (ExprNode::Sort(i), ExprNode::Sort(j)) | (ExprNode::MData(i), ExprNode::MData(j)) => *i == *j,
        (ExprNode::Const(c1, u1), ExprNode::Const(c2, u2)) => {
            if *c1 != *c2 || u1.len() != u2.len() { return false; }
            for i in 0usize..u1.len() { if u1[i] != u2[i] { return false; } }
            true
        }
        (ExprNode::App(f1, a1), ExprNode::App(f2, a2)) => *f1 == *f2 && *a1 == *a2,
        (ExprNode::Lam(n1, t1, b1, i1), ExprNode::Lam(n2, t2, b2, i2))
        | (ExprNode::ForallE(n1, t1, b1, i1), ExprNode::ForallE(n2, t2, b2, i2)) => *n1 == *n2 && *t1 == *t2 && *b1 == *b2 && *i1 == *i2,
        (ExprNode::LetE(n1, t1, v1, b1, d1), ExprNode::LetE(n2, t2, v2, b2, d2)) => *n1 == *n2 && *t1 == *t2 && *v1 == *v2 && *b1 == *b2 && *d1 == *d2,
        (ExprNode::LitNat(v1), ExprNode::LitNat(v2)) => BigNat::eq_bn(v1, v2),
        (ExprNode::LitStr(s1), ExprNode::LitStr(s2)) => bytes_eq(s1.as_bytes(), s2.as_bytes()),
        (ExprNode::Proj(t1, i1, s1), ExprNode::Proj(t2, i2, s2)) => *t1 == *t2 && *i1 == *i2 && *s1 == *s2,
        _ => false,
    }
}

pub struct ExprArena {
    pub nodes: Vec<ExprNode>,
    pub meta: Vec<ExprMeta>,
    work_stack: Vec<WorkFrame>,
    memo0: Vec<(u32, u32)>,
    memo_epoch: u32,
    memo_off: HashMap<u64, u64>,
    /// The hash-consing table of a `sharing` arena: `(hash << 32) | (id + 1)`, zero when empty.
    shared: Vec<u64>,
    shared_len: usize,
    sharing: bool,
}
impl Drop for ExprArena {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ExprArena { nodes, meta, work_stack, memo0, memo_epoch: _, memo_off, shared, shared_len: _, sharing: _ } = self;
        let _ = (nodes, meta, work_stack, memo0, memo_off, shared);
    }
}

impl ExprArena {
    pub fn new() -> ExprArena with Alloc {
        ExprArena {
            nodes: Vec::with_capacity(256usize),
            meta: Vec::with_capacity(256usize),
            work_stack: Vec::with_capacity(64usize),
            memo0: Vec::new(),
            memo_epoch: 1u32,
            memo_off: HashMap::new(),
            shared: Vec::new(),
            shared_len: 0usize,
            sharing: false,
        }
    }
    /// From here on a node equal to one already built is not added again, so equal expressions have
    /// one id and are found equal, and found in every cache keyed on ids, without traversal.
    pub fn enable_sharing(&mut self) { self.sharing = true; }

    fn grow_shared(&mut self) with Alloc {
        let cap = if self.shared.len() == 0usize { 1024usize } else { self.shared.len() * 2usize };
        let mut next: Vec<u64> = Vec::with_capacity(cap);
        for _ in 0usize..cap { next.push(0u64); }
        let mask = cap - 1usize;
        for i in 0usize..self.shared.len() {
            let s = self.shared[i];
            if s == 0u64 { continue; }
            let mut at = ((s >> 32u32) as usize) & mask;
            for _ in 0usize..cap {
                if next[at] == 0u64 { next[at] = s; break; }
                at = (at + 1usize) & mask;
            }
        }
        self.shared = next;
    }

    fn push_node(&mut self, node: ExprNode, m: ExprMeta) -> u32 with Alloc {
        let id = u32::truncate(self.nodes.len());
        if !self.sharing { self.nodes.push(node); self.meta.push(m); return id; }
        if self.shared_len * 2usize >= self.shared.len() { self.grow_shared(); }
        let h = node_hash(&node) >> 32u32;
        let mask = self.shared.len() - 1usize;
        let mut at = (h as usize) & mask;
        for _ in 0usize..self.shared.len() {
            let s = self.shared[at];
            if s == 0u64 { break; }
            if (s >> 32u32) == h {
                let old = u32::truncate(s) - 1u32;
                if node_same(&self.nodes[old as usize], &node) { return old; }
            }
            at = (at + 1usize) & mask;
        }
        self.shared[at] = (h << 32u32) | ((id as u64) + 1u64);
        self.shared_len += 1usize;
        self.nodes.push(node); self.meta.push(m); id
    }
    pub fn mk_bvar(&mut self, idx: u32) -> u32 with Alloc {
        let lbr = if idx < BVAR_MAX_EXCLUSIVE { idx + 1u32 } else { BVAR_MAX_EXCLUSIVE };
        self.push_node(ExprNode::BVar(idx), ExprMeta { loose_bvar_range: lbr, has_fvar: false, has_lvl_param: false })
    }
    pub fn mk_fvar(&mut self, fid: u32) -> u32 with Alloc {
        self.push_node(ExprNode::FVar(fid), ExprMeta { loose_bvar_range: 0u32, has_fvar: true, has_lvl_param: false })
    }
    pub fn mk_sort(&mut self, lvls: &LevelArena, lvl: u32) -> u32 with Alloc {
        self.push_node(ExprNode::Sort(lvl), ExprMeta { loose_bvar_range: 0u32, has_fvar: false, has_lvl_param: lvls.has_param_at(lvl) })
    }
    pub fn mk_const(&mut self, lvls: &LevelArena, name: u32, us: Vec<u32>) -> u32 with Alloc {
        let mut hp = false;
        for i in 0usize..us.len() { if lvls.has_param_at(us[i]) { hp = true; break; } }
        self.push_node(ExprNode::Const(name, us), ExprMeta { loose_bvar_range: 0u32, has_fvar: false, has_lvl_param: hp })
    }
    pub fn mk_app(&mut self, f: u32, a: u32) -> u32 with Alloc {
        let (mf, ma) = (self.meta[f as usize], self.meta[a as usize]);
        self.push_node(ExprNode::App(f, a), ExprMeta { loose_bvar_range: expr_max_u32(mf.loose_bvar_range, ma.loose_bvar_range), has_fvar: mf.has_fvar || ma.has_fvar, has_lvl_param: mf.has_lvl_param || ma.has_lvl_param })
    }
    fn binder_meta(&self, ty: u32, body: u32) -> (r: ExprMeta)
        ensures ((ty as Nat) < self.meta.view().len() && (body as Nat) < self.meta.view().len())
            ==> ((r.loose_bvar_range as Nat) == crate::spec::level::nat_max(
                    self.meta.view().index_at(ty as Nat).loose_bvar_range as Nat,
                    crate::proofs::expr_sound::nat_sat_sub(
                        self.meta.view().index_at(body as Nat).loose_bvar_range as Nat,
                        1,
                    ),
                )
                && r.has_fvar == (self.meta.view().index_at(ty as Nat).has_fvar
                    || self.meta.view().index_at(body as Nat).has_fvar)
                && r.has_lvl_param == (self.meta.view().index_at(ty as Nat).has_lvl_param
                    || self.meta.view().index_at(body as Nat).has_lvl_param))
    {
        let mt = self.meta[ty as usize];
        let mb = self.meta[body as usize];
        ExprMeta { loose_bvar_range: expr_max_u32(mt.loose_bvar_range, sat_sub_u32(mb.loose_bvar_range, 1u32)), has_fvar: mt.has_fvar || mb.has_fvar, has_lvl_param: mt.has_lvl_param || mb.has_lvl_param }
    }
    pub fn mk_lam(&mut self, name: u32, ty: u32, body: u32, bi: u8) -> u32 with Alloc {
        let m = self.binder_meta(ty, body); self.push_node(ExprNode::Lam(name, ty, body, bi), m)
    }
    pub fn mk_forall(&mut self, name: u32, ty: u32, body: u32, bi: u8) -> u32 with Alloc {
        let m = self.binder_meta(ty, body); self.push_node(ExprNode::ForallE(name, ty, body, bi), m)
    }
    pub fn mk_let(&mut self, name: u32, ty: u32, val: u32, body: u32, non_dep: bool) -> u32 with Alloc {
        let (mt, mv, mb) = (self.meta[ty as usize], self.meta[val as usize], self.meta[body as usize]);
        self.push_node(ExprNode::LetE(name, ty, val, body, non_dep), ExprMeta {
            loose_bvar_range: expr_max_u32(expr_max_u32(mt.loose_bvar_range, mv.loose_bvar_range), sat_sub_u32(mb.loose_bvar_range, 1u32)),
            has_fvar: mt.has_fvar || mv.has_fvar || mb.has_fvar, has_lvl_param: mt.has_lvl_param || mv.has_lvl_param || mb.has_lvl_param,
        })
    }
    pub fn mk_lit_nat(&mut self, n: BigNat) -> u32 with Alloc { self.push_node(ExprNode::LitNat(n), ExprMeta { loose_bvar_range: 0u32, has_fvar: false, has_lvl_param: false }) }
    pub fn mk_lit_str(&mut self, s: String) -> u32 with Alloc { self.push_node(ExprNode::LitStr(s), ExprMeta { loose_bvar_range: 0u32, has_fvar: false, has_lvl_param: false }) }
    pub fn mk_mdata(&mut self, inner: u32) -> u32 with Alloc { let m = self.meta[inner as usize]; self.push_node(ExprNode::MData(inner), m) }
    pub fn mk_proj(&mut self, type_name: u32, field_idx: u32, struct_e: u32) -> u32 with Alloc { let m = self.meta[struct_e as usize]; self.push_node(ExprNode::Proj(type_name, field_idx, struct_e), m) }

    pub fn strip_mdata(&self, e: u32) -> (r: u32)
        ensures (r as Nat) == crate::proofs::expr_sound::strip_mdata_go(self.nodes.view().len(), self.nodes.view(), e as Nat)
    {
        let mut cur = e;
        let mut rem = self.nodes.len();
        while rem > 0usize
            invariant (rem as Nat) <= self.nodes.view().len()
            invariant crate::proofs::expr_sound::strip_mdata_go(rem as Nat, self.nodes.view(), cur as Nat)
                == crate::proofs::expr_sound::strip_mdata_go(self.nodes.view().len(), self.nodes.view(), e as Nat)
            decreases rem
        {
            let next_rem = rem - 1usize;
            assert(1 <= (rem as Nat));
            assert((next_rem as Nat) + 1 == (rem as Nat));
            assert((rem as Nat) == (next_rem as Nat) + 1);
            assert(crate::proofs::expr_sound::strip_mdata_go((next_rem as Nat) + 1, self.nodes.view(), cur as Nat)
                == crate::proofs::expr_sound::strip_mdata_go(self.nodes.view().len(), self.nodes.view(), e as Nat));
            if (cur as usize) >= self.nodes.len() {
                assert(crate::proofs::expr_sound::strip_mdata_go((next_rem as Nat) + 1, self.nodes.view(), cur as Nat) == (cur as Nat));
                return cur;
            }
            match &self.nodes[cur as usize] {
                ExprNode::MData(inner) => {
                    assert(crate::proofs::expr_sound::is_mdata_node(self.nodes.view().index_at(cur as Nat)) == 1);
                    assert((crate::proofs::expr_sound::mdata_inner_id(self.nodes.view().index_at(cur as Nat)) as Nat) == (*inner as Nat));
                    assert(crate::proofs::expr_sound::strip_mdata_go((next_rem as Nat) + 1, self.nodes.view(), cur as Nat)
                        == crate::proofs::expr_sound::strip_mdata_go(next_rem as Nat, self.nodes.view(), crate::proofs::expr_sound::mdata_inner_id(self.nodes.view().index_at(cur as Nat)) as Nat));
                    assert(crate::proofs::expr_sound::strip_mdata_go(next_rem as Nat, self.nodes.view(), crate::proofs::expr_sound::mdata_inner_id(self.nodes.view().index_at(cur as Nat)) as Nat)
                        == crate::proofs::expr_sound::strip_mdata_go(next_rem as Nat, self.nodes.view(), *inner as Nat));
                    cur = *inner;
                    rem = next_rem;
                }
                _ => {
                    assert(crate::proofs::expr_sound::is_mdata_node(self.nodes.view().index_at(cur as Nat)) == 0);
                    assert(crate::proofs::expr_sound::is_mdata_node(self.nodes.view().index_at(cur as Nat)) != 1);
                    assert(crate::proofs::expr_sound::strip_mdata_go((next_rem as Nat) + 1, self.nodes.view(), cur as Nat) == (cur as Nat));
                    return cur;
                }
            }
        }
        cur
    }
    pub fn mk_app_n(&mut self, f: u32, args: &[u32]) -> u32 with Alloc {
        let mut cur = f; for i in 0usize..args.len() { cur = self.mk_app(cur, args[i]); } cur
    }
    pub fn get_app_fn_args(&self, e: u32) -> (u32, Vec<u32>) with Alloc {
        let (mut args, mut cur): (Vec<u32>, u32) = (Vec::new(), self.strip_mdata(e));
        for _ in 0usize..self.nodes.len() {
            if (cur as usize) >= self.nodes.len() { break; }
            match &self.nodes[cur as usize] { ExprNode::MData(inner) => { cur = *inner; } ExprNode::App(f, a) => { args.push(*a); cur = *f; } _ => break }
        }
        let n = args.len();
        let mut lo = 0usize;
        let mut hi = n;
        while lo + 1usize < hi decreases hi - lo {
            hi -= 1usize;
            let tmp = args[lo];
            args[lo] = args[hi];
            args[hi] = tmp;
            lo += 1usize;
        }
        (cur, args)
    }

    fn begin_memo(&mut self, orig_len: usize) -> u32 with Alloc {
        if self.memo_epoch < 0xffff_fff0u32 {
            self.memo_epoch += 1u32;
        } else {
            for i in 0usize..self.memo0.len() { self.memo0[i] = (0u32, 0u32); }
            self.memo_off.clear();
            self.memo_epoch = 1u32;
        }
        if self.memo0.len() < orig_len {
            self.memo0.reserve(orig_len - self.memo0.len());
            let mut n = self.memo0.len();
            while n < orig_len decreases orig_len - n {
                self.memo0.push((0u32, 0u32));
                n += 1usize;
            }
        }
        self.memo_epoch
    }

    fn memo_get_cur(&self, e: u32, off: u32, ep: u32) -> u32 {
        if off == 0u32 {
            let idx = e as usize;
            if idx < self.memo0.len() && self.memo0[idx].0 == ep { self.memo0[idx].1 } else { e }
        } else {
            match self.memo_off.get(&pack_u32_pair(e, off)) {
                Option::Some(v) => if (*v >> 32u32) == (ep as u64) { u32::truncate(*v) } else { e },
                Option::None => e,
            }
        }
    }

    fn push_compound_filtered(&mut self, e: u32, off: u32, inc: u32, mode: u8) -> bool with Alloc {
        let (mut k, mut a, mut b, mut c) = (0u8, 0u32, 0u32, 0u32);
        match &self.nodes[e as usize] {
            ExprNode::App(f, arg) => { k = 1u8; a = *f; b = *arg; }
            ExprNode::Lam(_, ty, body, _) | ExprNode::ForallE(_, ty, body, _) => { k = 2u8; a = *ty; b = *body; }
            ExprNode::LetE(_, ty, val, body, _) => { k = 3u8; a = *ty; b = *val; c = *body; }
            ExprNode::MData(inner) => { k = 4u8; a = *inner; }
            ExprNode::Proj(_, _, s) => { k = 4u8; a = *s; }
            _ => return false,
        }
        self.work_stack.push(WorkFrame { e, off, post: true });
        if mode == 0u8 {
            if k == 1u8 {
                if self.meta[b as usize].loose_bvar_range > off { self.work_stack.push(WorkFrame { e: b, off, post: false }); }
                if self.meta[a as usize].loose_bvar_range > off { self.work_stack.push(WorkFrame { e: a, off, post: false }); }
            } else if k == 2u8 {
                let boff = off + inc;
                if self.meta[b as usize].loose_bvar_range > boff { self.work_stack.push(WorkFrame { e: b, off: boff, post: false }); }
                if self.meta[a as usize].loose_bvar_range > off { self.work_stack.push(WorkFrame { e: a, off, post: false }); }
            } else if k == 3u8 {
                let boff = off + inc;
                if self.meta[c as usize].loose_bvar_range > boff { self.work_stack.push(WorkFrame { e: c, off: boff, post: false }); }
                if self.meta[b as usize].loose_bvar_range > off { self.work_stack.push(WorkFrame { e: b, off, post: false }); }
                if self.meta[a as usize].loose_bvar_range > off { self.work_stack.push(WorkFrame { e: a, off, post: false }); }
            } else {
                if self.meta[a as usize].loose_bvar_range > off { self.work_stack.push(WorkFrame { e: a, off, post: false }); }
            }
        } else if mode == 1u8 {
            if k == 1u8 {
                if self.meta[b as usize].has_fvar { self.work_stack.push(WorkFrame { e: b, off, post: false }); }
                if self.meta[a as usize].has_fvar { self.work_stack.push(WorkFrame { e: a, off, post: false }); }
            } else if k == 2u8 {
                if self.meta[b as usize].has_fvar { self.work_stack.push(WorkFrame { e: b, off: off + inc, post: false }); }
                if self.meta[a as usize].has_fvar { self.work_stack.push(WorkFrame { e: a, off, post: false }); }
            } else if k == 3u8 {
                if self.meta[c as usize].has_fvar { self.work_stack.push(WorkFrame { e: c, off: off + inc, post: false }); }
                if self.meta[b as usize].has_fvar { self.work_stack.push(WorkFrame { e: b, off, post: false }); }
                if self.meta[a as usize].has_fvar { self.work_stack.push(WorkFrame { e: a, off, post: false }); }
            } else {
                if self.meta[a as usize].has_fvar { self.work_stack.push(WorkFrame { e: a, off, post: false }); }
            }
        } else {
            if k == 1u8 {
                if self.meta[b as usize].has_lvl_param { self.work_stack.push(WorkFrame { e: b, off: 0u32, post: false }); }
                if self.meta[a as usize].has_lvl_param { self.work_stack.push(WorkFrame { e: a, off: 0u32, post: false }); }
            } else if k == 2u8 {
                if self.meta[b as usize].has_lvl_param { self.work_stack.push(WorkFrame { e: b, off: 0u32, post: false }); }
                if self.meta[a as usize].has_lvl_param { self.work_stack.push(WorkFrame { e: a, off: 0u32, post: false }); }
            } else if k == 3u8 {
                if self.meta[c as usize].has_lvl_param { self.work_stack.push(WorkFrame { e: c, off: 0u32, post: false }); }
                if self.meta[b as usize].has_lvl_param { self.work_stack.push(WorkFrame { e: b, off: 0u32, post: false }); }
                if self.meta[a as usize].has_lvl_param { self.work_stack.push(WorkFrame { e: a, off: 0u32, post: false }); }
            } else {
                if self.meta[a as usize].has_lvl_param { self.work_stack.push(WorkFrame { e: a, off: 0u32, post: false }); }
            }
        }
        true
    }

    fn rebuild_compound_cur(&mut self, e: u32, off: u32, inc: u32, ep: u32) -> u32 with Alloc {
        let (mut k, mut a, mut b, mut c, mut d, mut bi, mut nd) = (0u8, 0u32, 0u32, 0u32, 0u32, 0u8, false);
        match &self.nodes[e as usize] {
            ExprNode::App(f, arg) => { k = 1u8; a = *f; b = *arg; }
            ExprNode::Lam(nm, ty, body, binfo) => { k = 2u8; a = *nm; b = *ty; c = *body; bi = *binfo; }
            ExprNode::ForallE(nm, ty, body, binfo) => { k = 3u8; a = *nm; b = *ty; c = *body; bi = *binfo; }
            ExprNode::LetE(nm, ty, val, body, non_dep) => { k = 4u8; a = *nm; b = *ty; c = *val; d = *body; nd = *non_dep; }
            ExprNode::MData(inner) => { k = 5u8; a = *inner; }
            ExprNode::Proj(tn, idx, s) => { k = 6u8; a = *tn; b = *idx; c = *s; }
            _ => return e,
        }
        if k == 1u8 {
            let (nf, na) = if off == 0u32 {
                let (ea, va) = self.memo0[a as usize];
                let (eb, vb) = self.memo0[b as usize];
                (if ea == ep { va } else { a }, if eb == ep { vb } else { b })
            } else {
                (self.memo_get_cur(a, off, ep), self.memo_get_cur(b, off, ep))
            };
            if nf == a && na == b { e } else { self.mk_app(nf, na) }
        } else if k == 2u8 || k == 3u8 {
            let nt = if off == 0u32 {
                let (eb, vb) = self.memo0[b as usize];
                if eb == ep { vb } else { b }
            } else { self.memo_get_cur(b, off, ep) };
            let nb = if off + inc == 0u32 {
                let (ec, vc) = self.memo0[c as usize];
                if ec == ep { vc } else { c }
            } else { self.memo_get_cur(c, off + inc, ep) };
            if nt == b && nb == c { e } else if k == 2u8 { self.mk_lam(a, nt, nb, bi) } else { self.mk_forall(a, nt, nb, bi) }
        } else if k == 4u8 {
            let nt = if off == 0u32 {
                let (eb, vb) = self.memo0[b as usize];
                if eb == ep { vb } else { b }
            } else { self.memo_get_cur(b, off, ep) };
            let nv = if off == 0u32 {
                let (ec, vc) = self.memo0[c as usize];
                if ec == ep { vc } else { c }
            } else { self.memo_get_cur(c, off, ep) };
            let nb = if off + inc == 0u32 {
                let (ed, vd) = self.memo0[d as usize];
                if ed == ep { vd } else { d }
            } else { self.memo_get_cur(d, off + inc, ep) };
            if nt == b && nv == c && nb == d { e } else { self.mk_let(a, nt, nv, nb, nd) }
        } else if k == 5u8 {
            let ni = if off == 0u32 {
                let (ea, va) = self.memo0[a as usize];
                if ea == ep { va } else { a }
            } else { self.memo_get_cur(a, off, ep) };
            if ni == a { e } else { self.mk_mdata(ni) }
        } else {
            let ns = if off == 0u32 {
                let (ec, vc) = self.memo0[c as usize];
                if ec == ep { vc } else { c }
            } else { self.memo_get_cur(c, off, ep) };
            if ns == c { e } else { self.mk_proj(a, b, ns) }
        }
    }

    fn push_compound(&self, e: u32, off: u32, inc: u32, stack: &mut Vec<WorkFrame>) -> bool with Alloc {
        match &self.nodes[e as usize] {
            ExprNode::App(f, a) => { stack.push(WorkFrame { e, off, post: true }); stack.push(WorkFrame { e: *a, off, post: false }); stack.push(WorkFrame { e: *f, off, post: false }); true }
            ExprNode::Lam(_, ty, body, _) | ExprNode::ForallE(_, ty, body, _) => { stack.push(WorkFrame { e, off, post: true }); stack.push(WorkFrame { e: *body, off: off + inc, post: false }); stack.push(WorkFrame { e: *ty, off, post: false }); true }
            ExprNode::LetE(_, ty, val, body, _) => { stack.push(WorkFrame { e, off, post: true }); stack.push(WorkFrame { e: *body, off: off + inc, post: false }); stack.push(WorkFrame { e: *val, off, post: false }); stack.push(WorkFrame { e: *ty, off, post: false }); true }
            ExprNode::MData(inner) => { stack.push(WorkFrame { e, off, post: true }); stack.push(WorkFrame { e: *inner, off, post: false }); true }
            ExprNode::Proj(_, _, s) => { stack.push(WorkFrame { e, off, post: true }); stack.push(WorkFrame { e: *s, off, post: false }); true }
            _ => false,
        }
    }
    fn rebuild_compound(&mut self, e: u32, off: u32, inc: u32, memo: &HashMap<u64, u32>) -> u32 with Alloc {
        let (mut k, mut a, mut b, mut c, mut d, mut bi, mut nd) = (0u8, 0u32, 0u32, 0u32, 0u32, 0u8, false);
        match &self.nodes[e as usize] {
            ExprNode::App(f, arg) => { k = 1u8; a = *f; b = *arg; }
            ExprNode::Lam(nm, ty, body, binfo) => { k = 2u8; a = *nm; b = *ty; c = *body; bi = *binfo; }
            ExprNode::ForallE(nm, ty, body, binfo) => { k = 3u8; a = *nm; b = *ty; c = *body; bi = *binfo; }
            ExprNode::LetE(nm, ty, val, body, non_dep) => { k = 4u8; a = *nm; b = *ty; c = *val; d = *body; nd = *non_dep; }
            ExprNode::MData(inner) => { k = 5u8; a = *inner; }
            ExprNode::Proj(tn, idx, s) => { k = 6u8; a = *tn; b = *idx; c = *s; }
            _ => return e,
        }
        if k == 1u8 {
            let nf = match memo.get(&pack_u32_pair(a, off)) { Option::Some(v) => *v, Option::None => a };
            let na = match memo.get(&pack_u32_pair(b, off)) { Option::Some(v) => *v, Option::None => b };
            if nf == a && na == b { e } else { self.mk_app(nf, na) }
        } else if k == 2u8 || k == 3u8 {
            let nt = match memo.get(&pack_u32_pair(b, off)) { Option::Some(v) => *v, Option::None => b };
            let nb = match memo.get(&pack_u32_pair(c, off + inc)) { Option::Some(v) => *v, Option::None => c };
            if nt == b && nb == c { e } else if k == 2u8 { self.mk_lam(a, nt, nb, bi) } else { self.mk_forall(a, nt, nb, bi) }
        } else if k == 4u8 {
            let nt = match memo.get(&pack_u32_pair(b, off)) { Option::Some(v) => *v, Option::None => b };
            let nv = match memo.get(&pack_u32_pair(c, off)) { Option::Some(v) => *v, Option::None => c };
            let nb = match memo.get(&pack_u32_pair(d, off + inc)) { Option::Some(v) => *v, Option::None => d };
            if nt == b && nv == c && nb == d { e } else { self.mk_let(a, nt, nv, nb, nd) }
        } else if k == 5u8 {
            let ni = match memo.get(&pack_u32_pair(a, off)) { Option::Some(v) => *v, Option::None => a };
            if ni == a { e } else { self.mk_mdata(ni) }
        } else {
            let ns = match memo.get(&pack_u32_pair(c, off)) { Option::Some(v) => *v, Option::None => c };
            if ns == c { e } else { self.mk_proj(a, b, ns) }
        }
    }

    pub fn lift_loose_bvars(&mut self, root: u32, start: u32, delta: u32) -> u32 with Alloc + div {
        if delta == 0u32 || self.meta[root as usize].loose_bvar_range <= start { return root; }
        let mut memo: HashMap<u64, u32> = HashMap::new(); let mut stack: Vec<WorkFrame> = Vec::with_capacity(16usize);
        stack.push(WorkFrame { e: root, off: start, post: false });
        loop {
            let fr = match stack.pop() { Option::Some(v) => v, Option::None => break };
            let key = pack_u32_pair(fr.e, fr.off);
            if memo.contains_key(&key) { continue; }
            if self.meta[fr.e as usize].loose_bvar_range <= fr.off { let _ = memo.insert(key, fr.e); continue; }
            if !fr.post {
                if !self.push_compound(fr.e, fr.off, 1u32, &mut stack) {
                    let mut bv: Option<u32> = Option::None;
                    if let ExprNode::BVar(idx) = &self.nodes[fr.e as usize] { bv = Option::Some(*idx); }
                    let res = match bv { Option::Some(i) => if i >= fr.off { self.mk_bvar(i + delta) } else { fr.e }, Option::None => fr.e };
                    let _ = memo.insert(key, res);
                }
            } else { let res = self.rebuild_compound(fr.e, fr.off, 1u32, &memo); let _ = memo.insert(key, res); }
        }
        match memo.get(&pack_u32_pair(root, start)) { Option::Some(r) => *r, Option::None => root }
    }

    fn instantiate_rev_iter(&mut self, root: u32, subst: &[u32], init_off: u32, ep: u32) -> u32 with Alloc + div {
        let (n, n_u32) = (subst.len(), u32::truncate(subst.len()));
        let ep_hi = (ep as u64) << 32u32;
        self.work_stack.clear();
        self.work_stack.push(WorkFrame { e: root, off: init_off, post: false });
        loop {
            let fr = match self.work_stack.pop() { Option::Some(v) => v, Option::None => break };
            if fr.off == 0u32 {
                if self.memo0[fr.e as usize].0 == ep { continue; }
            } else {
                if let Option::Some(v) = self.memo_off.get(&pack_u32_pair(fr.e, fr.off)) {
                    if (*v >> 32u32) == (ep as u64) { continue; }
                }
            }
            if self.meta[fr.e as usize].loose_bvar_range <= fr.off { continue; }
            if !fr.post {
                if !self.push_compound_filtered(fr.e, fr.off, 1u32, 0u8) {
                    let mut bv: Option<u32> = Option::None;
                    if let ExprNode::BVar(idx) = &self.nodes[fr.e as usize] { bv = Option::Some(*idx); }
                    let res = match bv {
                        Option::Some(i) => if i < fr.off { fr.e } else {
                            let k = (i - fr.off) as usize;
                            if k < n {
                                let sv = subst[n - 1usize - k];
                                if fr.off == 0u32 || self.meta[sv as usize].loose_bvar_range == 0u32 { sv } else { self.lift_loose_bvars(sv, 0u32, fr.off) }
                            } else { self.mk_bvar(i - n_u32) }
                        },
                        Option::None => fr.e,
                    };
                    if fr.off == 0u32 { self.memo0[fr.e as usize] = (ep, res); }
                    else { let _ = self.memo_off.insert(pack_u32_pair(fr.e, fr.off), ep_hi | (res as u64)); }
                }
            } else {
                let res = self.rebuild_compound_cur(fr.e, fr.off, 1u32, ep);
                if fr.off == 0u32 { self.memo0[fr.e as usize] = (ep, res); }
                else { let _ = self.memo_off.insert(pack_u32_pair(fr.e, fr.off), ep_hi | (res as u64)); }
            }
        }
        self.memo_get_cur(root, init_off, ep)
    }

    fn instantiate_rev_rec(&mut self, e: u32, subst: &[u32], off: u32, ep: u32, depth: u32) -> u32 with Alloc + div {
        if self.meta[e as usize].loose_bvar_range <= off { return e; }
        if off == 0u32 {
            let (ce, cv) = self.memo0[e as usize];
            if ce == ep { return cv; }
        } else {
            if let Option::Some(v) = self.memo_off.get(&pack_u32_pair(e, off)) {
                if (*v >> 32u32) == (ep as u64) { return u32::truncate(*v); }
            }
        }
        if depth == 0u32 { return self.instantiate_rev_iter(e, subst, off, ep); }
        let (mut k, mut a, mut b, mut c, mut d, mut bi, mut nd) = (0u8, 0u32, 0u32, 0u32, 0u32, 0u8, false);
        match &self.nodes[e as usize] {
            ExprNode::BVar(idx) => {
                let i = *idx;
                if i < off { return e; }
                let ki = (i - off) as usize;
                let n = subst.len();
                let res = if ki < n {
                    let sv = subst[n - 1usize - ki];
                    if off == 0u32 || self.meta[sv as usize].loose_bvar_range == 0u32 { sv } else { self.lift_loose_bvars(sv, 0u32, off) }
                } else { self.mk_bvar(i - u32::truncate(n)) };
                return res;
            }
            ExprNode::App(f, arg) => { k = 1u8; a = *f; b = *arg; }
            ExprNode::Lam(nm, ty, body, binfo) => { k = 2u8; a = *nm; b = *ty; c = *body; bi = *binfo; }
            ExprNode::ForallE(nm, ty, body, binfo) => { k = 3u8; a = *nm; b = *ty; c = *body; bi = *binfo; }
            ExprNode::LetE(nm, ty, val, body, non_dep) => { k = 4u8; a = *nm; b = *ty; c = *val; d = *body; nd = *non_dep; }
            ExprNode::MData(inner) => { k = 5u8; a = *inner; }
            ExprNode::Proj(tn, idx, s) => { k = 6u8; a = *tn; b = *idx; c = *s; }
            _ => return e,
        }
        let next_d = depth - 1u32;
        let res = if k == 1u8 {
            let nf = if self.meta[a as usize].loose_bvar_range > off { self.instantiate_rev_rec(a, subst, off, ep, next_d) } else { a };
            let na = if self.meta[b as usize].loose_bvar_range > off { self.instantiate_rev_rec(b, subst, off, ep, next_d) } else { b };
            if nf == a && na == b { e } else { self.mk_app(nf, na) }
        } else if k == 2u8 || k == 3u8 {
            let nt = if self.meta[b as usize].loose_bvar_range > off { self.instantiate_rev_rec(b, subst, off, ep, next_d) } else { b };
            let boff = off + 1u32;
            let nb = if self.meta[c as usize].loose_bvar_range > boff { self.instantiate_rev_rec(c, subst, boff, ep, next_d) } else { c };
            if nt == b && nb == c { e } else if k == 2u8 { self.mk_lam(a, nt, nb, bi) } else { self.mk_forall(a, nt, nb, bi) }
        } else if k == 4u8 {
            let nt = if self.meta[b as usize].loose_bvar_range > off { self.instantiate_rev_rec(b, subst, off, ep, next_d) } else { b };
            let nv = if self.meta[c as usize].loose_bvar_range > off { self.instantiate_rev_rec(c, subst, off, ep, next_d) } else { c };
            let boff = off + 1u32;
            let nb = if self.meta[d as usize].loose_bvar_range > boff { self.instantiate_rev_rec(d, subst, boff, ep, next_d) } else { d };
            if nt == b && nv == c && nb == d { e } else { self.mk_let(a, nt, nv, nb, nd) }
        } else if k == 5u8 {
            let ni = if self.meta[a as usize].loose_bvar_range > off { self.instantiate_rev_rec(a, subst, off, ep, next_d) } else { a };
            if ni == a { e } else { self.mk_mdata(ni) }
        } else {
            let ns = if self.meta[c as usize].loose_bvar_range > off { self.instantiate_rev_rec(c, subst, off, ep, next_d) } else { c };
            if ns == c { e } else { self.mk_proj(a, b, ns) }
        };
        if off == 0u32 { self.memo0[e as usize] = (ep, res); }
        else { let _ = self.memo_off.insert(pack_u32_pair(e, off), ((ep as u64) << 32u32) | (res as u64)); }
        res
    }

    pub fn instantiate_rev(&mut self, _lvls: &LevelArena, root: u32, subst: &[u32]) -> u32 with Alloc + div {
        if subst.is_empty() || self.meta[root as usize].loose_bvar_range == 0u32 { return root; }
        let (n, n_u32) = (subst.len(), u32::truncate(subst.len()));
        if let ExprNode::BVar(idx) = &self.nodes[root as usize] {
            let idx = *idx;
            let k = idx as usize;
            return if k < n { subst[n - 1usize - k] } else { self.mk_bvar(idx - n_u32) };
        }
        let orig_len = self.nodes.len();
        let ep = self.begin_memo(orig_len);
        let ans = self.instantiate_rev_rec(root, subst, 0u32, ep, 64u32);
        if self.memo_off.len() > 4096usize {
            if self.memo_off.capacity() > 16384usize { self.memo_off = HashMap::new(); }
            else { self.memo_off.clear(); }
        }
        ans
    }

    pub fn instantiate1(&mut self, lvls: &LevelArena, root: u32, val: u32) -> u32 with Alloc + div {
        let arr: [u32; 1] = [val]; self.instantiate_rev(lvls, root, arr.as_slice())
    }

    fn abstract_fvars_iter(&mut self, root: u32, fvars: &[u32], use_map: bool, fvar_pos: &HashMap<u32, u32>, init_off: u32, ep: u32) -> u32 with Alloc + div {
        let n = fvars.len();
        let ep_hi = (ep as u64) << 32u32;
        self.work_stack.clear();
        self.work_stack.push(WorkFrame { e: root, off: init_off, post: false });
        loop {
            let fr = match self.work_stack.pop() { Option::Some(v) => v, Option::None => break };
            if fr.off == 0u32 {
                if self.memo0[fr.e as usize].0 == ep { continue; }
            } else {
                if let Option::Some(v) = self.memo_off.get(&pack_u32_pair(fr.e, fr.off)) {
                    if (*v >> 32u32) == (ep as u64) { continue; }
                }
            }
            if !self.meta[fr.e as usize].has_fvar { continue; }
            if !fr.post {
                if !self.push_compound_filtered(fr.e, fr.off, 1u32, 1u8) {
                    let mut fv: Option<u32> = Option::None;
                    if let ExprNode::FVar(fid) = &self.nodes[fr.e as usize] { fv = Option::Some(*fid); }
                    let res = match fv {
                        Option::Some(fid) => {
                            let mut found: Option<u32> = Option::None;
                            if use_map {
                                if let Option::Some(ri) = fvar_pos.get(&fid) { found = Option::Some(*ri); }
                            } else {
                                for i in 0usize..n { if fvars[i] == fid { found = Option::Some(u32::truncate(n - 1usize - i)); break; } }
                            }
                            match found { Option::Some(ri) => self.mk_bvar(fr.off + ri), Option::None => fr.e }
                        }
                        Option::None => fr.e,
                    };
                    if fr.off == 0u32 { self.memo0[fr.e as usize] = (ep, res); }
                    else { let _ = self.memo_off.insert(pack_u32_pair(fr.e, fr.off), ep_hi | (res as u64)); }
                }
            } else {
                let res = self.rebuild_compound_cur(fr.e, fr.off, 1u32, ep);
                if fr.off == 0u32 { self.memo0[fr.e as usize] = (ep, res); }
                else { let _ = self.memo_off.insert(pack_u32_pair(fr.e, fr.off), ep_hi | (res as u64)); }
            }
        }
        self.memo_get_cur(root, init_off, ep)
    }

    fn abstract_fvars_rec(&mut self, e: u32, fvars: &[u32], use_map: bool, fvar_pos: &HashMap<u32, u32>, off: u32, ep: u32, depth: u32) -> u32 with Alloc + div {
        if !self.meta[e as usize].has_fvar { return e; }
        if off == 0u32 {
            let (ce, cv) = self.memo0[e as usize];
            if ce == ep { return cv; }
        } else {
            if let Option::Some(v) = self.memo_off.get(&pack_u32_pair(e, off)) {
                if (*v >> 32u32) == (ep as u64) { return u32::truncate(*v); }
            }
        }
        if depth == 0u32 { return self.abstract_fvars_iter(e, fvars, use_map, fvar_pos, off, ep); }
        let (mut k, mut a, mut b, mut c, mut d, mut bi, mut nd) = (0u8, 0u32, 0u32, 0u32, 0u32, 0u8, false);
        match &self.nodes[e as usize] {
            ExprNode::FVar(fid) => {
                let fv = *fid;
                let mut found: Option<u32> = Option::None;
                if use_map {
                    if let Option::Some(ri) = fvar_pos.get(&fv) { found = Option::Some(*ri); }
                } else {
                    let n = fvars.len();
                    for i in 0usize..n { if fvars[i] == fv { found = Option::Some(u32::truncate(n - 1usize - i)); break; } }
                }
                return match found { Option::Some(ri) => self.mk_bvar(off + ri), Option::None => e };
            }
            ExprNode::App(f, arg) => { k = 1u8; a = *f; b = *arg; }
            ExprNode::Lam(nm, ty, body, binfo) => { k = 2u8; a = *nm; b = *ty; c = *body; bi = *binfo; }
            ExprNode::ForallE(nm, ty, body, binfo) => { k = 3u8; a = *nm; b = *ty; c = *body; bi = *binfo; }
            ExprNode::LetE(nm, ty, val, body, non_dep) => { k = 4u8; a = *nm; b = *ty; c = *val; d = *body; nd = *non_dep; }
            ExprNode::MData(inner) => { k = 5u8; a = *inner; }
            ExprNode::Proj(tn, idx, s) => { k = 6u8; a = *tn; b = *idx; c = *s; }
            _ => return e,
        }
        let next_d = depth - 1u32;
        let res = if k == 1u8 {
            let nf = if self.meta[a as usize].has_fvar { self.abstract_fvars_rec(a, fvars, use_map, fvar_pos, off, ep, next_d) } else { a };
            let na = if self.meta[b as usize].has_fvar { self.abstract_fvars_rec(b, fvars, use_map, fvar_pos, off, ep, next_d) } else { b };
            if nf == a && na == b { e } else { self.mk_app(nf, na) }
        } else if k == 2u8 || k == 3u8 {
            let nt = if self.meta[b as usize].has_fvar { self.abstract_fvars_rec(b, fvars, use_map, fvar_pos, off, ep, next_d) } else { b };
            let nb = if self.meta[c as usize].has_fvar { self.abstract_fvars_rec(c, fvars, use_map, fvar_pos, off + 1u32, ep, next_d) } else { c };
            if nt == b && nb == c { e } else if k == 2u8 { self.mk_lam(a, nt, nb, bi) } else { self.mk_forall(a, nt, nb, bi) }
        } else if k == 4u8 {
            let nt = if self.meta[b as usize].has_fvar { self.abstract_fvars_rec(b, fvars, use_map, fvar_pos, off, ep, next_d) } else { b };
            let nv = if self.meta[c as usize].has_fvar { self.abstract_fvars_rec(c, fvars, use_map, fvar_pos, off, ep, next_d) } else { c };
            let nb = if self.meta[d as usize].has_fvar { self.abstract_fvars_rec(d, fvars, use_map, fvar_pos, off + 1u32, ep, next_d) } else { d };
            if nt == b && nv == c && nb == d { e } else { self.mk_let(a, nt, nv, nb, nd) }
        } else if k == 5u8 {
            let ni = if self.meta[a as usize].has_fvar { self.abstract_fvars_rec(a, fvars, use_map, fvar_pos, off, ep, next_d) } else { a };
            if ni == a { e } else { self.mk_mdata(ni) }
        } else {
            let ns = if self.meta[c as usize].has_fvar { self.abstract_fvars_rec(c, fvars, use_map, fvar_pos, off, ep, next_d) } else { c };
            if ns == c { e } else { self.mk_proj(a, b, ns) }
        };
        if off == 0u32 { self.memo0[e as usize] = (ep, res); }
        else { let _ = self.memo_off.insert(pack_u32_pair(e, off), ((ep as u64) << 32u32) | (res as u64)); }
        res
    }

    pub fn abstract_fvars(&mut self, _lvls: &LevelArena, root: u32, fvars: &[u32]) -> u32 with Alloc + div {
        if fvars.is_empty() || !self.meta[root as usize].has_fvar { return root; }
        let n = fvars.len();
        if let ExprNode::FVar(fid) = &self.nodes[root as usize] {
            let fv = *fid;
            for i in 0usize..n { if fvars[i] == fv { return self.mk_bvar(u32::truncate(n - 1usize - i)); } }
            return root;
        }
        let use_map = n > 8usize;
        let mut fvar_pos: HashMap<u32, u32> = if use_map { HashMap::with_capacity(n) } else { HashMap::new() };
        if use_map {
            for i in 0usize..n { let _ = fvar_pos.insert(fvars[i], u32::truncate(n - 1usize - i)); }
        }
        let orig_len = self.nodes.len();
        let ep = self.begin_memo(orig_len);
        let ans = self.abstract_fvars_rec(root, fvars, use_map, &fvar_pos, 0u32, ep, 64u32);
        if self.memo_off.len() > 4096usize {
            if self.memo_off.capacity() > 16384usize { self.memo_off = HashMap::new(); }
            else { self.memo_off.clear(); }
        }
        ans
    }

    fn inst_level_leaf(&mut self, lvls: &mut LevelArena, e: u32, param_nids: &[u32], vals: &[u32]) -> u32 with Alloc + div {
        let (mut kind, mut sl_or_cid, mut u_len) = (0u8, 0u32, 0usize);
        let mut small_us: [u32; 8] = [0u32; 8];
        match &self.nodes[e as usize] {
            ExprNode::Sort(l) => { kind = 1u8; sl_or_cid = *l; }
            ExprNode::Const(nid, us) => {
                kind = 2u8; sl_or_cid = *nid; u_len = us.len();
                if u_len <= 8usize { for i in 0usize..u_len { small_us[i] = us[i]; } }
            }
            _ => return e,
        }
        if kind == 1u8 {
            let nl = lvls.subst(sl_or_cid, param_nids, vals);
            return if nl == sl_or_cid { e } else { self.mk_sort(lvls, nl) };
        }
        if u_len <= 8usize {
            let mut chg = false;
            let mut out_us: [u32; 8] = [0u32; 8];
            for i in 0usize..u_len {
                let nl = lvls.subst(small_us[i], param_nids, vals);
                if nl != small_us[i] { chg = true; }
                out_us[i] = nl;
            }
            if !chg { return e; }
            let mut nus: Vec<u32> = Vec::with_capacity(u_len);
            for i in 0usize..u_len { nus.push(out_us[i]); }
            return self.mk_const(lvls, sl_or_cid, nus);
        }
        let cus = match &self.nodes[e as usize] { ExprNode::Const(_, us) => us.clone(), _ => return e };
        let (mut chg, mut nus): (bool, Vec<u32>) = (false, Vec::with_capacity(cus.len()));
        for i in 0usize..cus.len() { let nl = lvls.subst(cus[i], param_nids, vals); if nl != cus[i] { chg = true; } nus.push(nl); }
        if chg { self.mk_const(lvls, sl_or_cid, nus) } else { e }
    }

    fn inst_level_params_iter(&mut self, lvls: &mut LevelArena, root: u32, param_nids: &[u32], vals: &[u32], ep: u32) -> u32 with Alloc + div {
        self.work_stack.clear();
        self.work_stack.push(WorkFrame { e: root, off: 0u32, post: false });
        loop {
            let fr = match self.work_stack.pop() { Option::Some(v) => v, Option::None => break };
            if self.memo0[fr.e as usize].0 == ep { continue; }
            if !self.meta[fr.e as usize].has_lvl_param { continue; }
            if !fr.post {
                if !self.push_compound_filtered(fr.e, 0u32, 0u32, 2u8) {
                    let res = self.inst_level_leaf(lvls, fr.e, param_nids, vals);
                    self.memo0[fr.e as usize] = (ep, res);
                }
            } else {
                let res = self.rebuild_compound_cur(fr.e, 0u32, 0u32, ep);
                self.memo0[fr.e as usize] = (ep, res);
            }
        }
        if self.memo0[root as usize].0 == ep { self.memo0[root as usize].1 } else { root }
    }

    fn inst_level_params_rec(&mut self, lvls: &mut LevelArena, e: u32, param_nids: &[u32], vals: &[u32], ep: u32, depth: u32) -> u32 with Alloc + div {
        if !self.meta[e as usize].has_lvl_param { return e; }
        let (ce, cv) = self.memo0[e as usize];
        if ce == ep { return cv; }
        if depth == 0u32 { return self.inst_level_params_iter(lvls, e, param_nids, vals, ep); }
        let (mut k, mut a, mut b, mut c, mut d, mut bi, mut nd) = (0u8, 0u32, 0u32, 0u32, 0u32, 0u8, false);
        match &self.nodes[e as usize] {
            ExprNode::Sort(_) | ExprNode::Const(_, _) => {
                let res = self.inst_level_leaf(lvls, e, param_nids, vals);
                self.memo0[e as usize] = (ep, res);
                return res;
            }
            ExprNode::App(f, arg) => { k = 1u8; a = *f; b = *arg; }
            ExprNode::Lam(nm, ty, body, binfo) => { k = 2u8; a = *nm; b = *ty; c = *body; bi = *binfo; }
            ExprNode::ForallE(nm, ty, body, binfo) => { k = 3u8; a = *nm; b = *ty; c = *body; bi = *binfo; }
            ExprNode::LetE(nm, ty, val, body, non_dep) => { k = 4u8; a = *nm; b = *ty; c = *val; d = *body; nd = *non_dep; }
            ExprNode::MData(inner) => { k = 5u8; a = *inner; }
            ExprNode::Proj(tn, idx, s) => { k = 6u8; a = *tn; b = *idx; c = *s; }
            _ => return e,
        }
        let next_d = depth - 1u32;
        let res = if k == 1u8 {
            let nf = if self.meta[a as usize].has_lvl_param { self.inst_level_params_rec(lvls, a, param_nids, vals, ep, next_d) } else { a };
            let na = if self.meta[b as usize].has_lvl_param { self.inst_level_params_rec(lvls, b, param_nids, vals, ep, next_d) } else { b };
            if nf == a && na == b { e } else { self.mk_app(nf, na) }
        } else if k == 2u8 || k == 3u8 {
            let nt = if self.meta[b as usize].has_lvl_param { self.inst_level_params_rec(lvls, b, param_nids, vals, ep, next_d) } else { b };
            let nb = if self.meta[c as usize].has_lvl_param { self.inst_level_params_rec(lvls, c, param_nids, vals, ep, next_d) } else { c };
            if nt == b && nb == c { e } else if k == 2u8 { self.mk_lam(a, nt, nb, bi) } else { self.mk_forall(a, nt, nb, bi) }
        } else if k == 4u8 {
            let nt = if self.meta[b as usize].has_lvl_param { self.inst_level_params_rec(lvls, b, param_nids, vals, ep, next_d) } else { b };
            let nv = if self.meta[c as usize].has_lvl_param { self.inst_level_params_rec(lvls, c, param_nids, vals, ep, next_d) } else { c };
            let nb = if self.meta[d as usize].has_lvl_param { self.inst_level_params_rec(lvls, d, param_nids, vals, ep, next_d) } else { d };
            if nt == b && nv == c && nb == d { e } else { self.mk_let(a, nt, nv, nb, nd) }
        } else if k == 5u8 {
            let ni = if self.meta[a as usize].has_lvl_param { self.inst_level_params_rec(lvls, a, param_nids, vals, ep, next_d) } else { a };
            if ni == a { e } else { self.mk_mdata(ni) }
        } else {
            let ns = if self.meta[c as usize].has_lvl_param { self.inst_level_params_rec(lvls, c, param_nids, vals, ep, next_d) } else { c };
            if ns == c { e } else { self.mk_proj(a, b, ns) }
        };
        self.memo0[e as usize] = (ep, res);
        res
    }

    pub fn inst_level_params(&mut self, lvls: &mut LevelArena, root: u32, param_nids: &[u32], vals: &[u32]) -> u32 with Alloc + div {
        if param_nids.is_empty() || !self.meta[root as usize].has_lvl_param { return root; }
        match &self.nodes[root as usize] {
            ExprNode::Sort(_) | ExprNode::Const(_, _) => return self.inst_level_leaf(lvls, root, param_nids, vals),
            _ => {}
        }
        let orig_len = self.nodes.len();
        let ep = self.begin_memo(orig_len);
        self.inst_level_params_rec(lvls, root, param_nids, vals, ep, 64u32)
    }

    pub fn expr_eqv(&self, lvls: &mut LevelArena, a: u32, b: u32) -> bool with Alloc + div {
        let mut visited: HashMap<u64, bool> = HashMap::new(); let mut stack: Vec<(u32, u32)> = Vec::with_capacity(64usize);
        stack.push((a, b));
        loop {
            let (x0, y0) = match stack.pop() { Option::Some(p) => p, Option::None => return true };
            let (x, y) = (self.strip_mdata(x0), self.strip_mdata(y0));
            if x == y { continue; }
            let key = pack_u32_pair(x, y);
            if visited.contains_key(&key) { continue; }
            let _ = visited.insert(key, true);
            let (mx, my) = (self.meta[x as usize], self.meta[y as usize]);
            if mx.loose_bvar_range != my.loose_bvar_range || mx.has_fvar != my.has_fvar { return false; }
            match (&self.nodes[x as usize], &self.nodes[y as usize]) {
                (ExprNode::BVar(i), ExprNode::BVar(j)) | (ExprNode::FVar(i), ExprNode::FVar(j)) => { if *i != *j { return false; } }
                (ExprNode::Sort(l1), ExprNode::Sort(l2)) => { if !lvls.is_eq(*l1, *l2) { return false; } }
                (ExprNode::Const(n1, u1), ExprNode::Const(n2, u2)) => {
                    if *n1 != *n2 || u1.len() != u2.len() { return false; }
                    for k in 0usize..u1.len() { if !lvls.is_eq(u1[k], u2[k]) { return false; } }
                }
                (ExprNode::App(f1, a1), ExprNode::App(f2, a2)) => { stack.push((*a1, *a2)); stack.push((*f1, *f2)); }
                (ExprNode::Lam(_, t1, b1, _), ExprNode::Lam(_, t2, b2, _))
                | (ExprNode::ForallE(_, t1, b1, _), ExprNode::ForallE(_, t2, b2, _)) => { stack.push((*b1, *b2)); stack.push((*t1, *t2)); }
                (ExprNode::LetE(_, t1, v1, b1, n1), ExprNode::LetE(_, t2, v2, b2, n2)) => { if *n1 != *n2 { return false; } stack.push((*b1, *b2)); stack.push((*v1, *v2)); stack.push((*t1, *t2)); }
                (ExprNode::LitNat(n1), ExprNode::LitNat(n2)) => { if !BigNat::eq_bn(n1, n2) { return false; } }
                (ExprNode::LitStr(s1), ExprNode::LitStr(s2)) => { if !bytes_eq(s1.as_bytes(), s2.as_bytes()) { return false; } }
                (ExprNode::Proj(tn1, i1, s1), ExprNode::Proj(tn2, i2, s2)) => { if *tn1 != *tn2 || *i1 != *i2 { return false; } stack.push((*s1, *s2)); }
                _ => return false,
            }
        }
    }

    /// Structural equality as Lean's `Expr.eqv`: binder names and infos aside, a `let`'s
    /// `nondep` flag and levels as written. Levels are interned, so one id is one spelling.
    pub fn expr_same(&self, a: u32, b: u32) -> bool with Alloc + div {
        let mut visited: HashMap<u64, bool> = HashMap::new(); let mut stack: Vec<(u32, u32)> = Vec::with_capacity(32usize);
        stack.push((a, b));
        loop {
            let (x0, y0) = match stack.pop() { Option::Some(p) => p, Option::None => return true };
            let (x, y) = (self.strip_mdata(x0), self.strip_mdata(y0));
            if x == y { continue; }
            let key = pack_u32_pair(x, y);
            if visited.contains_key(&key) { continue; }
            let _ = visited.insert(key, true);
            match (&self.nodes[x as usize], &self.nodes[y as usize]) {
                (ExprNode::BVar(i), ExprNode::BVar(j)) | (ExprNode::FVar(i), ExprNode::FVar(j)) => { if *i != *j { return false; } }
                (ExprNode::Sort(l1), ExprNode::Sort(l2)) => { if *l1 != *l2 { return false; } }
                (ExprNode::Const(n1, u1), ExprNode::Const(n2, u2)) => {
                    if *n1 != *n2 || u1.len() != u2.len() { return false; }
                    for k in 0usize..u1.len() { if u1[k] != u2[k] { return false; } }
                }
                (ExprNode::App(f1, a1), ExprNode::App(f2, a2)) => { stack.push((*a1, *a2)); stack.push((*f1, *f2)); }
                (ExprNode::Lam(_, t1, b1, _), ExprNode::Lam(_, t2, b2, _))
                | (ExprNode::ForallE(_, t1, b1, _), ExprNode::ForallE(_, t2, b2, _)) => { stack.push((*b1, *b2)); stack.push((*t1, *t2)); }
                (ExprNode::LetE(_, t1, v1, b1, n1), ExprNode::LetE(_, t2, v2, b2, n2)) => { if *n1 != *n2 { return false; } stack.push((*b1, *b2)); stack.push((*v1, *v2)); stack.push((*t1, *t2)); }
                (ExprNode::LitNat(n1), ExprNode::LitNat(n2)) => { if !BigNat::eq_bn(n1, n2) { return false; } }
                (ExprNode::LitStr(s1), ExprNode::LitStr(s2)) => { if !bytes_eq(s1.as_bytes(), s2.as_bytes()) { return false; } }
                (ExprNode::Proj(tn1, i1, s1), ExprNode::Proj(tn2, i2, s2)) => { if *tn1 != *tn2 || *i1 != *i2 { return false; } stack.push((*s1, *s2)); }
                _ => return false,
            }
        }
    }

    pub fn collect_used_consts(&self, root: u32, out: &mut Vec<u32>, seen: &mut HashMap<u32, bool>) with Alloc + div {
        if (root as usize) >= self.nodes.len() { return; }
        match &self.nodes[root as usize] {
            ExprNode::Const(nid, _) => { if !seen.contains_key(nid) { let _ = seen.insert(*nid, true); out.push(*nid); } return; }
            ExprNode::BVar(_) | ExprNode::FVar(_) | ExprNode::Sort(_) | ExprNode::LitNat(_) | ExprNode::LitStr(_) => return,
            _ => {}
        }
        let mut visited: HashMap<u32, bool> = HashMap::new(); let mut stack: Vec<u32> = Vec::with_capacity(32usize);
        stack.push(root);
        loop {
            let cur = match stack.pop() { Option::Some(v) => v, Option::None => break };
            if (cur as usize) >= self.nodes.len() { continue; }
            match &self.nodes[cur as usize] {
                ExprNode::Const(nid, _) => { if !seen.contains_key(nid) { let _ = seen.insert(*nid, true); out.push(*nid); } }
                ExprNode::BVar(_) | ExprNode::FVar(_) | ExprNode::Sort(_) | ExprNode::LitNat(_) | ExprNode::LitStr(_) => {}
                ExprNode::App(f, a) => {
                    if !visited.contains_key(&cur) { let _ = visited.insert(cur, true); stack.push(*a); stack.push(*f); }
                }
                ExprNode::Lam(_, ty, b, _) | ExprNode::ForallE(_, ty, b, _) => {
                    if !visited.contains_key(&cur) { let _ = visited.insert(cur, true); stack.push(*b); stack.push(*ty); }
                }
                ExprNode::LetE(_, ty, v, b, _) => {
                    if !visited.contains_key(&cur) { let _ = visited.insert(cur, true); stack.push(*b); stack.push(*v); stack.push(*ty); }
                }
                ExprNode::MData(inner) => {
                    if !visited.contains_key(&cur) { let _ = visited.insert(cur, true); stack.push(*inner); }
                }
                ExprNode::Proj(tn, _, s) => {
                    if !visited.contains_key(&cur) {
                        let _ = visited.insert(cur, true);
                        if !seen.contains_key(tn) { let _ = seen.insert(*tn, true); out.push(*tn); }
                        stack.push(*s);
                    }
                }
            }
        }
    }
}

// ---- Section 3: Kernel Declarations & Exact Definition Hash (`encodeConstantInfo`) ---------------

pub enum ReducibilityHints { Opaque, Abbrev, Regular(u32) }
impl Copy for ReducibilityHints { fn copy(&self) -> ReducibilityHints { match self { ReducibilityHints::Opaque => ReducibilityHints::Opaque, ReducibilityHints::Abbrev => ReducibilityHints::Abbrev, ReducibilityHints::Regular(h) => ReducibilityHints::Regular(*h) } } }
impl Clone for ReducibilityHints { fn clone(&self) -> (c: ReducibilityHints) ensures c == *self { *self } }

pub enum DefSafety { Unsafe, Safe, Partial }
impl Copy for DefSafety { fn copy(&self) -> DefSafety { match self { DefSafety::Unsafe => DefSafety::Unsafe, DefSafety::Safe => DefSafety::Safe, DefSafety::Partial => DefSafety::Partial } } }
impl Clone for DefSafety { fn clone(&self) -> (c: DefSafety) ensures c == *self { *self } }

pub enum QuotKind { Type, Ctor, Lift, Ind }
impl Copy for QuotKind { fn copy(&self) -> QuotKind { match self { QuotKind::Type => QuotKind::Type, QuotKind::Ctor => QuotKind::Ctor, QuotKind::Lift => QuotKind::Lift, QuotKind::Ind => QuotKind::Ind } } }
impl Clone for QuotKind { fn clone(&self) -> (c: QuotKind) ensures c == *self { *self } }

pub struct AxiomVal { pub name: u32, pub level_params: Vec<u32>, pub ty: u32, pub is_unsafe: bool }
impl Drop for AxiomVal { effect E = Alloc; fn drop(self) with Alloc { let AxiomVal { name: _, level_params, ty: _, is_unsafe: _ } = self; let _ = level_params; } }

pub struct DefnVal { pub name: u32, pub level_params: Vec<u32>, pub ty: u32, pub value: u32, pub hints: ReducibilityHints, pub safety: DefSafety, pub all: Vec<u32> }
impl Drop for DefnVal { effect E = Alloc; fn drop(self) with Alloc { let DefnVal { name: _, level_params, ty: _, value: _, hints: _, safety: _, all } = self; let _ = (level_params, all); } }

pub struct ThmVal { pub name: u32, pub level_params: Vec<u32>, pub ty: u32, pub value: u32, pub all: Vec<u32> }
impl Drop for ThmVal { effect E = Alloc; fn drop(self) with Alloc { let ThmVal { name: _, level_params, ty: _, value: _, all } = self; let _ = (level_params, all); } }

pub struct OpaqueVal { pub name: u32, pub level_params: Vec<u32>, pub ty: u32, pub value: u32, pub is_unsafe: bool, pub all: Vec<u32> }
impl Drop for OpaqueVal { effect E = Alloc; fn drop(self) with Alloc { let OpaqueVal { name: _, level_params, ty: _, value: _, is_unsafe: _, all } = self; let _ = (level_params, all); } }

pub struct QuotVal { pub name: u32, pub level_params: Vec<u32>, pub ty: u32, pub kind: QuotKind }
impl Drop for QuotVal { effect E = Alloc; fn drop(self) with Alloc { let QuotVal { name: _, level_params, ty: _, kind: _ } = self; let _ = level_params; } }

pub struct InductiveVal { pub name: u32, pub level_params: Vec<u32>, pub ty: u32, pub num_params: u32, pub num_indices: u32, pub all: Vec<u32>, pub ctors: Vec<u32>, pub num_nested: u32, pub is_rec: bool, pub is_unsafe: bool, pub is_reflexive: bool }
impl Drop for InductiveVal { effect E = Alloc; fn drop(self) with Alloc { let InductiveVal { name: _, level_params, ty: _, num_params: _, num_indices: _, all, ctors, num_nested: _, is_rec: _, is_unsafe: _, is_reflexive: _ } = self; let _ = (level_params, all, ctors); } }

pub struct ConstructorVal { pub name: u32, pub level_params: Vec<u32>, pub ty: u32, pub induct: u32, pub cidx: u32, pub num_params: u32, pub num_fields: u32, pub is_unsafe: bool }
impl Drop for ConstructorVal { effect E = Alloc; fn drop(self) with Alloc { let ConstructorVal { name: _, level_params, ty: _, induct: _, cidx: _, num_params: _, num_fields: _, is_unsafe: _ } = self; let _ = level_params; } }

pub struct RecursorRule { pub ctor: u32, pub nfields: u32, pub rhs: u32 }
impl Copy for RecursorRule { fn copy(&self) -> RecursorRule { RecursorRule { ctor: self.ctor, nfields: self.nfields, rhs: self.rhs } } }
impl Clone for RecursorRule { fn clone(&self) -> (c: RecursorRule) ensures c == *self { *self } }

pub struct RecursorVal { pub name: u32, pub level_params: Vec<u32>, pub ty: u32, pub all: Vec<u32>, pub num_params: u32, pub num_indices: u32, pub num_motives: u32, pub num_minors: u32, pub rules: Vec<RecursorRule>, pub k: bool, pub is_unsafe: bool }
impl Drop for RecursorVal { effect E = Alloc; fn drop(self) with Alloc { let RecursorVal { name: _, level_params, ty: _, all, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules, k: _, is_unsafe: _ } = self; let _ = (level_params, all, rules); } }

pub enum ConstantInfo { Axiom(AxiomVal), Defn(DefnVal), Thm(ThmVal), Opaque(OpaqueVal), Quot(QuotVal), Induct(InductiveVal), Ctor(ConstructorVal), Rec(RecursorVal) }
impl Drop for ConstantInfo {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self { ConstantInfo::Axiom(v) => { let _ = v; } ConstantInfo::Defn(v) => { let _ = v; } ConstantInfo::Thm(v) => { let _ = v; } ConstantInfo::Opaque(v) => { let _ = v; } ConstantInfo::Quot(v) => { let _ = v; } ConstantInfo::Induct(v) => { let _ = v; } ConstantInfo::Ctor(v) => { let _ = v; } ConstantInfo::Rec(v) => { let _ = v; } }
    }
}
impl ConstantInfo {
    pub fn name(&self) -> u32 { match self { ConstantInfo::Axiom(v) => v.name, ConstantInfo::Defn(v) => v.name, ConstantInfo::Thm(v) => v.name, ConstantInfo::Opaque(v) => v.name, ConstantInfo::Quot(v) => v.name, ConstantInfo::Induct(v) => v.name, ConstantInfo::Ctor(v) => v.name, ConstantInfo::Rec(v) => v.name } }
    pub fn level_params(&self) -> &[u32] { match self { ConstantInfo::Axiom(v) => v.level_params.as_slice(), ConstantInfo::Defn(v) => v.level_params.as_slice(), ConstantInfo::Thm(v) => v.level_params.as_slice(), ConstantInfo::Opaque(v) => v.level_params.as_slice(), ConstantInfo::Quot(v) => v.level_params.as_slice(), ConstantInfo::Induct(v) => v.level_params.as_slice(), ConstantInfo::Ctor(v) => v.level_params.as_slice(), ConstantInfo::Rec(v) => v.level_params.as_slice() } }
    pub fn ty(&self) -> u32 { match self { ConstantInfo::Axiom(v) => v.ty, ConstantInfo::Defn(v) => v.ty, ConstantInfo::Thm(v) => v.ty, ConstantInfo::Opaque(v) => v.ty, ConstantInfo::Quot(v) => v.ty, ConstantInfo::Induct(v) => v.ty, ConstantInfo::Ctor(v) => v.ty, ConstantInfo::Rec(v) => v.ty } }
}

pub enum ParsedDecl { AxiomD(AxiomVal), DefnD(DefnVal), ThmD(ThmVal), OpaqueD(OpaqueVal), QuotD(QuotVal), InductBlock(Vec<InductiveVal>, Vec<ConstructorVal>, Vec<RecursorVal>) }
impl Drop for ParsedDecl {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self { ParsedDecl::AxiomD(v) => { let _ = v; } ParsedDecl::DefnD(v) => { let _ = v; } ParsedDecl::ThmD(v) => { let _ = v; } ParsedDecl::OpaqueD(v) => { let _ = v; } ParsedDecl::QuotD(v) => { let _ = v; } ParsedDecl::InductBlock(t, c, r) => { let _ = (t, c, r); } }
    }
}

pub struct ParsedStream { pub decls: Vec<ParsedDecl>, pub saw_nat_lit: bool, pub saw_str_lit: bool, pub total_lines: u64 }
impl Drop for ParsedStream { effect E = Alloc; fn drop(self) with Alloc { let ParsedStream { decls, saw_nat_lit: _, saw_str_lit: _, total_lines: _ } = self; let _ = decls; } }

fn enc_bool_pin(out: &mut Vec<u8>, v: bool) with Alloc { out.push(if v { 1u8 } else { 0u8 }); }
fn enc_names_pin(names: &NameArena, ns: &[u32], out: &mut Vec<u8>) with Alloc {
    push_u32_le(out, u32::truncate(ns.len())); for i in 0usize..ns.len() { names.encode_name_pin(ns[i], out); }
}

fn enc_level_pin(names: &NameArena, lvls: &LevelArena, ps: &[u32], root: u32, out: &mut Vec<u8>) with Alloc + div {
    let mut stack: Vec<u32> = Vec::with_capacity(16usize); stack.push(root);
    loop {
        let l = match stack.pop() { Option::Some(v) => v, Option::None => break };
        match lvls.node(l) {
            LevelNode::Zero => out.push(0x00u8),
            LevelNode::Succ(inner) => { out.push(0x01u8); stack.push(inner); }
            LevelNode::Max(a, b) => { out.push(0x02u8); stack.push(b); stack.push(a); }
            LevelNode::IMax(a, b) => { out.push(0x03u8); stack.push(b); stack.push(a); }
            LevelNode::Param(nid) => {
                let mut found: Option<u32> = Option::None;
                for i in 0usize..ps.len() { if ps[i] == nid { found = Option::Some(u32::truncate(i)); break; } }
                match found { Option::Some(idx) => { out.push(0x04u8); push_u32_le(out, idx); } Option::None => { out.push(0x05u8); names.encode_name_pin(nid, out); } }
            }
        }
    }
}

fn enc_expr_pin(names: &NameArena, lvls: &LevelArena, exprs: &ExprArena, ps: &[u32], root: u32, out: &mut Vec<u8>) with Alloc + div {
    let mut stack: Vec<u32> = Vec::with_capacity(64usize); stack.push(root);
    loop {
        let cur = match stack.pop() { Option::Some(v) => exprs.strip_mdata(v), Option::None => break };
        match &exprs.nodes[cur as usize] {
            ExprNode::MData(inner) => stack.push(*inner),
            ExprNode::BVar(idx) => { out.push(0x01u8); push_u64_le(out, *idx as u64); }
            ExprNode::FVar(_) => { out.push(0x02u8); out.push(0x00u8); }
            ExprNode::Sort(l) => { out.push(0x04u8); enc_level_pin(names, lvls, ps, *l, out); }
            ExprNode::Const(c, us) => {
                out.push(0x05u8); names.encode_name_pin(*c, out); push_u32_le(out, u32::truncate(us.len()));
                for i in 0usize..us.len() { enc_level_pin(names, lvls, ps, us[i], out); }
            }
            ExprNode::App(f, a) => { out.push(0x06u8); stack.push(*a); stack.push(*f); }
            ExprNode::Lam(_, ty, b, _) => { out.push(0x07u8); stack.push(*b); stack.push(*ty); }
            ExprNode::ForallE(_, ty, b, _) => { out.push(0x08u8); stack.push(*b); stack.push(*ty); }
            ExprNode::LetE(_, ty, v, b, _) => { out.push(0x09u8); stack.push(*b); stack.push(*v); stack.push(*ty); }
            ExprNode::LitNat(n) => { out.push(0x0au8); let dec = n.to_dec_string(); push_len_bytes(out, dec.as_bytes()); }
            ExprNode::LitStr(s) => { out.push(0x0bu8); push_len_bytes(out, s.as_bytes()); }
            ExprNode::Proj(tn, idx, s) => { out.push(0x0cu8); names.encode_name_pin(*tn, out); push_u64_le(out, *idx as u64); stack.push(*s); }
        }
    }
}

/// Exact `Replay.lean` `encodeConstantInfo` SHA-256 definition hash.
pub fn constant_def_hash(names: &NameArena, lvls: &LevelArena, exprs: &ExprArena, ci: &ConstantInfo) -> Digest256 with Alloc + div {
    constant_hash(names, lvls, exprs, ci, true)
}

/// As `constant_def_hash`, without a theorem's proof: what a pinned dependency closure holds fixed.
pub fn constant_closure_hash(names: &NameArena, lvls: &LevelArena, exprs: &ExprArena, ci: &ConstantInfo) -> Digest256 with Alloc + div {
    constant_hash(names, lvls, exprs, ci, false)
}

fn constant_hash(names: &NameArena, lvls: &LevelArena, exprs: &ExprArena, ci: &ConstantInfo, with_proof: bool) -> Digest256 with Alloc + div {
    let ps = ci.level_params();
    let mut buf: Vec<u8> = Vec::with_capacity(256usize);
    names.encode_name_pin(ci.name(), &mut buf);
    push_u32_le(&mut buf, u32::truncate(ps.len()));
    enc_expr_pin(names, lvls, exprs, ps, ci.ty(), &mut buf);
    match ci {
        ConstantInfo::Axiom(v) => { buf.push(0x10u8); enc_bool_pin(&mut buf, v.is_unsafe); }
        ConstantInfo::Defn(v) => {
            buf.push(0x11u8); enc_expr_pin(names, lvls, exprs, ps, v.value, &mut buf);
            match v.hints { ReducibilityHints::Opaque => buf.push(0x00u8), ReducibilityHints::Abbrev => buf.push(0x01u8), ReducibilityHints::Regular(h) => { buf.push(0x02u8); push_u32_le(&mut buf, h); } }
            match v.safety { DefSafety::Unsafe => buf.push(0x00u8), DefSafety::Safe => buf.push(0x01u8), DefSafety::Partial => buf.push(0x02u8) }
        }
        ConstantInfo::Thm(v) => { buf.push(0x12u8); if with_proof { enc_expr_pin(names, lvls, exprs, ps, v.value, &mut buf); } }
        ConstantInfo::Opaque(v) => { buf.push(0x13u8); enc_expr_pin(names, lvls, exprs, ps, v.value, &mut buf); enc_bool_pin(&mut buf, v.is_unsafe); }
        ConstantInfo::Quot(v) => { buf.push(0x14u8); match v.kind { QuotKind::Type => buf.push(0x00u8), QuotKind::Ctor => buf.push(0x01u8), QuotKind::Lift => buf.push(0x02u8), QuotKind::Ind => buf.push(0x03u8) } }
        ConstantInfo::Induct(v) => {
            buf.push(0x15u8); push_u32_le(&mut buf, v.num_params); push_u32_le(&mut buf, v.num_indices);
            enc_names_pin(names, v.all.as_slice(), &mut buf); enc_names_pin(names, v.ctors.as_slice(), &mut buf);
            push_u32_le(&mut buf, v.num_nested); enc_bool_pin(&mut buf, v.is_rec); enc_bool_pin(&mut buf, v.is_unsafe); enc_bool_pin(&mut buf, v.is_reflexive);
        }
        ConstantInfo::Ctor(v) => {
            buf.push(0x16u8); names.encode_name_pin(v.induct, &mut buf);
            push_u32_le(&mut buf, v.cidx); push_u32_le(&mut buf, v.num_params); push_u32_le(&mut buf, v.num_fields); enc_bool_pin(&mut buf, v.is_unsafe);
        }
        ConstantInfo::Rec(v) => {
            buf.push(0x17u8); enc_names_pin(names, v.all.as_slice(), &mut buf);
            push_u32_le(&mut buf, v.num_params); push_u32_le(&mut buf, v.num_indices); push_u32_le(&mut buf, v.num_motives); push_u32_le(&mut buf, v.num_minors);
            push_u32_le(&mut buf, u32::truncate(v.rules.len()));
            for i in 0usize..v.rules.len() { let r = v.rules[i]; names.encode_name_pin(r.ctor, &mut buf); push_u32_le(&mut buf, r.nfields); enc_expr_pin(names, lvls, exprs, ps, r.rhs, &mut buf); }
            enc_bool_pin(&mut buf, v.k); enc_bool_pin(&mut buf, v.is_unsafe);
        }
    }
    sha256_bytes(buf.as_slice())
}

/// Checks `ci` against all 53 well-known pinned constants by structured `NameNode` components.
pub fn verify_pin_hash_if_well_known(names: &NameArena, lvls: &LevelArena, exprs: &ExprArena, ci: &ConstantInfo) -> Result<(), String> with Alloc + div {
    let nid = ci.name();
    for idx in 0usize..WELL_KNOWN_COUNT {
        let wk = well_known_at(idx);
        let entry = well_known_entry(&wk);
        if names.matches_kernel_name(nid, pin_kernel_name(&entry)) {
            let actual = constant_def_hash(names, lvls, exprs, ci);
            if !digest256_eq(&actual, pin_def_hash(&entry)) {
                let mut msg = String::from_str("well-known definition-hash mismatch for `");
                let nm = names.format_name(nid); msg.push_str(nm.as_str()); msg.push_str("`");
                return Result::Err(msg);
            }
            return Result::Ok(());
        }
    }
    Result::Ok(())
}

// ---- Section 4: Strict Fast `lean4export 3.1.0` NDJSON Stream Parser --------------------------------

struct Cur { hi: usize, pos: usize, ok: bool }
impl Copy for Cur { fn copy(&self) -> Cur { Cur { hi: self.hi, pos: self.pos, ok: self.ok } } }
impl Clone for Cur { fn clone(&self) -> (c: Cur) ensures c == *self { *self } }

/// `src[lo..hi]`, or empty when that is not a range of `src`: slicing itself does not check.
fn span_of(src: &[u8], lo: usize, hi: usize) -> &[u8] {
    if lo <= hi && hi <= src.len() { &src[lo..hi] } else { &src[0usize..0usize] }
}

fn skip_ws(src: &[u8], c: &mut Cur) { while c.pos < c.hi && (src[c.pos] == b' ' || src[c.pos] == b'\t' || src[c.pos] == b'\r') decreases c.hi - c.pos { c.pos += 1usize; } }
fn peek_b(src: &[u8], c: &mut Cur) -> u8 {
    if c.pos < c.hi {
        let b = src[c.pos];
        if b != b' ' && b != b'\t' && b != b'\r' { return b; }
        skip_ws(src, c);
        if c.pos < c.hi { src[c.pos] } else { 0u8 }
    } else { 0u8 }
}
fn expect_b(src: &[u8], c: &mut Cur, w: u8) {
    if c.pos < c.hi {
        let b = src[c.pos];
        if b == w { c.pos += 1usize; return; }
        if b == b' ' || b == b'\t' || b == b'\r' {
            skip_ws(src, c);
            if c.pos < c.hi && src[c.pos] == w { c.pos += 1usize; return; }
        }
    }
    c.ok = false;
}
fn mark_bit(seen: &mut u32, bit: u32) -> bool { if (*seen & bit) != 0u32 { false } else { *seen |= bit; true } }

fn hex4_at(src: &[u8], p: usize, hi: usize) -> Option<u32> {
    if hi < p || hi - p < 4usize { return Option::None; }
    let mut acc: u32 = 0u32;
    for k in 0usize..4usize {
        let b = src[p + k];
        let v: u32 = if b'0' <= b && b <= b'9' { (b - b'0') as u32 } else if b'a' <= b && b <= b'f' { ((b - b'a') + 10u8) as u32 } else if b'A' <= b && b <= b'F' { ((b - b'A') + 10u8) as u32 } else { return Option::None; };
        acc = (acc << 4u32) | v;
    }
    Option::Some(acc)
}
fn push_utf8_cp(out: &mut Vec<u8>, cp: u32) with Alloc {
    if cp <= 0x7fu32 { out.push(u8::truncate(cp)); }
    else if cp <= 0x7ffu32 { out.push(u8::truncate(0xc0u32 | (cp >> 6u32))); out.push(u8::truncate(0x80u32 | (cp & 0x3fu32))); }
    else if cp <= 0xffffu32 { out.push(u8::truncate(0xe0u32 | (cp >> 12u32))); out.push(u8::truncate(0x80u32 | ((cp >> 6u32) & 0x3fu32))); out.push(u8::truncate(0x80u32 | (cp & 0x3fu32))); }
    else { out.push(u8::truncate(0xf0u32 | (cp >> 18u32))); out.push(u8::truncate(0x80u32 | ((cp >> 12u32) & 0x3fu32))); out.push(u8::truncate(0x80u32 | ((cp >> 6u32) & 0x3fu32))); out.push(u8::truncate(0x80u32 | (cp & 0x3fu32))); }
}
fn read_str_span(src: &[u8], c: &mut Cur) -> (usize, usize) {
    expect_b(src, c, b'"'); if !c.ok { return (0usize, 0usize); }
    let (start, lim) = (c.pos, c.hi);
    while c.pos < lim && src[c.pos] != b'"' decreases lim - c.pos {
        let (before, b) = (c.pos, src[c.pos]);
        if b == b'\\' { c.pos += 1usize; if c.pos >= c.hi { c.ok = false; return (0usize, 0usize); } }
        else if b < 0x20u8 { c.ok = false; return (0usize, 0usize); }
        c.pos += 1usize; if c.pos <= before || c.pos > lim { c.ok = false; break; }
    }
    let end = c.pos; expect_b(src, c, b'"'); (start, end)
}
fn decode_json_str(src: &[u8], c: &mut Cur, line: u64) -> Result<String, String> with Alloc {
    let (lo, hi) = read_str_span(src, c);
    if !c.ok || lo > hi || hi > src.len() { return Result::Err(err_line(line, "malformed JSON string")); }
    let (mut out, mut i): (Vec<u8>, usize) = (Vec::with_capacity(hi - lo), lo);
    while i < hi decreases hi - i {
        let (before, b) = (i, src[i]); i += 1usize;
        if b != b'\\' { out.push(b); } else if i >= hi { return Result::Err(err_line(line, "unterminated JSON escape")); } else {
            let esc = src[i]; i += 1usize;
            if esc == b'"' || esc == b'\\' || esc == b'/' { out.push(esc); }
            else if esc == b'b' { out.push(0x08u8); } else if esc == b'f' { out.push(0x0cu8); } else if esc == b'n' { out.push(0x0au8); }
            else if esc == b'r' { out.push(0x0du8); } else if esc == b't' { out.push(0x09u8); }
            else if esc == b'u' {
                let u0 = match hex4_at(src, i, hi) { Option::Some(v) => v, Option::None => return Result::Err(err_line(line, "invalid \\uXXXX escape")) };
                i += 4usize; let mut cp = u0;
                if 0xd800u32 <= u0 && u0 <= 0xdbffu32 {
                    if hi - i < 6usize || src[i] != b'\\' || src[i + 1usize] != b'u' { return Result::Err(err_line(line, "lone UTF-16 high surrogate")); }
                    let u1 = match hex4_at(src, i + 2usize, hi) { Option::Some(v) => v, Option::None => return Result::Err(err_line(line, "invalid low surrogate")) };
                    if u1 < 0xdc00u32 || u1 > 0xdfffu32 { return Result::Err(err_line(line, "invalid UTF-16 low surrogate")); }
                    i += 6usize; cp = 0x10000u32 + ((u0 - 0xd800u32) << 10u32) + (u1 - 0xdc00u32);
                } else if 0xdc00u32 <= u0 && u0 <= 0xdfffu32 { return Result::Err(err_line(line, "lone UTF-16 low surrogate")); }
                push_utf8_cp(&mut out, cp);
            } else { return Result::Err(err_line(line, "invalid JSON escape")); }
        }
        if i <= before || i > hi { return Result::Err(err_line(line, "malformed JSON string")); }
    }
    match String::from_utf8(out) { Result::Ok(s) => Result::Ok(s), Result::Err(e) => { let _ = e; Result::Err(err_line(line, "invalid UTF-8 in JSON string")) } }
}
fn read_u64_j(src: &[u8], c: &mut Cur) -> u64 {
    if c.pos < c.hi {
        let b0 = src[c.pos];
        if b0 == b' ' || b0 == b'\t' || b0 == b'\r' { skip_ws(src, c); }
    }
    if c.pos >= c.hi || src[c.pos] < b'0' || src[c.pos] > b'9' { c.ok = false; return 0u64; }
    let (first, mut acc) = (c.pos, 0u64);
    while c.pos < c.hi && b'0' <= src[c.pos] && src[c.pos] <= b'9' decreases c.hi - c.pos {
        let d = (src[c.pos] - b'0') as u64;
        if acc >= 1844674407370955161u64 && (acc > 1844674407370955161u64 || d > 5u64) { c.ok = false; return 0u64; }
        acc = (acc * 10u64) + d; c.pos += 1usize;
    }
    if c.pos - first > 1usize && src[first] == b'0' { c.ok = false; } acc
}
fn read_u32_j(src: &[u8], c: &mut Cur) -> u32 { let v = read_u64_j(src, c); if v > 0xffff_ffffu64 { c.ok = false; 0u32 } else { u32::truncate(v) } }
fn read_bool_j(src: &[u8], c: &mut Cur) -> bool {
    skip_ws(src, c);
    if c.hi - c.pos >= 4usize && bytes_eq(span_of(src, c.pos, c.pos + 4usize), b"true") { c.pos += 4usize; true }
    else if c.hi - c.pos >= 5usize && bytes_eq(span_of(src, c.pos, c.pos + 5usize), b"false") { c.pos += 5usize; false }
    else { c.ok = false; false }
}
fn skip_jval(src: &[u8], c: &mut Cur, rem: usize) decreases rem {
    if rem == 0usize { c.ok = false; return; }
    let b = peek_b(src, c);
    if b == b'"' { let _ = read_str_span(src, c); }
    else if b == b'{' || b == b'[' {
        let (close, mut first) = (if b == b'{' { b'}' } else { b']' }, true); expect_b(src, c, b);
        let lim = c.hi;
        while c.ok && c.pos < lim decreases lim - c.pos {
            let before = c.pos; if peek_b(src, c) == close { break; }
            if !first { expect_b(src, c, b','); } first = false;
            if b == b'{' { let _ = read_str_span(src, c); expect_b(src, c, b':'); }
            skip_jval(src, c, rem - 1usize); if c.pos <= before || c.pos > lim { c.ok = false; break; }
        }
        expect_b(src, c, close);
    } else if b == b't' || b == b'f' { let _ = read_bool_j(src, c); }
    else if b == b'n' && c.hi - c.pos >= 4usize && bytes_eq(span_of(src, c.pos, c.pos + 4usize), b"null") { c.pos += 4usize; }
    else { let _ = read_u64_j(src, c); }
}
fn next_key(src: &[u8], c: &mut Cur, first: &mut bool, line: u64) -> Result<(usize, usize), String> with Alloc {
    if !*first { expect_b(src, c, b','); } *first = false;
    let (lo, hi) = read_str_span(src, c); expect_b(src, c, b':');
    if !c.ok || lo > hi || hi > src.len() { Result::Err(err_line(line, "malformed JSON object key")) } else { Result::Ok((lo, hi)) }
}
fn resolve_ref(raw: u64, tab: &[u32], kind: &str, line: u64) -> Result<u32, String> with Alloc {
    if raw >= (tab.len() as u64) {
        let mut p = String::from_str("forward or dangling "); p.push_str(kind); p.push_str(" ");
        return Result::Err(err_line_id(line, p.as_str(), raw, ""));
    }
    Result::Ok(tab[raw as usize])
}
fn read_ref(src: &[u8], c: &mut Cur, tab: &[u32], kind: &str, line: u64) -> Result<u32, String> with Alloc {
    let raw = read_u64_j(src, c);
    if !c.ok { return Result::Err(err_line(line, "expected non-negative table ID")); }
    resolve_ref(raw, tab, kind, line)
}
fn read_ref_vec(src: &[u8], c: &mut Cur, tab: &[u32], kind: &str, line: u64) -> Result<Vec<u32>, String> with Alloc {
    expect_b(src, c, b'[');
    let (mut out, mut first): (Vec<u32>, bool) = (Vec::new(), true);
    let lim = c.hi;
    while c.ok && c.pos < lim decreases lim - c.pos {
        let before = c.pos; if peek_b(src, c) == b']' { break; }
        if !first { expect_b(src, c, b','); } first = false;
        out.push(read_ref(src, c, tab, kind, line)?); if c.pos <= before || c.pos > lim { c.ok = false; break; }
    }
    expect_b(src, c, b']'); if !c.ok { Result::Err(err_line(line, "malformed ID array")) } else { Result::Ok(out) }
}
fn read_lps(src: &[u8], c: &mut Cur, nt: &[u32], line: u64) -> Result<Vec<u32>, String> with Alloc {
    let ps = read_ref_vec(src, c, nt, "NameId", line)?;
    for i in 0usize..ps.len() {
        if ps[i] == NAME_ANON { return Result::Err(err_line(line, "invalid universe levelParams")); }
        for j in (i + 1usize)..ps.len() { if ps[i] == ps[j] { return Result::Err(err_line(line, "invalid universe levelParams")); } }
    }
    Result::Ok(ps)
}
fn expect_two_str_obj(src: &[u8], c: &mut Cur, k1: &[u8], k2: &[u8]) -> Result<(), String> with Alloc {
    expect_b(src, c, b'{'); let (mut seen, mut first) = (0u32, true);
    let lim = c.hi;
    while c.ok && c.pos < lim decreases lim - c.pos {
        let before = c.pos; if peek_b(src, c) == b'}' { break; }
        let (lo, hi) = next_key(src, c, &mut first, 1u64)?; let k = span_of(src, lo, hi);
        if (bytes_eq(k, k1) && mark_bit(&mut seen, 1u32)) || (bytes_eq(k, k2) && mark_bit(&mut seen, 2u32)) { let _ = decode_json_str(src, c, 1u64)?; } else { c.ok = false; break; }
        if c.pos <= before || c.pos > lim { c.ok = false; break; }
    }
    expect_b(src, c, b'}'); if !c.ok || seen != 3u32 { Result::Err(String::from_str("line 1: missing or invalid meta header")) } else { Result::Ok(()) }
}
fn parse_meta_header(src: &[u8], c: &mut Cur) -> Result<(), String> with Alloc {
    expect_b(src, c, b'{'); let (mut seen, mut first) = (0u32, true);
    let lim = c.hi;
    while c.ok && c.pos < lim decreases lim - c.pos {
        let before = c.pos; if peek_b(src, c) == b'}' { break; }
        let (k_lo, k_hi) = next_key(src, c, &mut first, 1u64)?; let k = span_of(src, k_lo, k_hi);
        if bytes_eq(k, b"format") && mark_bit(&mut seen, 1u32) {
            expect_b(src, c, b'{'); let mut ff = true; let (fl, fh) = next_key(src, c, &mut ff, 1u64)?;
            let ver = decode_json_str(src, c, 1u64)?; expect_b(src, c, b'}');
            if !c.ok || !bytes_eq(span_of(src, fl, fh), b"version") || !bytes_eq(ver.as_bytes(), b"3.1.0") {
                return Result::Err(String::from_str("line 1: missing or invalid meta header: unsupported format version"));
            }
        } else if bytes_eq(k, b"exporter") && mark_bit(&mut seen, 2u32) { expect_two_str_obj(src, c, b"name", b"version")?; }
        else if bytes_eq(k, b"lean") && mark_bit(&mut seen, 4u32) { expect_two_str_obj(src, c, b"githash", b"version")?; }
        else { return Result::Err(String::from_str("line 1: missing or invalid meta header")); }
        if c.pos <= before || c.pos > lim { c.ok = false; break; }
    }
    expect_b(src, c, b'}'); if !c.ok || seen != 7u32 { Result::Err(String::from_str("line 1: missing or invalid meta header")) } else { Result::Ok(()) }
}

fn parse_rules(src: &[u8], c: &mut Cur, nt: &[u32], et: &[u32], line: u64) -> Result<Vec<RecursorRule>, String> with Alloc {
    expect_b(src, c, b'['); let (mut out, mut first): (Vec<RecursorRule>, bool) = (Vec::new(), true);
    let lim = c.hi;
    while c.ok && c.pos < lim decreases lim - c.pos {
        let before = c.pos; if peek_b(src, c) == b']' { break; }
        if !first { expect_b(src, c, b','); } first = false; expect_b(src, c, b'{');
        let (mut ctor, mut nf, mut rhs, mut seen, mut rf) = (0u32, 0u32, 0u32, 0u32, true);
        while c.ok && c.pos < lim decreases lim - c.pos {
            let rb = c.pos; if peek_b(src, c) == b'}' { break; }
            let (kl, kh) = next_key(src, c, &mut rf, line)?; let k = span_of(src, kl, kh);
            if bytes_eq(k, b"ctor") && mark_bit(&mut seen, 1u32) { ctor = read_ref(src, c, nt, "NameId", line)?; }
            else if bytes_eq(k, b"nfields") && mark_bit(&mut seen, 2u32) { nf = read_u32_j(src, c); }
            else if bytes_eq(k, b"rhs") && mark_bit(&mut seen, 4u32) { rhs = read_ref(src, c, et, "ExprId", line)?; }
            else { c.ok = false; break; }
            if c.pos <= rb || c.pos > lim { c.ok = false; break; }
        }
        expect_b(src, c, b'}'); if !c.ok || seen != 7u32 || c.pos <= before || c.pos > lim { return Result::Err(err_line(line, "malformed recursor rule")); }
        out.push(RecursorRule { ctor, nfields: nf, rhs });
    }
    expect_b(src, c, b']'); if !c.ok { Result::Err(err_line(line, "malformed recursor rules")) } else { Result::Ok(out) }
}

fn parse_ind_val(src: &[u8], c: &mut Cur, nt: &[u32], et: &[u32], line: u64) -> Result<InductiveVal, String> with Alloc {
    expect_b(src, c, b'{');
    let (mut name, mut ty, mut np, mut ni, mut nn, mut seen) = (0u32, 0u32, 0u32, 0u32, 0u32, 0u32);
    let (mut is_rec, mut is_unsafe, mut is_reflexive, mut first) = (false, false, false, true);
    let (mut lps, mut all, mut ctors): (Vec<u32>, Vec<u32>, Vec<u32>) = (Vec::new(), Vec::new(), Vec::new());
    let lim = c.hi;
    while c.ok && c.pos < lim decreases lim - c.pos {
        let before = c.pos; if peek_b(src, c) == b'}' { break; }
        let (kl, kh) = next_key(src, c, &mut first, line)?; let k = span_of(src, kl, kh);
        if bytes_eq(k, b"name") && mark_bit(&mut seen, 1u32) { name = read_ref(src, c, nt, "NameId", line)?; }
        else if bytes_eq(k, b"levelParams") && mark_bit(&mut seen, 2u32) { lps = read_lps(src, c, nt, line)?; }
        else if bytes_eq(k, b"type") && mark_bit(&mut seen, 4u32) { ty = read_ref(src, c, et, "ExprId", line)?; }
        else if bytes_eq(k, b"numParams") && mark_bit(&mut seen, 8u32) { np = read_u32_j(src, c); }
        else if bytes_eq(k, b"numIndices") && mark_bit(&mut seen, 16u32) { ni = read_u32_j(src, c); }
        else if bytes_eq(k, b"all") && mark_bit(&mut seen, 32u32) { all = read_ref_vec(src, c, nt, "NameId", line)?; }
        else if bytes_eq(k, b"ctors") && mark_bit(&mut seen, 64u32) { ctors = read_ref_vec(src, c, nt, "NameId", line)?; }
        else if bytes_eq(k, b"numNested") && mark_bit(&mut seen, 128u32) { nn = read_u32_j(src, c); }
        else if bytes_eq(k, b"isRec") && mark_bit(&mut seen, 256u32) { is_rec = read_bool_j(src, c); }
        else if bytes_eq(k, b"isUnsafe") && mark_bit(&mut seen, 512u32) { is_unsafe = read_bool_j(src, c); }
        else if bytes_eq(k, b"isReflexive") && mark_bit(&mut seen, 1024u32) { is_reflexive = read_bool_j(src, c); }
        else { c.ok = false; break; }
        if c.pos <= before || c.pos > lim { c.ok = false; break; }
    }
    expect_b(src, c, b'}'); if !c.ok || seen != 2047u32 { return Result::Err(err_line(line, "malformed inductive entry")); }
    Result::Ok(InductiveVal { name, level_params: lps, ty, num_params: np, num_indices: ni, all, ctors, num_nested: nn, is_rec, is_unsafe, is_reflexive })
}

fn parse_ctor_val(src: &[u8], c: &mut Cur, nt: &[u32], et: &[u32], line: u64) -> Result<ConstructorVal, String> with Alloc {
    expect_b(src, c, b'{');
    let (mut name, mut ty, mut induct, mut cidx, mut np, mut nf, mut seen) = (0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32);
    let (mut is_unsafe, mut first, mut lps): (bool, bool, Vec<u32>) = (false, true, Vec::new());
    let lim = c.hi;
    while c.ok && c.pos < lim decreases lim - c.pos {
        let before = c.pos; if peek_b(src, c) == b'}' { break; }
        let (kl, kh) = next_key(src, c, &mut first, line)?; let k = span_of(src, kl, kh);
        if bytes_eq(k, b"name") && mark_bit(&mut seen, 1u32) { name = read_ref(src, c, nt, "NameId", line)?; }
        else if bytes_eq(k, b"levelParams") && mark_bit(&mut seen, 2u32) { lps = read_lps(src, c, nt, line)?; }
        else if bytes_eq(k, b"type") && mark_bit(&mut seen, 4u32) { ty = read_ref(src, c, et, "ExprId", line)?; }
        else if bytes_eq(k, b"induct") && mark_bit(&mut seen, 8u32) { induct = read_ref(src, c, nt, "NameId", line)?; }
        else if bytes_eq(k, b"cidx") && mark_bit(&mut seen, 16u32) { cidx = read_u32_j(src, c); }
        else if bytes_eq(k, b"numParams") && mark_bit(&mut seen, 32u32) { np = read_u32_j(src, c); }
        else if bytes_eq(k, b"numFields") && mark_bit(&mut seen, 64u32) { nf = read_u32_j(src, c); }
        else if bytes_eq(k, b"isUnsafe") && mark_bit(&mut seen, 128u32) { is_unsafe = read_bool_j(src, c); }
        else { c.ok = false; break; }
        if c.pos <= before || c.pos > lim { c.ok = false; break; }
    }
    expect_b(src, c, b'}'); if !c.ok || seen != 255u32 { return Result::Err(err_line(line, "malformed constructor entry")); }
    Result::Ok(ConstructorVal { name, level_params: lps, ty, induct, cidx, num_params: np, num_fields: nf, is_unsafe })
}

fn parse_rec_val(src: &[u8], c: &mut Cur, nt: &[u32], et: &[u32], line: u64) -> Result<RecursorVal, String> with Alloc {
    expect_b(src, c, b'{');
    let (mut name, mut ty, mut np, mut ni, mut nmot, mut nmin, mut seen) = (0u32, 0u32, 0u32, 0u32, 0u32, 0u32, 0u32);
    let (mut kv, mut is_unsafe, mut first) = (false, false, true);
    let (mut lps, mut all, mut rules): (Vec<u32>, Vec<u32>, Vec<RecursorRule>) = (Vec::new(), Vec::new(), Vec::new());
    let lim = c.hi;
    while c.ok && c.pos < lim decreases lim - c.pos {
        let before = c.pos; if peek_b(src, c) == b'}' { break; }
        let (kl, kh) = next_key(src, c, &mut first, line)?; let k = span_of(src, kl, kh);
        if bytes_eq(k, b"name") && mark_bit(&mut seen, 1u32) { name = read_ref(src, c, nt, "NameId", line)?; }
        else if bytes_eq(k, b"levelParams") && mark_bit(&mut seen, 2u32) { lps = read_lps(src, c, nt, line)?; }
        else if bytes_eq(k, b"type") && mark_bit(&mut seen, 4u32) { ty = read_ref(src, c, et, "ExprId", line)?; }
        else if bytes_eq(k, b"all") && mark_bit(&mut seen, 8u32) { all = read_ref_vec(src, c, nt, "NameId", line)?; }
        else if bytes_eq(k, b"numParams") && mark_bit(&mut seen, 16u32) { np = read_u32_j(src, c); }
        else if bytes_eq(k, b"numIndices") && mark_bit(&mut seen, 32u32) { ni = read_u32_j(src, c); }
        else if bytes_eq(k, b"numMotives") && mark_bit(&mut seen, 64u32) { nmot = read_u32_j(src, c); }
        else if bytes_eq(k, b"numMinors") && mark_bit(&mut seen, 128u32) { nmin = read_u32_j(src, c); }
        else if bytes_eq(k, b"rules") && mark_bit(&mut seen, 256u32) { rules = parse_rules(src, c, nt, et, line)?; }
        else if bytes_eq(k, b"k") && mark_bit(&mut seen, 512u32) { kv = read_bool_j(src, c); }
        else if bytes_eq(k, b"isUnsafe") && mark_bit(&mut seen, 1024u32) { is_unsafe = read_bool_j(src, c); }
        else { c.ok = false; break; }
        if c.pos <= before || c.pos > lim { c.ok = false; break; }
    }
    expect_b(src, c, b'}'); if !c.ok || seen != 2047u32 { return Result::Err(err_line(line, "malformed recursor entry")); }
    Result::Ok(RecursorVal { name, level_params: lps, ty, all, num_params: np, num_indices: ni, num_motives: nmot, num_minors: nmin, rules, k: kv, is_unsafe })
}

fn parse_decl_line(src: &[u8], c: &mut Cur, tag: &[u8], nt: &[u32], et: &[u32], line: u64) -> Result<ParsedDecl, String> with Alloc {
    if bytes_eq(tag, b"inductive") {
        expect_b(src, c, b'{'); let (mut seen, mut first) = (0u32, true);
        let (mut tys, mut cts, mut rcs): (Vec<InductiveVal>, Vec<ConstructorVal>, Vec<RecursorVal>) = (Vec::new(), Vec::new(), Vec::new());
        let lim = c.hi;
        while c.ok && c.pos < lim decreases lim - c.pos {
            let before = c.pos; if peek_b(src, c) == b'}' { break; }
            let (kl, kh) = next_key(src, c, &mut first, line)?; let k = span_of(src, kl, kh);
            let kd: u8 = if bytes_eq(k, b"types") && mark_bit(&mut seen, 1u32) { 0u8 } else if bytes_eq(k, b"ctors") && mark_bit(&mut seen, 2u32) { 1u8 } else if bytes_eq(k, b"recs") && mark_bit(&mut seen, 4u32) { 2u8 } else { return Result::Err(err_line(line, "malformed inductive block")); };
            expect_b(src, c, b'['); let mut item_f = true;
            while c.ok && c.pos < lim decreases lim - c.pos {
                let ib = c.pos; if peek_b(src, c) == b']' { break; }
                if !item_f { expect_b(src, c, b','); } item_f = false;
                if kd == 0u8 { tys.push(parse_ind_val(src, c, nt, et, line)?); } else if kd == 1u8 { cts.push(parse_ctor_val(src, c, nt, et, line)?); } else { rcs.push(parse_rec_val(src, c, nt, et, line)?); }
                if c.pos <= ib || c.pos > lim { c.ok = false; break; }
            }
            expect_b(src, c, b']'); if c.pos <= before || c.pos > lim { c.ok = false; break; }
        }
        expect_b(src, c, b'}'); if !c.ok || seen != 7u32 { return Result::Err(err_line(line, "malformed inductive block")); }
        return Result::Ok(ParsedDecl::InductBlock(tys, cts, rcs));
    }
    let dk: u8 = if bytes_eq(tag, b"axiom") { 0u8 } else if bytes_eq(tag, b"def") { 1u8 } else if bytes_eq(tag, b"thm") { 2u8 } else if bytes_eq(tag, b"opaque") { 3u8 } else if bytes_eq(tag, b"quot") { 4u8 } else { return Result::Err(err_line(line, "unknown declaration tag")); };
    let want: u32 = if dk == 0u8 { 15u32 } else if dk == 1u8 { 127u32 } else if dk == 2u8 { 31u32 } else if dk == 3u8 { 159u32 } else { 263u32 };
    expect_b(src, c, b'{');
    let (mut name, mut ty, mut val, mut seen, mut is_unsafe, mut first) = (0u32, 0u32, 0u32, 0u32, false, true);
    let (mut lps, mut all, mut hints, mut safety, mut qkind): (Vec<u32>, Vec<u32>, ReducibilityHints, DefSafety, QuotKind) = (Vec::new(), Vec::new(), ReducibilityHints::Opaque, DefSafety::Safe, QuotKind::Type);
    let lim = c.hi;
    while c.ok && c.pos < lim decreases lim - c.pos {
        let before = c.pos; if peek_b(src, c) == b'}' { break; }
        let (kl, kh) = next_key(src, c, &mut first, line)?; let k = span_of(src, kl, kh);
        if bytes_eq(k, b"name") && mark_bit(&mut seen, 1u32) { name = read_ref(src, c, nt, "NameId", line)?; }
        else if bytes_eq(k, b"levelParams") && mark_bit(&mut seen, 2u32) { lps = read_lps(src, c, nt, line)?; }
        else if bytes_eq(k, b"type") && mark_bit(&mut seen, 4u32) { ty = read_ref(src, c, et, "ExprId", line)?; }
        else if dk == 0u8 && bytes_eq(k, b"isUnsafe") && mark_bit(&mut seen, 8u32) { is_unsafe = read_bool_j(src, c); }
        else if dk == 3u8 && bytes_eq(k, b"isUnsafe") && mark_bit(&mut seen, 128u32) { is_unsafe = read_bool_j(src, c); }
        else if (dk == 1u8 || dk == 2u8 || dk == 3u8) && bytes_eq(k, b"value") && mark_bit(&mut seen, 8u32) { val = read_ref(src, c, et, "ExprId", line)?; }
        else if (dk == 1u8 || dk == 2u8 || dk == 3u8) && bytes_eq(k, b"all") && mark_bit(&mut seen, 16u32) { all = read_ref_vec(src, c, nt, "NameId", line)?; }
        else if dk == 1u8 && bytes_eq(k, b"hints") && mark_bit(&mut seen, 32u32) {
            if peek_b(src, c) == b'"' {
                let s = decode_json_str(src, c, line)?;
                if bytes_eq(s.as_bytes(), b"opaque") { hints = ReducibilityHints::Opaque; } else if bytes_eq(s.as_bytes(), b"abbrev") { hints = ReducibilityHints::Abbrev; } else { return Result::Err(err_line(line, "invalid hints")); }
            } else {
                expect_b(src, c, b'{'); let mut hf = true; let (hl, hh) = next_key(src, c, &mut hf, line)?;
                if !bytes_eq(span_of(src, hl, hh), b"regular") { return Result::Err(err_line(line, "invalid hints")); }
                hints = ReducibilityHints::Regular(read_u32_j(src, c)); expect_b(src, c, b'}');
            }
        } else if dk == 1u8 && bytes_eq(k, b"safety") && mark_bit(&mut seen, 64u32) {
            let s = decode_json_str(src, c, line)?;
            if bytes_eq(s.as_bytes(), b"safe") { safety = DefSafety::Safe; } else if bytes_eq(s.as_bytes(), b"unsafe") { safety = DefSafety::Unsafe; } else if bytes_eq(s.as_bytes(), b"partial") { safety = DefSafety::Partial; } else { return Result::Err(err_line(line, "invalid safety")); }
        } else if dk == 4u8 && bytes_eq(k, b"kind") && mark_bit(&mut seen, 256u32) {
            let s = decode_json_str(src, c, line)?;
            if bytes_eq(s.as_bytes(), b"type") { qkind = QuotKind::Type; } else if bytes_eq(s.as_bytes(), b"ctor") { qkind = QuotKind::Ctor; } else if bytes_eq(s.as_bytes(), b"lift") { qkind = QuotKind::Lift; } else if bytes_eq(s.as_bytes(), b"ind") { qkind = QuotKind::Ind; } else { return Result::Err(err_line(line, "invalid quot kind")); }
        } else { c.ok = false; break; }
        if c.pos <= before || c.pos > lim { c.ok = false; break; }
    }
    expect_b(src, c, b'}'); if !c.ok || seen != want { return Result::Err(err_line(line, "malformed declaration object")); }
    if dk == 0u8 { Result::Ok(ParsedDecl::AxiomD(AxiomVal { name, level_params: lps, ty, is_unsafe })) }
    else if dk == 1u8 { Result::Ok(ParsedDecl::DefnD(DefnVal { name, level_params: lps, ty, value: val, hints, safety, all })) }
    else if dk == 2u8 { Result::Ok(ParsedDecl::ThmD(ThmVal { name, level_params: lps, ty, value: val, all })) }
    else if dk == 3u8 { Result::Ok(ParsedDecl::OpaqueD(OpaqueVal { name, level_params: lps, ty, value: val, is_unsafe, all })) }
    else { Result::Ok(ParsedDecl::QuotD(QuotVal { name, level_params: lps, ty, kind: qkind })) }
}

fn parse_ie_entry(
    src: &[u8], c: &mut Cur, vtag: &[u8], nt: &[u32], lt: &[u32], et: &[u32],
    lvls: &LevelArena, exprs: &mut ExprArena, saw_nat: &mut bool, saw_str: &mut bool, line: u64,
) -> Result<u32, String> with Alloc {
    let vlen = vtag.len();
    let ek: u8 = if vlen == 3usize && vtag[0usize] == b'a' && vtag[1usize] == b'p' && vtag[2usize] == b'p' { 1u8 }
        else if vlen == 4usize && vtag[0usize] == b'b' && vtag[1usize] == b'v' && vtag[2usize] == b'a' && vtag[3usize] == b'r' {
            let idx = read_u64_j(src, c); if !c.ok { return Result::Err(err_line(line, "invalid bvar index")); }
            if idx >= (BVAR_MAX_EXCLUSIVE as u64) { return Result::Err(err_line_id(line, "bvar index ", idx, " >= 2^32 - 1")); }
            return Result::Ok(exprs.mk_bvar(u32::truncate(idx)));
        }
        else if vlen == 5usize && vtag[0usize] == b'c' && vtag[1usize] == b'o' && vtag[2usize] == b'n' && vtag[3usize] == b's' && vtag[4usize] == b't' { 2u8 }
        else if vlen == 3usize && vtag[0usize] == b'l' && vtag[1usize] == b'a' && vtag[2usize] == b'm' { 3u8 }
        else if bytes_eq(vtag, b"forallE") { 4u8 }
        else if bytes_eq(vtag, b"letE") { 5u8 }
        else if bytes_eq(vtag, b"proj") { 6u8 }
        else if bytes_eq(vtag, b"sort") { return Result::Ok(exprs.mk_sort(lvls, read_ref(src, c, lt, "LevelId", line)?)); }
        else if bytes_eq(vtag, b"natVal") {
            let s = decode_json_str(src, c, line)?; let bs = s.as_bytes();
            if bs.is_empty() || bs.len() > 25000usize || (bs.len() > 1usize && bs[0usize] == b'0') { return Result::Err(err_line(line, "invalid decimal natVal")); }
            for i in 0usize..bs.len() { if bs[i] < b'0' || bs[i] > b'9' { return Result::Err(err_line(line, "non-digit in decimal natVal")); } }
            let bn = match BigNat::from_dec_bytes(bs) { Option::Some(v) => v, Option::None => return Result::Err(err_line(line, "invalid decimal natVal")) };
            *saw_nat = true; return Result::Ok(exprs.mk_lit_nat(bn));
        }
        else if bytes_eq(vtag, b"strVal") { *saw_str = true; return Result::Ok(exprs.mk_lit_str(decode_json_str(src, c, line)?)); }
        else if bytes_eq(vtag, b"mdata") { return Result::Err(err_line(line, "mdata records are refused in kernel export")); }
        else { return Result::Err(err_line(line, "unknown expr variant")); };
    let want: u32 = if ek == 1u8 || ek == 2u8 { 3u32 } else if ek == 3u8 || ek == 4u8 { 15u32 } else if ek == 5u8 { 31u32 } else { 7u32 };
    expect_b(src, c, b'{');
    let (mut a, mut b, mut cv, mut dv, mut seen, mut bi, mut nd, mut first) = (0u32, 0u32, 0u32, 0u32, 0u32, BI_DEFAULT, false, true);
    let (mut raw_fn, mut raw_arg): (u64, u64) = (0u64, 0u64);
    let mut us: Vec<u32> = Vec::new();
    let lim = c.hi;
    while c.ok && c.pos < lim decreases lim - c.pos {
        let before = c.pos; if peek_b(src, c) == b'}' { break; }
        let (kl, kh) = next_key(src, c, &mut first, line)?; let k = span_of(src, kl, kh);
        if ek == 1u8 && bytes_eq(k, b"fn") && mark_bit(&mut seen, 1u32) { raw_fn = read_u64_j(src, c); }
        else if ek == 1u8 && bytes_eq(k, b"arg") && mark_bit(&mut seen, 2u32) { raw_arg = read_u64_j(src, c); }
        else if ek == 2u8 && bytes_eq(k, b"name") && mark_bit(&mut seen, 1u32) { a = read_ref(src, c, nt, "NameId", line)?; }
        else if ek == 2u8 && bytes_eq(k, b"us") && mark_bit(&mut seen, 2u32) { us = read_ref_vec(src, c, lt, "LevelId", line)?; }
        else if (ek == 3u8 || ek == 4u8 || ek == 5u8) && bytes_eq(k, b"name") && mark_bit(&mut seen, 1u32) { a = read_ref(src, c, nt, "NameId", line)?; }
        else if (ek == 3u8 || ek == 4u8 || ek == 5u8) && bytes_eq(k, b"type") && mark_bit(&mut seen, 2u32) { b = read_ref(src, c, et, "ExprId", line)?; }
        else if (ek == 3u8 || ek == 4u8) && bytes_eq(k, b"body") && mark_bit(&mut seen, 4u32) { cv = read_ref(src, c, et, "ExprId", line)?; }
        else if (ek == 3u8 || ek == 4u8) && bytes_eq(k, b"binderInfo") && mark_bit(&mut seen, 8u32) {
            let s = decode_json_str(src, c, line)?; let bs = s.as_bytes();
            if bytes_eq(bs, b"default") { bi = BI_DEFAULT; } else if bytes_eq(bs, b"implicit") { bi = BI_IMPLICIT; } else if bytes_eq(bs, b"strictImplicit") { bi = BI_STRICT_IMPLICIT; } else if bytes_eq(bs, b"instImplicit") { bi = BI_INST_IMPLICIT; } else { return Result::Err(err_line(line, "invalid binderInfo")); }
        } else if ek == 5u8 && bytes_eq(k, b"value") && mark_bit(&mut seen, 4u32) { cv = read_ref(src, c, et, "ExprId", line)?; }
        else if ek == 5u8 && bytes_eq(k, b"body") && mark_bit(&mut seen, 8u32) { dv = read_ref(src, c, et, "ExprId", line)?; }
        else if ek == 5u8 && bytes_eq(k, b"nondep") && mark_bit(&mut seen, 16u32) { nd = read_bool_j(src, c); }
        else if ek == 6u8 && bytes_eq(k, b"typeName") && mark_bit(&mut seen, 1u32) { a = read_ref(src, c, nt, "NameId", line)?; }
        else if ek == 6u8 && bytes_eq(k, b"idx") && mark_bit(&mut seen, 2u32) {
            let pi = read_u64_j(src, c); if c.ok && pi >= (BVAR_MAX_EXCLUSIVE as u64) { return Result::Err(err_line_id(line, "proj index ", pi, " >= 2^32 - 1")); } b = u32::truncate(pi);
        } else if ek == 6u8 && bytes_eq(k, b"struct") && mark_bit(&mut seen, 4u32) { cv = read_ref(src, c, et, "ExprId", line)?; }
        else { c.ok = false; break; }
        if c.pos <= before || c.pos > lim { c.ok = false; break; }
    }
    expect_b(src, c, b'}'); if !c.ok || seen != want { return Result::Err(err_line(line, "malformed expr object")); }
    if ek == 1u8 { a = resolve_ref(raw_fn, et, "ExprId", line)?; b = resolve_ref(raw_arg, et, "ExprId", line)?; Result::Ok(exprs.mk_app(a, b)) } else if ek == 2u8 { Result::Ok(exprs.mk_const(lvls, a, us)) }
    else if ek == 3u8 { Result::Ok(exprs.mk_lam(a, b, cv, bi)) } else if ek == 4u8 { Result::Ok(exprs.mk_forall(a, b, cv, bi)) }
    else if ek == 5u8 { Result::Ok(exprs.mk_let(a, b, cv, dv, nd)) } else { Result::Ok(exprs.mk_proj(a, b, cv)) }
}

/// The value of an `in` record, as the name it adds.
fn parse_name_body(src: &[u8], c: &mut Cur, vtag: &[u8], nt: &[u32], names: &mut NameArena, line: u64) -> Result<u32, String> with Alloc + div {
    // Two lets, not a tuple: the operand-order check refuses two calls into another file there.
    let is_str = bytes_eq(vtag, b"str");
    let is_num = bytes_eq(vtag, b"num");
    if !is_str && !is_num { return Result::Err(err_line(line, "unknown name variant")); }
    expect_b(src, c, b'{');
    let (mut pre, mut num_v, mut seen, mut nf, mut sv) = (NAME_ANON, 0u64, 0u32, true, String::new());
    let lim = c.hi;
    while c.ok && c.pos < lim decreases lim - c.pos {
        let nb = c.pos; if peek_b(src, c) == b'}' { break; }
        let (fl, fh) = next_key(src, c, &mut nf, line)?; let fk = span_of(src, fl, fh);
        if bytes_eq(fk, b"pre") && mark_bit(&mut seen, 1u32) { pre = read_ref(src, c, nt, "NameId", line)?; }
        else if is_str && bytes_eq(fk, b"str") && mark_bit(&mut seen, 2u32) { sv = decode_json_str(src, c, line)?; }
        else if is_num && bytes_eq(fk, b"i") && mark_bit(&mut seen, 2u32) { num_v = read_u64_j(src, c); }
        else { c.ok = false; break; }
        if c.pos <= nb || c.pos > lim { c.ok = false; break; }
    }
    expect_b(src, c, b'}'); if !c.ok || seen != 3u32 { return Result::Err(err_line(line, "malformed name entry")); }
    Result::Ok(if is_str { names.mk_str(pre, sv.as_str()) } else { names.mk_num(pre, num_v) })
}

/// The value of an `il` record, as the level it adds.
fn parse_level_body(src: &[u8], c: &mut Cur, vtag: &[u8], nt: &[u32], lt: &[u32], lvls: &mut LevelArena, line: u64) -> Result<u32, String> with Alloc + div {
    if bytes_eq(vtag, b"succ") { Result::Ok(lvls.mk_succ(read_ref(src, c, lt, "LevelId", line)?)) }
    else if bytes_eq(vtag, b"param") { Result::Ok(lvls.mk_param(read_ref(src, c, nt, "NameId", line)?)) }
    else if bytes_eq(vtag, b"max") || bytes_eq(vtag, b"imax") {
        let pair = read_ref_vec(src, c, lt, "LevelId", line)?;
        if pair.len() != 2usize { return Result::Err(err_line(line, "max/imax expects 2 levels")); }
        Result::Ok(if bytes_eq(vtag, b"max") { lvls.mk_max(pair[0usize], pair[1usize]) } else { lvls.mk_imax(pair[0usize], pair[1usize]) })
    } else { Result::Err(err_line(line, "unknown level variant")) }
}

/// Strict fast zero-copy `lean4export 3.1.0` NDJSON stream parser matching `Replay.lean`.
pub fn parse_ndjson_stream(src: &[u8], names: &mut NameArena, lvls: &mut LevelArena, exprs: &mut ExprArena) -> Result<ParsedStream, String> with Alloc + div {
    if validate_utf8(src).is_err() { return Result::Err(String::from_str("invalid UTF-8 in NDJSON stream")); }
    if src.is_empty() { return Result::Err(String::from_str("empty NDJSON stream (missing or invalid meta header)")); }
    if src[src.len() - 1usize] != b'\n' { return Result::Err(String::from_str("truncated NDJSON stream (missing trailing newline)")); }
    let est_exprs = src.len() / 52usize;
    if est_exprs > 2048usize {
        exprs.nodes.reserve(est_exprs * 2usize);
        exprs.meta.reserve(est_exprs * 2usize);
    }
    let mut name_tab: Vec<u32> = Vec::with_capacity(1024usize); name_tab.push(NAME_ANON);
    let mut lvl_tab: Vec<u32> = Vec::with_capacity(256usize); lvl_tab.push(LVL_ZERO);
    let (mut expr_tab, mut decls): (Vec<u32>, Vec<ParsedDecl>) = (Vec::with_capacity(if est_exprs > 2048usize { est_exprs } else { 2048usize }), Vec::with_capacity(128usize));
    let (mut saw_nat_lit, mut saw_str_lit, mut last_was_decl, mut pos, mut line_no) = (false, false, false, 0usize, 0u64);
    while pos < src.len() decreases src.len() - pos {
        let lo = pos;
        while pos < src.len() && src[pos] != b'\n' invariant lo <= pos decreases src.len() - pos { pos += 1usize; }
        let hi = pos; if pos < src.len() { pos += 1usize; } line_no += 1u64;
        if pos <= lo || pos > src.len() { return Result::Err(err_line(line_no, "no progress in NDJSON stream")); }
        if lo == hi { return Result::Err(err_line(line_no, "empty line in NDJSON stream")); }
        let (mut c, mut top_f) = (Cur { hi, pos: lo, ok: true }, true); expect_b(src, &mut c, b'{');
        let (k0_lo, k0_hi) = next_key(src, &mut c, &mut top_f, line_no)?; let k0 = span_of(src, k0_lo, k0_hi);
        if line_no == 1u64 {
            if !bytes_eq(k0, b"meta") { return Result::Err(String::from_str("line 1: missing or invalid meta header")); }
            parse_meta_header(src, &mut c)?;
        } else if k0.len() == 2usize && k0[0usize] == b'i' && k0[1usize] == b'e' {
            let got_id = read_u64_j(src, &mut c); if !c.ok { return Result::Err(err_line(line_no, "malformed table ID")); }
            let exp_id = expr_tab.len() as u64;
            if got_id != exp_id || exp_id >= (BVAR_MAX_EXCLUSIVE as u64) { return Result::Err(err_line_id(line_no, "non-dense or invalid table ID ", got_id, "")); }
            let (vl, vh) = next_key(src, &mut c, &mut top_f, line_no)?;
            let vtag = span_of(src, vl, vh);
            expr_tab.push(parse_ie_entry(src, &mut c, vtag, name_tab.as_slice(), lvl_tab.as_slice(), expr_tab.as_slice(), lvls, exprs, &mut saw_nat_lit, &mut saw_str_lit, line_no)?);
            last_was_decl = false;
        } else if bytes_eq(k0, b"meta") { return Result::Err(err_line(line_no, "unexpected duplicate meta header after line 1")); }
        else if bytes_eq(k0, b"axiom") || bytes_eq(k0, b"def") || bytes_eq(k0, b"thm") || bytes_eq(k0, b"opaque") || bytes_eq(k0, b"quot") || bytes_eq(k0, b"inductive") {
            decls.push(parse_decl_line(src, &mut c, k0, name_tab.as_slice(), expr_tab.as_slice(), line_no)?);
            last_was_decl = true;
        } else {
            if bytes_eq(k0, b"mdata") { return Result::Err(err_line(line_no, "mdata records are refused in kernel export")); }
            let tag_first = bytes_eq(k0, b"in") || bytes_eq(k0, b"il") || bytes_eq(k0, b"ie");
            if tag_first {
                let got_id = read_u64_j(src, &mut c); if !c.ok { return Result::Err(err_line(line_no, "malformed table ID")); }
                let exp_id: u64 = if bytes_eq(k0, b"in") { name_tab.len() as u64 } else if bytes_eq(k0, b"il") { lvl_tab.len() as u64 } else { expr_tab.len() as u64 };
                if got_id != exp_id || exp_id >= (BVAR_MAX_EXCLUSIVE as u64) { return Result::Err(err_line_id(line_no, "non-dense or invalid table ID ", got_id, "")); }
                let (vl, vh) = next_key(src, &mut c, &mut top_f, line_no)?;
                let vtag = span_of(src, vl, vh);
                if bytes_eq(k0, b"ie") {
                    expr_tab.push(parse_ie_entry(src, &mut c, vtag, name_tab.as_slice(), lvl_tab.as_slice(), expr_tab.as_slice(), lvls, exprs, &mut saw_nat_lit, &mut saw_str_lit, line_no)?);
                } else if bytes_eq(k0, b"in") {
                    let nid = parse_name_body(src, &mut c, vtag, name_tab.as_slice(), names, line_no)?;
                    name_tab.push(nid);
                } else {
                    let lid = parse_level_body(src, &mut c, vtag, name_tab.as_slice(), lvl_tab.as_slice(), lvls, line_no)?;
                    lvl_tab.push(lid);
                }
                last_was_decl = false;
            } else {
                let pl = c.pos; skip_jval(src, &mut c, 16usize); let ph = c.pos;
                if !c.ok { return Result::Err(err_line(line_no, "malformed table value")); }
                let (tl, th) = next_key(src, &mut c, &mut top_f, line_no)?;
                let got_id = read_u64_j(src, &mut c);
                let (tk, vtag) = (span_of(src, tl, th), span_of(src, k0_lo, k0_hi));
                let exp_id: u64 = if bytes_eq(tk, b"in") { name_tab.len() as u64 } else if bytes_eq(tk, b"il") { lvl_tab.len() as u64 } else if bytes_eq(tk, b"ie") { expr_tab.len() as u64 } else { return Result::Err(err_line(line_no, "unknown top-level record tag")); };
                if !c.ok || got_id != exp_id || exp_id >= (BVAR_MAX_EXCLUSIVE as u64) { return Result::Err(err_line_id(line_no, "non-dense or invalid table ID ", got_id, "")); }
                let mut vc = Cur { hi: ph, pos: pl, ok: true };
                if bytes_eq(tk, b"in") {
                    let nid = parse_name_body(src, &mut vc, vtag, name_tab.as_slice(), names, line_no)?;
                    name_tab.push(nid);
                } else if bytes_eq(tk, b"il") {
                    let lid = parse_level_body(src, &mut vc, vtag, name_tab.as_slice(), lvl_tab.as_slice(), lvls, line_no)?;
                    lvl_tab.push(lid);
                } else {
                    expr_tab.push(parse_ie_entry(src, &mut vc, vtag, name_tab.as_slice(), lvl_tab.as_slice(), expr_tab.as_slice(), lvls, exprs, &mut saw_nat_lit, &mut saw_str_lit, line_no)?);
                }
                skip_ws(src, &mut vc); if !vc.ok || vc.pos != vc.hi { return Result::Err(err_line(line_no, "trailing characters in table entry")); }
                last_was_decl = false;
            }
        }
        expect_b(src, &mut c, b'}'); skip_ws(src, &mut c);
        if !c.ok || c.pos != c.hi { return Result::Err(err_line(line_no, "trailing characters after JSON object on line")); }
    }
    if decls.is_empty() { return Result::Err(String::from_str("truncated NDJSON stream (0 declarations)")); }
    if !last_was_decl { return Result::Err(String::from_str("truncated NDJSON stream (trailing table records after last declaration)")); }
    Result::Ok(ParsedStream { decls, saw_nat_lit, saw_str_lit, total_lines: line_no })
}
