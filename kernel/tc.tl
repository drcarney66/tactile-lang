//! Fast, stack-safe pure-Tactile Lean 4.35 CIC typechecker engine (`kernel/tc.tl`).
//!
//! Zero explicit lifetime parameters, zero FFI, zero upward crate edges (`lang`, `std`,
//! `tcb`, `crate::*` only). Deep `Level::Max`, `ForallE`, `Lam`, `LetE`, `App`, and `Nat.succ`
//! chains are processed iteratively with O(1) call-stack depth and per-declaration closed caches.

use tcb::spec::prims::Digest256;
use crate::bignat::BigNat;
use crate::expr::{
    ConstantInfo, ExprArena, ExprNode, NameArena, QuotKind, RecursorRule, ReducibilityHints,
};
use crate::level::{LVL_ZERO, LevelArena, LevelNode};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use tcb::spec::prims::bytes_eq;

/// Lean 4.35's default `LEAN_NAT_MAX_SIZE`: the kernel refuses `Nat` numerals above 128 MiB.
const NAT_MAX_SIZE_BYTES: u64 = 134_217_728u64;
/// Evaluation budget for `Nat.pow` with a base above `2`, on a lower bound of the result's bits (so
/// a result below twice this is computed). Lean computes up to the size limit; our multiplication is
/// schoolbook, and unfolding `Nat.pow` instead would exhaust memory, so a larger one is refused.
const MAX_NAT_ACCEL_POW_BITS: u64 = 1_048_576u64;
const TC_FVAR_BASE: u32 = 0x4000_0000u32;
const SMALL_APP_CAP: usize = 16usize;
const SMALL_LVL_CAP: usize = 8usize;

fn pack_pair(a: u32, b: u32) -> u64 {
    let lo = b ^ a.wrapping_mul(0x9e37_79b9u32);
    ((a as u64) << 32u32) | (lo as u64)
}

fn hint_rank(h: ReducibilityHints) -> u64 {
    match h {
        ReducibilityHints::Abbrev => 0xffff_ffff_ffff_ffffu64,
        ReducibilityHints::Regular(d) => (d as u64) + 1u64,
        ReducibilityHints::Opaque => 0u64,
    }
}

fn bignat_bit_len(n: &BigNat) -> u64 {
    let len = n.limbs.len();
    if len == 0usize { return 0u64; }
    let (mut top, mut bits) = (n.limbs[len - 1usize], 0u64);
    while top > 0u32 decreases top { top >>= 1u32; bits += 1u64; }
    ((len - 1usize) as u64) * 32u64 + bits
}

/// Lean's `nat_size_in_bytes`: whole 64-bit words, at least one.
fn nat_size_bytes(n: &BigNat) -> u64 {
    let len = n.limbs.len() as u64;
    if len == 0u64 { return 8u64; }
    ((len - 1u64) / 2u64 + 1u64).saturating_mul(8u64)
}

fn check_nat_size(bytes: u64) -> Result<(), String> with Alloc {
    if bytes > NAT_MAX_SIZE_BYTES { return Result::Err(String::from_str("natSizeExceeded")); }
    Result::Ok(())
}

/// Lean's `get_count_arg`: an exponent or shift amount must fit in `u32`.
fn nat_count_arg(n: &BigNat) -> Result<u64, String> with Alloc {
    if let Option::Some(v) = n.to_u64_opt() { if v <= 0xffff_ffffu64 { return Result::Ok(v); } }
    Result::Err(String::from_str("natCountTooLarge"))
}

/// The errors by which the kernel refuses a `Nat` operation: Lean's two, and our `Nat.pow` budget.
fn is_nat_refusal(err: &String) -> bool {
    bytes_eq(err.as_bytes(), b"natSizeExceeded") || bytes_eq(err.as_bytes(), b"natCountTooLarge")
        || bytes_eq(err.as_bytes(), b"natPowBudgetExceeded")
}

/// A `Nat` operation result under Lean's size limit. `None` from `BigNat` is over the limit.
fn nat_within_limit(r: Option<BigNat>) -> Result<BigNat, String> with Alloc {
    match r {
        Option::Some(v) => { check_nat_size(nat_size_bytes(&v))?; Result::Ok(v) }
        Option::None => Result::Err(String::from_str("natSizeExceeded")),
    }
}

// ---- Section 1: `LocalEntry`, `WellKnownIds`, and `KernelEnv` ---------------------------------------

#[derive(Copy, Clone, Eq)]
pub struct LocalEntry { pub fvar_id: u32, pub ty: u32, pub val: Option<u32> }

#[derive(Copy, Clone)]
struct TcCacheEntry {
    infer_tag: u32,
    infer_val: u32,
    whnf_tag: u32,
    whnf_val: u32,
    is_prop_tag: u32,
}

pub struct WellKnownIds {
    pub propext: u32, pub quot_sound: u32, pub quot: u32, pub quot_mk: u32,
    pub quot_lift: u32, pub quot_ind: u32, pub eq: u32,
    pub nat: u32, pub nat_zero: u32, pub nat_succ: u32, pub nat_add: u32, pub nat_sub: u32,
    pub nat_mul: u32, pub nat_div: u32, pub nat_mod: u32, pub nat_pow: u32, pub nat_gcd: u32,
    pub nat_beq: u32, pub nat_ble: u32, pub nat_land: u32, pub nat_lor: u32, pub nat_xor: u32,
    pub nat_shl: u32, pub nat_shr: u32,
    pub bool_ty: u32, pub bool_true: u32, pub bool_false: u32,
    pub string_ty: u32, pub string_of_list: u32, pub string_mk: u32,
    pub char_ty: u32, pub char_of_nat: u32,
    pub list_ty: u32, pub list_nil: u32, pub list_cons: u32,
    pub opt_param: u32, pub auto_param: u32, pub out_param: u32, pub semi_out_param: u32,
}

impl WellKnownIds {
    fn intern_all(n: &mut NameArena) -> WellKnownIds with Alloc {
        WellKnownIds {
            propext: n.mk_path1("propext"), quot_sound: n.mk_path2("Quot", "sound"),
            quot: n.mk_path1("Quot"), quot_mk: n.mk_path2("Quot", "mk"),
            quot_lift: n.mk_path2("Quot", "lift"), quot_ind: n.mk_path2("Quot", "ind"),
            eq: n.mk_path1("Eq"), nat: n.mk_path1("Nat"), nat_zero: n.mk_path2("Nat", "zero"),
            nat_succ: n.mk_path2("Nat", "succ"), nat_add: n.mk_path2("Nat", "add"),
            nat_sub: n.mk_path2("Nat", "sub"), nat_mul: n.mk_path2("Nat", "mul"),
            nat_div: n.mk_path2("Nat", "div"), nat_mod: n.mk_path2("Nat", "mod"),
            nat_pow: n.mk_path2("Nat", "pow"), nat_gcd: n.mk_path2("Nat", "gcd"),
            nat_beq: n.mk_path2("Nat", "beq"), nat_ble: n.mk_path2("Nat", "ble"),
            nat_land: n.mk_path2("Nat", "land"), nat_lor: n.mk_path2("Nat", "lor"),
            nat_xor: n.mk_path2("Nat", "xor"), nat_shl: n.mk_path2("Nat", "shiftLeft"),
            nat_shr: n.mk_path2("Nat", "shiftRight"),
            bool_ty: n.mk_path1("Bool"), bool_true: n.mk_path2("Bool", "true"),
            bool_false: n.mk_path2("Bool", "false"),
            string_ty: n.mk_path1("String"), string_of_list: n.mk_path2("String", "ofList"),
            string_mk: n.mk_path2("String", "mk"), char_ty: n.mk_path1("Char"),
            char_of_nat: n.mk_path2("Char", "ofNat"), list_ty: n.mk_path1("List"),
            list_nil: n.mk_path2("List", "nil"), list_cons: n.mk_path2("List", "cons"),
            opt_param: n.mk_path1("optParam"), auto_param: n.mk_path1("autoParam"),
            out_param: n.mk_path1("outParam"), semi_out_param: n.mk_path1("semiOutParam"),
        }
    }
}

pub struct KernelEnv {
    pub names: NameArena, pub lvls: LevelArena, pub exprs: ExprArena, pub wk: WellKnownIds,
    pub decls: HashMap<u32, ConstantInfo>, pub decl_order: Vec<u32>,
    pub base_names: HashMap<u32, bool>, pub base_order: Vec<u32>,
    pub unit_names: HashMap<u32, bool>, pub unit_order: Vec<u32>,
    pub base_decl_records: u64, pub unit_decl_records: u64,
    pub cur_lparams: Vec<u32>, pub lctx: Vec<LocalEntry>, pub next_fvar: u32,
    pub infer_cache_closed: HashMap<u32, u32>, pub whnf_cache_closed: HashMap<u32, u32>,
    pub def_eq_cache_closed: HashMap<u64, bool>,
    pub cached_str_ty: Option<u32>, pub cached_nat_ty: Option<u32>,
    infer_unchecked_closed: HashMap<u32, u32>,
    tc_locals: Vec<Option<LocalEntry>>,
    tc_epoch: u32,
    tc_cache: Vec<TcCacheEntry>,
    def_eq_cache: HashMap<u64, u32>,
    const_ty_cache: HashMap<u32, u32>,
    /// Bodies instantiated at a constant's levels, `(epoch << 32) | result`, keyed on the constant
    /// node and the body: Lean's `instantiate_value_lparams` cache.
    inst_cache: HashMap<u64, u64>,
    /// Closure hashes of base constants, shared between the pinned dependency closures.
    pub closure_hashes: HashMap<u32, Digest256>,
}

impl Drop for KernelEnv {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let KernelEnv {
            names, lvls, exprs, wk: _, decls, decl_order, base_names, base_order,
            unit_names, unit_order, base_decl_records: _, unit_decl_records: _,
            cur_lparams, lctx, next_fvar: _, infer_cache_closed, whnf_cache_closed,
            def_eq_cache_closed, cached_str_ty: _, cached_nat_ty: _, infer_unchecked_closed,
            tc_locals, tc_epoch: _, tc_cache, def_eq_cache, const_ty_cache, inst_cache, closure_hashes,
        } = self;
        let _ = (
            names, lvls, exprs, decls, decl_order, base_names, base_order, unit_names, unit_order,
            cur_lparams, lctx, infer_cache_closed, whnf_cache_closed, def_eq_cache_closed,
            infer_unchecked_closed, tc_locals, tc_cache, def_eq_cache, const_ty_cache, inst_cache, closure_hashes,
        );
    }
}

impl KernelEnv {
    pub fn new() -> KernelEnv with Alloc {
        let mut names = NameArena::new();
        let wk = WellKnownIds::intern_all(&mut names);
        KernelEnv {
            names, lvls: LevelArena::new(), exprs: ExprArena::new(), wk,
            decls: HashMap::new(), decl_order: Vec::new(),
            base_names: HashMap::new(), base_order: Vec::new(),
            unit_names: HashMap::new(), unit_order: Vec::new(),
            base_decl_records: 0u64, unit_decl_records: 0u64,
            cur_lparams: Vec::new(), lctx: Vec::new(), next_fvar: 0u32,
            infer_cache_closed: HashMap::new(), whnf_cache_closed: HashMap::new(),
            def_eq_cache_closed: HashMap::new(),
            cached_str_ty: Option::None, cached_nat_ty: Option::None,
            infer_unchecked_closed: HashMap::new(),
            tc_locals: Vec::new(),
            tc_epoch: 1u32,
            tc_cache: Vec::new(),
            def_eq_cache: HashMap::new(),
            closure_hashes: HashMap::new(), const_ty_cache: HashMap::new(), inst_cache: HashMap::new(),
        }
    }

    fn bump_tc_epoch(&mut self) {
        if self.tc_epoch < 0x3fff_fff0u32 {
            self.tc_epoch += 1u32;
        } else {
            let empty = TcCacheEntry { infer_tag: 0u32, infer_val: 0u32, whnf_tag: 0u32, whnf_val: 0u32, is_prop_tag: 0u32 };
            for i in 0usize..self.tc_cache.len() { self.tc_cache[i] = empty; }
            self.def_eq_cache.clear();
            self.inst_cache.clear();
            self.tc_epoch = 1u32;
        }
    }

    pub fn reset_tc_state(&mut self, lparams: &[u32]) with Alloc {
        self.cur_lparams.clear();
        self.cur_lparams.extend_from_slice(lparams);
        self.lctx.clear();
        self.next_fvar = 0u32;
        self.tc_locals.clear();
        self.bump_tc_epoch();
        if self.inst_cache.len() > 4096usize { self.inst_cache = HashMap::new(); }
        if self.def_eq_cache.capacity() > 4096usize {
            self.def_eq_cache = HashMap::new();
        } else if self.def_eq_cache.len() > 2048usize {
            self.def_eq_cache.clear();
        }
    }

    /// Removes a temporary constant, and every type remembered for it.
    pub fn forget_const(&mut self, nid: u32) with Alloc {
        let _ = self.decls.remove(&nid);
        self.const_ty_cache.clear();
        self.bump_tc_epoch();
    }

    pub fn rollback_unit(&mut self) with Alloc {
        for i in 0usize..self.unit_order.len() {
            let nid = self.unit_order[i];
            let _ = self.decls.remove(&nid);
            let _ = self.unit_names.remove(&nid);
        }
        self.decl_order.truncate(self.base_order.len());
        self.unit_order.clear();
        self.unit_names.clear();
        self.unit_decl_records = 0u64;
        self.const_ty_cache.clear();
        let empty: [u32; 0] = [];
        self.reset_tc_state(empty.as_slice());
    }

    pub fn push_local(&mut self, ty: u32, val: Option<u32>) -> u32 with Alloc {
        let fid = self.next_fvar;
        self.next_fvar += 1u32;
        self.lctx.push(LocalEntry { fvar_id: fid, ty, val });
        self.exprs.mk_fvar(fid)
    }

    pub fn pop_locals_to(&mut self, mark: usize) {
        self.lctx.truncate(mark);
        self.next_fvar = u32::truncate(mark);
        self.const_ty_cache.clear();
        self.bump_tc_epoch();
    }

    fn push_tc_local(&mut self, ty: u32, val: Option<u32>) -> (u32, u32) with Alloc {
        let fid = TC_FVAR_BASE + u32::truncate(self.tc_locals.len());
        self.tc_locals.push(Option::Some(LocalEntry { fvar_id: fid, ty, val }));
        (self.exprs.mk_fvar(fid), fid)
    }

    fn pop_tc_local(&mut self, fid: u32) {
        if fid >= TC_FVAR_BASE {
            let idx = (fid - TC_FVAR_BASE) as usize;
            if idx < self.tc_locals.len() { self.tc_locals[idx] = Option::None; }
        }
    }

    fn pop_tc_locals(&mut self, fids: &[u32]) {
        for i in 0usize..fids.len() { self.pop_tc_local(fids[i]); }
    }

    pub fn lookup_fvar(&self, fid: u32) -> Option<LocalEntry> {
        if fid >= TC_FVAR_BASE {
            let idx = (fid - TC_FVAR_BASE) as usize;
            return if idx < self.tc_locals.len() { self.tc_locals[idx] } else { Option::None };
        }
        let idx = fid as usize;
        if idx < self.lctx.len() && self.lctx[idx].fvar_id == fid { return Option::Some(self.lctx[idx]); }
        let mut i = self.lctx.len();
        while i > 0usize decreases i { i -= 1usize; if self.lctx[i].fvar_id == fid { return Option::Some(self.lctx[i]); } }
        Option::None
    }

    pub fn get_decl(&self, nid: u32) -> Option<&ConstantInfo> { self.decls.get(&nid) }
    pub fn has_decl(&self, nid: u32) -> bool { self.decls.contains_key(&nid) }
    fn is_locally_closed(&self, e: u32) -> bool { self.exprs.meta[e as usize].loose_bvar_range == 0u32 }

    fn strip_mdata_fast(&self, e: u32) -> u32 {
        match &self.exprs.nodes[e as usize] {
            ExprNode::MData(_) => self.exprs.strip_mdata(e),
            _ => e,
        }
    }

    fn get_app_fn(&self, e: u32) -> u32 {
        let mut cur = e;
        for _ in 0usize..self.exprs.nodes.len() {
            match &self.exprs.nodes[cur as usize] {
                ExprNode::App(f, _) => { cur = *f; }
                ExprNode::MData(inner) => { cur = *inner; }
                _ => break,
            }
        }
        cur
    }

    fn get_app_fn_and_arity(&self, e: u32) -> (u32, usize) {
        let (mut cur, mut n) = (e, 0usize);
        for _ in 0usize..self.exprs.nodes.len() {
            match &self.exprs.nodes[cur as usize] {
                ExprNode::App(f, _) => { cur = *f; n += 1usize; }
                ExprNode::MData(inner) => { cur = *inner; }
                _ => break,
            }
        }
        (cur, n)
    }

    fn fill_app_args_small(&self, e: u32, arity: usize, out: &mut [u32; 16]) {
        let (mut cur, mut pos) = (e, arity);
        while pos > 0usize decreases pos {
            match &self.exprs.nodes[cur as usize] {
                ExprNode::App(f, a) => { pos -= 1usize; out[pos] = *a; cur = *f; }
                ExprNode::MData(inner) => { cur = *inner; }
                _ => break,
            }
        }
    }

    fn mk_app_range(&mut self, f: u32, args: &[u32], lo: usize, hi: usize) -> u32 with Alloc {
        let mut cur = f;
        for i in lo..hi { cur = self.exprs.mk_app(cur, args[i]); }
        cur
    }

    fn instantiate_slice(&mut self, e: u32, args: &[u32], lo: usize, hi: usize) -> u32 with Alloc + div {
        if lo >= hi || self.exprs.meta[e as usize].loose_bvar_range == 0u32 { return e; }
        self.exprs.instantiate_rev(&self.lvls, e, &args[lo..hi])
    }

    fn is_nat_op_name(&self, fn_nid: u32) -> bool {
        fn_nid == self.wk.nat_succ || fn_nid == self.wk.nat_add || fn_nid == self.wk.nat_sub
            || fn_nid == self.wk.nat_mul || fn_nid == self.wk.nat_div || fn_nid == self.wk.nat_mod
            || fn_nid == self.wk.nat_pow || fn_nid == self.wk.nat_gcd || fn_nid == self.wk.nat_land
            || fn_nid == self.wk.nat_lor || fn_nid == self.wk.nat_xor || fn_nid == self.wk.nat_shl
            || fn_nid == self.wk.nat_shr || fn_nid == self.wk.nat_beq || fn_nid == self.wk.nat_ble
    }

    fn ind_type_is_nonzero_sort(&self, ind_nid: u32) -> bool {
        let mut cur = match self.decls.get(&ind_nid) {
            Option::Some(ConstantInfo::Induct(iv)) => iv.ty,
            _ => return false,
        };
        for _ in 0usize..self.exprs.nodes.len() {
            match &self.exprs.nodes[cur as usize] {
                ExprNode::MData(inner) => { cur = *inner; }
                ExprNode::ForallE(_, _, body, _) => { cur = *body; }
                ExprNode::Sort(u) => {
                    return match self.lvls.node(*u) { LevelNode::Succ(_) => true, _ => false };
                }
                _ => return false,
            }
        }
        false
    }

    fn cannot_be_proof(&self, e: u32) -> bool {
        match &self.exprs.nodes[e as usize] {
            ExprNode::Sort(_) | ExprNode::ForallE(_, _, _, _) | ExprNode::LitNat(_) | ExprNode::LitStr(_) => return true,
            ExprNode::Const(nid, _) => {
                return match self.decls.get(nid) {
                    Option::Some(ConstantInfo::Induct(_)) => true,
                    Option::Some(ConstantInfo::Quot(qv)) => match qv.kind { QuotKind::Type => true, _ => false },
                    Option::Some(ConstantInfo::Ctor(cv)) => self.ind_type_is_nonzero_sort(cv.induct),
                    _ => false,
                };
            }
            ExprNode::App(_, _) => {
                let (fn_e, arity) = self.get_app_fn_and_arity(e);
                if let ExprNode::Const(nid, _) = &self.exprs.nodes[fn_e as usize] {
                    return match self.decls.get(nid) {
                        Option::Some(ConstantInfo::Induct(_)) => true,
                        Option::Some(ConstantInfo::Quot(qv)) => match qv.kind { QuotKind::Type => true, _ => false },
                        Option::Some(ConstantInfo::Ctor(cv)) =>
                            arity <= (cv.num_params as usize) + (cv.num_fields as usize)
                                && self.ind_type_is_nonzero_sort(cv.induct),
                        _ => false,
                    };
                }
            }
            _ => {}
        }
        false
    }

    fn ensure_tc_cache(&mut self, idx: usize) with Alloc {
        if idx >= self.tc_cache.len() {
            let want = idx + 1usize;
            self.tc_cache.reserve(want - self.tc_cache.len());
            let empty = TcCacheEntry { infer_tag: 0u32, infer_val: 0u32, whnf_tag: 0u32, whnf_val: 0u32, is_prop_tag: 0u32 };
            while self.tc_cache.len() < want decreases want - self.tc_cache.len() {
                self.tc_cache.push(empty);
            }
        }
    }

    fn levels_eq(&mut self, a: &[u32], b: &[u32]) -> bool with Alloc + div {
        if a.len() != b.len() { return false; }
        for i in 0usize..a.len() { if !self.lvls.is_eq(a[i], b[i]) { return false; } }
        true
    }

    fn has_cur_lparam(&self, nid: u32) -> bool {
        for i in 0usize..self.cur_lparams.len() { if self.cur_lparams[i] == nid { return true; } }
        false
    }

    fn try_expand_str_lit(&mut self, e: u32) -> Option<u32> with Alloc {
        let mut s_opt: Option<String> = Option::None;
        if let ExprNode::LitStr(st) = &self.exprs.nodes[e as usize] { s_opt = Option::Some(st.clone()); }
        match s_opt { Option::Some(st) => Option::Some(self.expand_str_lit(st.as_str())), Option::None => Option::None }
    }

    // ---- Section 2: Level Param Checks, Nat Acceleration & String Expansion -------------------------

    pub fn check_level_params(&self, lvl_id: u32) -> Result<(), String> with Alloc {
        if !self.lvls.has_param_at(lvl_id) { return Result::Ok(()); }
        let (mut stack, mut visited): (Vec<u32>, HashMap<u32, bool>) = (Vec::with_capacity(32usize), HashMap::new());
        stack.push(lvl_id);
        let mut fuel: usize = self.lvls.nodes.len() * 3usize + 4usize;
        while stack.len() > 0usize && fuel > 0usize decreases fuel {
            fuel -= 1usize;
            let cur = match stack.pop() { Option::Some(v) => v, Option::None => break };
            if visited.contains_key(&cur) || !self.lvls.has_param_at(cur) { continue; }
            let _ = visited.insert(cur, true);
            match self.lvls.node(cur) {
                LevelNode::Zero => {}
                LevelNode::Succ(a) => stack.push(a),
                LevelNode::Max(a, b) | LevelNode::IMax(a, b) => { stack.push(b); stack.push(a); }
                LevelNode::Param(nid) => if !self.has_cur_lparam(nid) {
                    let mut msg = String::from_str("unknownLevelParam: ");
                    let nm = self.names.format_name(nid); msg.push_str(nm.as_str());
                    return Result::Err(msg);
                },
            }
        }
        Result::Ok(())
    }

    /// The value of `e` if its WHNF is a literal, `Nat.zero` or `Nat.succ` of such a value.
    /// Errors (including an over-limit numeral) propagate: they must not pass as "not a literal".
    pub fn is_nat_lit_or_zero_succ(&mut self, e: u32) -> Result<Option<BigNat>, String> with Alloc + div {
        let mut cur = e;
        let mut extra: u64 = 0u64;
        loop {
            let cur_w = self.whnf(cur)?;
            let w = self.strip_mdata_fast(cur_w);
            let (mut tag, mut av): (u8, u32) = (0u8, 0u32);
            match &self.exprs.nodes[w as usize] {
                ExprNode::LitNat(bn) => {
                    if extra == 0u64 { return Result::Ok(Option::Some(bn.clone())); }
                    let sum = nat_within_limit(Option::Some(BigNat::add(bn, &BigNat::from_u64(extra))))?;
                    return Result::Ok(Option::Some(sum));
                }
                ExprNode::Const(nid, _) => {
                    if *nid == self.wk.nat_zero { return Result::Ok(Option::Some(BigNat::from_u64(extra))); }
                    return Result::Ok(Option::None);
                }
                ExprNode::App(f, a) => {
                    let f0 = self.strip_mdata_fast(*f);
                    if let ExprNode::Const(nid, _) = &self.exprs.nodes[f0 as usize] {
                        if *nid == self.wk.nat_succ { tag = 1u8; av = *a; }
                    }
                }
                _ => return Result::Ok(Option::None),
            }
            if tag == 1u8 {
                extra = extra.wrapping_add(1u64);
                cur = av;
                continue;
            }
            return Result::Ok(Option::None);
        }
    }

    fn is_nat_succ_app(&self, e: u32) -> bool {
        match &self.exprs.nodes[e as usize] {
            ExprNode::App(f, _) => match &self.exprs.nodes[self.strip_mdata_fast(*f) as usize] { ExprNode::Const(n, _) => *n == self.wk.nat_succ, _ => false },
            _ => false,
        }
    }

    /// Lean's `reduce_nat` on a closed term inside `lazy_delta_reduction`: a binary operation, or
    /// `Nat.succ`. Lean's `is_def_eq_offset` runs first and compares predecessors when `other` is
    /// a successor or nonzero literal, so `Nat.succ` is not evaluated against those.
    fn try_eval_closed_nat(&mut self, e: u32, other: u32) -> Result<Option<u32>, String> with Alloc + div {
        if !self.is_nat_succ_app(e) {
            let (f, arity) = self.get_app_fn_and_arity(e);
            return self.try_reduce_nat_app(e, f, arity);
        }
        let other_is_succ = match &self.exprs.nodes[other as usize] {
            ExprNode::LitNat(n) => !n.is_zero(),
            _ => self.is_nat_succ_app(other),
        };
        if other_is_succ { return Result::Ok(Option::None); }
        match self.is_nat_lit_or_zero_succ(e)? {
            Option::Some(v) => Result::Ok(Option::Some(self.exprs.mk_lit_nat(v))),
            Option::None => Result::Ok(Option::None),
        }
    }

    fn try_reduce_nat_app(&mut self, cur: u32, fn_e: u32, arity: usize) -> Result<Option<u32>, String> with Alloc + div {
        if arity < 2usize { return Result::Ok(Option::None); }
        let cnid = match &self.exprs.nodes[fn_e as usize] {
            ExprNode::Const(nid, _) => *nid,
            _ => return Result::Ok(Option::None),
        };
        if !self.is_nat_op_name(cnid) || cnid == self.wk.nat_succ { return Result::Ok(Option::None); }
        if arity <= SMALL_APP_CAP {
            let mut buf: [u32; 16] = [0u32; 16];
            self.fill_app_args_small(cur, arity, &mut buf);
            self.reduce_nat_op(cnid, &buf[0usize..arity])
        } else {
            let (_, args) = self.exprs.get_app_fn_args(cur);
            self.reduce_nat_op(cnid, args.as_slice())
        }
    }

    fn reduce_nat_op(&mut self, fn_nid: u32, args: &[u32]) -> Result<Option<u32>, String> with Alloc + div {
        let is_nat_bin = fn_nid == self.wk.nat_add || fn_nid == self.wk.nat_sub || fn_nid == self.wk.nat_mul
            || fn_nid == self.wk.nat_div || fn_nid == self.wk.nat_mod || fn_nid == self.wk.nat_pow
            || fn_nid == self.wk.nat_gcd || fn_nid == self.wk.nat_land || fn_nid == self.wk.nat_lor
            || fn_nid == self.wk.nat_xor || fn_nid == self.wk.nat_shl || fn_nid == self.wk.nat_shr;
        let is_bool_bin = fn_nid == self.wk.nat_beq || fn_nid == self.wk.nat_ble;
        if (!is_nat_bin && !is_bool_bin) || args.len() < 2usize || !self.has_decl(fn_nid) { return Result::Ok(Option::None); }
        let a = match self.is_nat_lit_or_zero_succ(args[0usize])? { Option::Some(v) => v, Option::None => return Result::Ok(Option::None) };
        let b = match self.is_nat_lit_or_zero_succ(args[1usize])? { Option::Some(v) => v, Option::None => return Result::Ok(Option::None) };
        if is_bool_bin {
            if !self.has_decl(self.wk.bool_true) || !self.has_decl(self.wk.bool_false) { return Result::Ok(Option::None); }
            let ok = if fn_nid == self.wk.nat_beq { BigNat::eq_bn(&a, &b) } else { BigNat::le_bn(&a, &b) };
            let head = self.exprs.mk_const(&self.lvls, if ok { self.wk.bool_true } else { self.wk.bool_false }, Vec::new());
            return Result::Ok(Option::Some(self.mk_app_range(head, args, 2usize, args.len())));
        }
        let res_bn = match self.eval_nat_bin(fn_nid, &a, &b)? { Option::Some(v) => v, Option::None => return Result::Ok(Option::None) };
        let lit = self.exprs.mk_lit_nat(res_bn);
        Result::Ok(Option::Some(self.mk_app_range(lit, args, 2usize, args.len())))
    }

    /// An accelerated `Nat` operation under Lean 4.35's size policy: `Err` where Lean refuses,
    /// `None` for an operation the kernel does not compute.
    fn eval_nat_bin(&self, fn_nid: u32, a: &BigNat, b: &BigNat) -> Result<Option<BigNat>, String> with Alloc + div {
        let r = if fn_nid == self.wk.nat_add { nat_within_limit(Option::Some(BigNat::add(a, b)))? }
            else if fn_nid == self.wk.nat_sub { BigNat::sub(a, b) }
            else if fn_nid == self.wk.nat_mul { nat_within_limit(BigNat::mul(a, b))? }
            else if fn_nid == self.wk.nat_div { nat_within_limit(BigNat::div(a, b))? }
            else if fn_nid == self.wk.nat_mod { nat_within_limit(BigNat::rem(a, b))? }
            else if fn_nid == self.wk.nat_gcd { nat_within_limit(BigNat::gcd(a, b))? }
            else if fn_nid == self.wk.nat_land { BigNat::land(a, b) }
            else if fn_nid == self.wk.nat_lor { BigNat::lor(a, b) }
            else if fn_nid == self.wk.nat_xor { BigNat::lxor(a, b) }
            else if fn_nid == self.wk.nat_shr { BigNat::shr(a, b) }
            else if fn_nid == self.wk.nat_shl {
                if !a.is_zero() {
                    let k = nat_count_arg(b)?;
                    check_nat_size(nat_size_bytes(a) + k / 8u64 + 1u64)?;
                }
                nat_within_limit(BigNat::shl(a, b))?
            } else if fn_nid == self.wk.nat_pow {
                let k = nat_count_arg(b)?;
                let base_le_one = a.limbs.len() == 0usize || (a.limbs.len() == 1usize && a.limbs[0usize] <= 1u32);
                if !base_le_one && k != 0u64 && nat_size_bytes(a) > NAT_MAX_SIZE_BYTES / k {
                    return Result::Err(String::from_str("natSizeExceeded"));
                }
                // `2 ^ k` is a shift; other bases multiply, so they carry our own budget.
                let base_is_two = a.limbs.len() == 1usize && a.limbs[0usize] == 2u32;
                if !base_le_one && !base_is_two && (bignat_bit_len(a) - 1u64) * k >= MAX_NAT_ACCEL_POW_BITS {
                    return Result::Err(String::from_str("natPowBudgetExceeded"));
                }
                nat_within_limit(BigNat::pow(a, b))?
            } else {
                return Result::Ok(Option::None);
            };
        Result::Ok(Option::Some(r))
    }

    pub fn expand_str_lit(&mut self, s: &str) -> u32 with Alloc {
        let (bs, mut i) = (s.as_bytes(), 0usize);
        let n = bs.len();
        let mut cps: Vec<u32> = Vec::with_capacity(n);
        while i < n decreases n - i {
            let b0 = bs[i];
            if b0 < 0x80u8 { cps.push(b0 as u32); i += 1usize; }
            else if (b0 & 0xe0u8) == 0xc0u8 && i + 1usize < n {
                cps.push((((b0 & 0x1fu8) as u32) << 6u32) | ((bs[i + 1usize] & 0x3fu8) as u32)); i += 2usize;
            } else if (b0 & 0xf0u8) == 0xe0u8 && i + 2usize < n {
                cps.push((((b0 & 0x0fu8) as u32) << 12u32) | (((bs[i + 1usize] & 0x3fu8) as u32) << 6u32) | ((bs[i + 2usize] & 0x3fu8) as u32)); i += 3usize;
            } else if i + 3usize < n {
                cps.push((((b0 & 0x07u8) as u32) << 18u32) | (((bs[i + 1usize] & 0x3fu8) as u32) << 12u32) | (((bs[i + 2usize] & 0x3fu8) as u32) << 6u32) | ((bs[i + 3usize] & 0x3fu8) as u32)); i += 4usize;
            } else { i += 1usize; }
        }
        let char_c = self.exprs.mk_const(&self.lvls, self.wk.char_ty, Vec::new());
        let char_of_nat = self.exprs.mk_const(&self.lvls, self.wk.char_of_nat, Vec::new());
        let (mut u0_a, mut u0_b): (Vec<u32>, Vec<u32>) = (Vec::with_capacity(1usize), Vec::with_capacity(1usize));
        u0_a.push(LVL_ZERO); u0_b.push(LVL_ZERO);
        let list_nil = self.exprs.mk_const(&self.lvls, self.wk.list_nil, u0_a);
        let list_cons = self.exprs.mk_const(&self.lvls, self.wk.list_cons, u0_b);
        let mut acc = self.exprs.mk_app(list_nil, char_c);
        let cons_char = self.exprs.mk_app(list_cons, char_c);
        let mut k = cps.len();
        while k > 0usize decreases k {
            k -= 1usize;
            let lit = self.exprs.mk_lit_nat(BigNat::from_u64(cps[k] as u64));
            let ch = self.exprs.mk_app(char_of_nat, lit);
            let hd = self.exprs.mk_app(cons_char, ch);
            acc = self.exprs.mk_app(hd, acc);
        }
        let ctor_nid = if self.has_decl(self.wk.string_of_list) { self.wk.string_of_list } else { self.wk.string_mk };
        let fn_c = self.exprs.mk_const(&self.lvls, ctor_nid, Vec::new());
        self.exprs.mk_app(fn_c, acc)
    }

    // ---- Section 3: Reduction (`whnf_core` & `whnf`) ------------------------------------------------

    fn reduce_proj(&mut self, ty_nm: u32, idx: u32, struct_e: u32, cheap_rec: bool, cheap_proj: bool) -> Result<Option<u32>, String> with Alloc + div {
        let mut s = self.exprs.strip_mdata(if cheap_proj { self.whnf_core(struct_e, cheap_rec, true)? } else { self.whnf(struct_e)? });
        if let Option::Some(exp) = self.try_expand_str_lit(s) {
            s = self.exprs.strip_mdata(if cheap_proj { self.whnf_core(exp, cheap_rec, true)? } else { self.whnf(exp)? });
        }
        Result::Ok(self.ctor_field(ty_nm, idx, s))
    }

    /// Field `idx` of `s`, if `s` is a saturated enough constructor application of `ty_nm`.
    fn ctor_field(&mut self, ty_nm: u32, idx: u32, s: u32) -> Option<u32> with Alloc + div {
        let (fn_e, args) = self.exprs.get_app_fn_args(s);
        let ctor_nid = match &self.exprs.nodes[fn_e as usize] { ExprNode::Const(nid, _) => *nid, _ => return Option::None };
        let (induct, num_params, num_fields) = match self.decls.get(&ctor_nid) {
            Option::Some(ConstantInfo::Ctor(cv)) => (cv.induct, cv.num_params, cv.num_fields),
            _ => return Option::None,
        };
        if induct != ty_nm || idx >= num_fields { return Option::None; }
        let pos = (num_params + idx) as usize;
        if pos < args.len() { Option::Some(args[pos]) } else { Option::None }
    }

    fn reduce_quot(&mut self, fn_nid: u32, args: &[u32]) -> Result<Option<u32>, String> with Alloc + div {
        let (major_idx, f_idx) = match self.decls.get(&fn_nid) {
            Option::Some(ConstantInfo::Quot(qv)) => match qv.kind { QuotKind::Lift => (5usize, 3usize), QuotKind::Ind => (4usize, 3usize), _ => return Result::Ok(Option::None) },
            _ => return Result::Ok(Option::None),
        };
        if args.len() <= major_idx { return Result::Ok(Option::None); }
        let mw = self.whnf(args[major_idx])?;
        let (m_fn, m_args) = self.exprs.get_app_fn_args(mw);
        if m_args.len() != 3usize { return Result::Ok(Option::None); }
        let mk_nid = match &self.exprs.nodes[m_fn as usize] { ExprNode::Const(nid, _) => *nid, _ => return Result::Ok(Option::None) };
        let is_qmk = match self.decls.get(&mk_nid) { Option::Some(ConstantInfo::Quot(qv)) => match qv.kind { QuotKind::Ctor => true, _ => false }, _ => false };
        if !is_qmk { return Result::Ok(Option::None); }
        let applied = self.exprs.mk_app(args[f_idx], m_args[2usize]);
        Result::Ok(Option::Some(self.mk_app_range(applied, args, major_idx + 1usize, args.len())))
    }

    /// `expr` with the level parameters of `decl_nid`, the constant `fn_e` names, replaced by the
    /// levels of `fn_e`.
    fn inst_expr_with_const_levels(&mut self, expr: u32, decl_nid: u32, fn_e: u32) -> u32 with Alloc + div {
        if !self.exprs.meta[expr as usize].has_lvl_param { return expr; }
        let (key, ep) = (pack_pair(fn_e, expr), self.tc_epoch as u64);
        if let Option::Some(v) = self.inst_cache.get(&key) {
            if (*v >> 32u32) == ep { return u32::truncate(*v); }
        }
        let res = self.instantiate_const_levels(expr, decl_nid, fn_e);
        let _ = self.inst_cache.insert(key, (ep << 32u32) | (res as u64));
        res
    }

    fn instantiate_const_levels(&mut self, expr: u32, decl_nid: u32, fn_e: u32) -> u32 with Alloc + div {
        let u_len = match &self.exprs.nodes[fn_e as usize] {
            ExprNode::Const(_, us) => us.len(),
            _ => return expr,
        };
        if u_len == 0usize { return expr; }
        if u_len <= SMALL_LVL_CAP {
            let mut lp_buf: [u32; 8] = [0u32; 8];
            let mut us_buf: [u32; 8] = [0u32; 8];
            match self.decls.get(&decl_nid) {
                Option::Some(ci) => {
                    let lps = ci.level_params();
                    if lps.len() != u_len { return expr; }
                    for i in 0usize..u_len { lp_buf[i] = lps[i]; }
                }
                Option::None => return expr,
            }
            match &self.exprs.nodes[fn_e as usize] {
                ExprNode::Const(_, us) => { for i in 0usize..u_len { us_buf[i] = us[i]; } }
                _ => return expr,
            }
            return self.exprs.inst_level_params(&mut self.lvls, expr, &lp_buf[0usize..u_len], &us_buf[0usize..u_len]);
        }
        let lps = match self.decls.get(&decl_nid) {
            Option::Some(ci) => {
                let s = ci.level_params();
                if s.len() != u_len { return expr; }
                let mut v: Vec<u32> = Vec::with_capacity(u_len);
                v.extend_from_slice(s);
                v
            }
            Option::None => return expr,
        };
        let us = match &self.exprs.nodes[fn_e as usize] {
            ExprNode::Const(_, u) => u.clone(),
            _ => return expr,
        };
        self.exprs.inst_level_params(&mut self.lvls, expr, lps.as_slice(), us.as_slice())
    }

    fn reduce_recursor(&mut self, fn_e: u32, rec_nid: u32, args: &[u32], cheap_rec: bool) -> Result<Option<u32>, String> with Alloc + div {
        let rec_u_len = match &self.exprs.nodes[fn_e as usize] { ExprNode::Const(_, us) => us.len(), _ => return Result::Ok(Option::None) };
        let (num_params, num_motives, num_minors, num_indices, is_k, ind0, lp_len, k_rule_opt) = match self.decls.get(&rec_nid) {
            Option::Some(ConstantInfo::Rec(rv)) => (
                rv.num_params, rv.num_motives, rv.num_minors, rv.num_indices, rv.k,
                if rv.all.len() > 0usize { rv.all[0usize] } else { 0u32 },
                rv.level_params.len(),
                if rv.k && rv.rules.len() == 1usize && rv.rules[0usize].nfields == 0u32 { Option::Some(rv.rules[0usize]) } else { Option::None },
            ),
            _ => return Result::Ok(Option::None),
        };
        if rec_u_len != lp_len { return Result::Ok(Option::None); }
        let n_prefix = (num_params + num_motives + num_minors) as usize;
        let major_idx = n_prefix + (num_indices as usize);
        if args.len() <= major_idx { return Result::Ok(Option::None); }
        let major = args[major_idx];

        if let Option::Some(k_rule) = k_rule_opt {
            let major_ty = self.infer_type(major, false)?;
            let major_ty_w = self.whnf(major_ty)?;
            let (m_fn, m_args) = self.exprs.get_app_fn_args(major_ty_w);
            let (mut ind_ok, mut ind_lvls): (bool, Vec<u32>) = (false, Vec::new());
            if let ExprNode::Const(inid, ilvls) = &self.exprs.nodes[m_fn as usize] {
                if *inid == ind0 && m_args.len() >= (num_params as usize) { ind_ok = true; ind_lvls = ilvls.clone(); }
            }
            if ind_ok {
                let ctor_head = self.exprs.mk_const(&self.lvls, k_rule.ctor, ind_lvls);
                let ctor_app = self.mk_app_range(ctor_head, m_args.as_slice(), 0usize, num_params as usize);
                let ctor_ty = self.infer_type(ctor_app, false)?;
                if self.is_def_eq(major_ty_w, ctor_ty)? {
                    let rhs = self.inst_expr_with_const_levels(k_rule.rhs, rec_nid, fn_e);
                    let r1 = self.mk_app_range(rhs, args, 0usize, n_prefix);
                    return Result::Ok(Option::Some(self.mk_app_range(r1, args, major_idx + 1usize, args.len())));
                }
            }
        }
        let _ = is_k;

        let mut mw = self.strip_mdata_fast(if cheap_rec { self.whnf_core(major, true, true)? } else { self.whnf(major)? });
        // Lean's `whnf` evaluates `Nat.succ` over a literal, refusing a result past the size limit.
        if !cheap_rec && self.is_nat_succ_app(mw) {
            if let Option::Some(v) = self.is_nat_lit_or_zero_succ(mw)? { mw = self.exprs.mk_lit_nat(v); }
        }
        let mut lit_nat: Option<BigNat> = Option::None;
        if let ExprNode::LitNat(bn) = &self.exprs.nodes[mw as usize] { lit_nat = Option::Some(bn.clone()); }
        let (ctor_nid, major_args): (u32, Vec<u32>) = if let Option::Some(bn) = lit_nat {
            if bn.is_zero() { (self.wk.nat_zero, Vec::<u32>::new()) }
            else {
                let pred = self.exprs.mk_lit_nat(bn.pred());
                let mut v: Vec<u32> = Vec::with_capacity(1usize); v.push(pred);
                (self.wk.nat_succ, v)
            }
        } else {
            // Lean's order: a string literal expands; anything else may be structure-eta expanded.
            if let Option::Some(exp) = self.try_expand_str_lit(mw) {
                mw = self.strip_mdata_fast(if cheap_rec { self.whnf_core(exp, true, true)? } else { self.whnf(exp)? });
            } else if let Option::Some(induct) = self.rec_major_induct(rec_nid, major_idx) {
                if let Option::Some(x) = self.to_ctor_when_structure(induct, mw, cheap_rec)? { mw = x; }
            }
            let (m_fn, m_args) = self.exprs.get_app_fn_args(mw);
            match &self.exprs.nodes[m_fn as usize] { ExprNode::Const(nid, _) => (*nid, m_args), _ => return Result::Ok(Option::None) }
        };
        let mut matched: Option<RecursorRule> = Option::None;
        if let Option::Some(ConstantInfo::Rec(rv)) = self.decls.get(&rec_nid) {
            for i in 0usize..rv.rules.len() { if rv.rules[i].ctor == ctor_nid { matched = Option::Some(rv.rules[i]); break; } }
        }
        let rule = match matched { Option::Some(r) => r, Option::None => return Result::Ok(Option::None) };
        let ctor_params = match self.decls.get(&ctor_nid) { Option::Some(ConstantInfo::Ctor(cv)) => cv.num_params, _ => num_params };
        if major_args.len() != (ctor_params as usize) + (rule.nfields as usize) { return Result::Ok(Option::None); }
        let rhs = self.inst_expr_with_const_levels(rule.rhs, rec_nid, fn_e);
        let r1 = self.mk_app_range(rhs, args, 0usize, n_prefix);
        let r2 = self.mk_app_range(r1, major_args.as_slice(), ctor_params as usize, major_args.len());
        Result::Ok(Option::Some(self.mk_app_range(r2, args, major_idx + 1usize, args.len())))
    }

    /// Lean's `get_major_induct`: the head of the major premise's domain in the recursor type.
    /// For nested and mutual recursors this is not `all[0]`.
    fn rec_major_induct(&self, rec_nid: u32, major_idx: usize) -> Option<u32> {
        let mut t = match self.decls.get(&rec_nid) { Option::Some(ConstantInfo::Rec(rv)) => rv.ty, _ => return Option::None };
        for _ in 0usize..major_idx {
            match &self.exprs.nodes[self.strip_mdata_fast(t) as usize] { ExprNode::ForallE(_, _, b, _) => t = *b, _ => return Option::None }
        }
        let dom = match &self.exprs.nodes[self.strip_mdata_fast(t) as usize] { ExprNode::ForallE(_, d, _, _) => *d, _ => return Option::None };
        match &self.exprs.nodes[self.get_app_fn(dom) as usize] { ExprNode::Const(n, _) => Option::Some(*n), _ => Option::None }
    }

    /// Lean's `to_cnstr_when_structure`: a major premise `e` that is not a constructor application,
    /// of a non-recursive structure outside `Prop`, reduces as `mk params e.0 .. e.(n-1)`.
    fn to_ctor_when_structure(&mut self, ind_nid: u32, e: u32, cheap_rec: bool) -> Result<Option<u32>, String> with Alloc + div {
        let ctor_nid = match self.decls.get(&ind_nid) {
            Option::Some(ConstantInfo::Induct(iv)) => if iv.ctors.len() == 1usize && iv.num_indices == 0u32 && !iv.is_rec { iv.ctors[0usize] } else { return Result::Ok(Option::None) },
            _ => return Result::Ok(Option::None),
        };
        let head = self.get_app_fn(e);
        if let ExprNode::Const(n, _) = &self.exprs.nodes[head as usize] {
            if let Option::Some(ConstantInfo::Ctor(_)) = self.decls.get(n) { return Result::Ok(Option::None); }
        }
        let (num_params, num_fields) = match self.decls.get(&ctor_nid) {
            Option::Some(ConstantInfo::Ctor(cv)) => (cv.num_params as usize, cv.num_fields),
            _ => return Result::Ok(Option::None),
        };
        let ty = self.infer_type(e, false)?;
        let ty_w = self.strip_mdata_fast(if cheap_rec { self.whnf_core(ty, true, true)? } else { self.whnf(ty)? });
        let (ty_fn, ty_args) = self.exprs.get_app_fn_args(ty_w);
        let lvls = match &self.exprs.nodes[ty_fn as usize] {
            ExprNode::Const(n, us) => if *n == ind_nid { us.clone() } else { return Result::Ok(Option::None) },
            _ => return Result::Ok(Option::None),
        };
        if ty_args.len() < num_params || self.is_prop(ty_w)? { return Result::Ok(Option::None); }
        let ctor_head = self.exprs.mk_const(&self.lvls, ctor_nid, lvls);
        let mut app = self.mk_app_range(ctor_head, ty_args.as_slice(), 0usize, num_params);
        for k in 0u32..num_fields {
            let field = self.exprs.mk_proj(ind_nid, k, e);
            app = self.exprs.mk_app(app, field);
        }
        Result::Ok(Option::Some(app))
    }

    /// Unfolds a definition or, as Lean's `has_value`, a theorem.
    fn try_unfold_defn(&mut self, fn_e: u32) -> Option<u32> with Alloc + div {
        let (nid, u_len) = match &self.exprs.nodes[fn_e as usize] { ExprNode::Const(n, us) => (*n, us.len()), _ => return Option::None };
        let val = match self.decls.get(&nid) {
            Option::Some(ConstantInfo::Defn(dv)) => if u_len == dv.level_params.len() { dv.value } else { return Option::None },
            Option::Some(ConstantInfo::Thm(tv)) => if u_len == tv.level_params.len() { tv.value } else { return Option::None },
            _ => return Option::None,
        };
        if u_len == 0usize || !self.exprs.meta[val as usize].has_lvl_param {
            return Option::Some(val);
        }
        Option::Some(self.inst_expr_with_const_levels(val, nid, fn_e))
    }

    fn reduce_app_const_args(&mut self, fn_e: u32, cnid: u32, args: &[u32], cheap_rec: bool) -> Result<Option<u32>, String> with Alloc + div {
        let kind: u8 = match self.decls.get(&cnid) {
            Option::Some(ConstantInfo::Quot(_)) => 1u8,
            Option::Some(ConstantInfo::Rec(_)) => 2u8,
            _ => 0u8,
        };
        if kind == 1u8 { return self.reduce_quot(cnid, args); }
        if kind == 2u8 { return self.reduce_recursor(fn_e, cnid, args, cheap_rec); }
        Result::Ok(Option::None)
    }

    fn beta_reduce_app_args(&mut self, fn_e: u32, args: &[u32]) -> u32 with Alloc + div {
        let (mut body, mut k) = (fn_e, 0usize);
        while k < args.len() decreases args.len() - k {
            let b0 = self.strip_mdata_fast(body);
            match &self.exprs.nodes[b0 as usize] { ExprNode::Lam(_, _, inner, _) => { body = *inner; k += 1usize; } _ => break }
        }
        let red = self.instantiate_slice(body, args, 0usize, k);
        self.mk_app_range(red, args, k, args.len())
    }

    pub fn whnf_core(&mut self, e: u32, cheap_rec: bool, cheap_proj: bool) -> Result<u32, String> with Alloc + div {
        let mut cur = e;
        loop {
            cur = self.strip_mdata_fast(cur);
            let (mut tag, mut a, mut b, mut c) = (0u8, 0u32, 0u32, 0u32);
            match &self.exprs.nodes[cur as usize] {
                ExprNode::FVar(fid) => { tag = 1u8; a = *fid; }
                ExprNode::LetE(_, _, _, _, _) => { tag = 2u8; }
                ExprNode::Proj(tn, idx, s) => { tag = 3u8; a = *tn; b = *idx; c = *s; }
                ExprNode::App(_, _) => { tag = 4u8; }
                _ => return Result::Ok(cur),
            }
            if tag == 1u8 {
                match self.lookup_fvar(a) {
                    Option::Some(ent) => match ent.val { Option::Some(v) => { cur = v; continue; } Option::None => return Result::Ok(cur) },
                    Option::None => return Result::Ok(cur),
                }
            } else if tag == 2u8 {
                let mut subst: Vec<u32> = Vec::new();
                loop {
                    cur = self.strip_mdata_fast(cur);
                    let (val, body) = match &self.exprs.nodes[cur as usize] { ExprNode::LetE(_, _, v, b, _) => (*v, *b), _ => break };
                    let vi = self.exprs.instantiate_rev(&self.lvls, val, subst.as_slice());
                    subst.push(vi); cur = body;
                }
                cur = self.exprs.instantiate_rev(&self.lvls, cur, subst.as_slice());
                continue;
            } else if tag == 3u8 {
                match self.reduce_proj(a, b, c, cheap_rec, cheap_proj)? { Option::Some(r) => { cur = r; continue; } Option::None => return Result::Ok(cur) }
            } else {
                let (fn_e, arity) = self.get_app_fn_and_arity(cur);
                let (mut hk, mut cnid, mut fvid): (u8, u32, u32) = (0u8, 0u32, 0u32);
                match &self.exprs.nodes[fn_e as usize] {
                    ExprNode::Lam(_, _, _, _) => { hk = 1u8; }
                    ExprNode::Const(nid, _) => { hk = 2u8; cnid = *nid; }
                    ExprNode::FVar(fid) => { hk = 4u8; fvid = *fid; }
                    ExprNode::LetE(_, _, _, _, _) | ExprNode::Proj(_, _, _) => { hk = 3u8; }
                    _ => {}
                }
                if hk == 0u8 { return Result::Ok(cur); }
                if hk == 4u8 {
                    let fv_val = match self.lookup_fvar(fvid) { Option::Some(ent) => ent.val, Option::None => Option::None };
                    match fv_val {
                        Option::None => return Result::Ok(cur),
                        Option::Some(v) => {
                            if arity <= SMALL_APP_CAP {
                                let mut buf: [u32; 16] = [0u32; 16];
                                self.fill_app_args_small(cur, arity, &mut buf);
                                cur = self.exprs.mk_app_n(v, &buf[0usize..arity]);
                            } else {
                                let (_, args) = self.exprs.get_app_fn_args(cur);
                                cur = self.exprs.mk_app_n(v, args.as_slice());
                            }
                            continue;
                        }
                    }
                } else if hk == 3u8 {
                    let fn_w = self.whnf_core(fn_e, cheap_rec, cheap_proj)?;
                    if fn_w != fn_e {
                        if arity <= SMALL_APP_CAP {
                            let mut buf: [u32; 16] = [0u32; 16];
                            self.fill_app_args_small(cur, arity, &mut buf);
                            cur = self.exprs.mk_app_n(fn_w, &buf[0usize..arity]);
                        } else {
                            let (_, args) = self.exprs.get_app_fn_args(cur);
                            cur = self.exprs.mk_app_n(fn_w, args.as_slice());
                        }
                        continue;
                    }
                    return Result::Ok(cur);
                } else if hk == 1u8 {
                    if arity <= SMALL_APP_CAP {
                        let mut buf: [u32; 16] = [0u32; 16];
                        self.fill_app_args_small(cur, arity, &mut buf);
                        cur = self.beta_reduce_app_args(fn_e, &buf[0usize..arity]);
                    } else {
                        let (_, args) = self.exprs.get_app_fn_args(cur);
                        cur = self.beta_reduce_app_args(fn_e, args.as_slice());
                    }
                    continue;
                } else {
                    // hk == 2u8: Const head. Fast-skip when not Quot Lift/Ind or saturated Rec!
                    // Nat ops are reduced lazily in `whnf` and `unfold_and_whnf_core` (after `is_def_eq_app`),
                    // preventing eager delta unfolding of `Nat.mod`/`Nat.div` on symbolic `FVar` arguments.
                    let maybe_reducible = match self.decls.get(&cnid) {
                        Option::Some(ConstantInfo::Quot(qv)) => match qv.kind { QuotKind::Lift => arity > 5usize, QuotKind::Ind => arity > 4usize, _ => false },
                        Option::Some(ConstantInfo::Rec(rv)) => arity > ((rv.num_params + rv.num_motives + rv.num_minors + rv.num_indices) as usize),
                        _ => false,
                    };
                    if !maybe_reducible { return Result::Ok(cur); }
                    let red_opt = if arity <= SMALL_APP_CAP {
                        let mut buf: [u32; 16] = [0u32; 16];
                        self.fill_app_args_small(cur, arity, &mut buf);
                        self.reduce_app_const_args(fn_e, cnid, &buf[0usize..arity], cheap_rec)?
                    } else {
                        let (_, args) = self.exprs.get_app_fn_args(cur);
                        self.reduce_app_const_args(fn_e, cnid, args.as_slice(), cheap_rec)?
                    };
                    match red_opt { Option::Some(r) => { cur = r; continue; } Option::None => return Result::Ok(cur) }
                }
            }
        }
    }

    pub fn whnf(&mut self, e: u32) -> Result<u32, String> with Alloc + div {
        let cur0 = self.strip_mdata_fast(e);
        // Immediate WHNF fast paths (zero cache overhead, zero allocations).
        match &self.exprs.nodes[cur0 as usize] {
            ExprNode::Sort(_) | ExprNode::ForallE(_, _, _, _) | ExprNode::Lam(_, _, _, _)
            | ExprNode::LitNat(_) | ExprNode::LitStr(_) | ExprNode::BVar(_) => return Result::Ok(cur0),
            ExprNode::FVar(fid) => {
                let fid_v = *fid;
                match self.lookup_fvar(fid_v) {
                    Option::Some(ent) => if ent.val.is_none() { return Result::Ok(cur0); },
                    Option::None => return Result::Ok(cur0),
                }
            }
            ExprNode::Const(nid, _) => {
                match self.decls.get(nid) {
                    Option::Some(ConstantInfo::Defn(_)) | Option::Some(ConstantInfo::Thm(_)) => {}
                    _ => return Result::Ok(cur0),
                }
            }
            _ => {}
        }
        let cacheable = self.is_locally_closed(cur0);
        let ep = self.tc_epoch;
        if cacheable {
            let idx = cur0 as usize;
            if idx < self.tc_cache.len() {
                let ent = self.tc_cache[idx];
                if ent.whnf_tag == ep { return Result::Ok(ent.whnf_val); }
            }
        }
        let mut cur = cur0;
        loop {
            cur = self.whnf_core(cur, false, false)?;
            let (fn_e, arity) = self.get_app_fn_and_arity(cur);
            if let Option::Some(r) = self.try_reduce_nat_app(cur, fn_e, arity)? {
                cur = r;
                continue;
            }
            if let Option::Some(unfolded) = self.try_unfold_defn(fn_e) {
                if arity == 0usize {
                    cur = unfolded;
                } else if arity <= SMALL_APP_CAP {
                    let mut buf: [u32; 16] = [0u32; 16];
                    self.fill_app_args_small(cur, arity, &mut buf);
                    cur = self.exprs.mk_app_n(unfolded, &buf[0usize..arity]);
                } else {
                    let (_, args) = self.exprs.get_app_fn_args(cur);
                    cur = self.exprs.mk_app_n(unfolded, args.as_slice());
                }
                continue;
            }
            break;
        }
        if cacheable && self.tc_epoch == ep {
            let idx = cur0 as usize;
            self.ensure_tc_cache(idx);
            let mut ent = self.tc_cache[idx];
            ent.whnf_tag = ep;
            ent.whnf_val = cur;
            self.tc_cache[idx] = ent;
        }
        Result::Ok(cur)
    }

    // ---- Section 4: Definitional Equality (`is_def_eq`) ---------------------------------------------

    fn is_delta(&self, e: u32) -> Option<(u32, u64)> {
        let cur = self.get_app_fn(e);
        match &self.exprs.nodes[cur as usize] {
            ExprNode::Const(nid, us) => match self.decls.get(nid) {
                Option::Some(ConstantInfo::Defn(dv)) => if us.len() == dv.level_params.len() { Option::Some((*nid, hint_rank(dv.hints))) } else { Option::None },
                // Lean gives a theorem the opaque hint: it unfolds after any definition.
                Option::Some(ConstantInfo::Thm(tv)) => if us.len() == tv.level_params.len() { Option::Some((*nid, 0u64)) } else { Option::None },
                _ => Option::None,
            },
            _ => Option::None,
        }
    }

    fn unfold_and_whnf_core(&mut self, e: u32) -> Result<u32, String> with Alloc + div {
        let (fn_e, arity) = self.get_app_fn_and_arity(e);
        if let Option::Some(r) = self.try_reduce_nat_app(e, fn_e, arity)? {
            return self.whnf_core(r, false, true);
        }
        match self.try_unfold_defn(fn_e) {
            Option::Some(unfolded) => {
                let app = if arity == 0usize {
                    unfolded
                } else if arity <= SMALL_APP_CAP {
                    let mut buf: [u32; 16] = [0u32; 16];
                    self.fill_app_args_small(e, arity, &mut buf);
                    self.exprs.mk_app_n(unfolded, &buf[0usize..arity])
                } else {
                    let (_, args) = self.exprs.get_app_fn_args(e);
                    self.exprs.mk_app_n(unfolded, args.as_slice())
                };
                self.whnf_core(app, false, true)
            }
            Option::None => Result::Ok(e),
        }
    }

    fn quick_expr_eq(&self, t: u32, s: u32) -> bool {
        let (mt, ms) = (self.exprs.meta[t as usize], self.exprs.meta[s as usize]);
        if mt.loose_bvar_range != ms.loose_bvar_range || mt.has_fvar != ms.has_fvar { return false; }
        let mut stack: [(u32, u32); 16] = [(0u32, 0u32); 16];
        stack[0usize] = (t, s);
        let (mut sp, mut budget) = (1usize, 48usize);
        while sp > 0usize && budget > 0usize decreases budget {
            budget -= 1usize;
            sp -= 1usize;
            let (x0, y0) = stack[sp];
            let (x, y) = (self.strip_mdata_fast(x0), self.strip_mdata_fast(y0));
            if x == y { continue; }
            let (mx, my) = (self.exprs.meta[x as usize], self.exprs.meta[y as usize]);
            if mx.loose_bvar_range != my.loose_bvar_range || mx.has_fvar != my.has_fvar { return false; }
            match (&self.exprs.nodes[x as usize], &self.exprs.nodes[y as usize]) {
                (ExprNode::BVar(i), ExprNode::BVar(j)) | (ExprNode::FVar(i), ExprNode::FVar(j)) => {
                    if *i != *j { return false; }
                }
                (ExprNode::Sort(u1), ExprNode::Sort(u2)) => {
                    if *u1 != *u2 { return false; }
                }
                (ExprNode::Const(n1, u1), ExprNode::Const(n2, u2)) => {
                    if *n1 != *n2 || u1.len() != u2.len() { return false; }
                    for k in 0usize..u1.len() { if u1[k] != u2[k] { return false; } }
                }
                (ExprNode::App(f1, a1), ExprNode::App(f2, a2)) => {
                    if sp + 2usize > 16usize { return false; }
                    stack[sp] = (*a1, *a2); sp += 1usize;
                    stack[sp] = (*f1, *f2); sp += 1usize;
                }
                (ExprNode::Lam(_, t1, b1, _), ExprNode::Lam(_, t2, b2, _))
                | (ExprNode::ForallE(_, t1, b1, _), ExprNode::ForallE(_, t2, b2, _)) => {
                    if sp + 2usize > 16usize { return false; }
                    stack[sp] = (*b1, *b2); sp += 1usize;
                    stack[sp] = (*t1, *t2); sp += 1usize;
                }
                (ExprNode::LetE(_, t1, v1, b1, _), ExprNode::LetE(_, t2, v2, b2, _)) => {
                    if sp + 3usize > 16usize { return false; }
                    stack[sp] = (*b1, *b2); sp += 1usize;
                    stack[sp] = (*v1, *v2); sp += 1usize;
                    stack[sp] = (*t1, *t2); sp += 1usize;
                }
                (ExprNode::Proj(tn1, i1, s1), ExprNode::Proj(tn2, i2, s2)) => {
                    if *tn1 != *tn2 || *i1 != *i2 || sp + 1usize > 16usize { return false; }
                    stack[sp] = (*s1, *s2); sp += 1usize;
                }
                (ExprNode::LitNat(n1), ExprNode::LitNat(n2)) => {
                    if !BigNat::eq_bn(n1, n2) { return false; }
                }
                (ExprNode::LitStr(s1), ExprNode::LitStr(s2)) => {
                    if !bytes_eq(s1.as_bytes(), s2.as_bytes()) { return false; }
                }
                _ => return false,
            }
        }
        sp == 0usize
    }

    fn try_quick_same_atom(&mut self, t: u32, s: u32) -> Option<bool> with Alloc + div {
        let (mut sort_pair, mut const_check, mut res): (Option<(u32, u32)>, bool, Option<bool>) = (Option::None, false, Option::None);
        match (&self.exprs.nodes[t as usize], &self.exprs.nodes[s as usize]) {
            (ExprNode::Sort(u1), ExprNode::Sort(u2)) => {
                if *u1 == *u2 { res = Option::Some(true); } else { sort_pair = Option::Some((*u1, *u2)); }
            }
            (ExprNode::LitNat(n1), ExprNode::LitNat(n2)) => res = Option::Some(BigNat::eq_bn(n1, n2)),
            (ExprNode::LitStr(s1), ExprNode::LitStr(s2)) => res = Option::Some(bytes_eq(s1.as_bytes(), s2.as_bytes())),
            (ExprNode::BVar(i), ExprNode::BVar(j)) => res = Option::Some(*i == *j),
            (ExprNode::FVar(i), ExprNode::FVar(j)) => if *i == *j { res = Option::Some(true); },
            (ExprNode::Const(n1, u1), ExprNode::Const(n2, u2)) => {
                if *n1 == *n2 && u1.len() == u2.len() {
                    let mut exact = true;
                    for i in 0usize..u1.len() { if u1[i] != u2[i] { exact = false; break; } }
                    if exact { res = Option::Some(true); } else { const_check = true; }
                }
            }
            (ExprNode::Proj(t1, i1, s1), ExprNode::Proj(t2, i2, s2)) => {
                if *t1 == *t2 && *i1 == *i2 && *s1 == *s2 { res = Option::Some(true); }
            }
            _ => {}
        }
        if let Option::Some((u1, u2)) = sort_pair { return Option::Some(self.lvls.is_eq(u1, u2)); }
        if const_check {
            if let Option::Some(true) = self.is_def_eq_const_heads(t, s) { return Option::Some(true); }
        }
        res
    }

    fn is_def_eq_binding(&mut self, t: u32, s: u32, is_forall: bool) -> Result<bool, String> with Alloc + div {
        let (mut fvars, mut fids, mut cur1, mut cur2): (Vec<u32>, Vec<u32>, u32, u32) = (Vec::new(), Vec::new(), t, s);
        loop {
            cur1 = self.strip_mdata_fast(cur1); cur2 = self.strip_mdata_fast(cur2);
            let pair = if is_forall {
                match (&self.exprs.nodes[cur1 as usize], &self.exprs.nodes[cur2 as usize]) {
                    (ExprNode::ForallE(_, d1, b1, _), ExprNode::ForallE(_, d2, b2, _)) => Option::Some((*d1, *b1, *d2, *b2)), _ => Option::None,
                }
            } else {
                match (&self.exprs.nodes[cur1 as usize], &self.exprs.nodes[cur2 as usize]) {
                    (ExprNode::Lam(_, d1, b1, _), ExprNode::Lam(_, d2, b2, _)) => Option::Some((*d1, *b1, *d2, *b2)), _ => Option::None,
                }
            };
            let (d1, b1, d2, b2) = match pair { Option::Some(p) => p, Option::None => break };
            let d1_i = self.exprs.instantiate_rev(&self.lvls, d1, fvars.as_slice());
            let d2_i = self.exprs.instantiate_rev(&self.lvls, d2, fvars.as_slice());
            match self.is_def_eq(d1_i, d2_i) {
                Result::Ok(true) => {}
                Result::Ok(false) => { self.pop_tc_locals(fids.as_slice()); return Result::Ok(false); }
                Result::Err(err) => { self.pop_tc_locals(fids.as_slice()); return Result::Err(err); }
            }
            let (fv, fid) = self.push_tc_local(d1_i, Option::None);
            fvars.push(fv); fids.push(fid); cur1 = b1; cur2 = b2;
        }
        let r1 = self.exprs.instantiate_rev(&self.lvls, cur1, fvars.as_slice());
        let r2 = self.exprs.instantiate_rev(&self.lvls, cur2, fvars.as_slice());
        let res = self.is_def_eq(r1, r2);
        self.pop_tc_locals(fids.as_slice());
        res
    }

    fn is_def_eq_const_heads(&mut self, f1: u32, f2: u32) -> Option<bool> with Alloc + div {
        let mut small_a: [u32; 8] = [0u32; 8];
        let mut small_b: [u32; 8] = [0u32; 8];
        let (mut len, mut need_vec) = (0usize, false);
        match (&self.exprs.nodes[f1 as usize], &self.exprs.nodes[f2 as usize]) {
            (ExprNode::Const(a, ua), ExprNode::Const(b, ub)) => {
                if *a != *b || ua.len() != ub.len() { return Option::Some(false); }
                len = ua.len();
                if len == 0usize { return Option::Some(true); }
                let mut all_same = true;
                for i in 0usize..len { if ua[i] != ub[i] { all_same = false; break; } }
                if all_same { return Option::Some(true); }
                if len <= SMALL_LVL_CAP {
                    for i in 0usize..len { small_a[i] = ua[i]; small_b[i] = ub[i]; }
                } else {
                    need_vec = true;
                }
            }
            _ => return Option::None,
        }
        if !need_vec {
            return Option::Some(self.levels_eq(&small_a[0usize..len], &small_b[0usize..len]));
        }
        let (u1, u2) = match (&self.exprs.nodes[f1 as usize], &self.exprs.nodes[f2 as usize]) {
            (ExprNode::Const(_, ua), ExprNode::Const(_, ub)) => (ua.clone(), ub.clone()),
            _ => return Option::None,
        };
        Option::Some(self.levels_eq(u1.as_slice(), u2.as_slice()))
    }

    fn is_def_eq_app(&mut self, t: u32, s: u32, last_first: bool) -> Result<bool, String> with Alloc + div {
        let ((f1, n1), (f2, n2)) = (self.get_app_fn_and_arity(t), self.get_app_fn_and_arity(s));
        if n1 != n2 { return Result::Ok(false); }
        let head_eq = match self.is_def_eq_const_heads(f1, f2) { Option::Some(b) => b, Option::None => self.is_def_eq(f1, f2)? };
        if !head_eq { return Result::Ok(false); }
        if n1 <= SMALL_APP_CAP {
            let (mut b1, mut b2): ([u32; 16], [u32; 16]) = ([0u32; 16], [0u32; 16]);
            self.fill_app_args_small(t, n1, &mut b1);
            self.fill_app_args_small(s, n2, &mut b2);
            for i in 0usize..n1 {
                let j = if last_first { n1 - 1usize - i } else { i };
                if !self.is_def_eq(b1[j], b2[j])? { return Result::Ok(false); }
            }
            return Result::Ok(true);
        }
        let ((_, a1), (_, a2)) = (self.exprs.get_app_fn_args(t), self.exprs.get_app_fn_args(s));
        for i in 0usize..a1.len() {
            let j = if last_first { a1.len() - 1usize - i } else { i };
            if !self.is_def_eq(a1[j], a2[j])? { return Result::Ok(false); }
        }
        Result::Ok(true)
    }

    /// Lean's argument shortcut in `lazy_delta_reduction_step` for two applications of one
    /// regular definition: the levels, then the arguments from the last one back. The order matters:
    /// the first pair to differ ends the comparison, and another pair may be one Lean refuses.
    fn try_same_head_args(&mut self, t: u32, s: u32) -> Result<bool, String> with Alloc + div {
        let ((f1, n1), (f2, n2)) = (self.get_app_fn_and_arity(t), self.get_app_fn_and_arity(s));
        if n1 == 0usize || n2 == 0usize { return Result::Ok(false); }
        let heads = match self.is_def_eq_const_heads(f1, f2) { Option::Some(b) => b, Option::None => false };
        if !heads { return Result::Ok(false); }
        let ((_, a1), (_, a2)) = (self.exprs.get_app_fn_args(t), self.exprs.get_app_fn_args(s));
        let mut k = 0usize;
        while k < n1 && k < n2 decreases n1 - k {
            if !self.is_def_eq(a1[n1 - 1usize - k], a2[n2 - 1usize - k])? { return Result::Ok(false); }
            k += 1usize;
        }
        Result::Ok(n1 == n2)
    }

    /// The `reduce_nat` step of Lean's `lazy_delta_reduction` on closed `t` and `s`. Lean has
    /// compared them structurally by then, so equal terms are equal whatever they would evaluate to.
    fn def_eq_closed_nat(&mut self, t: u32, s: u32) -> Result<Option<bool>, String> with Alloc + div {
        let err = match self.try_eval_closed_nat(t, s) {
            Result::Ok(Option::Some(v)) => return Result::Ok(Option::Some(self.is_def_eq(v, s)?)),
            Result::Ok(Option::None) => match self.try_eval_closed_nat(s, t) {
                Result::Ok(Option::Some(v)) => return Result::Ok(Option::Some(self.is_def_eq(t, v)?)),
                Result::Ok(Option::None) => return Result::Ok(Option::None),
                Result::Err(err) => err,
            },
            Result::Err(err) => err,
        };
        if is_nat_refusal(&err) && self.exprs.expr_eqv(&mut self.lvls, t, s) { return Result::Ok(Option::Some(true)); }
        Result::Err(err)
    }

    /// Lean's `try_eta_expansion_core`: `lam` against `fun y => other y`, only where `other` is a
    /// function, over the domain of `other`'s type.
    fn try_eta_expansion(&mut self, lam: u32, other: u32) -> Result<bool, String> with Alloc + div {
        let ty = self.infer_type(other, false)?;
        let w = self.strip_mdata_fast(self.whnf(ty)?);
        let (nm, dom, bi) = match &self.exprs.nodes[w as usize] { ExprNode::ForallE(nm, d, _, bi) => (*nm, *d, *bi), _ => return Result::Ok(false) };
        let b0 = self.exprs.mk_bvar(0u32);
        let body = self.exprs.mk_app(other, b0);
        let expanded = self.exprs.mk_lam(nm, dom, body, bi);
        self.is_def_eq(lam, expanded)
    }

    fn is_def_eq_struct_eta(&mut self, t: u32, s: u32) -> Result<bool, String> with Alloc + div {
        let ty_t = self.infer_type(t, false)?;
        let ty_t_w = self.whnf(ty_t)?;
        if self.is_prop(ty_t_w)? { return Result::Ok(false); }
        let fn_e = self.get_app_fn(ty_t_w);
        let ind_nid = match &self.exprs.nodes[fn_e as usize] { ExprNode::Const(nid, _) => *nid, _ => return Result::Ok(false) };
        let ctor_nid = match self.decls.get(&ind_nid) {
            Option::Some(ConstantInfo::Induct(iv)) => if iv.ctors.len() == 1usize && iv.num_indices == 0u32 && !iv.is_rec { iv.ctors[0usize] } else { return Result::Ok(false); },
            _ => return Result::Ok(false),
        };
        let nfields = match self.decls.get(&ctor_nid) { Option::Some(ConstantInfo::Ctor(cv)) => cv.num_fields, _ => return Result::Ok(false) };
        if nfields == 0u32 { let ty_s = self.infer_type(s, false)?; return self.is_def_eq(ty_t_w, ty_s); }
        let (tf, sf) = (self.get_app_fn(t), self.get_app_fn(s));
        let t_c = match &self.exprs.nodes[tf as usize] { ExprNode::Const(n, _) => *n == ctor_nid, _ => false };
        let s_c = match &self.exprs.nodes[sf as usize] { ExprNode::Const(n, _) => *n == ctor_nid, _ => false };
        if !t_c && !s_c { return Result::Ok(false); }
        let ty_s = self.infer_type(s, false)?;
        if !self.is_def_eq(ty_t_w, ty_s)? { return Result::Ok(false); }
        for k in 0u32..nfields {
            let (pt, ps) = (self.exprs.mk_proj(ind_nid, k, t), self.exprs.mk_proj(ind_nid, k, s));
            if !self.is_def_eq(pt, ps)? { return Result::Ok(false); }
        }
        Result::Ok(true)
    }

    fn is_def_eq_nat_lit_ctor(&mut self, lit_e: u32, other: u32) -> Result<Option<bool>, String> with Alloc + div {
        let bn = match &self.exprs.nodes[lit_e as usize] { ExprNode::LitNat(n) => n.clone(), _ => return Result::Ok(Option::None) };
        let (mut is_zero_c, mut succ_arg): (bool, Option<u32>) = (false, Option::None);
        match &self.exprs.nodes[other as usize] {
            ExprNode::Const(nid, _) => if *nid == self.wk.nat_zero { is_zero_c = true; },
            ExprNode::App(f, a) => {
                let f0 = self.strip_mdata_fast(*f);
                if let ExprNode::Const(nid, _) = &self.exprs.nodes[f0 as usize] { if *nid == self.wk.nat_succ { succ_arg = Option::Some(*a); } }
            }
            _ => {}
        }
        if is_zero_c { return Result::Ok(Option::Some(bn.is_zero())); }
        if let Option::Some(m) = succ_arg {
            if bn.is_zero() { return Result::Ok(Option::Some(false)); }
            let pred = self.exprs.mk_lit_nat(bn.pred());
            return Result::Ok(Option::Some(self.is_def_eq(pred, m)?));
        }
        Result::Ok(Option::None)
    }

    /// `whnf_core` of a projection, applied or not, if that makes progress.
    fn unfold_proj_app(&mut self, e: u32) -> Result<Option<u32>, String> with Alloc + div {
        let f = self.get_app_fn(e);
        let is_proj = match &self.exprs.nodes[f as usize] { ExprNode::Proj(_, _, _) => true, _ => false };
        if !is_proj { return Result::Ok(Option::None); }
        let r = self.whnf_core(e, false, false)?;
        Result::Ok(if r == e { Option::None } else { Option::Some(r) })
    }

    /// Lean's `lazy_delta_reduction_step`: 0 when neither side unfolds, 1 when the results are
    /// equal, 2 when they differ, 3 to go on.
    fn lazy_delta_step(&mut self, tn: &mut u32, sn: &mut u32) -> Result<u8, String> with Alloc + div {
        match (self.is_delta(*tn), self.is_delta(*sn)) {
            (Option::None, Option::None) => return Result::Ok(0u8),
            (Option::Some((tid, _)), Option::None) => {
                let lit = if tid == self.wk.string_of_list || tid == self.wk.string_mk { self.try_expand_str_lit(*sn) } else { Option::None };
                match lit {
                    Option::Some(exp) => { *sn = exp; }
                    Option::None => match self.unfold_proj_app(*sn)? {
                        Option::Some(r) => { *sn = r; }
                        Option::None => { *tn = self.unfold_and_whnf_core(*tn)?; }
                    },
                }
            }
            (Option::None, Option::Some((sid, _))) => {
                let lit = if sid == self.wk.string_of_list || sid == self.wk.string_mk { self.try_expand_str_lit(*tn) } else { Option::None };
                match lit {
                    Option::Some(exp) => { *tn = exp; }
                    Option::None => match self.unfold_proj_app(*tn)? {
                        Option::Some(r) => { *tn = r; }
                        Option::None => { *sn = self.unfold_and_whnf_core(*sn)?; }
                    },
                }
            }
            (Option::Some((tid, th)), Option::Some((sid, sh))) => {
                if tid == sid {
                    // Only a regular definition: an abbreviation or an opaque one unfolds at once.
                    let regular = th != 0u64 && th != 0xffff_ffff_ffff_ffffu64;
                    if regular && self.try_same_head_args(*tn, *sn)? { return Result::Ok(1u8); }
                    *tn = self.unfold_and_whnf_core(*tn)?; *sn = self.unfold_and_whnf_core(*sn)?;
                } else if th > sh { *tn = self.unfold_and_whnf_core(*tn)?; }
                else if sh > th { *sn = self.unfold_and_whnf_core(*sn)?; }
                else { *tn = self.unfold_and_whnf_core(*tn)?; *sn = self.unfold_and_whnf_core(*sn)?; }
            }
        }
        *tn = self.strip_mdata_fast(*tn); *sn = self.strip_mdata_fast(*sn);
        if *tn == *sn { return Result::Ok(1u8); }
        Result::Ok(match self.try_quick_same_atom(*tn, *sn) { Option::Some(b) => if b { 1u8 } else { 2u8 }, Option::None => 3u8 })
    }

    /// Lean's `lazy_delta_proj_reduction`: two projections of one field compare their structures,
    /// arguments before unfolding, and only then the fields.
    fn lazy_delta_proj(&mut self, ty_nm: u32, idx: u32, t: u32, s: u32) -> Result<bool, String> with Alloc + div {
        let (mut tn, mut sn) = (t, s);
        loop {
            match self.lazy_delta_step(&mut tn, &mut sn)? {
                1u8 => return Result::Ok(true),
                3u8 => {}
                _ => break,
            }
        }
        if let Option::Some(a) = self.ctor_field(ty_nm, idx, tn) {
            if let Option::Some(b) = self.ctor_field(ty_nm, idx, sn) { return self.is_def_eq_core(a, b); }
        }
        self.is_def_eq_core(tn, sn)
    }

    fn is_def_eq_core(&mut self, t: u32, s: u32) -> Result<bool, String> with Alloc + div {
        if let Option::Some(r) = self.try_quick_same_atom(t, s) { return Result::Ok(r); }
        match (&self.exprs.nodes[t as usize], &self.exprs.nodes[s as usize]) {
            (ExprNode::ForallE(_, _, _, _), ExprNode::ForallE(_, _, _, _)) => return self.is_def_eq_binding(t, s, true),
            (ExprNode::Lam(_, _, _, _), ExprNode::Lam(_, _, _, _)) => return self.is_def_eq_binding(t, s, false),
            (ExprNode::App(_, _), ExprNode::App(_, _)) => {
                if self.quick_expr_eq(t, s) { return Result::Ok(true); }
            }
            _ => {}
        }
        if !self.cannot_be_proof(t) && !self.cannot_be_proof(s) {
            let ty_t = self.infer_type(t, false)?;
            if self.is_prop(ty_t)? { let ty_s = self.infer_type(s, false)?; return self.is_def_eq(ty_t, ty_s); }
        }

        let (mut tn, mut sn) = (self.whnf_core(t, false, true)?, self.whnf_core(s, false, true)?);
        loop {
            tn = self.strip_mdata_fast(tn); sn = self.strip_mdata_fast(sn);
            if tn == sn { return Result::Ok(true); }
            if let Option::Some(r) = self.try_quick_same_atom(tn, sn) { return Result::Ok(r); }
            // As Lean's `lazy_delta_reduction`: closed `Nat` operations evaluate before any
            // congruence shortcut, so an over-limit operation is refused here too.
            if !self.exprs.meta[tn as usize].has_fvar && !self.exprs.meta[sn as usize].has_fvar {
                if let Option::Some(r) = self.def_eq_closed_nat(tn, sn)? { return Result::Ok(r); }
            }
            match self.lazy_delta_step(&mut tn, &mut sn)? {
                0u8 => break,
                1u8 => return Result::Ok(true),
                _ => {}
            }
        }

        if tn == sn { return Result::Ok(true); }
        if let Option::Some(r) = self.try_quick_same_atom(tn, sn) { return Result::Ok(r); }
        let (mut same_field, mut ty_nm, mut idx, mut s1, mut s2) = (false, 0u32, 0u32, 0u32, 0u32);
        if let ExprNode::Proj(t1, i1, x1) = &self.exprs.nodes[tn as usize] {
            if let ExprNode::Proj(t2, i2, x2) = &self.exprs.nodes[sn as usize] {
                if *t1 == *t2 && *i1 == *i2 { same_field = true; ty_nm = *t1; idx = *i1; s1 = *x1; s2 = *x2; }
            }
        }
        if same_field && self.lazy_delta_proj(ty_nm, idx, s1, s2)? { return Result::Ok(true); }
        let (tnn, snn) = (self.whnf_core(tn, false, false)?, self.whnf_core(sn, false, false)?);
        if tnn != tn || snn != sn { return self.is_def_eq_core(tnn, snn); }
        let (mut kp, mut p1, mut p3) = (0u8, 0u32, 0u32);
        match (&self.exprs.nodes[tn as usize], &self.exprs.nodes[sn as usize]) {
            (ExprNode::ForallE(_, _, _, _), ExprNode::ForallE(_, _, _, _)) => kp = 1u8,
            (ExprNode::Lam(_, _, _, _), ExprNode::Lam(_, _, _, _)) => kp = 2u8,
            (ExprNode::Const(_, _), ExprNode::Const(_, _)) => kp = 3u8,
            (ExprNode::App(_, _), ExprNode::App(_, _)) => kp = 4u8,
            (ExprNode::Lam(_, _, _, _), _) => { kp = 6u8; p1 = tn; p3 = sn; }
            (_, ExprNode::Lam(_, _, _, _)) => { kp = 6u8; p1 = sn; p3 = tn; }
            _ => {}
        }
        if kp == 1u8 { return self.is_def_eq_binding(tn, sn, true); }
        if kp == 2u8 { return self.is_def_eq_binding(tn, sn, false); }
        if kp == 3u8 { if let Option::Some(true) = self.is_def_eq_const_heads(tn, sn) { return Result::Ok(true); } }
        else if kp == 4u8 { if self.is_def_eq_app(tn, sn, false)? { return Result::Ok(true); } }
        else if kp == 6u8 { if self.try_eta_expansion(p1, p3)? { return Result::Ok(true); } }
        if let Option::Some(r) = self.is_def_eq_nat_lit_ctor(tn, sn)? { return Result::Ok(r); }
        if let Option::Some(r) = self.is_def_eq_nat_lit_ctor(sn, tn)? { return Result::Ok(r); }
        if let Option::Some(exp) = self.try_expand_str_lit(tn) { return self.is_def_eq(exp, sn); }
        if let Option::Some(exp) = self.try_expand_str_lit(sn) { return self.is_def_eq(tn, exp); }
        self.is_def_eq_struct_eta(tn, sn)
    }

    pub fn is_def_eq(&mut self, a: u32, b: u32) -> Result<bool, String> with Alloc + div {
        if a == b { return Result::Ok(true); }
        let (t, s) = (self.strip_mdata_fast(a), self.strip_mdata_fast(b));
        if t == s { return Result::Ok(true); }
        let cacheable = self.is_locally_closed(t) && self.is_locally_closed(s);
        let ep = self.tc_epoch;
        let key = if t <= s { pack_pair(t, s) } else { pack_pair(s, t) };
        if cacheable {
            if let Option::Some(v) = self.def_eq_cache.get(&key) {
                if (*v >> 1u32) == ep { return Result::Ok((*v & 1u32) != 0u32); }
            }
        }
        let res = self.is_def_eq_core(t, s)?;
        if cacheable && self.tc_epoch == ep {
            let encoded = (ep << 1u32) | (if res { 1u32 } else { 0u32 });
            let _ = self.def_eq_cache.insert(key, encoded);
        }
        Result::Ok(res)
    }

    // ---- Section 5: Type Inference (`infer_type`, `ensure_sort`, `ensure_forall`) -------------------

    pub fn ensure_sort(&mut self, e: u32) -> Result<u32, String> with Alloc + div {
        let e0 = self.strip_mdata_fast(e);
        if let ExprNode::Sort(u) = &self.exprs.nodes[e0 as usize] { return Result::Ok(*u); }
        let w = self.strip_mdata_fast(self.whnf(e0)?);
        match &self.exprs.nodes[w as usize] { ExprNode::Sort(u) => Result::Ok(*u), _ => Result::Err(String::from_str("typeExpected")) }
    }

    pub fn ensure_forall(&mut self, e: u32) -> Result<(u32, u32), String> with Alloc + div {
        let e0 = self.strip_mdata_fast(e);
        if let ExprNode::ForallE(_, d, b, _) = &self.exprs.nodes[e0 as usize] { return Result::Ok((*d, *b)); }
        let w = self.strip_mdata_fast(self.whnf(e0)?);
        match &self.exprs.nodes[w as usize] { ExprNode::ForallE(_, d, b, _) => Result::Ok((*d, *b)), _ => Result::Err(String::from_str("funExpected")) }
    }

    fn is_prop(&mut self, ty: u32) -> Result<bool, String> with Alloc + div {
        let ty0 = self.strip_mdata_fast(ty);
        if let ExprNode::Sort(_) = &self.exprs.nodes[ty0 as usize] { return Result::Ok(false); }
        let cacheable = self.is_locally_closed(ty0);
        let ep = self.tc_epoch;
        let true_tag = ep * 2u32 + 1u32;
        let false_tag = ep * 2u32;
        if cacheable {
            let idx = ty0 as usize;
            if idx < self.tc_cache.len() {
                let tag = self.tc_cache[idx].is_prop_tag;
                if tag == true_tag { return Result::Ok(true); }
                if tag == false_tag { return Result::Ok(false); }
            }
        }
        let ty_ty = self.infer_type(ty0, false)?;
        let u = self.ensure_sort(ty_ty)?;
        let res = self.lvls.is_zero(u);
        if cacheable && self.tc_epoch == ep {
            let idx = ty0 as usize;
            self.ensure_tc_cache(idx);
            let mut ent = self.tc_cache[idx];
            ent.is_prop_tag = if res { true_tag } else { false_tag };
            self.tc_cache[idx] = ent;
        }
        Result::Ok(res)
    }

    fn infer_lam(&mut self, e: u32, check: bool) -> Result<u32, String> with Alloc + div {
        let (mut fvars, mut fvar_ids, mut cur): (Vec<u32>, Vec<u32>, u32) = (Vec::new(), Vec::new(), e);
        let mut binds: Vec<(u32, u32, u8)> = Vec::new();
        loop {
            cur = self.strip_mdata_fast(cur);
            let (nm, dom, body, bi) = match &self.exprs.nodes[cur as usize] { ExprNode::Lam(nm, d, b, bi) => (*nm, *d, *b, *bi), _ => break };
            let dom_i = self.exprs.instantiate_rev(&self.lvls, dom, fvars.as_slice());
            if check {
                let dt = match self.infer_type(dom_i, true) { Result::Ok(t) => t, Result::Err(err) => { self.pop_tc_locals(fvar_ids.as_slice()); return Result::Err(err); } };
                if let Result::Err(err) = self.ensure_sort(dt) { self.pop_tc_locals(fvar_ids.as_slice()); return Result::Err(err); }
            }
            let (fv, fid) = self.push_tc_local(dom_i, Option::None);
            fvars.push(fv); fvar_ids.push(fid); binds.push((nm, dom_i, bi)); cur = body;
        }
        let body_i = self.exprs.instantiate_rev(&self.lvls, cur, fvars.as_slice());
        let body_ty = match self.infer_type(body_i, check) { Result::Ok(t) => t, Result::Err(err) => { self.pop_tc_locals(fvar_ids.as_slice()); return Result::Err(err); } };
        self.pop_tc_locals(fvar_ids.as_slice());
        let mut res = self.exprs.abstract_fvars(&self.lvls, body_ty, fvar_ids.as_slice());
        let mut k = binds.len();
        while k > 0usize decreases k {
            k -= 1usize; let _ = fvar_ids.pop();
            let (nm, dom_i, bi) = binds[k];
            let dom_abs = self.exprs.abstract_fvars(&self.lvls, dom_i, fvar_ids.as_slice());
            res = self.exprs.mk_forall(nm, dom_abs, res, bi);
        }
        Result::Ok(res)
    }

    fn infer_forall(&mut self, e: u32, check: bool) -> Result<u32, String> with Alloc + div {
        let (mut fvars, mut fvar_ids, mut dom_lvls, mut cur): (Vec<u32>, Vec<u32>, Vec<u32>, u32) = (Vec::new(), Vec::new(), Vec::new(), e);
        loop {
            cur = self.strip_mdata_fast(cur);
            let (dom, body) = match &self.exprs.nodes[cur as usize] { ExprNode::ForallE(_, d, b, _) => (*d, *b), _ => break };
            let dom_i = self.exprs.instantiate_rev(&self.lvls, dom, fvars.as_slice());
            let dt = match self.infer_type(dom_i, check) { Result::Ok(t) => t, Result::Err(err) => { self.pop_tc_locals(fvar_ids.as_slice()); return Result::Err(err); } };
            let dl = match self.ensure_sort(dt) { Result::Ok(l) => l, Result::Err(err) => { self.pop_tc_locals(fvar_ids.as_slice()); return Result::Err(err); } };
            dom_lvls.push(dl);
            let (fv, fid) = self.push_tc_local(dom_i, Option::None);
            fvars.push(fv); fvar_ids.push(fid); cur = body;
        }
        let body_i = self.exprs.instantiate_rev(&self.lvls, cur, fvars.as_slice());
        let body_lvl_res = match self.infer_type(body_i, check) { Result::Ok(bt) => self.ensure_sort(bt), Result::Err(err) => Result::Err(err) };
        self.pop_tc_locals(fvar_ids.as_slice());
        let mut acc = match body_lvl_res { Result::Ok(l) => l, Result::Err(err) => return Result::Err(err) };
        let mut k = dom_lvls.len();
        while k > 0usize decreases k { k -= 1usize; acc = self.lvls.mk_imax(dom_lvls[k], acc); }
        Result::Ok(self.exprs.mk_sort(&self.lvls, acc))
    }

    fn infer_let(&mut self, e: u32, check: bool) -> Result<u32, String> with Alloc + div {
        let (mut fvars, mut fvar_ids, mut cur): (Vec<u32>, Vec<u32>, u32) = (Vec::new(), Vec::new(), e);
        let mut binds: Vec<(u32, u32, u32, bool)> = Vec::new();
        loop {
            cur = self.strip_mdata_fast(cur);
            let (nm, ty, val, body, nd) = match &self.exprs.nodes[cur as usize] { ExprNode::LetE(nm, ty, val, body, nd) => (*nm, *ty, *val, *body, *nd), _ => break };
            let ty_i = self.exprs.instantiate_rev(&self.lvls, ty, fvars.as_slice());
            let val_i = self.exprs.instantiate_rev(&self.lvls, val, fvars.as_slice());
            if check {
                let ts = match self.infer_type(ty_i, true) { Result::Ok(t) => t, Result::Err(err) => { self.pop_tc_locals(fvar_ids.as_slice()); return Result::Err(err); } };
                if let Result::Err(err) = self.ensure_sort(ts) { self.pop_tc_locals(fvar_ids.as_slice()); return Result::Err(err); }
                let vt = match self.infer_type(val_i, true) { Result::Ok(t) => t, Result::Err(err) => { self.pop_tc_locals(fvar_ids.as_slice()); return Result::Err(err); } };
                match self.is_def_eq(vt, ty_i) {
                    Result::Ok(true) => {}
                    Result::Ok(false) => { self.pop_tc_locals(fvar_ids.as_slice()); return Result::Err(String::from_str("letTypeMismatch")); }
                    Result::Err(err) => { self.pop_tc_locals(fvar_ids.as_slice()); return Result::Err(err); }
                }
            }
            let (fv, fid) = self.push_tc_local(ty_i, Option::Some(val_i));
            fvars.push(fv); fvar_ids.push(fid); binds.push((nm, ty_i, val_i, nd)); cur = body;
        }
        let body_i = self.exprs.instantiate_rev(&self.lvls, cur, fvars.as_slice());
        let body_ty = match self.infer_type(body_i, check) { Result::Ok(t) => t, Result::Err(err) => { self.pop_tc_locals(fvar_ids.as_slice()); return Result::Err(err); } };
        self.pop_tc_locals(fvar_ids.as_slice());
        if !self.exprs.meta[body_ty as usize].has_fvar { return Result::Ok(body_ty); }
        let abs = self.exprs.abstract_fvars(&self.lvls, body_ty, fvar_ids.as_slice());
        if abs == body_ty { return Result::Ok(body_ty); }
        let (mut res, mut k) = (abs, binds.len());
        while k > 0usize decreases k {
            k -= 1usize; let _ = fvar_ids.pop();
            let (nm, ty_i, val_i, nd) = binds[k];
            let ty_abs = self.exprs.abstract_fvars(&self.lvls, ty_i, fvar_ids.as_slice());
            let val_abs = self.exprs.abstract_fvars(&self.lvls, val_i, fvar_ids.as_slice());
            res = self.exprs.mk_let(nm, ty_abs, val_abs, res, nd);
        }
        Result::Ok(res)
    }

    fn infer_app_args(&mut self, fn_e: u32, args: &[u32], check: bool) -> Result<u32, String> with Alloc + div {
        let (mut fn_ty, mut j) = (self.infer_type(fn_e, check)?, 0usize);
        for i in 0usize..args.len() {
            let cur_ty = self.strip_mdata_fast(fn_ty);
            let fa_opt = match &self.exprs.nodes[cur_ty as usize] { ExprNode::ForallE(_, d, b, _) => Option::Some((*d, *b)), _ => Option::None };
            let (dom, body) = match fa_opt {
                Option::Some((d, b)) => (if check && j < i { self.instantiate_slice(d, args, j, i) } else { d }, b),
                Option::None => {
                    if j < i { fn_ty = self.instantiate_slice(fn_ty, args, j, i); j = i; }
                    self.ensure_forall(fn_ty)?
                }
            };
            if check {
                let arg_ty = self.infer_type(args[i], true)?;
                if !self.is_def_eq(arg_ty, dom)? { return Result::Err(String::from_str("appTypeMismatch")); }
            }
            fn_ty = body;
        }
        if j < args.len() { fn_ty = self.instantiate_slice(fn_ty, args, j, args.len()); }
        Result::Ok(fn_ty)
    }

    fn infer_app(&mut self, e: u32, check: bool) -> Result<u32, String> with Alloc + div {
        let (fn_e, arity) = self.get_app_fn_and_arity(e);
        if arity <= SMALL_APP_CAP {
            let mut buf: [u32; 16] = [0u32; 16];
            self.fill_app_args_small(e, arity, &mut buf);
            return self.infer_app_args(fn_e, &buf[0usize..arity], check);
        }
        let (_, args) = self.exprs.get_app_fn_args(e);
        self.infer_app_args(fn_e, args.as_slice(), check)
    }

    fn infer_proj(&mut self, ty_nm: u32, idx: u32, struct_e: u32, check: bool) -> Result<u32, String> with Alloc + div {
        let s_ty = self.infer_type(struct_e, check)?;
        let s_ty_w = self.whnf(s_ty)?;
        let (fn_e, args) = self.exprs.get_app_fn_args(s_ty_w);
        let (ind_nid, lvls) = match &self.exprs.nodes[fn_e as usize] {
            ExprNode::Const(nid, us) => (*nid, us.clone()), _ => return Result::Err(String::from_str("invalidProj")),
        };
        if ind_nid != ty_nm { return Result::Err(String::from_str("invalidProj")); }
        let (num_params, ctor_nid) = match self.decls.get(&ty_nm) {
            Option::Some(ConstantInfo::Induct(iv)) => {
                // Lean's `infer_proj` asks for one constructor and a fully applied type. Recursion
                // and indices rule out structure eta, not projections.
                if iv.ctors.len() != 1usize || args.len() != (iv.num_params as usize) + (iv.num_indices as usize) {
                    return Result::Err(String::from_str("invalidProj"));
                }
                (iv.num_params, iv.ctors[0usize])
            }
            _ => return Result::Err(String::from_str("invalidProj")),
        };
        let is_prop_struct = self.is_prop(s_ty_w)?;
        let (ctor_lparams, ctor_ty, num_fields) = match self.decls.get(&ctor_nid) {
            Option::Some(ConstantInfo::Ctor(cv)) => (cv.level_params.clone(), cv.ty, cv.num_fields),
            _ => return Result::Err(String::from_str("invalidProj")),
        };
        if idx >= num_fields || lvls.len() != ctor_lparams.len() { return Result::Err(String::from_str("invalidProj")); }
        let mut r = self.exprs.inst_level_params(&mut self.lvls, ctor_ty, ctor_lparams.as_slice(), lvls.as_slice());
        for i in 0usize..(num_params as usize) { let (_, body) = self.ensure_forall(r)?; r = self.exprs.instantiate1(&self.lvls, body, args[i]); }
        for j in 0u32..idx {
            let (dom, body) = self.ensure_forall(r)?;
            if is_prop_struct && self.exprs.meta[body as usize].loose_bvar_range > 0u32 && !self.is_prop(dom)? {
                return Result::Err(String::from_str("invalidProj"));
            }
            let pj = self.exprs.mk_proj(ty_nm, j, struct_e);
            r = self.exprs.instantiate1(&self.lvls, body, pj);
        }
        let (res_ty, _) = self.ensure_forall(r)?;
        if is_prop_struct && !self.is_prop(res_ty)? { return Result::Err(String::from_str("invalidProj")); }
        Result::Ok(res_ty)
    }

    pub fn infer_type(&mut self, e: u32, check: bool) -> Result<u32, String> with Alloc + div {
        let cur = self.strip_mdata_fast(e);
        // Fast path for FVar: O(1) direct lookup, no cache overhead needed.
        if let ExprNode::FVar(fid) = &self.exprs.nodes[cur as usize] {
            let fid_v = *fid;
            return match self.lookup_fvar(fid_v) {
                Option::Some(ent) => Result::Ok(ent.ty),
                Option::None => Result::Err(String::from_str("unknownFVar")),
            };
        }
        let cacheable = self.is_locally_closed(cur);
        let ep = self.tc_epoch;
        let checked_tag = ep * 2u32 + 1u32;
        let unchecked_tag = ep * 2u32;
        if cacheable {
            let idx = cur as usize;
            if idx < self.tc_cache.len() {
                let ent = self.tc_cache[idx];
                if ent.infer_tag == checked_tag || (!check && ent.infer_tag == unchecked_tag) {
                    return Result::Ok(ent.infer_val);
                }
            }
        }
        let (mut tag, mut a, mut b, mut c): (u8, u32, u32, u32) = (0u8, 0u32, 0u32, 0u32);
        match &self.exprs.nodes[cur as usize] {
            ExprNode::BVar(_) => return Result::Err(String::from_str("unexpected loose bvar")),
            ExprNode::FVar(fid) => { tag = 1u8; a = *fid; }
            ExprNode::Sort(u) => { tag = 2u8; a = *u; }
            ExprNode::Const(nid, _) => { tag = 3u8; a = *nid; }
            ExprNode::App(_, _) => tag = 4u8,
            ExprNode::Lam(_, _, _, _) => tag = 5u8,
            ExprNode::ForallE(_, _, _, _) => tag = 6u8,
            ExprNode::LetE(_, _, _, _, _) => tag = 7u8,
            ExprNode::LitNat(_) => tag = 8u8,
            ExprNode::LitStr(_) => tag = 9u8,
            ExprNode::Proj(tn, idx, s) => { tag = 10u8; a = *tn; b = *idx; c = *s; }
            ExprNode::MData(_) => return Result::Err(String::from_str("unexpected mdata")),
        }
        let ty = if tag == 1u8 {
            match self.lookup_fvar(a) { Option::Some(ent) => ent.ty, Option::None => return Result::Err(String::from_str("unknownFVar")) }
        } else if tag == 2u8 {
            if check { self.check_level_params(a)?; }
            let su = self.lvls.mk_succ(a);
            self.exprs.mk_sort(&self.lvls, su)
        } else if tag == 3u8 {
            let no_lp = !self.exprs.meta[cur as usize].has_lvl_param;
            if no_lp {
                if let Option::Some(ct) = self.const_ty_cache.get(&cur) {
                    let cached_ct = *ct;
                    if cacheable && self.tc_epoch == ep {
                        let idx = cur as usize;
                        self.ensure_tc_cache(idx);
                        let mut ent = self.tc_cache[idx];
                        ent.infer_tag = checked_tag;
                        ent.infer_val = cached_ct;
                        self.tc_cache[idx] = ent;
                    }
                    return Result::Ok(cached_ct);
                }
            }
            let (cty, lp_len) = match self.decls.get(&a) {
                Option::Some(ci) => (ci.ty(), ci.level_params().len()),
                Option::None => {
                    let mut msg = String::from_str("unknownConstant: ");
                    let nm = self.names.format_name(a); msg.push_str(nm.as_str());
                    return Result::Err(msg);
                }
            };
            let u_len = match &self.exprs.nodes[cur as usize] { ExprNode::Const(_, us) => us.len(), _ => 0usize };
            if u_len != lp_len { return Result::Err(String::from_str("incorrectLevelParamsCount")); }
            let res_cty = if u_len == 0usize {
                cty
            } else {
                if check && !no_lp {
                    if u_len <= SMALL_LVL_CAP {
                        let mut us_buf: [u32; 8] = [0u32; 8];
                        if let ExprNode::Const(_, us) = &self.exprs.nodes[cur as usize] {
                            for i in 0usize..u_len { us_buf[i] = us[i]; }
                        }
                        for i in 0usize..u_len { self.check_level_params(us_buf[i])?; }
                    } else {
                        let us_v = match &self.exprs.nodes[cur as usize] { ExprNode::Const(_, us) => us.clone(), _ => Vec::new() };
                        for i in 0usize..us_v.len() { self.check_level_params(us_v[i])?; }
                    }
                }
                self.inst_expr_with_const_levels(cty, a, cur)
            };
            if no_lp { let _ = self.const_ty_cache.insert(cur, res_cty); }
            res_cty
        } else if tag == 4u8 { self.infer_app(cur, check)? }
        else if tag == 5u8 { self.infer_lam(cur, check)? }
        else if tag == 6u8 { self.infer_forall(cur, check)? }
        else if tag == 7u8 { self.infer_let(cur, check)? }
        else if tag == 8u8 {
            if !self.has_decl(self.wk.nat) { return Result::Err(String::from_str("unknownConstant: Nat")); }
            match self.cached_nat_ty {
                Option::Some(t) => t,
                Option::None => { let t = self.exprs.mk_const(&self.lvls, self.wk.nat, Vec::new()); self.cached_nat_ty = Option::Some(t); t }
            }
        } else if tag == 9u8 {
            if !self.has_decl(self.wk.string_ty) { return Result::Err(String::from_str("unknownConstant: String")); }
            match self.cached_str_ty {
                Option::Some(t) => t,
                Option::None => { let t = self.exprs.mk_const(&self.lvls, self.wk.string_ty, Vec::new()); self.cached_str_ty = Option::Some(t); t }
            }
        } else { self.infer_proj(a, b, c, check)? };
        if cacheable && self.tc_epoch == ep {
            let idx = cur as usize;
            self.ensure_tc_cache(idx);
            let mut ent = self.tc_cache[idx];
            if check {
                ent.infer_tag = checked_tag;
                ent.infer_val = ty;
                self.tc_cache[idx] = ent;
            } else if ent.infer_tag != checked_tag {
                ent.infer_tag = unchecked_tag;
                ent.infer_val = ty;
                self.tc_cache[idx] = ent;
            }
        }
        Result::Ok(ty)
    }
}
