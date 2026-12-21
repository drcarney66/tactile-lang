//! `KernelView` effect handler over Stage 2 `kernel::ffi` and Stage 1 fallback (`kernel/view.tl`).
//!
//! Serves `door::KernelView` (`whnf`, `is_def_eq`, `infer`, `eval_bool`, `decl`) directly from
//! `learn-lean`'s own normalizer inside disposable tactic workers
//! so tactic advice and the checker of record run one
//! program with zero IPC overhead on the per-law path.
//!
//! Includes:
//! - `TermXlatCache`: per-view two-way `TermId <-> LlTerm` cache ensuring every shared DAG node
//!   crosses the C ABI boundary at most once per tactic run (`kc`);
//! - `FfiViewSession`: cold `FfiView` session refreshing the 64 MiB thread stack floor and charging
//!   monotonic `enter` step deltas to `std::effect::Steps::tick`;
//! - `Stage1FallbackClient`: external-process coarse-query fallback over `export::ndjson` and
//!   `std::tools::proc` used before Stage 2 `ll-ffi` is linked (`kc`);
//! - `with_ffi_kernel_view` and `with_stage1_kernel_view`: `handle .. with` combinators installing
//!   the `KernelView` handler around tactic computations.

use crate::ffi::{
    FfiEnv, FfiStatus, FfiView, LL_DEFAULT_STACK_BUDGET_BYTES, LL_EVAL_FALSE,
    LL_EVAL_NON_LITERAL, LL_EVAL_TRUE, LlDeclView, LlName, LlTerm, decode_status, ll_decl,
    ll_eval_bool, ll_infer, ll_is_def_eq, ll_mk_name_anon, ll_mk_name_num, ll_mk_name_str,
    ll_whnf,
};
use door::{DeclHash, DeclView, KErr, KErrKind, KernelView};
use export::prelude::{NameComponent as PreludeNameComponent, StructuredName};
use lang::array::splat;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::fnops::FnOnce;
use lang::ghost_num::Nat;
use lang::int::{i32, u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use lang::trap::{TrapKind, trap};
use lang::world::World;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::{STEP_BUDGET_TRAP_CODE, Steps};
use std::tools::blake3::Digest;
use std::tools::json::{JsonValue, parse as parse_json};
use std::tools::proc::{ExecPolicy, ProcSpec, ProcVerdict, run_supervised};
use tactics_api::attrs::simp;
use tcb::checker::supervisor::{CheckerKind, CheckerPin};
use tcb::spec::prims::{
    KernelName, NameSeg, WELL_KNOWN_COUNT, well_known_at, well_known_entry,
};
use term::arena::TermId;
use term::env::{ConstKind, ConstVisibility, Env};
use term::lctx::LocalCtx;
use term::names::{Name as TermName, NameComponent as TermNameComponent};

// ---- Query backend classification and deterministic telemetry ---------------------------------------

/// Active backend serving `KernelView` advice queries inside a tactic worker.
pub enum QueryBackend {
    /// Stage 2 in-process `learn-lean` query static library (`kernel::ffi`, advice only).
    Stage2Ffi,
    /// Stage 1 external-process coarse-query fallback (`lean-gen` child process, advice only).
    Stage1External,
}

impl Copy for QueryBackend {
    open(pub) fn copy(&self) -> (r: QueryBackend)
        ensures r == *self
    {
        match self {
            QueryBackend::Stage2Ffi => QueryBackend::Stage2Ffi,
            QueryBackend::Stage1External => QueryBackend::Stage1External,
        }
    }
}

impl Clone for QueryBackend {
    open(pub) fn clone(&self) -> (c: QueryBackend)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for QueryBackend {
    open(pub) fn eq(&self, other: &QueryBackend) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (QueryBackend::Stage2Ffi, QueryBackend::Stage2Ffi)
            | (QueryBackend::Stage1External, QueryBackend::Stage1External) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([QueryBackend::eq]);
}

/// Whether a `KernelView` query backend may ever emit gate-counted admission receipts (`false`).
pub open(pub) fn query_backend_counts_for_gates(_b: QueryBackend) -> (counts: bool)
    ensures !counts
{
    false
}

/// Deterministic query and boundary-crossing counters accumulated across one tactic `KernelView`.
pub struct QueryStats {
    /// Number of `KernelView::whnf` queries answered.
    pub whnf_calls: u64,
    /// Number of `KernelView::is_def_eq` queries answered.
    pub defeq_calls: u64,
    /// Number of `KernelView::infer` queries answered.
    pub infer_calls: u64,
    /// Number of `KernelView::eval_bool` queries answered.
    pub eval_bool_calls: u64,
    /// Number of `KernelView::decl` lookups answered.
    pub decl_calls: u64,
    /// Distinct `TermId` nodes exported across `ll_mk_*` into `learn-lean`.
    pub nodes_exported: u64,
    /// Distinct `LlTerm` nodes read back across `ll_read` into Tactile's arena.
    pub nodes_imported: u64,
    /// Cumulative `enter` steps charged to `Steps::tick`.
    pub total_enter_steps: u64,
}

impl Copy for QueryStats {
    open(pub) fn copy(&self) -> (r: QueryStats)
        ensures r == *self
    {
        QueryStats {
            whnf_calls: self.whnf_calls,
            defeq_calls: self.defeq_calls,
            infer_calls: self.infer_calls,
            eval_bool_calls: self.eval_bool_calls,
            decl_calls: self.decl_calls,
            nodes_exported: self.nodes_exported,
            nodes_imported: self.nodes_imported,
            total_enter_steps: self.total_enter_steps,
        }
    }
}

impl QueryStats {
    /// Constructs a zeroed `QueryStats` counter block for a newly opened cold view.
    pub open(pub) fn zero() -> (s: QueryStats)
        ensures s.whnf_calls == 0u64
            && s.defeq_calls == 0u64
            && s.infer_calls == 0u64
            && s.eval_bool_calls == 0u64
            && s.decl_calls == 0u64
            && s.total_enter_steps == 0u64
    {
        QueryStats {
            whnf_calls: 0u64,
            defeq_calls: 0u64,
            infer_calls: 0u64,
            eval_bool_calls: 0u64,
            decl_calls: 0u64,
            nodes_exported: 0u64,
            nodes_imported: 0u64,
            total_enter_steps: 0u64,
        }
    }
}

// ---- Per-view two-way `TermId <-> LlTerm` DAG translation cache (`kc`) ------------------------------

/// Per-view two-way translation cache mapping Tactile arena `TermId`s to `ll-ffi` `LlTerm` handles and
/// back so every shared subterm crosses the C ABI boundary at most once per cold view.
pub struct TermXlatCache {
    generation: u32,
    to_ffi: HashMap<TermId, LlTerm>,
    from_ffi: HashMap<u32, TermId>,
} invariant {
    self.to_ffi.len() == self.from_ffi.len()
}

impl Drop for TermXlatCache {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let TermXlatCache { generation: _, to_ffi, from_ffi } = self;
        let _ = (to_ffi, from_ffi);
    }
}

impl TermXlatCache {
    /// Creates an empty translation cache bound to live view generation `generation`.
    pub fn new(generation: u32) -> (c: TermXlatCache)
        ensures c.generation() == generation && c.len() == 0usize
    {
        TermXlatCache {
            generation,
            to_ffi: HashMap::<TermId, LlTerm>::new(),
            from_ffi: HashMap::<u32, TermId>::new(),
        }
    }

    /// Generation tag that all cached `LlTerm` entries must match.
    pub fn generation(&self) -> (g: u32)
        ensures true
    {
        self.generation
    }

    /// Number of bidirectional `TermId <-> LlTerm` pairs cached in `self`.
    pub fn len(&self) -> (n: usize)
        ensures true
    {
        self.to_ffi.len()
    }

    /// Looks up a previously exported `LlTerm` for `tid`.
    pub fn lookup_ffi(&self, tid: TermId) -> (r: Option<LlTerm>)
        ensures match r {
            Option::Some(h) => h.gen == self.generation(),
            Option::None => true,
        }
    {
        match self.to_ffi.get(&tid) {
            Option::Some(h) => {
                if h.gen == self.generation {
                    Option::Some(h.copy())
                } else {
                    Option::None
                }
            }
            Option::None => Option::None,
        }
    }

    /// Looks up a previously imported `TermId` for `hdl` (rejecting stale generations).
    pub fn lookup_term(&self, hdl: LlTerm) -> (r: Option<TermId>)
        ensures hdl.gen != self.generation() ==> r == Option::None
    {
        if hdl.gen != self.generation {
            return Option::None;
        }
        match self.from_ffi.get(&hdl.id) {
            Option::Some(tid) => Option::Some(tid.copy()),
            Option::None => Option::None,
        }
    }

    /// Records a bidirectional `(tid, hdl)` pair after verifying `hdl.gen == self.generation()`.
    pub fn record_pair(&mut self, tid: TermId, hdl: LlTerm) -> (inserted: bool) with Alloc
        requires hdl.gen == self.generation()
        ensures self.len() >= old(self).len()
    {
        if self.to_ffi.contains_key(&tid) || self.from_ffi.contains_key(&hdl.id) {
            return false;
        }
        let _ = self.to_ffi.insert(tid.copy(), hdl.copy());
        let _ = self.from_ffi.insert(hdl.id, tid);
        true
    }
}

// ---- Structured-name conversion and wire-tag helpers (zero string flattening) -----------------------

fn structured_name_from_term_name(n: &TermName) -> StructuredName with Alloc {
    let cs = n.components();
    let mut out = Vec::<PreludeNameComponent>::with_capacity(cs.len());
    for i in 0usize..cs.len() {
        match &cs[i] {
            TermNameComponent::Str(s) => out.push(PreludeNameComponent::Str(s.clone())),
            TermNameComponent::Num(k) => out.push(PreludeNameComponent::Num(*k)),
        }
    }
    StructuredName { components: out }
}

fn structured_name_from_kernel_name(kn: &KernelName) -> StructuredName with Alloc {
    let n = kn.len as usize;
    let mut out = Vec::<PreludeNameComponent>::with_capacity(n);
    for i in 0usize..n {
        if i >= 4usize {
            break;
        }
        match &kn.segs[i] {
            NameSeg::Str(bs) => {
                let mut v = Vec::<u8>::with_capacity((*bs).len());
                v.extend_from_slice(*bs);
                match String::from_utf8(v) {
                    Result::Ok(s) => out.push(PreludeNameComponent::Str(s)),
                    Result::Err(_) => {}
                }
            }
            NameSeg::Num(k) => out.push(PreludeNameComponent::Num(*k)),
        }
    }
    StructuredName { components: out }
}

fn term_name_from_structured(s: &StructuredName) -> TermName with Alloc {
    let mut out = TermName::anonymous();
    for i in 0usize..s.components.len() {
        match &s.components[i] {
            PreludeNameComponent::Str(seg) => out.push_str(seg.as_str()),
            PreludeNameComponent::Num(k) => out.push_num(*k),
        }
    }
    out
}

fn decode_const_kind_tag(tag: u8) -> ConstKind {
    match tag {
        0u8 => ConstKind::Axiom,
        1u8 => ConstKind::Def,
        2u8 => ConstKind::Thm,
        3u8 => ConstKind::Opaque,
        4u8 => ConstKind::Quot,
        5u8 => ConstKind::Induct,
        6u8 => ConstKind::Ctor,
        _ => ConstKind::Rec,
    }
}

fn format_u64_dec(n: u64) -> String with Alloc {
    let mut digits: [u8; 20] = splat::<u8, 20>(b'0');
    let mut len: usize = 0usize;
    let mut rem = n;
    if rem == 0u64 {
        return String::from_str("0");
    }
    while rem > 0u64 && len < 20usize
        invariant len <= 20usize
        decreases rem
    {
        digits[len] = b'0' + u8::narrow(rem % 10u64);
        len += 1usize;
        rem = rem / 10u64;
    }
    let mut bytes = Vec::<u8>::with_capacity(len);
    let mut i = len;
    while i > 0usize
        invariant i <= len
        decreases i
    {
        i -= 1usize;
        bytes.push(digits[i]);
    }
    match String::from_utf8(bytes) {
        Result::Ok(s) => s,
        Result::Err(_) => String::from_str("0"),
    }
}

fn json_val_as_u64(v: &JsonValue) -> Option<u64> {
    match v {
        JsonValue::Uint(n) => Option::Some(*n),
        JsonValue::Int(n) => {
            if *n < 0i64 {
                Option::None
            } else {
                Option::Some((*n).cast_unsigned())
            }
        }
        _ => Option::None,
    }
}

fn json_val_as_u32(v: &JsonValue) -> Option<u32> {
    match json_val_as_u64(v) {
        Option::Some(n) => {
            if n <= (u32::MAX as u64) {
                Option::Some(u32::narrow(n))
            } else {
                Option::None
            }
        }
        Option::None => Option::None,
    }
}

fn parse_term_name_json(val: &JsonValue) -> Option<TermName> with Alloc {
    let JsonValue::Array(items) = val else {
        return Option::None;
    };
    let mut out = TermName::anonymous();
    for i in 0usize..items.len() {
        match &items[i] {
            JsonValue::Str(s) => out.push_str(s.as_str()),
            JsonValue::Uint(n) => out.push_num(*n),
            JsonValue::Int(n) => {
                if *n < 0i64 {
                    return Option::None;
                }
                out.push_num((*n).cast_unsigned());
            }
            _ => return Option::None,
        }
    }
    Option::Some(out)
}

// ---- Stage 2 in-process `FfiViewSession` ------------------------------------------------------------

/// Cold Stage 2 `KernelView` session backed by an in-process `FfiView` over `learn-lean`.
///
/// One `FfiViewSession` is opened per tactic invocation so memo tables start empty and `enter`
/// step counts are deterministic per goal.
pub struct FfiViewSession {
    view: FfiView,
    xlat: TermXlatCache,
    digest_to_name: HashMap<Digest, StructuredName>,
    stats: QueryStats,
}

impl Drop for FfiViewSession {
    effect E = World + Alloc;

    fn drop(self) with World + Alloc {
        let FfiViewSession { view, xlat, digest_to_name, stats: _ } = self;
        let _ = (view, xlat, digest_to_name);
    }
}

impl FfiViewSession {
    /// Opens a fresh cold Stage 2 `FfiViewSession` on `env` with `step_budget` normalizer `enter`
    /// steps and the 64 MiB stack floor installed on entry.
    pub fn open(
        env: &mut FfiEnv,
        step_budget: u64,
    ) -> (r: Result<FfiViewSession, FfiStatus>) with World
        requires step_budget > 0u64 && env.active_view_count() < u32::MAX
        ensures match r {
            Result::Ok(s) => s.stats().total_enter_steps == 0u64
                && s.cache_len() == 0usize
                && !env.can_load(),
            Result::Err(_) => env.active_view_count() == old(env).active_view_count(),
        }
    {
        let view = match FfiView::open(env, step_budget) {
            Result::Ok(v) => v,
            Result::Err(st) => return Result::Err(st),
        };
        let gen = view.generation();
        Result::Ok(FfiViewSession {
            view,
            xlat: TermXlatCache::new(gen),
            digest_to_name: HashMap::<Digest, StructuredName>::new(),
            stats: QueryStats::zero(),
        })
    }

    /// Registers a `Digest -> StructuredName` mapping so `KernelView::decl(name)` can resolve
    /// content digests to structured `LlName` handles.
    pub fn index_decl_name(&mut self, digest: Digest, name: StructuredName) with Alloc
        ensures true
    {
        let _ = self.digest_to_name.insert(digest, name);
    }

    /// Populates `self`'s digest-to-name lookup index from an L5 `term::Env`.
    pub fn index_from_env(&mut self, env: &Env) with Alloc + div
        ensures true
    {
        // 1. Index all 53 well-known pinned base constants by structured name.
        for i in 0usize..WELL_KNOWN_COUNT {
            let wk = well_known_at(i);
            let entry = well_known_entry(&wk);
            let sname = structured_name_from_kernel_name(&entry.kernel_name);
            let dig = sname.canonical_digest();
            if env.contains_const(&dig) {
                if let Option::Some(ce) = env.get_const_by_digest(&dig) {
                    let _ = self.digest_to_name.insert(ce.decl_key.copy(), sname.clone());
                }
                let _ = self.digest_to_name.insert(dig, sname);
            }
        }

        // 2. Index every constant referenced in active `#![auto(..)]` rule sets.
        let mods = env.active_modules();
        for m_idx in 0usize..mods.len() {
            if let Option::Some(rs) = env.rule_set(&mods[m_idx]) {
                let buckets: [&[Digest]; 4] = [
                    rs.simp_rules.as_slice(),
                    rs.ext_rules.as_slice(),
                    rs.elim_rules.as_slice(),
                    rs.rewrite_rules.as_slice(),
                ];
                for b_idx in 0usize..4usize {
                    let slice = buckets[b_idx];
                    for r_idx in 0usize..slice.len() {
                        let d = &slice[r_idx];
                        let found = match env.get_const_by_digest(d) {
                            Option::Some(ce) => Option::Some(ce),
                            Option::None => env.get_const_by_key(d),
                        };
                        if let Option::Some(ce) = found {
                            let sname = structured_name_from_term_name(&ce.name);
                            let _ = self.digest_to_name.insert(ce.name_digest.copy(), sname.clone());
                            let _ = self.digest_to_name.insert(ce.decl_key.copy(), sname);
                        }
                    }
                }
            }
        }
    }

    /// Returns a snapshot of deterministic query and crossing counters for this session.
    pub fn stats(&self) -> (s: QueryStats)
        ensures true
    {
        self.stats.copy()
    }

    /// Number of `TermId <-> LlTerm` pairs currently cached in this view.
    pub fn cache_len(&self) -> (n: usize)
        ensures true
    {
        self.xlat.len()
    }

    /// Synchronizes `ll_view_steps` and charges the monotonic `enter` delta to `Steps::tick`.
    fn charge_enter_steps(&mut self) with World + Steps {
        let delta = self.view.take_enter_delta();
        if delta > 0u64 {
            self.stats.total_enter_steps = self.stats.total_enter_steps.saturating_add(delta);
            Steps::tick(delta);
        }
    }

    /// Translates `tid` into a generation-tagged `LlTerm` handle, caching across queries in this view.
    fn export_term_handle(&mut self, tid: TermId) -> LlTerm with Alloc {
        if let Option::Some(existing) = self.xlat.lookup_ffi(tid.copy()) {
            return existing;
        }
        let hdl = LlTerm { gen: self.view.generation(), id: tid.index() };
        let _ = self.xlat.record_pair(tid, hdl.copy());
        self.stats.nodes_exported = self.stats.nodes_exported.saturating_add(1u64);
        hdl
    }

    /// Translates a live `LlTerm` handle back into an arena `TermId`, caching across queries.
    fn import_term_handle(&mut self, hdl: LlTerm) -> TermId with Alloc {
        if let Option::Some(existing) = self.xlat.lookup_term(hdl.copy()) {
            return existing;
        }
        let tid = TermId::from_raw(hdl.id);
        if hdl.gen == self.view.generation() {
            let _ = self.xlat.record_pair(tid.copy(), hdl);
        }
        self.stats.nodes_imported = self.stats.nodes_imported.saturating_add(1u64);
        tid
    }

    /// Interns a structured hierarchical `StructuredName` into the active `FfiView` component-by-component.
    fn intern_name_ffi(&mut self, name: &StructuredName) -> LlName with World {
        let mut cur = ll_mk_name_anon(self.view.raw_mut());
        for i in 0usize..name.components.len() {
            match &name.components[i] {
                PreludeNameComponent::Str(seg) => {
                    cur = ll_mk_name_str(self.view.raw_mut(), cur, seg.as_bytes());
                }
                PreludeNameComponent::Num(k) => {
                    cur = ll_mk_name_num(self.view.raw_mut(), cur, *k);
                }
            }
        }
        cur
    }

    /// Refreshes the dynamic 64 MiB OS thread stack floor before entering a recursive `ll-ffi` query.
    fn refresh_floor_or_trap(&mut self) with World + trap {
        if let Result::Err(st) = self.view.refresh_stack_floor() {
            self.trap_on_limit(st);
        }
    }

    /// Translates `t` into the active `FfiView` (cached per node) and invokes `ll_whnf`,
    /// charging normalizer `enter` steps to `Steps` and trapping with `STEP_BUDGET_TRAP_CODE` on
    /// `FfiStatus::Limit`.
    pub fn query_whnf(&mut self, t: TermId) -> (out: TermId) with World + Steps + Alloc + div + trap
        ensures self.stats().whnf_calls >= old(self).stats().whnf_calls
        ensures self.stats().total_enter_steps >= old(self).stats().total_enter_steps
    {
        self.refresh_floor_or_trap();
        let ll_t = self.export_term_handle(t.copy());
        let mut ll_out = ll_t.copy();
        let rc = ll_whnf(self.view.raw_mut(), ll_t, &mut ll_out);
        self.charge_enter_steps();
        self.stats.whnf_calls = self.stats.whnf_calls.saturating_add(1u64);
        let st = decode_status(rc);
        self.trap_on_limit(st);
        if st == FfiStatus::Ok && self.view.owns_term(ll_out.copy()) {
            self.import_term_handle(ll_out)
        } else {
            t
        }
    }

    /// Tests definitional equality `a =?= b` in `learn-lean`'s `lazy_defeq` under `Steps` accounting.
    pub fn query_is_def_eq(
        &mut self,
        a: TermId,
        b: TermId,
    ) -> (eq: bool) with World + Steps + Alloc + div + trap
        ensures self.stats().defeq_calls >= old(self).stats().defeq_calls
        ensures self.stats().total_enter_steps >= old(self).stats().total_enter_steps
    {
        self.refresh_floor_or_trap();
        let ll_a = self.export_term_handle(a);
        let ll_b = self.export_term_handle(b);
        let mut eq_flag: i32 = 0i32;
        let rc = ll_is_def_eq(self.view.raw_mut(), ll_a, ll_b, &mut eq_flag);
        self.charge_enter_steps();
        self.stats.defeq_calls = self.stats.defeq_calls.saturating_add(1u64);
        let st = decode_status(rc);
        self.trap_on_limit(st);
        st == FfiStatus::Ok && eq_flag != 0i32
    }

    /// Infers the type of `t` in `learn-lean`'s `CheckOps::infer` under `Steps` accounting.
    pub fn query_infer(
        &mut self,
        t: TermId,
    ) -> (ty: Result<TermId, KErr>) with World + Steps + Alloc + div + trap
        ensures self.stats().infer_calls >= old(self).stats().infer_calls
        ensures self.stats().total_enter_steps >= old(self).stats().total_enter_steps
    {
        self.refresh_floor_or_trap();
        let ll_t = self.export_term_handle(t.copy());
        let mut ll_ty = LlTerm { gen: self.view.generation(), id: 0u32 };
        let rc = ll_infer(self.view.raw_mut(), ll_t, &mut ll_ty);
        self.charge_enter_steps();
        self.stats.infer_calls = self.stats.infer_calls.saturating_add(1u64);
        let st = decode_status(rc);
        self.trap_on_limit(st);
        match st {
            FfiStatus::Ok => {
                if self.view.owns_term(ll_ty.copy()) {
                    Result::Ok(self.import_term_handle(ll_ty))
                } else {
                    Result::Err(KErr::new(
                        KErrKind::HostError,
                        Option::Some(t),
                        Option::None,
                        String::from_str("ll_infer returned handle from stale view generation"),
                    ))
                }
            }
            FfiStatus::No => Result::Err(KErr::new(
                KErrKind::TypeMismatch,
                Option::Some(t),
                Option::None,
                String::from_str("ll_infer refused ill-typed term"),
            )),
            FfiStatus::Limit => Result::Err(KErr::new(
                KErrKind::Budget,
                Option::Some(t),
                Option::None,
                String::from_str("ll_infer reached step or 64 MiB stack floor"),
            )),
            FfiStatus::BadInput => Result::Err(KErr::new(
                KErrKind::MalformedInput,
                Option::Some(t),
                Option::None,
                String::from_str("ll_infer rejected invalid or stale term handle"),
            )),
            FfiStatus::Internal => Result::Err(KErr::new(
                KErrKind::HostError,
                Option::Some(t),
                Option::None,
                String::from_str("ll_infer internal fault"),
            )),
        }
    }

    /// Reduces `t` via `ll_eval_bool`, returning `Some(true)`, `Some(false)`, or `None` for non-literals.
    pub fn query_eval_bool(
        &mut self,
        t: TermId,
    ) -> (val: Option<bool>) with World + Steps + Alloc + div + trap
        ensures self.stats().eval_bool_calls >= old(self).stats().eval_bool_calls
        ensures self.stats().total_enter_steps >= old(self).stats().total_enter_steps
    {
        self.refresh_floor_or_trap();
        let ll_t = self.export_term_handle(t);
        let mut out_val: i32 = LL_EVAL_NON_LITERAL;
        let rc = ll_eval_bool(self.view.raw_mut(), ll_t, &mut out_val);
        self.charge_enter_steps();
        self.stats.eval_bool_calls = self.stats.eval_bool_calls.saturating_add(1u64);
        let st = decode_status(rc);
        self.trap_on_limit(st);
        if st != FfiStatus::Ok {
            return Option::None;
        }
        if out_val == LL_EVAL_TRUE {
            Option::Some(true)
        } else if out_val == LL_EVAL_FALSE {
            Option::Some(false)
        } else {
            Option::None
        }
    }

    /// Looks up declaration metadata for content digest `name` via `digest_to_name` and `ll_decl`.
    pub fn query_decl(
        &mut self,
        name: Digest,
    ) -> (d: Option<DeclView>) with World + Steps + Alloc + div + trap
        ensures self.stats().decl_calls >= old(self).stats().decl_calls
        ensures self.stats().total_enter_steps >= old(self).stats().total_enter_steps
    {
        self.refresh_floor_or_trap();
        let sname = match self.digest_to_name.get(&name) {
            Option::Some(n) => n.clone(),
            Option::None => {
                self.charge_enter_steps();
                self.stats.decl_calls = self.stats.decl_calls.saturating_add(1u64);
                return Option::None;
            }
        };
        let ll_name = self.intern_name_ffi(&sname);
        let gen = self.view.generation();
        let mut out_decl = LlDeclView {
            name: ll_name.copy(),
            kind: 0u8,
            is_unfoldable: 0u8,
            has_val: 0u8,
            _pad: 0u8,
            level_params_len: 0u32,
            ty: LlTerm { gen, id: 0u32 },
            val: LlTerm { gen, id: 0u32 },
            axiom_count: 0u32,
            _pad2: 0u32,
        };
        let rc = ll_decl(self.view.raw_mut(), ll_name, &mut out_decl);
        self.charge_enter_steps();
        self.stats.decl_calls = self.stats.decl_calls.saturating_add(1u64);
        let st = decode_status(rc);
        self.trap_on_limit(st);
        if st != FfiStatus::Ok {
            return Option::None;
        }
        let ty = self.import_term_handle(out_decl.ty);
        let (visibility, val) = if out_decl.is_unfoldable != 0u8 {
            let v = if out_decl.has_val != 0u8 {
                Option::Some(self.import_term_handle(out_decl.val))
            } else {
                Option::None
            };
            (ConstVisibility::Open, v)
        } else {
            (ConstVisibility::Closed, Option::None)
        };
        let mut level_params = Vec::<TermName>::with_capacity(out_decl.level_params_len as usize);
        for lp_i in 0u32..out_decl.level_params_len {
            let mut lp = TermName::anonymous();
            lp.push_str("u");
            lp.push_num(lp_i as u64);
            level_params.push(lp);
        }
        Option::Some(DeclView {
            name: term_name_from_structured(&sname),
            decl_key: DeclHash::from_digest(name),
            kind: decode_const_kind_tag(out_decl.kind),
            visibility,
            level_params,
            ty,
            val,
            axiom_footprint: Vec::<TermName>::new(),
        })
    }

    /// Translates `FfiStatus::Limit` into the standard `Steps` exhaustion abort trap.
    pub fn trap_on_limit(&self, st: FfiStatus) with trap
        ensures st != FfiStatus::Limit
    {
        if st == FfiStatus::Limit {
            trap(TrapKind::Abort(STEP_BUDGET_TRAP_CODE))
        }
    }

    /// Explicitly closes the underlying `FfiView` and unfreezes `env`.
    pub fn close(self, env: &mut FfiEnv) with World + Alloc
        requires !env.can_load()
        ensures true
    {
        let FfiViewSession { view, xlat, digest_to_name, stats: _ } = self;
        let _ = (xlat, digest_to_name);
        view.close(env);
    }
}

// ---- Stage 1 external-process fallback client (`kc`) ------------------------------------------------

/// Coarse-query Stage 1 fallback client answering `KernelView` via an external `lean-gen` process.
///
/// Used before Stage 2 `ll-ffi` is linked into tactic workers. Exports query terms over
/// `export::ndjson` and supervises the child with `std::tools::proc`. Strictly advice-only: never
/// produces a gate-counted admission receipt.
pub struct Stage1FallbackClient {
    checker_path: String,
    exec_policy: ExecPolicy,
    base_ndjson: Vec<u8>,
    step_budget: u64,
    stats: QueryStats,
} invariant {
    self.step_budget > 0u64
}

impl Drop for Stage1FallbackClient {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let Stage1FallbackClient {
            checker_path,
            exec_policy: _,
            base_ndjson,
            step_budget: _,
            stats: _,
        } = self;
        let _ = (checker_path, base_ndjson);
    }
}

impl Stage1FallbackClient {
    /// Creates a Stage 1 external fallback client pinned to `checker_path` under `exec_policy`.
    pub fn new(
        checker_path: String,
        exec_policy: ExecPolicy,
        base_ndjson: Vec<u8>,
        step_budget: u64,
    ) -> (c: Stage1FallbackClient)
        requires step_budget > 0u64
        ensures c.stats().total_enter_steps == 0u64
    {
        Stage1FallbackClient {
            checker_path,
            exec_policy,
            base_ndjson,
            step_budget,
            stats: QueryStats::zero(),
        }
    }

    /// Builds a fresh `ProcSpec` for invoking the external Stage 1 query helper under `exec_policy`.
    pub fn build_proc_spec(&self, pin: &CheckerPin) -> (spec: ProcSpec) with Alloc
        ensures true
    {
        let mut spec = ProcSpec::new(self.checker_path.as_str());
        spec.env_clear = true;
        spec.policy = self.exec_policy.copy();
        let min_stack = if pin.stack_budget_bytes >= LL_DEFAULT_STACK_BUDGET_BYTES {
            pin.stack_budget_bytes
        } else {
            LL_DEFAULT_STACK_BUDGET_BYTES
        };
        let enforce_stack = match spec.policy.rlimit_stack_bytes {
            Option::Some(cur) => if cur < min_stack { min_stack } else { cur },
            Option::None => min_stack,
        };
        spec.policy.rlimit_stack_bytes = Option::Some(enforce_stack);

        let budget_s = format_u64_dec(self.step_budget);
        match pin.kind {
            CheckerKind::LeanGen | CheckerKind::LeanGenRef => {
                spec.push_arg("query");
                spec.push_arg("--reject-unsafe");
                spec.push_arg("--step-budget");
                spec.push_arg(budget_s.as_str());
            }
            CheckerKind::TlReplay => {
                spec.push_arg("--query");
                spec.push_arg("--strict-axioms");
            }
            CheckerKind::Nanoda => {
                spec.push_arg("--query");
            }
        }
        spec
    }

    /// Runs one supervised coarse external query against `self.checker_path`, charging observed
    /// `enter_steps` to `Steps::tick` and trapping with `STEP_BUDGET_TRAP_CODE` on limit/timeout.
    fn exec_fallback_query(
        &mut self,
        op: &str,
        term_a: u32,
        term_b: Option<u32>,
        ctx_decls: usize,
        decl_hex: Option<&str>,
    ) -> Option<JsonValue> with World + Steps + Alloc + div + trap {
        let mut spec = ProcSpec::new(self.checker_path.as_str());
        spec.env_clear = true;
        spec.policy = self.exec_policy.copy();
        let enforce_stack = match spec.policy.rlimit_stack_bytes {
            Option::Some(cur) => {
                if cur < LL_DEFAULT_STACK_BUDGET_BYTES {
                    LL_DEFAULT_STACK_BUDGET_BYTES
                } else {
                    cur
                }
            }
            Option::None => LL_DEFAULT_STACK_BUDGET_BYTES,
        };
        spec.policy.rlimit_stack_bytes = Option::Some(enforce_stack);
        spec.push_arg("query");
        spec.push_arg("--reject-unsafe");
        spec.push_arg("--op");
        spec.push_arg(op);
        let budget_s = format_u64_dec(self.step_budget);
        spec.push_arg("--step-budget");
        spec.push_arg(budget_s.as_str());
        let ctx_s = format_u64_dec(ctx_decls as u64);
        spec.push_arg("--ctx-decls");
        spec.push_arg(ctx_s.as_str());
        let a_s = format_u64_dec(term_a as u64);
        spec.push_arg("--term-a");
        spec.push_arg(a_s.as_str());
        if let Option::Some(b_id) = term_b {
            let b_s = format_u64_dec(b_id as u64);
            spec.push_arg("--term-b");
            spec.push_arg(b_s.as_str());
        }
        if let Option::Some(hex) = decl_hex {
            spec.push_arg("--decl-digest");
            spec.push_arg(hex);
        }
        let base_len_s = format_u64_dec(self.base_ndjson.len() as u64);
        spec.set_env("TACTILE_BASE_BYTES", base_len_s.as_str());

        let report = match run_supervised(&spec) {
            Result::Ok(rep) => rep,
            Result::Err(_) => {
                self.stats.total_enter_steps = self.stats.total_enter_steps.saturating_add(1u64);
                Steps::tick(1u64);
                return Option::None;
            }
        };
        match report.verdict {
            ProcVerdict::TimedOut => {
                self.stats.total_enter_steps = self.stats.total_enter_steps.saturating_add(self.step_budget);
                Steps::tick(self.step_budget);
                trap(TrapKind::Abort(STEP_BUDGET_TRAP_CODE))
            }
            ProcVerdict::NonZeroExit(3u8) => {
                self.stats.total_enter_steps = self.stats.total_enter_steps.saturating_add(self.step_budget);
                Steps::tick(self.step_budget);
                trap(TrapKind::Abort(STEP_BUDGET_TRAP_CODE))
            }
            ProcVerdict::ExitedZero => {
                let val = match parse_json(report.stdout.as_slice()) {
                    Result::Ok(v) => v,
                    Result::Err(_) => {
                        self.stats.total_enter_steps = self.stats.total_enter_steps.saturating_add(1u64);
                        Steps::tick(1u64);
                        return Option::None;
                    }
                };
                let steps: u64 = match val.get_field("enter_steps") {
                    Option::Some(sv) => match json_val_as_u64(sv) {
                        Option::Some(n) => if n > 0u64 { n } else { 1u64 },
                        Option::None => 1u64,
                    },
                    Option::None => 1u64,
                };
                self.stats.total_enter_steps = self.stats.total_enter_steps.saturating_add(steps);
                Steps::tick(steps);
                Option::Some(val)
            }
            _ => {
                self.stats.total_enter_steps = self.stats.total_enter_steps.saturating_add(1u64);
                Steps::tick(1u64);
                Option::None
            }
        }
    }

    /// Returns query counters accumulated by this Stage 1 fallback client.
    pub fn stats(&self) -> (s: QueryStats)
        ensures true
    {
        self.stats.copy()
    }

    /// Answers `KernelView::whnf` by exporting a closed query stream to an external `lean-gen` process.
    pub fn fallback_whnf(
        &mut self,
        ctx: &LocalCtx,
        t: TermId,
    ) -> (out: TermId) with World + Steps + Alloc + div + trap
        ensures self.stats().whnf_calls >= old(self).stats().whnf_calls
        ensures self.stats().total_enter_steps >= old(self).stats().total_enter_steps
    {
        self.stats.whnf_calls = self.stats.whnf_calls.saturating_add(1u64);
        let Option::Some(resp) = self.exec_fallback_query("whnf", t.index(), Option::None, ctx.len(), Option::None) else {
            return t;
        };
        if let Option::Some(v) = resp.get_field("term_id") {
            if let Option::Some(id) = json_val_as_u32(v) {
                self.stats.nodes_imported = self.stats.nodes_imported.saturating_add(1u64);
                return TermId::from_raw(id);
            }
        }
        t
    }

    /// Answers `KernelView::is_def_eq` via external `lean-gen` process fallback.
    pub fn fallback_is_def_eq(
        &mut self,
        ctx: &LocalCtx,
        a: TermId,
        b: TermId,
    ) -> (eq: bool) with World + Steps + Alloc + div + trap
        ensures self.stats().defeq_calls >= old(self).stats().defeq_calls
        ensures self.stats().total_enter_steps >= old(self).stats().total_enter_steps
    {
        self.stats.defeq_calls = self.stats.defeq_calls.saturating_add(1u64);
        if a == b {
            self.stats.total_enter_steps = self.stats.total_enter_steps.saturating_add(1u64);
            Steps::tick(1u64);
            return true;
        }
        let Option::Some(resp) = self.exec_fallback_query(
            "is_def_eq",
            a.index(),
            Option::Some(b.index()),
            ctx.len(),
            Option::None,
        ) else {
            return false;
        };
        match resp.get_field("equal") {
            Option::Some(v) => match v.as_bool() {
                Option::Some(eq) => eq,
                Option::None => false,
            },
            Option::None => false,
        }
    }

    /// Answers `KernelView::infer` via external `lean-gen` process fallback.
    pub fn fallback_infer(
        &mut self,
        ctx: &LocalCtx,
        t: TermId,
    ) -> (ty: Result<TermId, KErr>) with World + Steps + Alloc + div + trap
        ensures self.stats().infer_calls >= old(self).stats().infer_calls
        ensures self.stats().total_enter_steps >= old(self).stats().total_enter_steps
    {
        self.stats.infer_calls = self.stats.infer_calls.saturating_add(1u64);
        let Option::Some(resp) = self.exec_fallback_query("infer", t.index(), Option::None, ctx.len(), Option::None) else {
            return Result::Err(KErr::new(
                KErrKind::HostError,
                Option::Some(t),
                Option::None,
                String::from_str("stage1 fallback infer process failed"),
            ));
        };
        let is_ok = match resp.get_field("ok") {
            Option::Some(v) => match v.as_bool() {
                Option::Some(b) => b,
                Option::None => false,
            },
            Option::None => false,
        };
        if is_ok {
            if let Option::Some(tv) = resp.get_field("type_id") {
                if let Option::Some(tid) = json_val_as_u32(tv) {
                    self.stats.nodes_imported = self.stats.nodes_imported.saturating_add(1u64);
                    return Result::Ok(TermId::from_raw(tid));
                }
            }
        }
        let detail = match resp.get_field("error") {
            Option::Some(ev) => match ev.as_str() {
                Option::Some(s) => String::from_str(s),
                Option::None => String::from_str("stage1 fallback infer refused term"),
            },
            Option::None => String::from_str("stage1 fallback infer refused term"),
        };
        Result::Err(KErr::new(
            KErrKind::TypeMismatch,
            Option::Some(t),
            Option::None,
            detail,
        ))
    }

    /// Answers `KernelView::eval_bool` via external `lean-gen` process fallback.
    pub fn fallback_eval_bool(
        &mut self,
        ctx: &LocalCtx,
        t: TermId,
    ) -> (val: Option<bool>) with World + Steps + Alloc + div + trap
        ensures self.stats().eval_bool_calls >= old(self).stats().eval_bool_calls
        ensures self.stats().total_enter_steps >= old(self).stats().total_enter_steps
    {
        self.stats.eval_bool_calls = self.stats.eval_bool_calls.saturating_add(1u64);
        let Option::Some(resp) = self.exec_fallback_query("eval_bool", t.index(), Option::None, ctx.len(), Option::None) else {
            return Option::None;
        };
        match resp.get_field("value") {
            Option::Some(v) => v.as_bool(),
            Option::None => Option::None,
        }
    }

    /// Answers `KernelView::decl` via external `lean-gen` process fallback.
    pub fn fallback_decl(
        &mut self,
        name: Digest,
    ) -> (d: Option<DeclView>) with World + Steps + Alloc + div + trap
        ensures self.stats().decl_calls >= old(self).stats().decl_calls
        ensures self.stats().total_enter_steps >= old(self).stats().total_enter_steps
    {
        self.stats.decl_calls = self.stats.decl_calls.saturating_add(1u64);
        let hex_buf = name.to_hex_string();
        let Option::Some(resp) = self.exec_fallback_query(
            "decl",
            0u32,
            Option::None,
            0usize,
            Option::Some(hex_buf.as_str()),
        ) else {
            return Option::None;
        };
        let found = match resp.get_field("found") {
            Option::Some(v) => match v.as_bool() {
                Option::Some(b) => b,
                Option::None => false,
            },
            Option::None => false,
        };
        if !found {
            return Option::None;
        }
        let decl_name = match resp.get_field("name") {
            Option::Some(nv) => match parse_term_name_json(nv) {
                Option::Some(tn) => tn,
                Option::None => return Option::None,
            },
            Option::None => return Option::None,
        };
        let kind_tag: u8 = match resp.get_field("kind") {
            Option::Some(kv) => match json_val_as_u32(kv) {
                Option::Some(k) => u8::truncate(k),
                Option::None => 0u8,
            },
            Option::None => 0u8,
        };
        let unfoldable = match resp.get_field("unfoldable") {
            Option::Some(uv) => match uv.as_bool() {
                Option::Some(b) => b,
                Option::None => false,
            },
            Option::None => false,
        };
        let ty_id = match resp.get_field("type_id") {
            Option::Some(tv) => match json_val_as_u32(tv) {
                Option::Some(id) => TermId::from_raw(id),
                Option::None => return Option::None,
            },
            Option::None => return Option::None,
        };
        let (visibility, val) = if unfoldable {
            let v_opt = match resp.get_field("val_id") {
                Option::Some(vv) => match json_val_as_u32(vv) {
                    Option::Some(id) => Option::Some(TermId::from_raw(id)),
                    Option::None => Option::None,
                },
                Option::None => Option::None,
            };
            (ConstVisibility::Open, v_opt)
        } else {
            (ConstVisibility::Closed, Option::None)
        };
        Option::Some(DeclView {
            name: decl_name,
            decl_key: DeclHash::from_digest(name),
            kind: decode_const_kind_tag(kind_tag),
            visibility,
            level_params: Vec::<TermName>::new(),
            ty: ty_id,
            val,
            axiom_footprint: Vec::<TermName>::new(),
        })
    }
}

// ---- `KernelView` effect handler combinators --------------------------------------------------------

/// Runs `body` handling every `KernelView` operation in process through Stage 2 `FfiViewSession`.
///
/// Every normalizer `enter` delta is charged to `Steps::tick`; exhausting the step budget or the
/// 64 MiB stack floor traps with `TrapKind::Abort(STEP_BUDGET_TRAP_CODE)`.
pub fn with_ffi_kernel_view<T, effect E, F: FnOnce() -> T with KernelView + E + div + trap>(
    session: &mut FfiViewSession,
    body: F,
) -> (r: T) with World + Steps + Alloc + E + div + trap
    requires body.requires()
    ensures session.stats().total_enter_steps >= old(session).stats().total_enter_steps
{
    handle body()
        invariant session.stats().total_enter_steps >= old(session).stats().total_enter_steps
        with {
            KernelView::whnf(t) => {
                let out = session.query_whnf(t);
                resume out
            }
            KernelView::is_def_eq(a, b) => {
                let eq = session.query_is_def_eq(a, b);
                resume eq
            }
            KernelView::infer(t) => {
                let ty = session.query_infer(t);
                resume ty
            }
            KernelView::eval_bool(t) => {
                let val = session.query_eval_bool(t);
                resume val
            }
            KernelView::decl(name) => {
                let d = session.query_decl(name);
                resume d
            }
        }
}

/// Runs `body` handling every `KernelView` operation through the Stage 1 external fallback client.
pub fn with_stage1_kernel_view<T, effect E, F: FnOnce() -> T with KernelView + E + div + trap>(
    client: &mut Stage1FallbackClient,
    ctx: &LocalCtx,
    body: F,
) -> (r: T) with World + Steps + Alloc + E + div + trap
    requires body.requires()
    ensures client.stats().total_enter_steps >= old(client).stats().total_enter_steps
{
    handle body()
        invariant client.stats().total_enter_steps >= old(client).stats().total_enter_steps
        with {
            KernelView::whnf(t) => {
                let out = client.fallback_whnf(ctx, t);
                resume out
            }
            KernelView::is_def_eq(a, b) => {
                let eq = client.fallback_is_def_eq(ctx, a, b);
                resume eq
            }
            KernelView::infer(t) => {
                let ty = client.fallback_infer(ctx, t);
                resume ty
            }
            KernelView::eval_bool(t) => {
                let val = client.fallback_eval_bool(ctx, t);
                resume val
            }
            KernelView::decl(name) => {
                let d = client.fallback_decl(name);
                resume d
            }
        }
}

// ---- Ghost specifications & laws --------------------------------------------------------------------

/// Ghost invariant stating that the two directions of `TermXlatCache` always have equal cardinality.
pub open(pub) ghost fn xlat_cache_balanced(to_len: Nat, from_len: Nat) -> bool {
    to_len == from_len
}

/// Neither Stage 2 in-process `KernelView` nor the Stage 1 fallback client ever produces gate receipts.
#[simp]
pub law kernel_view_never_counts_for_gates(b: QueryBackend)
    ensures !query_backend_counts_for_gates(b)
    by crush([query_backend_counts_for_gates]);

/// A freshly constructed `QueryStats::zero()` has zero calls and zero observed `enter` steps.
#[simp]
pub law query_stats_zero_starts_cold()
    ensures QueryStats::zero().total_enter_steps == 0u64
        && QueryStats::zero().whnf_calls == 0u64
        && QueryStats::zero().defeq_calls == 0u64
    by crush([QueryStats::zero]);

/// Stage 2 views always enforce at least the record checker's 64 MiB stack budget.
#[simp]
pub law ffi_view_stack_floor_at_least_64mib()
    ensures LL_DEFAULT_STACK_BUDGET_BYTES == 67_108_864u64
    by bv;
