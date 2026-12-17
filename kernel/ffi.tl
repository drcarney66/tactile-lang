//! Stage 2 C-ABI FFI bindings to `learn-lean`'s read-only query library (`kernel/ffi.tl`).
//!
//! Binds the `ll-ffi` static library
//! strictly for **disposable sandboxed tactic workers**.
//!
//! Security and trust boundaries enforced by construction:
//! - **Query-only (advice only):** exposes zero admission entry points; gate admission runs
//!   exclusively in supervised external processes (`tcb::checker::supervisor`).
//! - **Frozen environment during views:** `FfiEnv` tracks open view count so `ll_env_load` is
//!   rejected with `FfiStatus::BadInput` while any `FfiView` borrows the environment.
//! - **Generation-tagged handles:** `LlTerm`, `LlLevel`, and `LlName` carry `gen: u32` so handles
//!   from a closed view are refused rather than aliased when IDs recycle.
//! - **Dynamic 64 MiB stack floor:** every query entry sets the thread stack floor dynamically
//!   from the current stack pointer and OS thread bounds against `REQUIRED_STACK_BUDGET_BYTES`
//!   (`64 MiB`) inside a `128 MiB` worker thread stack (`kc`).
//! - **Deterministic `enter` step counter:** each tactic run opens a cold `FfiView` with empty memo
//!   tables and charges monotonic normalizer `enter` deltas to `Steps::tick`.

use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{i32, u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::world::World;
use std::clone::Clone;
use std::tools::blake3::Digest;
use tactics_api::attrs::simp;
use tcb::checker::supervisor::{REQUIRED_STACK_BUDGET_BYTES, WORKER_STACK_FLOOR_BYTES};

// ---- C-ABI status codes, binder tags, node tags, and stack constants (`kc`) -------------------------

/// Query succeeded (`LL_OK == 0`).
pub const LL_OK: i32 = 0i32;

/// Query answered negatively / typecheck refusal (`LL_NO == 1`).
pub const LL_NO: i32 = 1i32;

/// Query stopped at step budget or 64 MiB recursion stack floor (`LL_LIMIT == 2`).
pub const LL_LIMIT: i32 = 2i32;

/// Invalid handle generation, malformed bytes, or mutating a frozen env (`LL_BAD_INPUT == 3`).
pub const LL_BAD_INPUT: i32 = 3i32;

/// Caught panic inside `ll-ffi` (`catch_unwind`) or internal host error (`LL_INTERNAL == 4`).
pub const LL_INTERNAL: i32 = 4i32;

/// Binder kind tag for `Expr.lam` passed to `ll_mk_bind`.
pub const LL_BIND_LAM: i32 = 0i32;

/// Binder kind tag for `Expr.forallE` passed to `ll_mk_bind`.
pub const LL_BIND_FORALL: i32 = 1i32;

/// `ll_eval_bool` output when the expression reduced to `Bool.false`.
pub const LL_EVAL_FALSE: i32 = 0i32;

/// `ll_eval_bool` output when the expression reduced to `Bool.true`.
pub const LL_EVAL_TRUE: i32 = 1i32;

/// `ll_eval_bool` output when the expression did not reduce to a closed `Bool` literal.
pub const LL_EVAL_NON_LITERAL: i32 = -1i32;

/// `LlNode::kind` tags matching `lean4export 3.1.0` expression discriminants.
pub const LL_NODE_BVAR: u8 = 1u8;
/// `LlNode::kind` tag for `Sort`.
pub const LL_NODE_SORT: u8 = 4u8;
/// `LlNode::kind` tag for `Const`.
pub const LL_NODE_CONST: u8 = 5u8;
/// `LlNode::kind` tag for `App`.
pub const LL_NODE_APP: u8 = 6u8;
/// `LlNode::kind` tag for `Lam`.
pub const LL_NODE_LAM: u8 = 7u8;
/// `LlNode::kind` tag for `ForallE`.
pub const LL_NODE_FORALL: u8 = 8u8;
/// `LlNode::kind` tag for `LetE`.
pub const LL_NODE_LET: u8 = 9u8;
/// `LlNode::kind` tag for `NatVal`.
pub const LL_NODE_NAT: u8 = 10u8;
/// `LlNode::kind` tag for `StrVal`.
pub const LL_NODE_STR: u8 = 11u8;
/// `LlNode::kind` tag for `Proj`.
pub const LL_NODE_PROJ: u8 = 12u8;

/// Record-checker recursion stack budget mirrored in Stage 2 tactic workers (`64 MiB`).
pub const LL_DEFAULT_STACK_BUDGET_BYTES: u64 = REQUIRED_STACK_BUDGET_BYTES;

/// Dedicated tactic worker thread stack size accommodating the 64 MiB floor plus guard (`128 MiB`).
pub const LL_DEFAULT_WORKER_STACK_BYTES: u64 = WORKER_STACK_FLOOR_BYTES;

// ---- C-ABI opaque handles and `#[repr(C)]` POD value structs ----------------------------------------

/// Opaque C handle representing a `learn-lean` advice environment (`struct ll_env`).
#[repr(C)]
pub struct LlEnvOpaque {
    _opaque: u8,
}

/// Opaque C handle representing a single cold query scope (`struct ll_view`).
#[repr(C)]
pub struct LlViewOpaque {
    _opaque: u8,
}

/// Generation-tagged expression handle local to one `LlViewOpaque` (`struct ll_term`).
#[repr(C)]
pub struct LlTerm {
    /// View generation counter; refused with `LL_BAD_INPUT` once its view closes.
    pub gen: u32,
    /// Dense node index inside the view's hash-consed store.
    pub id: u32,
}

impl Copy for LlTerm {
    open(pub) fn copy(&self) -> (r: LlTerm)
        ensures r == *self
    {
        LlTerm { gen: self.gen, id: self.id }
    }
}

impl Clone for LlTerm {
    open(pub) fn clone(&self) -> (c: LlTerm)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for LlTerm {
    open(pub) fn eq(&self, other: &LlTerm) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.gen == other.gen && self.id == other.id
    }
    law eq_spec(a, b) by crush([LlTerm::eq]);
}

/// Generation-tagged universe-level handle local to one `LlViewOpaque` (`struct ll_level`).
#[repr(C)]
pub struct LlLevel {
    /// View generation counter.
    pub gen: u32,
    /// Dense level index inside the view's store.
    pub id: u32,
}

impl Copy for LlLevel {
    open(pub) fn copy(&self) -> (r: LlLevel)
        ensures r == *self
    {
        LlLevel { gen: self.gen, id: self.id }
    }
}

/// Generation-tagged structured-name handle local to one `LlViewOpaque` (`struct ll_name`).
#[repr(C)]
pub struct LlName {
    /// View generation counter.
    pub gen: u32,
    /// Dense name index inside the view's store.
    pub id: u32,
}

impl Copy for LlName {
    open(pub) fn copy(&self) -> (r: LlName)
        ensures r == *self
    {
        LlName { gen: self.gen, id: self.id }
    }
}

/// 32-byte content hash passed by value across the C ABI (`struct ll_hash`).
#[repr(C)]
pub struct LlHash {
    /// Raw 32-byte digest.
    pub bytes: [u8; 32],
}

impl Copy for LlHash {
    open(pub) fn copy(&self) -> (r: LlHash)
        ensures r == *self
    {
        LlHash { bytes: self.bytes.copy() }
    }
}

impl LlHash {
    /// Converts a `std::tools::blake3::Digest` into a C-ABI `LlHash`.
    pub open(pub) fn from_digest(d: Digest) -> (h: LlHash)
        ensures h.bytes == d.bytes
    {
        LlHash { bytes: d.bytes }
    }

    /// Converts `self` back into a `std::tools::blake3::Digest`.
    pub open(pub) fn into_digest(self) -> (d: Digest)
        ensures d.bytes == self.bytes
    {
        Digest::from_bytes(self.bytes)
    }
}

/// Decoded single term node returned by `ll_read` (`struct ll_node`).
#[repr(C)]
pub struct LlNode {
    /// Discriminant (`LL_NODE_BVAR` .. `LL_NODE_PROJ`).
    pub kind: u8,
    /// Binder info (`0..=3`) for `Lam`/`ForallE`.
    pub binder_info: u8,
    /// Non-dependent flag (`0`/`1`) for `LetE`.
    pub nondep: u8,
    /// Alignment padding byte (zeroed).
    pub _pad: u8,
    /// First child ID (`sort` level, `const` name, `app` fn, binder name, or `proj` type name).
    pub a: u32,
    /// Second child ID (`app` arg, binder type, `let` type, or `proj` struct).
    pub b: u32,
    /// Third child ID (`lam`/`forall` body or `let` value).
    pub c: u32,
    /// Fourth child ID (`let` body) or `0`.
    pub d: u32,
    /// `bvar` index or `proj` field index (`<= 2^32 - 2`).
    pub idx: u64,
    /// Pointer to view-owned literal payload (limbs for `NatVal`, UTF-8 for `StrVal`, or levels for `Const`).
    pub extra_ptr: *const u8,
    /// Byte length (or element count) of `extra_ptr`.
    pub extra_len: usize,
}

/// Declaration metadata returned by `ll_decl` (`struct ll_decl_view`).
#[repr(C)]
pub struct LlDeclView {
    /// Structured declaration name handle.
    pub name: LlName,
    /// Declaration kind tag (`0=axiom`, `1=def`, `2=thm`, `3=opaque`, `4=quot`, `5=ind`, `6=ctor`, `7=rec`).
    pub kind: u8,
    /// `1` if the active policy permits tactics to unfold this declaration's value.
    pub is_unfoldable: u8,
    /// `1` if `val` holds a valid body expression handle.
    pub has_val: u8,
    /// Alignment padding byte.
    pub _pad: u8,
    /// Number of universe level parameters.
    pub level_params_len: u32,
    /// Type expression handle in the active view.
    pub ty: LlTerm,
    /// Value expression handle when `has_val == 1`.
    pub val: LlTerm,
    /// Number of axioms in the declaration's structured-name footprint.
    pub axiom_count: u32,
    /// Reserved alignment padding.
    pub _pad2: u32,
}

/// Dynamic OS thread stack floor computed at `ll-ffi` entry against the 64 MiB recursion budget.
///
/// Computed via `pthread_get_stackaddr_np`/`pthread_get_stacksize_np` on macOS and
/// `pthread_getattr_np` on Linux (`kc`) so advice and record checker agree on deep terms
/// without ever overflowing the worker thread stack.
#[repr(C)]
pub struct LlStackFloor {
    /// Lowest usable stack address reported by the OS thread attributes (plus guard margin).
    pub thread_stack_lo: usize,
    /// Current stack pointer sampled at FFI entry.
    pub entry_sp: usize,
    /// Effective recursion floor address (`max(thread_stack_lo, entry_sp - budget_bytes)`).
    pub effective_floor: usize,
    /// Requested stack budget in bytes (`>= LL_DEFAULT_STACK_BUDGET_BYTES`).
    pub budget_bytes: u64,
}

impl Copy for LlStackFloor {
    open(pub) fn copy(&self) -> (r: LlStackFloor)
        ensures r == *self
    {
        LlStackFloor {
            thread_stack_lo: self.thread_stack_lo,
            entry_sp: self.entry_sp,
            effective_floor: self.effective_floor,
            budget_bytes: self.budget_bytes,
        }
    }
}

/// Typed Tactile classification of C-ABI status codes returned by `ll-ffi`.
pub enum FfiStatus {
    /// `LL_OK` (`0`).
    Ok,
    /// `LL_NO` (`1`): negative answer or type mismatch refusal.
    No,
    /// `LL_LIMIT` (`2`): `enter` step budget exhausted or 64 MiB stack floor reached.
    Limit,
    /// `LL_BAD_INPUT` (`3`): stale view generation, null/invalid args, or load while frozen.
    BadInput,
    /// `LL_INTERNAL` (`4`) or unrecognized status code: caught Rust panic or internal fault.
    Internal,
}

impl Copy for FfiStatus {
    open(pub) fn copy(&self) -> (r: FfiStatus)
        ensures r == *self
    {
        match self {
            FfiStatus::Ok => FfiStatus::Ok,
            FfiStatus::No => FfiStatus::No,
            FfiStatus::Limit => FfiStatus::Limit,
            FfiStatus::BadInput => FfiStatus::BadInput,
            FfiStatus::Internal => FfiStatus::Internal,
        }
    }
}

impl Clone for FfiStatus {
    open(pub) fn clone(&self) -> (c: FfiStatus)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for FfiStatus {
    open(pub) fn eq(&self, other: &FfiStatus) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (FfiStatus::Ok, FfiStatus::Ok)
            | (FfiStatus::No, FfiStatus::No)
            | (FfiStatus::Limit, FfiStatus::Limit)
            | (FfiStatus::BadInput, FfiStatus::BadInput)
            | (FfiStatus::Internal, FfiStatus::Internal) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([FfiStatus::eq]);
}

/// Decodes a raw `i32` C-ABI status code into `FfiStatus` (unknown codes fail closed as `Internal`).
pub open(pub) fn decode_status(code: i32) -> (st: FfiStatus)
    ensures (st == FfiStatus::Ok) <==> (code == LL_OK)
{
    if code == LL_OK {
        FfiStatus::Ok
    } else if code == LL_NO {
        FfiStatus::No
    } else if code == LL_LIMIT {
        FfiStatus::Limit
    } else if code == LL_BAD_INPUT {
        FfiStatus::BadInput
    } else {
        FfiStatus::Internal
    }
}

// ---- Raw `#[ffi("..")]` C-ABI imports from `libll_ffi.a` --------------------------------------------

/// Creates a new advice-only `ll_env` configured with `stack_budget` (`>= 64 MiB`).
#[ffi("ll_env_new")]
pub fn ll_env_new(stack_budget: u64) -> (env: *mut LlEnvOpaque) with World
    requires stack_budget >= LL_DEFAULT_STACK_BUDGET_BYTES;

/// Loads an NDJSON closure or checked image matching `expect` into `env`.
/// Returns `LL_BAD_INPUT` if any `ll_view` is currently open on `env`.
#[ffi("ll_env_load")]
pub fn ll_env_load(
    env: *mut LlEnvOpaque,
    bytes: &[u8],
    expect: LlHash,
) -> (rc: i32) with World
    requires !env.is_null();

/// Destroys `env` and releases its host memory (must have zero open views).
#[ffi("ll_env_free")]
pub fn ll_env_free(env: *mut LlEnvOpaque) with World
    requires !env.is_null();

/// Opens a fresh cold `ll_view` (empty memo tables) freezing `env` with `step_budget` `enter` steps.
#[ffi("ll_view_open")]
pub fn ll_view_open(env: *mut LlEnvOpaque, step_budget: u64) -> (view: *mut LlViewOpaque) with World
    requires !env.is_null() && step_budget > 0u64;

/// Computes and installs the dynamic OS thread stack floor for `view` against `budget_bytes` (64 MiB).
#[ffi("ll_view_set_stack_floor")]
pub fn ll_view_set_stack_floor(
    view: *mut LlViewOpaque,
    budget_bytes: u64,
    out_floor: &mut LlStackFloor,
) -> (rc: i32) with World
    requires !view.is_null() && budget_bytes >= LL_DEFAULT_STACK_BUDGET_BYTES;

/// Returns the cumulative normalizer `enter` steps executed in `view` since it was opened.
#[ffi("ll_view_steps")]
pub fn ll_view_steps(view: *const LlViewOpaque) -> (steps: u64) with World
    requires !view.is_null();

/// Returns the non-zero generation tag attached to every handle allocated inside `view`.
#[ffi("ll_view_generation")]
pub fn ll_view_generation(view: *const LlViewOpaque) -> (gen: u32) with World
    requires !view.is_null();

/// Closes `view`, clearing its scratch stores and unfreezing its parent `ll_env`.
#[ffi("ll_view_close")]
pub fn ll_view_close(view: *mut LlViewOpaque) with World
    requires !view.is_null();

/// Interns `Name.anonymous` in `view`.
#[ffi("ll_mk_name_anon")]
pub fn ll_mk_name_anon(view: *mut LlViewOpaque) -> (n: LlName) with World
    requires !view.is_null();

/// Interns `Name.str parent seg` in `view`.
#[ffi("ll_mk_name_str")]
pub fn ll_mk_name_str(
    view: *mut LlViewOpaque,
    parent: LlName,
    seg: &[u8],
) -> (n: LlName) with World
    requires !view.is_null();

/// Interns `Name.num parent val` in `view`.
#[ffi("ll_mk_name_num")]
pub fn ll_mk_name_num(view: *mut LlViewOpaque, parent: LlName, val: u64) -> (n: LlName) with World
    requires !view.is_null();

/// Interns `Level.zero` in `view`.
#[ffi("ll_mk_level_zero")]
pub fn ll_mk_level_zero(view: *mut LlViewOpaque) -> (lvl: LlLevel) with World
    requires !view.is_null();

/// Interns `Level.succ u` in `view`.
#[ffi("ll_mk_level_succ")]
pub fn ll_mk_level_succ(view: *mut LlViewOpaque, u: LlLevel) -> (lvl: LlLevel) with World
    requires !view.is_null();

/// Interns `Level.max u v` in `view`.
#[ffi("ll_mk_level_max")]
pub fn ll_mk_level_max(view: *mut LlViewOpaque, u: LlLevel, v: LlLevel) -> (lvl: LlLevel) with World
    requires !view.is_null();

/// Interns `Level.imax u v` in `view`.
#[ffi("ll_mk_level_imax")]
pub fn ll_mk_level_imax(view: *mut LlViewOpaque, u: LlLevel, v: LlLevel) -> (lvl: LlLevel) with World
    requires !view.is_null();

/// Interns `Level.param name` in `view`.
#[ffi("ll_mk_level_param")]
pub fn ll_mk_level_param(view: *mut LlViewOpaque, name: LlName) -> (lvl: LlLevel) with World
    requires !view.is_null();

/// Interns `Expr.sort u` in `view`.
#[ffi("ll_mk_sort")]
pub fn ll_mk_sort(view: *mut LlViewOpaque, u: LlLevel) -> (t: LlTerm) with World
    requires !view.is_null();

/// Interns `Expr.const name us` in `view`.
#[ffi("ll_mk_const")]
pub fn ll_mk_const(
    view: *mut LlViewOpaque,
    name: LlName,
    us: &[LlLevel],
) -> (t: LlTerm) with World
    requires !view.is_null();

/// Interns `Expr.app f a` in `view`.
#[ffi("ll_mk_app")]
pub fn ll_mk_app(view: *mut LlViewOpaque, f: LlTerm, a: LlTerm) -> (t: LlTerm) with World
    requires !view.is_null();

/// Interns `Expr.lam` (`kind == LL_BIND_LAM`) or `Expr.forallE` (`kind == LL_BIND_FORALL`) in `view`.
#[ffi("ll_mk_bind")]
pub fn ll_mk_bind(
    view: *mut LlViewOpaque,
    kind: i32,
    name: LlName,
    info: i32,
    ty: LlTerm,
    body: LlTerm,
) -> (t: LlTerm) with World
    requires !view.is_null() && (kind == LL_BIND_LAM || kind == LL_BIND_FORALL);

/// Interns `Expr.letE name ty val body` in `view`.
#[ffi("ll_mk_let")]
pub fn ll_mk_let(
    view: *mut LlViewOpaque,
    name: LlName,
    ty: LlTerm,
    val: LlTerm,
    body: LlTerm,
) -> (t: LlTerm) with World
    requires !view.is_null();

/// Interns `Expr.bvar idx` in `view`.
#[ffi("ll_mk_bvar")]
pub fn ll_mk_bvar(view: *mut LlViewOpaque, idx: u32) -> (t: LlTerm) with World
    requires !view.is_null();

/// Interns `Expr.lit (NatVal limbs)` in `view`.
#[ffi("ll_mk_nat")]
pub fn ll_mk_nat(view: *mut LlViewOpaque, limbs: &[u64]) -> (t: LlTerm) with World
    requires !view.is_null();

/// Interns `Expr.lit (StrVal bytes)` in `view`.
#[ffi("ll_mk_str")]
pub fn ll_mk_str(view: *mut LlViewOpaque, bytes: &[u8]) -> (t: LlTerm) with World
    requires !view.is_null();

/// Interns `Expr.proj type_name idx struct_expr` in `view`.
#[ffi("ll_mk_proj")]
pub fn ll_mk_proj(
    view: *mut LlViewOpaque,
    type_name: LlName,
    idx: u32,
    struct_expr: LlTerm,
) -> (t: LlTerm) with World
    requires !view.is_null();

/// Reduces `t` to weak head normal form using `learn-lean`'s normalizer (`WhnfOps::whnf`).
#[ffi("ll_whnf")]
pub fn ll_whnf(view: *mut LlViewOpaque, t: LlTerm, out: &mut LlTerm) -> (rc: i32) with World
    requires !view.is_null();

/// Tests definitional equality `a =?= b` using `learn-lean`'s `lazy_defeq`, writing `1` or `0` to `out`.
#[ffi("ll_is_def_eq")]
pub fn ll_is_def_eq(
    view: *mut LlViewOpaque,
    a: LlTerm,
    b: LlTerm,
    out: &mut i32,
) -> (rc: i32) with World
    requires !view.is_null();

/// Infers the type of `t` using `learn-lean`'s `CheckOps::infer`, writing the type handle to `out`.
#[ffi("ll_infer")]
pub fn ll_infer(view: *mut LlViewOpaque, t: LlTerm, out: &mut LlTerm) -> (rc: i32) with World
    requires !view.is_null();

/// Reduces `t` to `Bool.true` (`1`), `Bool.false` (`0`), or non-literal (`-1`).
#[ffi("ll_eval_bool")]
pub fn ll_eval_bool(view: *mut LlViewOpaque, t: LlTerm, out: &mut i32) -> (rc: i32) with World
    requires !view.is_null();

/// Reads back one hash-consed node's discriminant and child handles from `view`.
#[ffi("ll_read")]
pub fn ll_read(view: *mut LlViewOpaque, t: LlTerm, out: &mut LlNode) -> (rc: i32) with World
    requires !view.is_null();

/// Looks up declaration metadata by structured `LlName` inside `env`/`view`.
#[ffi("ll_decl")]
pub fn ll_decl(
    view: *mut LlViewOpaque,
    name: LlName,
    out: &mut LlDeclView,
) -> (rc: i32) with World
    requires !view.is_null();

/// Returns a null-terminated diagnostic string describing the last error on `env` (or null).
#[ffi("ll_last_error")]
pub fn ll_last_error(env: *const LlEnvOpaque) -> (msg: *const u8) with World
    requires !env.is_null();

// ---- Safe RAII wrappers (`FfiEnv` & `FfiView`) enforcing freeze, stack floor, and `enter` deltas ----

/// Owned handle to one Stage 2 `learn-lean` advice environment inside a disposable tactic worker.
pub struct FfiEnv {
    raw: *mut LlEnvOpaque,
    stack_budget: u64,
    active_views: u32,
    loaded_digest: Option<Digest>,
} invariant {
    !self.raw.is_null() && self.stack_budget >= LL_DEFAULT_STACK_BUDGET_BYTES
}

impl Drop for FfiEnv {
    effect E = World;

    fn drop(self) with World {
        if !self.raw.is_null() {
            ll_env_free(self.raw);
        }
    }
}

impl FfiEnv {
    /// Allocates a new `FfiEnv` enforcing at least `LL_DEFAULT_STACK_BUDGET_BYTES` (`64 MiB`).
    pub fn new(stack_budget: u64) -> (r: Result<FfiEnv, FfiStatus>) with World
        requires stack_budget >= LL_DEFAULT_STACK_BUDGET_BYTES
        ensures match r {
            Result::Ok(env) => env.stack_budget_bytes() == stack_budget && env.can_load(),
            Result::Err(_) => true,
        }
    {
        let raw = ll_env_new(stack_budget);
        if raw.is_null() {
            return Result::Err(FfiStatus::Internal);
        }
        Result::Ok(FfiEnv {
            raw,
            stack_budget,
            active_views: 0u32,
            loaded_digest: Option::None,
        })
    }

    /// Configured recursion stack budget in bytes (`>= 64 MiB`).
    pub fn stack_budget_bytes(&self) -> (b: u64)
        ensures b >= LL_DEFAULT_STACK_BUDGET_BYTES
    {
        self.stack_budget
    }

    /// Number of currently open `FfiView` scopes borrowing `self`.
    pub fn active_view_count(&self) -> (n: u32)
        ensures true
    {
        self.active_views
    }

    /// Whether `self` has zero open views and may accept `load`.
    pub open(pub) fn can_load(&self) -> (ok: bool)
        ensures ok <==> (self.active_view_count() == 0u32)
    {
        self.active_view_count() == 0u32
    }

    /// Loads NDJSON or checked-image bytes matching `expect` into `self`.
    /// Fails immediately with `FfiStatus::BadInput` if a view currently freezes `self`.
    pub fn load(&mut self, bytes: &[u8], expect: Digest) -> (r: Result<(), FfiStatus>) with World
        ensures match r {
            Result::Ok(()) => self.can_load(),
            Result::Err(_) => true,
        }
    {
        if self.active_views != 0u32 {
            return Result::Err(FfiStatus::BadInput);
        }
        let expect_hash = LlHash::from_digest(expect.copy());
        let rc = ll_env_load(self.raw, bytes, expect_hash);
        let st = decode_status(rc);
        if st != FfiStatus::Ok {
            return Result::Err(st);
        }
        self.loaded_digest = Option::Some(expect);
        Result::Ok(())
    }

    /// Returns the raw mutable environment handle for opening a child `FfiView`.
    pub(crate) fn raw_mut(&mut self) -> (p: *mut LlEnvOpaque)
        ensures !p.is_null()
    {
        self.raw
    }

    /// Increments the active view count, freezing `self` against `load`.
    pub(crate) fn mark_view_opened(&mut self)
        requires self.active_view_count() < u32::MAX
        ensures self.active_view_count() == old(self).active_view_count() + 1u32
        ensures !self.can_load()
    {
        self.active_views += 1u32;
    }

    /// Decrements the active view count when a child `FfiView` closes.
    pub(crate) fn mark_view_closed(&mut self)
        requires self.active_view_count() > 0u32
        ensures self.active_view_count() == old(self).active_view_count() - 1u32
    {
        self.active_views -= 1u32;
    }
}

/// Owned cold query scope over a frozen `FfiEnv` with dynamic 64 MiB stack floor and `enter` counter.
pub struct FfiView {
    raw: *mut LlViewOpaque,
    generation: u32,
    step_budget: u64,
    last_steps: u64,
    stack_floor: LlStackFloor,
} invariant {
    !self.raw.is_null()
        && self.step_budget > 0u64
        && self.stack_floor.budget_bytes >= LL_DEFAULT_STACK_BUDGET_BYTES
}

impl Drop for FfiView {
    effect E = World;

    fn drop(self) with World {
        if !self.raw.is_null() {
            ll_view_close(self.raw);
        }
    }
}

impl FfiView {
    /// Opens a fresh cold `FfiView` on `env` with empty memo tables, installs the dynamic thread
    /// stack floor against `env.stack_budget_bytes()` (64 MiB), and records its generation tag.
    pub fn open(env: &mut FfiEnv, step_budget: u64) -> (r: Result<FfiView, FfiStatus>) with World
        requires step_budget > 0u64 && env.active_view_count() < u32::MAX
        ensures match r {
            Result::Ok(v) => v.step_budget() == step_budget
                && v.steps_observed() == 0u64
                && !env.can_load()
                && env.active_view_count() == old(env).active_view_count() + 1u32,
            Result::Err(_) => env.active_view_count() == old(env).active_view_count(),
        }
    {
        let budget = env.stack_budget_bytes();
        let raw = ll_view_open(env.raw_mut(), step_budget);
        if raw.is_null() {
            return Result::Err(FfiStatus::Internal);
        }
        let mut floor = LlStackFloor {
            thread_stack_lo: 0usize,
            entry_sp: 0usize,
            effective_floor: 0usize,
            budget_bytes: budget,
        };
        let rc = ll_view_set_stack_floor(raw, budget, &mut floor);
        let st = decode_status(rc);
        if st != FfiStatus::Ok || floor.budget_bytes < LL_DEFAULT_STACK_BUDGET_BYTES {
            ll_view_close(raw);
            return Result::Err(if st != FfiStatus::Ok { st } else { FfiStatus::Limit });
        }
        let generation = ll_view_generation(raw.cast_const());
        env.mark_view_opened();
        Result::Ok(FfiView {
            raw,
            generation,
            step_budget,
            last_steps: 0u64,
            stack_floor: floor,
        })
    }

    /// Generation counter owned by this view; handles with any other `gen` are rejected.
    pub fn generation(&self) -> (g: u32)
        ensures true
    {
        self.generation
    }

    /// Configured `enter` step budget for this cold view.
    pub fn step_budget(&self) -> (b: u64)
        ensures b > 0u64
    {
        self.step_budget
    }

    /// Cumulative `enter` steps already accounted for on `self`.
    pub fn steps_observed(&self) -> (s: u64)
        ensures true
    {
        self.last_steps
    }

    /// Dynamic stack floor snapshot installed on entry to `self`.
    pub fn stack_floor(&self) -> (f: LlStackFloor)
        ensures f.budget_bytes >= LL_DEFAULT_STACK_BUDGET_BYTES
    {
        self.stack_floor.copy()
    }

    /// Checks that `t` was allocated by this live view generation (never a closed view).
    pub fn owns_term(&self, t: LlTerm) -> (ok: bool)
        ensures ok <==> (t.gen == self.generation())
    {
        t.gen == self.generation
    }

    /// Samples `ll_view_steps` and returns the monotonic `enter` delta since the last query so the
    /// caller can charge `Steps::tick(delta)` deterministically.
    pub fn take_enter_delta(&mut self) -> (delta: u64) with World
        ensures self.steps_observed() >= old(self).steps_observed()
    {
        let now = ll_view_steps(self.raw.cast_const());
        if now >= self.last_steps {
            let delta = now - self.last_steps;
            self.last_steps = now;
            delta
        } else {
            0u64
        }
    }

    /// Refreshes the dynamic OS thread stack floor before entering a recursive `ll-ffi` query.
    pub fn refresh_stack_floor(&mut self) -> (r: Result<LlStackFloor, FfiStatus>) with World
        ensures match r {
            Result::Ok(f) => f.budget_bytes >= LL_DEFAULT_STACK_BUDGET_BYTES,
            Result::Err(_) => true,
        }
    {
        let budget = self.stack_floor.budget_bytes;
        let mut floor = self.stack_floor.copy();
        let rc = ll_view_set_stack_floor(self.raw, budget, &mut floor);
        let st = decode_status(rc);
        if st != FfiStatus::Ok {
            return Result::Err(st);
        }
        if floor.budget_bytes < LL_DEFAULT_STACK_BUDGET_BYTES {
            return Result::Err(FfiStatus::Limit);
        }
        self.stack_floor = floor.copy();
        Result::Ok(floor)
    }

    /// Borrows the raw mutable view handle for `kernel::view`.
    pub(crate) fn raw_mut(&mut self) -> (p: *mut LlViewOpaque)
        ensures !p.is_null()
    {
        self.raw
    }

    /// Explicitly closes `self` and unfreezes its parent `env`.
    pub fn close(self, env: &mut FfiEnv) with World
        requires !env.can_load()
        ensures true
    {
        env.mark_view_closed();
        let _ = self;
    }
}

// ---- Ghost specifications & laws --------------------------------------------------------------------

/// Ghost predicate checking that a `LlTerm` handle belongs to live view generation `live_gen`.
pub open(pub) ghost fn term_gen_matches(t: LlTerm, live_gen: u32) -> bool {
    t.gen == live_gen
}

/// Ghost predicate verifying that a computed `LlStackFloor` covers the 64 MiB record budget and
/// respects the thread's real lower bound (`effective_floor >= thread_stack_lo`).
pub open(pub) ghost fn stack_floor_sufficient(f: LlStackFloor) -> bool {
    f.budget_bytes >= LL_DEFAULT_STACK_BUDGET_BYTES
        && f.effective_floor >= f.thread_stack_lo
        && f.entry_sp >= f.effective_floor
}

/// `decode_status(code) == FfiStatus::Ok` holds strictly for `LL_OK == 0`.
#[simp]
pub law decode_status_ok_unique(code: i32)
    ensures (decode_status(code) == FfiStatus::Ok) <==> (code == LL_OK)
    by crush([decode_status]);

/// A handle carrying a stale generation from a closed view never matches the active generation.
#[simp]
pub law closed_view_handle_rejected(gen_a: u32, gen_b: u32, id: u32)
    requires gen_a != gen_b
    ensures !term_gen_matches(LlTerm { gen: gen_a, id }, gen_b)
    by crush([term_gen_matches]);

/// Stage 2's default stack budget matches the record checker's `64 MiB` floor exactly.
#[simp]
pub law stack_budget_matches_record_checker()
    ensures LL_DEFAULT_STACK_BUDGET_BYTES == REQUIRED_STACK_BUDGET_BYTES
        && LL_DEFAULT_WORKER_STACK_BYTES >= LL_DEFAULT_STACK_BUDGET_BYTES
    by bv;
