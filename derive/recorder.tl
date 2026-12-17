//! Item-comptime `#[deriver(Recorder)]` implementation for tail-resumptive `effect` declarations
//! (`derive/recorder.tl`).
//!
//! Enables `#[derive(Recorder)]` directly on any tail-resumptive `effect E<..>` declaration.
//!
//! Appends ONLY `impl` items (strictly within `#[attribute(derive, adds(impls))]`):
//! 1. `impl<$g> EffectObserve<$ty> for RecorderOf<$ty> where $w` implementing the ghost recording
//!    handler (`handle body() with { $arms }` returning `std::effect::Observed { value, log }`);
//! 2. an inherent `impl<$g> $ty where $w` on `effect $ty` defining `pub ghost type Entry` and
//!    `pub open(pub) ghost fn recorder() -> RecorderOf<$ty>`, so specification laws write
//!    `E::recorder().observe(|| ..)` with zero extra imports.

use crate::copy::deriver;
use lang::bool::bool;
use lang::copy::Copy;
use lang::fnops::FnOnce;
use lang::int::{u64, usize};
use lang::option::Option;
use lang::reflect::{
    DeclInfo, EffectOpInfo, Items, MetaErr, QuotedArm, QuotedExpr, QuotedPat, QuotedType, Shape,
};
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::effect::{Observed, Steps};
use std::fmt::{Display, Write};
use tactics_api::attrs::simp;

// ---- `Recorder` Marker, `EffectObserve`, and `RecorderOf<effect Eff>` -------------------------------

/// Marker target passed to `#[derive(Recorder)]` on tail-resumptive `effect` declarations.
pub ghost struct Recorder;

impl Copy for Recorder {
    open(pub) fn copy(&self) -> (r: Recorder)
        ensures r == *self
    {
        *self
    }
}

/// Ghost recording handler trait implemented by `#[derive(Recorder)]` for each tail-resumptive
/// effect `Eff`.
///
/// Each derived `impl<$g> EffectObserve<$ty> for RecorderOf<$ty>` runs `body` under a ghost
/// `handle` that resumes every operation of `Eff`, appends each call's payload to `log`, and
/// returns `std::effect::Observed { value, log }`.
pub ghost trait EffectObserve<effect Eff> {
    /// Log entry type recorded for each call to an operation of `Eff`.
    type Entry;

    /// Runs ghost closure `body` under a recording handler for `Eff`, returning both the normal
    /// return value and the chronological `Seq<Self::Entry>` log of recorded calls.
    open(pub) fn observe<V, effect Outer, F: FnOnce() -> V with Eff + Outer>(
        self,
        body: F,
    ) -> (obs: Observed<V, Self::Entry>) with Outer
        requires body.requires();
}

/// Zero-sized ghost recorder handle returned by `E::recorder()` for a derived tail-resumptive
/// effect `E`.
///
/// Exposes an inherent `.observe(|| ..)` method forwarding to `EffectObserve<Eff>` so callers
/// write `Diag::recorder().observe(|| ..)` with no extra `EffectObserve` import.
pub ghost struct RecorderOf<effect Eff>;

impl<effect Eff> Copy for RecorderOf<Eff> {
    open(pub) fn copy(&self) -> (r: RecorderOf<Eff>)
        ensures r == *self
    {
        *self
    }
}

impl<effect Eff> RecorderOf<Eff> {
    /// Runs `body` under the derived ghost recording handler for `Eff`, returning
    /// `std::effect::Observed { value, log }`.
    pub open(pub) fn observe<V, effect Outer, F: FnOnce() -> V with Eff + Outer>(
        self,
        body: F,
    ) -> (obs: Observed<V, <Self as EffectObserve<Eff>>::Entry>) with Outer
        where Self: EffectObserve<Eff>
        requires body.requires()
    {
        <Self as EffectObserve<Eff>>::observe::<V, Outer, F>(self, body)
    }
}

// ---- Ghost Eligibility Predicates -------------------------------------------------------------------

/// Ghost predicate holding when every operation in `ops` is tail-resumptive (`!op.is_ctl()`).
pub open(pub) ghost fn all_tail_resumptive(ops: &[EffectOpInfo]) -> bool {
    forall i in 0usize..ops.len() { !ops[i].is_ctl() }
}

/// Ghost predicate characterizing declarations eligible for `#[derive(Recorder)]`: `effect` items
/// (`Shape::Effect`) whose operations are all tail-resumptive.
pub open(pub) ghost fn recorder_shape_supported(d: &DeclInfo) -> bool {
    match d.shape() {
        Shape::Effect(ops) => all_tail_resumptive(ops),
        _ => false,
    }
}

// ---- `#[deriver(Recorder)]` Implementation ----------------------------------------------------------

/// Derives a ghost recording handler (`E::recorder().observe(|| ..)`) for a tail-resumptive
/// `effect` declaration.
///
/// Refuses non-`effect` items (`Shape::Struct`, `Shape::Enum`, ..), effects containing any
/// `ctl fn` operation (which must be handled explicitly inside `observe`), and operations with
/// non-`()` return types (which need a domain-specific ghost answer stream, cf.
/// `std::effect::Fresh::recorder`).
///
/// Appends only `impl` items (covered by `adds(impls)`): `impl<$g> EffectObserve<$ty> for
/// RecorderOf<$ty>` and the inherent `impl<$g> $ty` defining `pub ghost type Entry` and
/// `pub open(pub) ghost fn recorder() -> RecorderOf<$ty>`.
#[deriver(Recorder)]
pub fn derive_recorder(d: &DeclInfo) -> (r: Result<Items, MetaErr>) with Steps + Alloc + div + trap
    ensures match r {
        Result::Ok(items) => recorder_shape_supported(d) && items.len() >= 2,
        Result::Err(_) => true,
    }
{
    let Shape::Effect(ops) = d.shape() else {
        return Result::Err(MetaErr::unsupported(d, "Recorder"));
    };

    let unit_ty = quote type(());
    let mut i: usize = 0usize;
    while i < ops.len()
        invariant i <= ops.len()
        invariant forall j in 0usize..i { !ops[j].is_ctl() }
        decreases ops.len() - i
    {
        Steps::tick(1u64);
        let op = &ops[i];
        if op.is_ctl() {
            return Result::Err(MetaErr::at_path(
                d.path(),
                "cannot derive `Recorder` on an effect with `ctl fn` operations; handle `ctl` effects inside `observe`",
            ));
        }
        if op.ret_ty() != unit_ty {
            return Result::Err(MetaErr::at_path(
                d.path(),
                "derived `Recorder` requires `()`-returning tail-resumptive operations; write a custom ghost recorder for value-returning ops",
            ));
        }
        i += 1usize;
    }

    let entry_ty = build_recorder_entry_type(d, ops);
    let mut arms: Vec<QuotedArm> = Vec::new();
    for k in 0usize..ops.len()
        invariant arms.len() == k
    {
        Steps::tick(1u64);
        let op = &ops[k];
        let arm = build_recorder_handler_arm(d, op, k, ops.len());
        arms.push(arm);
    }

    let g = d.generics();
    let ty = d.self_ty();
    let w = d.where_preds();
    let items = quote {
        impl<$g> EffectObserve<$ty> for RecorderOf<$ty> where $w {
            type Entry = $entry_ty;

            open(pub) fn observe<V, effect Outer, F: FnOnce() -> V with $ty + Outer>(
                self,
                body: F,
            ) -> (obs: Observed<V, $entry_ty>) with Outer {
                let mut log: Seq<$entry_ty> = Seq::empty();
                let value = handle body() with {
                    $arms
                };
                Observed { value, log }
            }
        }

        impl<$g> $ty where $w {
            /// Recorded call-log entry type for this tail-resumptive effect.
            pub ghost type Entry = $entry_ty;

            /// Returns the ghost recorder handle (`E::recorder().observe(|| ..)`), returning
            /// `std::effect::Observed { value, log }`.
            pub open(pub) ghost fn recorder() -> RecorderOf<$ty> {
                RecorderOf
            }
        }
    };
    Result::Ok(items)
}

// ---- Private Worker-Backed Reflection Helpers -------------------------------------------------------

/// Internal classification of how a tail-resumptive effect's call log entries are shaped without
/// emitting any new top-level types (staying strictly within `adds(impls)`).
enum EntryMode {
    /// Zero or one operation: entry type is `()`, `T`, or `(T0, .., Tn)`.
    SingleOp,
    /// Two or more 0-arg operations: entry type is the operation tag `usize`.
    MultiUnit,
    /// Two or more operations sharing identical payload type `P`: entry type is `(usize, P)`.
    MultiUniform,
    /// Two or more operations with distinct payload types `P0..Pm`: entry type is
    /// `(usize, Option<P0>, .., Option<Pm>)`.
    MultiHetero,
}

/// Builds a deterministic binder identifier `<prefix>_<idx>` within the active hygiene scope.
fn indexed_ident(prefix: &str, idx: usize) -> (s: String) with Alloc
    ensures !s.as_str().is_empty()
{
    let mut s = String::from_str(prefix);
    let _ = s.write_char('_');
    let _ = Display::fmt(&idx, &mut s);
    s
}

/// Builds the un-tagged payload type for a single operation's parameter slice.
fn op_payload_type(param_tys: &[QuotedType]) -> (ty: QuotedType)
    ensures ty == ty
{
    if param_tys.len() == 0usize {
        quote type(())
    } else if param_tys.len() == 1usize {
        param_tys[0usize]
    } else {
        let t0 = param_tys[0usize];
        let rest = &param_tys[1usize..param_tys.len()];
        quote type(($t0, $rest))
    }
}

/// Classifies the shared log-entry representation across all operations of an `effect`.
fn classify_ops_entry_mode(ops: &[EffectOpInfo]) -> EntryMode with Steps {
    if ops.len() <= 1usize {
        return EntryMode::SingleOp;
    }
    let mut all_unit: bool = true;
    let first_ty = op_payload_type(ops[0usize].param_tys());
    let mut all_same: bool = true;
    for i in 0usize..ops.len() {
        Steps::tick(1u64);
        let ps = ops[i].param_tys();
        if ps.len() > 0usize {
            all_unit = false;
        }
        if op_payload_type(ps) != first_ty {
            all_same = false;
        }
    }
    if all_unit {
        EntryMode::MultiUnit
    } else if all_same {
        EntryMode::MultiUniform
    } else {
        EntryMode::MultiHetero
    }
}

/// Computes the ghost log entry type for `ops`:
/// - `()` for an empty effect or a single 0-arg op;
/// - `T` for a single 1-arg op `fn op(x: T)` (matching `Diag::report(d: Diagnostic)` -> `Diagnostic`);
/// - `(T1, .., Tn)` for a single multi-arg op;
/// - `(usize, ..)` tagged entry tuple for multi-operation effects (emitting zero new top-level types
///   so the expansion stays strictly within `adds(impls)`).
fn build_recorder_entry_type(
    d: &DeclInfo,
    ops: &[EffectOpInfo],
) -> (ty: QuotedType) with Steps + Alloc + div + trap
    ensures ty == ty
{
    let _ = d;
    match classify_ops_entry_mode(ops) {
        EntryMode::SingleOp => {
            if ops.len() == 0usize {
                quote type(())
            } else {
                op_payload_type(ops[0usize].param_tys())
            }
        }
        EntryMode::MultiUnit => quote type(usize),
        EntryMode::MultiUniform => {
            let pty = op_payload_type(ops[0usize].param_tys());
            quote type((usize, $pty))
        }
        EntryMode::MultiHetero => {
            let mut slot_tys: Vec<QuotedType> = Vec::new();
            for i in 0usize..ops.len()
                invariant slot_tys.len() == i
            {
                Steps::tick(1u64);
                let pty = op_payload_type(ops[i].param_tys());
                slot_tys.push(quote type(Option<$pty>));
            }
            quote type((usize, $slot_tys))
        }
    }
}

/// Builds the ghost handler arm `E::op(a0, ..) => { log = log.push($entry); resume }` for
/// tail-resumptive operation `op` at index `op_idx` of `op_count`.
fn build_recorder_handler_arm(
    d: &DeclInfo,
    op: &EffectOpInfo,
    op_idx: usize,
    op_count: usize,
) -> (arm: QuotedArm) with Steps + Alloc + div + trap
    requires op_idx < op_count
    ensures arm == arm
{
    let param_tys = op.param_tys();
    let mut arg_pats: Vec<QuotedPat> = Vec::new();
    let mut arg_exprs: Vec<QuotedExpr> = Vec::new();
    for i in 0usize..param_tys.len()
        invariant arg_pats.len() == i && arg_exprs.len() == i
    {
        Steps::tick(1u64);
        let id_s = indexed_ident("a", i);
        let id = id_s.as_str();
        arg_pats.push(quote pat($id));
        arg_exprs.push(quote expr($id));
    }
    let payload = if arg_exprs.len() == 0usize {
        quote expr(())
    } else if arg_exprs.len() == 1usize {
        arg_exprs[0usize]
    } else {
        let e0 = arg_exprs[0usize];
        let rest = &arg_exprs[1usize..arg_exprs.len()];
        quote expr(($e0, $rest))
    };
    let mode = match d.shape() {
        Shape::Effect(ops) => classify_ops_entry_mode(ops),
        _ => EntryMode::SingleOp,
    };
    let entry = match mode {
        EntryMode::SingleOp => payload,
        EntryMode::MultiUnit => quote expr($op_idx),
        EntryMode::MultiUniform => quote expr(($op_idx, $payload)),
        EntryMode::MultiHetero => {
            let mut slot_exprs: Vec<QuotedExpr> = Vec::new();
            for j in 0usize..op_count
                invariant slot_exprs.len() == j
            {
                Steps::tick(1u64);
                if j == op_idx {
                    slot_exprs.push(quote expr(Option::Some($payload)));
                } else {
                    slot_exprs.push(quote expr(Option::None));
                }
            }
            quote expr(($op_idx, $slot_exprs))
        }
    };
    let eff_path = d.path();
    let op_name = op.name();
    quote arm($eff_path::$op_name($arg_pats) => {
        log = log.push($entry);
        resume
    })
}

/// Helper expression constructing `Observed { value, log }` for single-entry inspection tests.
pub open(pub) ghost fn recorded_single<V, L>(value: V, entry: L) -> (obs: Observed<V, L>)
    ensures obs.value == value && obs.log.len() == 1 && obs.log[0] == entry
{
    Observed { value, log: Seq::empty().push(entry) }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// `#[derive(Recorder)]` never accepts a `struct` declaration.
pub law recorder_rejects_struct(d: &DeclInfo)
    requires match d.shape() { Shape::Struct(_) => true, _ => false }
    ensures !recorder_shape_supported(d)
    by crush([recorder_shape_supported]);

/// `#[derive(Recorder)]` never accepts an `enum` declaration.
pub law recorder_rejects_enum(d: &DeclInfo)
    requires match d.shape() { Shape::Enum(_) => true, _ => false }
    ensures !recorder_shape_supported(d)
    by crush([recorder_shape_supported]);

/// An `effect` containing any `ctl fn` operation fails `recorder_shape_supported`.
pub law recorder_rejects_ctl_op(d: &DeclInfo, ops: &[EffectOpInfo], idx: usize)
    requires d.shape() == Shape::Effect(ops) && idx < ops.len() && ops[idx].is_ctl()
    ensures !recorder_shape_supported(d)
    by crush([recorder_shape_supported, all_tail_resumptive]);

/// Any `effect` declaration whose operations are all tail-resumptive satisfies
/// `recorder_shape_supported`.
pub law recorder_accepts_tail_resumptive_effect(d: &DeclInfo, ops: &[EffectOpInfo])
    requires d.shape() == Shape::Effect(ops) && all_tail_resumptive(ops)
    ensures recorder_shape_supported(d)
    by crush([recorder_shape_supported]);

/// `recorded_single(v, e)` yields a log of length `1`.
#[simp]
pub law recorded_single_len<V, L>(v: V, e: L)
    ensures recorded_single(v, e).log_len() == 1
    by crush([recorded_single, Observed::log_len]);
