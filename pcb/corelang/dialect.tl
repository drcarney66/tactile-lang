//! The Core dialect `CoreD<Wo, X>`, masked-`Nat` operation semantics, and per-op stepping laws (`pcb/corelang/dialect.tl`).
//!
//! Ghost-only definitions bound 1-to-1 to `pcb/lean/Blk.lean` (`Pcb.evalSignedDivRem`,
//! `Pcb.evalShr`, `Pcb.evalWrapBin`, `Pcb.evalCmp`, `Pcb.evalWiden`, `Pcb.evalNarrow`,
//! `Pcb.sliceValRadix`, `Pcb.splitOptValRadix`, `Pcb.joinOptValRadix`, `Pcb.coreStepOp`,
//! `Pcb.CoreD`) and `pcb/lean/Sim.lean` (`Pcb.evalChkBin_next_eq_evalWrapBin`), plus
//! `Pcb.coreStepOp_ne_exhausted` (`pcb/lean/Model.lean`) and per-operation unfolding laws.

use crate::blk::syntax::ExternId;
use crate::corelang::ext::{Exts, OpKey, all_vals_no_tok};
use crate::corelang::ops::{CoreOp, Tagged};
use crate::corelang::tags::{PrimKey, SurfTag};
use crate::corelang::tok::{OptVal, OptValRadix, Tok, TokPrim, val_has_tok_bool};
pub use crate::corelang::trace::{CoreTrace, Oracle, TraceEvent, oracle_keeps, oracle_keeps_ext};
use crate::corelang::types::TyIx;
use crate::corelang::val::{Bin, CmpRel, Sg, Val, ValRadix, Vals, W};
use crate::dialect::{Dialect, DialectReq, FunId, Step, TrapKind};
use crate::radix::Radix;
use crate::spec::{FunSpec, eval_pre_clauses};
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;

/// Masked-`Nat` signed two's-complement truncating division (`is_rem == false`) and remainder
/// (`is_rem == true`), returning `Option::None` on division by zero or `MIN / -1` overflow (`Pcb.evalSignedDivRem`).
#[kernel("Pcb.evalSignedDivRem")]
pub ghost fn eval_signed_div_rem(is_rem: bool, w: W, a: Nat, b: Nat) -> Option<Nat>;

/// Logical (`is_signed == false`) or arithmetic (`is_signed == true`) right shift on a `w`-bit masked `Nat` (`Pcb.evalShr`).
#[kernel("Pcb.evalShr")]
pub ghost fn eval_shr(is_signed: bool, w: W, a: Nat, k: Nat) -> (out: Nat)
    ensures a < w.modulus() ==> out < w.modulus();

/// Wrapping word binary arithmetic, bitwise, and shift evaluation in masked `Nat` (`Pcb.evalWrapBin`).
#[kernel("Pcb.evalWrapBin")]
pub ghost fn eval_wrap_bin(b: Bin, w: W, pk: PrimKey, x: Nat, y: Nat) -> Option<Nat>;

/// Word comparison `==`, `!=`, `<`, `<=` in unsigned (`Sg::U`) or signed (`Sg::S`) masked `Nat` (`Pcb.evalCmp`).
#[kernel("Pcb.evalCmp")]
pub ghost fn eval_cmp(rel: CmpRel, sg: Sg, w: W, x: Nat, y: Nat) -> bool;

/// Lossless zero (`Sg::U`) or sign (`Sg::S`) extension from `w_from` to `w_to` (`Pcb.evalWiden`).
#[kernel("Pcb.evalWiden")]
pub ghost fn eval_widen(sg: Sg, w_from: W, w_to: W, x: Nat) -> Option<Nat>;

/// Checked narrowing from `(sg_from, w_from)` to `(sg_to, w_to)`, returning `Option::None` when `x` does not fit (`Pcb.evalNarrow`).
#[kernel("Pcb.evalNarrow")]
pub ghost fn eval_narrow(sg_from: Sg, w_from: W, sg_to: Sg, w_to: W, x: Nat) -> Option<Nat>;

/// Extracts contiguous sub-slice `[lo .. lo + count)` from `src: ValRadix` into a fresh `ValRadix` (`Pcb.sliceValRadix`).
#[kernel("Pcb.sliceValRadix")]
pub ghost fn slice_val_radix(src: ValRadix, lo: Nat, count: Nat) -> Option<ValRadix>;

/// Splits `src: OptValRadix` at `k <= src.size()` into `[0..k)` and `[k..src.size())` (`Pcb.splitOptValRadix`).
#[kernel("Pcb.splitOptValRadix")]
pub ghost fn split_opt_val_radix(src: OptValRadix, k: Nat) -> Option<(OptValRadix, OptValRadix)>;

/// Concatenates two `OptValRadix` cell maps of sizes `n1` and `n2` into one of size `n1 + n2` (`Pcb.joinOptValRadix`).
#[kernel("Pcb.joinOptValRadix")]
pub ghost fn join_opt_val_radix(a: OptValRadix, b: OptValRadix) -> Option<OptValRadix>;

/// Single-operation semantics of `Tagged` Core instructions under extension table `X` (`Pcb.coreStepOp`).
#[kernel("Pcb.coreStepOp")]
pub ghost fn core_step_op<X: Exts>(
    tagged: Tagged,
    args: Seq<Val>,
    s: CoreTrace,
) -> Step<Val, CoreTrace>;

/// Branch condition test for `CoreD` (`Val::Bool(b)` -> `Some(b)`, all other shapes -> `None`).
pub open(pub) ghost fn core_test(v: Val) -> Option<bool> {
    match v {
        Val::Bool(b) => Option::Some(b),
        _ => Option::None,
    }
}

/// Switch scrutinee key extraction for `CoreD` (`Val::Word(_, n)` -> `Some(n)`, `Val::Agg(tag, _)` -> `Some(tag)`).
pub open(pub) ghost fn core_key(v: Val) -> Option<Nat> {
    match v {
        Val::Word(_, n) => Option::Some(n),
        Val::Agg(tag, _) => Option::Some(tag),
        _ => Option::None,
    }
}

/// Indirect call target extraction for `CoreD` (`Val::Fn(fid)` -> `Some(fid)`).
pub open(pub) ghost fn core_fn_target(v: Val) -> Option<FunId> {
    match v {
        Val::Fn(fid) => Option::Some(fid),
        _ => Option::None,
    }
}

/// Foreign / world call transition for `CoreD`, consulting `Wo::answer` and appending one `TraceEvent`.
pub open(pub) ghost fn core_ext_call<Wo: Oracle>(
    eid: ExternId,
    args: Seq<Val>,
    trace: CoreTrace,
) -> (step: Step<Val, CoreTrace>)
    ensures step
        == Step::Next(
            Wo::answer(trace, eid, args),
            trace.push(TraceEvent {
                ext: eid,
                args: Vals::of_seq(args),
                answer: Vals::of_seq(Wo::answer(trace, eid, args)),
            }),
        )
{
    let ans = Wo::answer(trace, eid, args);
    let ev = TraceEvent {
        ext: eid,
        args: Vals::of_seq(args),
        answer: Vals::of_seq(ans),
    };
    Step::Next(ans, trace.push(ev))
}

/// The Core dialect parameterized by world `Oracle` `Wo` and userland extension table `X`
/// (`Pcb.CoreD`).
#[kernel("Pcb.CoreD")]
pub ghost struct CoreD<Wo: Oracle, X: Exts>;

impl<Wo: Oracle, X: Exts> Dialect for CoreD<Wo, X> {
    type Val = Val;
    type St = CoreTrace;
    type Op = Tagged;
    type Ty = TyIx;
    type Spec = FunSpec;

    open(pub) fn op(o: Tagged, args: Seq<Val>, s: CoreTrace) -> Step<Val, CoreTrace> {
        core_step_op::<X>(o, args, s)
    }

    open(pub) fn test(v: Val) -> Option<bool> {
        core_test(v)
    }

    open(pub) fn key(v: Val) -> Option<Nat> {
        core_key(v)
    }

    open(pub) fn fn_target(v: Val) -> Option<FunId> {
        core_fn_target(v)
    }

    open(pub) fn ext_call(ext: ExternId, args: Seq<Val>, s: CoreTrace) -> Step<Val, CoreTrace> {
        core_ext_call::<Wo>(ext, args, s)
    }
}

impl<Wo: Oracle, X: Exts> DialectReq for CoreD<Wo, X> {
    open(pub) fn req(spec: FunSpec, args: Seq<Val>, s: CoreTrace) -> Prop {
        eval_pre_clauses(spec.contract.pre, args, s)
    }
}

// ============================================================================
// Per-Operation Stepping & Metatheory Laws for `CoreD`
// ============================================================================

/// No Core operation ever produces `Step::Exhausted` (`a64.phys` / `x64.phys` only).
pub law core_step_op_ne_exhausted<X: Exts>(tagged: Tagged, args: Seq<Val>, s: CoreTrace)
    ensures core_step_op::<X>(tagged, args, s) != Step::Exhausted
    by crush([core_step_op]);

/// Every non-stuck, non-trapping Core operation leaves the world `CoreTrace` unchanged.
pub law core_step_op_preserves_trace<X: Exts>(
    tagged: Tagged,
    args: Seq<Val>,
    s: CoreTrace,
    outs: Seq<Val>,
    s_next: CoreTrace,
)
    requires core_step_op::<X>(tagged, args, s) == Step::Next(outs, s_next)
    ensures s_next == s
    by crush([core_step_op]);

/// Whenever checked binary arithmetic `CoreOp::Chk(b, sg, w)` steps to `Step::Next` (non-trapping),
/// its masked `Nat` output equals wrapping `eval_wrap_bin(b, w, PrimKey::ArithWrap(b, sg, w), x, y)`
/// (check-elimination soundness).
pub law core_chk_next_eq_wrap<X: Exts>(
    b: Bin,
    sg: Sg,
    w: W,
    tag: SurfTag,
    x: Nat,
    y: Nat,
    w_rhs: W,
    res: Nat,
    s: CoreTrace,
)
    requires ((b == Bin::Shl || b == Bin::Shr) || w_rhs == w)
        && core_step_op::<X>(
            Tagged { op: CoreOp::Chk(b, sg, w), tag },
            Seq::cons(Val::Word(w, x), Seq::singleton(Val::Word(w_rhs, y))),
            s,
        ) == Step::Next(Seq::singleton(Val::Word(w, res)), s)
    ensures eval_wrap_bin(b, w, PrimKey::ArithWrap(b, sg, w), x, y) == Option::Some(res)
    by crush([core_step_op, eval_wrap_bin, Seq::singleton]);

/// Stepping `CoreOp::Wrap(b, w, pk)` on matching `w`-bit word operands yields `Step::Next([Val::Word(w, res)], s)`.
pub law step_core_wrap<X: Exts>(
    b: Bin,
    w: W,
    w_rhs: W,
    pk: PrimKey,
    tag: SurfTag,
    x: Nat,
    y: Nat,
    res: Nat,
    s: CoreTrace,
)
    requires ((b == Bin::Shl || b == Bin::Shr) || w_rhs == w)
        && eval_wrap_bin(b, w, pk, x, y) == Option::Some(res)
    ensures core_step_op::<X>(
        Tagged { op: CoreOp::Wrap(b, w, pk), tag },
        Seq::cons(Val::Word(w, x), Seq::singleton(Val::Word(w_rhs, y))),
        s,
    ) == Step::Next(Seq::singleton(Val::Word(w, res)), s)
    by crush([core_step_op, Seq::singleton]);

/// Checked unsigned addition `CoreOp::Chk(Bin::Add, Sg::U, w)` steps to `Step::Next` when `(x % m) + (y % m) < m`,
/// and traps with `TrapKind::Overflow` otherwise.
pub law step_core_chk_u_add<X: Exts>(w: W, tag: SurfTag, x: Nat, y: Nat, s: CoreTrace)
    ensures core_step_op::<X>(
        Tagged { op: CoreOp::Chk(Bin::Add, Sg::U, w), tag },
        Seq::cons(Val::Word(w, x), Seq::singleton(Val::Word(w, y))),
        s,
    ) == (if (x % w.modulus()) + (y % w.modulus()) < w.modulus() {
        Step::Next(Seq::singleton(Val::Word(w, (x % w.modulus()) + (y % w.modulus()))), s)
    } else {
        Step::Trap(TrapKind::Overflow)
    })
    by crush([core_step_op, Seq::singleton]);

/// Checked division `CoreOp::Chk(Bin::Div, sg, w)` by zero (`y % w.modulus() == 0`) traps with `TrapKind::DivZero`.
pub law step_core_chk_div_zero<X: Exts>(sg: Sg, w: W, tag: SurfTag, x: Nat, y: Nat, s: CoreTrace)
    requires y % w.modulus() == 0
    ensures core_step_op::<X>(
        Tagged { op: CoreOp::Chk(Bin::Div, sg, w), tag },
        Seq::cons(Val::Word(w, x), Seq::singleton(Val::Word(w, y))),
        s,
    ) == Step::Trap(TrapKind::DivZero)
    by crush([core_step_op, Seq::singleton]);

/// Stepping `CoreOp::Cmp(rel, sg, w)` yields `Val::Bool(eval_cmp(rel, sg, w, x, y))`.
pub law step_core_cmp<X: Exts>(
    rel: CmpRel,
    sg: Sg,
    w: W,
    tag: SurfTag,
    x: Nat,
    y: Nat,
    s: CoreTrace,
)
    ensures core_step_op::<X>(
        Tagged { op: CoreOp::Cmp(rel, sg, w), tag },
        Seq::cons(Val::Word(w, x), Seq::singleton(Val::Word(w, y))),
        s,
    ) == Step::Next(Seq::singleton(Val::Bool(eval_cmp(rel, sg, w, x, y))), s)
    by crush([core_step_op, Seq::singleton]);

/// Stepping `CoreOp::Widen(sg, w_from, w_to)` when `w_from.bits() <= w_to.bits()` yields `Step::Next`.
pub law step_core_widen<X: Exts>(
    sg: Sg,
    w_from: W,
    w_to: W,
    tag: SurfTag,
    x: Nat,
    res: Nat,
    s: CoreTrace,
)
    requires eval_widen(sg, w_from, w_to, x) == Option::Some(res)
    ensures core_step_op::<X>(
        Tagged { op: CoreOp::Widen(sg, w_from, w_to), tag },
        Seq::singleton(Val::Word(w_from, x)),
        s,
    ) == Step::Next(Seq::singleton(Val::Word(w_to, res)), s)
    by crush([core_step_op, Seq::singleton]);

/// Stepping `CoreOp::Trunc(w_from, w_to, pk)` when `w_to.bits() <= w_from.bits()` masks `x` to `w_to`.
pub law step_core_trunc<X: Exts>(
    w_from: W,
    w_to: W,
    pk: PrimKey,
    tag: SurfTag,
    x: Nat,
    s: CoreTrace,
)
    requires w_to.bits() <= w_from.bits()
    ensures core_step_op::<X>(
        Tagged { op: CoreOp::Trunc(w_from, w_to, pk), tag },
        Seq::singleton(Val::Word(w_from, x)),
        s,
    ) == Step::Next(
        Seq::singleton(Val::Word(w_to, (x % w_from.modulus()) % w_to.modulus())),
        s,
    )
    by crush([core_step_op, Seq::singleton]);

/// Stepping `CoreOp::Narrow(sg_from, w_from, sg_to, w_to)` either yields `Step::Next` or traps with `TrapKind::Narrow`.
pub law step_core_narrow<X: Exts>(
    sg_from: Sg,
    w_from: W,
    sg_to: Sg,
    w_to: W,
    tag: SurfTag,
    x: Nat,
    s: CoreTrace,
)
    ensures core_step_op::<X>(
        Tagged { op: CoreOp::Narrow(sg_from, w_from, sg_to, w_to), tag },
        Seq::singleton(Val::Word(w_from, x)),
        s,
    ) == (match eval_narrow(sg_from, w_from, sg_to, w_to, x) {
        Option::Some(res) => Step::Next(Seq::singleton(Val::Word(w_to, res)), s),
        Option::None => Step::Trap(TrapKind::Narrow),
    })
    by crush([core_step_op, Seq::singleton]);

/// Stepping `CoreOp::Not(w)` complements all `w` bits (`w.max_val() - (x % w.modulus())`).
pub law step_core_not<X: Exts>(w: W, tag: SurfTag, x: Nat, s: CoreTrace)
    ensures core_step_op::<X>(
        Tagged { op: CoreOp::Not(w), tag },
        Seq::singleton(Val::Word(w, x)),
        s,
    ) == Step::Next(
        Seq::singleton(Val::Word(w, w.max_val().saturating_sub(x % w.modulus()))),
        s,
    )
    by crush([core_step_op, Seq::singleton]);

/// Stepping `CoreOp::BNot` negates `Val::Bool(b)`.
pub law step_core_bnot<X: Exts>(tag: SurfTag, b: bool, s: CoreTrace)
    ensures core_step_op::<X>(Tagged { op: CoreOp::BNot, tag }, Seq::singleton(Val::Bool(b)), s)
        == Step::Next(Seq::singleton(Val::Bool(!b)), s)
    by crush([core_step_op, Seq::singleton]);

/// Stepping `CoreOp::Select` chooses `v_true` or `v_false` according to `Val::Bool(c)`.
pub law step_core_select<X: Exts>(tag: SurfTag, c: bool, v_true: Val, v_false: Val, s: CoreTrace)
    ensures core_step_op::<X>(
        Tagged { op: CoreOp::Select, tag },
        Seq::cons(Val::Bool(c), Seq::cons(v_true, Seq::singleton(v_false))),
        s,
    ) == Step::Next(Seq::singleton(if c { v_true } else { v_false }), s)
    by crush([core_step_op, Seq::singleton]);

/// Stepping `CoreOp::Make(ty, discr)` packs `args` into `Val::Agg(discr, ValRadix::of_radix(Radix::of_seq(args)))`.
pub law step_core_make<X: Exts>(ty: TyIx, discr: Nat, tag: SurfTag, args: Seq<Val>, s: CoreTrace)
    ensures core_step_op::<X>(Tagged { op: CoreOp::Make(ty, discr), tag }, args, s)
        == Step::Next(Seq::singleton(Val::Agg(discr, ValRadix::of_radix(Radix::of_seq(args)))), s)
    by crush([core_step_op, Seq::singleton]);

/// Stepping `CoreOp::Get(idx)` reads a token-free field `v` from `Val::Agg(discr, fields)`.
pub law step_core_get<X: Exts>(
    idx: Nat,
    tag: SurfTag,
    discr: Nat,
    fields: ValRadix,
    v: Val,
    s: CoreTrace,
)
    requires fields.get(idx) == Option::Some(v) && !val_has_tok_bool(v)
    ensures core_step_op::<X>(
        Tagged { op: CoreOp::Get(idx), tag },
        Seq::singleton(Val::Agg(discr, fields)),
        s,
    ) == Step::Next(Seq::singleton(v), s)
    by crush([core_step_op, Seq::singleton]);

/// Stepping `CoreOp::Take(idx)` extracts linear field `v` and replaces slot `idx` with `Val::Unit`.
pub law step_core_take<X: Exts>(
    idx: Nat,
    tag: SurfTag,
    discr: Nat,
    fields: ValRadix,
    fields_next: ValRadix,
    v: Val,
    s: CoreTrace,
)
    requires fields.get(idx) == Option::Some(v)
        && fields.upd(idx, Val::Unit) == Option::Some(fields_next)
    ensures core_step_op::<X>(
        Tagged { op: CoreOp::Take(idx), tag },
        Seq::singleton(Val::Agg(discr, fields)),
        s,
    ) == Step::Next(Seq::cons(v, Seq::singleton(Val::Agg(discr, fields_next))), s)
    by crush([core_step_op, Seq::singleton]);

/// Stepping `CoreOp::Tag` extracts an aggregate's 64-bit discriminant word.
pub law step_core_tag<X: Exts>(tag: SurfTag, discr: Nat, fields: ValRadix, s: CoreTrace)
    ensures core_step_op::<X>(
        Tagged { op: CoreOp::Tag, tag },
        Seq::singleton(Val::Agg(discr, fields)),
        s,
    ) == Step::Next(Seq::singleton(Val::Word(W::W64, discr % W::W64.modulus())), s)
    by crush([core_step_op, Seq::singleton]);

/// Stepping `CoreOp::SetField(idx)` replaces a token-free field `old_v` in `Val::Agg(discr, fields)`.
pub law step_core_set_field<X: Exts>(
    idx: Nat,
    tag: SurfTag,
    discr: Nat,
    fields: ValRadix,
    fields_next: ValRadix,
    old_v: Val,
    new_v: Val,
    s: CoreTrace,
)
    requires fields.get(idx) == Option::Some(old_v)
        && !val_has_tok_bool(old_v)
        && fields.upd(idx, new_v) == Option::Some(fields_next)
    ensures core_step_op::<X>(
        Tagged { op: CoreOp::SetField(idx), tag },
        Seq::cons(Val::Agg(discr, fields), Seq::singleton(new_v)),
        s,
    ) == Step::Next(Seq::singleton(Val::Agg(discr, fields_next)), s)
    by crush([core_step_op, Seq::singleton]);

/// Stepping checked `CoreOp::Index` reads `elems.get(idx)` in bounds and traps with `TrapKind::Bounds` out of bounds.
pub law step_core_index_trap<X: Exts>(tag: SurfTag, elems: ValRadix, idx: Nat, s: CoreTrace)
    requires idx >= elems.size()
    ensures core_step_op::<X>(
        Tagged { op: CoreOp::Index, tag },
        Seq::cons(Val::Arr(elems), Seq::singleton(Val::Word(W::W64, idx))),
        s,
    ) == Step::Trap(TrapKind::Bounds)
    by crush([core_step_op, Seq::singleton]);

/// Stepping `CoreOp::Len` returns the 64-bit element count of `Val::Arr(elems)`.
pub law step_core_len<X: Exts>(tag: SurfTag, elems: ValRadix, s: CoreTrace)
    ensures core_step_op::<X>(Tagged { op: CoreOp::Len, tag }, Seq::singleton(Val::Arr(elems)), s)
        == Step::Next(Seq::singleton(Val::Word(W::W64, elems.size() % W::W64.modulus())), s)
    by crush([core_step_op, Seq::singleton]);

/// Stepping `CoreOp::Load(req_ty)` reads an initialized token-free cell and returns `(v, tok)`.
pub law step_core_load<X: Exts>(
    req_ty: TyIx,
    tag: SurfTag,
    ptr: Nat,
    base: Nat,
    cells: OptValRadix,
    v: Val,
    s: CoreTrace,
)
    requires base <= ptr
        && ptr.saturating_sub(base) < cells.size()
        && cells.get(ptr.saturating_sub(base)) == Option::Some(OptVal::Some(v))
        && !val_has_tok_bool(v)
    ensures core_step_op::<X>(
        Tagged { op: CoreOp::Load(req_ty), tag },
        Seq::cons(Val::Ptr(ptr), Seq::singleton(Val::Tok(Tok::Cells(base, req_ty, cells)))),
        s,
    ) == Step::Next(
        Seq::cons(v, Seq::singleton(Val::Tok(Tok::Cells(base, req_ty, cells)))),
        s,
    )
    by crush([core_step_op, Seq::singleton]);

/// Stepping `CoreOp::Store(req_ty)` into an uninitialized cell initializes it with `v`.
pub law step_core_store_uninit<X: Exts>(
    req_ty: TyIx,
    tag: SurfTag,
    ptr: Nat,
    base: Nat,
    cells: OptValRadix,
    cells_next: OptValRadix,
    v: Val,
    s: CoreTrace,
)
    requires base <= ptr
        && ptr.saturating_sub(base) < cells.size()
        && cells.get(ptr.saturating_sub(base)) == Option::Some(OptVal::None)
        && cells.upd(ptr.saturating_sub(base), OptVal::Some(v)) == Option::Some(cells_next)
    ensures core_step_op::<X>(
        Tagged { op: CoreOp::Store(req_ty), tag },
        Seq::cons(
            Val::Ptr(ptr),
            Seq::cons(v, Seq::singleton(Val::Tok(Tok::Cells(base, req_ty, cells)))),
        ),
        s,
    ) == Step::Next(Seq::singleton(Val::Tok(Tok::Cells(base, req_ty, cells_next))), s)
    by crush([core_step_op, Seq::singleton]);

/// Stepping `CoreOp::PtrAdd(ty)` performs wrapping 64-bit address addition.
pub law step_core_ptr_add<X: Exts>(ty: TyIx, tag: SurfTag, ptr: Nat, off: Nat, s: CoreTrace)
    ensures core_step_op::<X>(
        Tagged { op: CoreOp::PtrAdd(ty), tag },
        Seq::cons(Val::Ptr(ptr), Seq::singleton(Val::Word(W::W64, off))),
        s,
    ) == Step::Next(Seq::singleton(Val::Ptr((ptr + off) % W::W64.modulus())), s)
    by crush([core_step_op, Seq::singleton]);

/// Stepping `CoreOp::TokOp(TokPrim::Join)` pairs two tokens into `Tok::Pair(t1, t2)`.
pub law step_core_tok_join<X: Exts>(tag: SurfTag, t1: Tok, t2: Tok, s: CoreTrace)
    ensures core_step_op::<X>(
        Tagged { op: CoreOp::TokOp(TokPrim::Join), tag },
        Seq::cons(Val::Tok(t1), Seq::singleton(Val::Tok(t2))),
        s,
    ) == Step::Next(Seq::singleton(Val::Tok(Tok::Pair(t1, t2))), s)
    by crush([core_step_op, Seq::singleton]);

/// Stepping `CoreOp::FnRef(fid)` materializes `Val::Fn(fid)`.
pub law step_core_fn_ref<X: Exts>(fid: FunId, tag: SurfTag, s: CoreTrace)
    ensures core_step_op::<X>(Tagged { op: CoreOp::FnRef(fid), tag }, Seq::empty(), s)
        == Step::Next(Seq::singleton(Val::Fn(fid)), s)
    by crush([core_step_op, Seq::singleton]);

/// Stepping `CoreOp::Ext(key)` on token-free arguments and outputs yields `Step::Next(outs, s)`.
pub law step_core_ext<X: Exts>(
    key: OpKey,
    tag: SurfTag,
    args: Seq<Val>,
    outs: Seq<Val>,
    s: CoreTrace,
)
    requires all_vals_no_tok(args)
        && X::eval(key, args) == Option::Some(outs)
        && all_vals_no_tok(outs)
    ensures core_step_op::<X>(Tagged { op: CoreOp::Ext(key), tag }, args, s)
        == Step::Next(outs, s)
    by crush([core_step_op, all_vals_no_tok]);

/// Stepping `CoreD::ext_call` appends one world interaction `(eid, args, Wo::answer(trace, eid, args))` to `trace`.
pub law step_core_ext_call<Wo: Oracle, X: Exts>(eid: ExternId, args: Seq<Val>, trace: CoreTrace)
    ensures CoreD::<Wo, X>::ext_call(eid, args, trace)
        == Step::Next(
            Wo::answer(trace, eid, args),
            trace.push(TraceEvent {
                ext: eid,
                args: Vals::of_seq(args),
                answer: Vals::of_seq(Wo::answer(trace, eid, args)),
            }),
        )
    by crush([CoreD::ext_call, core_ext_call]);
