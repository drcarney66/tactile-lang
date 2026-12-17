//! Userland `#[ext_op(def)]` extension table, content-hash keys, and generic `translate_ext` / `sym_ext` laws (`pcb/corelang/ext.tl`).
//!
//! Ghost-only definitions bound 1-to-1 to `pcb/lean/Blk.lean` (`Pcb.OpKey`, `Pcb.ExtRef`, `Pcb.Exts`)
//! and `pcb/lean/Sim.lean` (`Pcb.ExtRef.beq`, `Pcb.ExtRef.eq_of_beq`).
//!
//! A userland crate declares a target value operation (`clz64`, `ctz64`, `crc32c_u64`) by pairing a
//! total `pub open(pub) ghost fn def` over existing `Val` shapes with `#[ext_op(def)]` on a
//! bodiless exec `fn`; the elaborator lowers calls to `CoreOp::Ext(hash(def))`, and `translate_ext`
//! and `sym_ext` handle any such definition generically so adding an extension changes no existing
//! proof or hash.

use crate::blk::laws::run_insts_cons_op;
use crate::blk::sem::{bind_results, eval_opnds, run_insts};
use crate::blk::syntax::{Block, Fun, Inst, Opnd, Prog};
use crate::corelang::dialect::{CoreD, core_step_op, step_core_ext};
use crate::corelang::ops::{CoreOp, Tagged};
use crate::corelang::tags::SurfTag;
use crate::corelang::tok::{val_has_tok_bool, val_has_tok_word};
use crate::corelang::trace::{CoreTrace, Oracle};
use crate::corelang::types::TyIx;
use crate::corelang::val::{Val, W};
use crate::dialect::{FunId, Step};
use crate::radix::Radix;
use crate::tree::KeyOrd;
use lang::ghost_num::Nat;
use lang::option::Option;
use lang::seq::Seq;

/// 64-bit content-hash key of a userland `#[ext_op(def)]` ghost definition (`Pcb.OpKey`).
#[kernel("Pcb.OpKey")]
pub ghost struct OpKey(pub u64);

impl OpKey {
    /// Extracts the underlying 64-bit definition hash.
    pub open(pub) fn raw(self) -> (w: u64)
        ensures w == self.0
    {
        self.0
    }

    /// Strict ordering on `OpKey` digests for `Tree<OpKey, ..>` lookups (`Pcb.OpKey.lt`).
    #[kernel("Pcb.OpKey.lt")]
    pub fn lt(self, other: OpKey) -> bool;

    /// Boolean equality on `OpKey` digests (`Pcb.OpKey.beq`).
    #[kernel("Pcb.OpKey.beq")]
    pub fn beq(self, other: OpKey) -> (eq: bool)
        ensures eq <==> (self == other);

    /// `a.beq(b) == true` implies `a == b` (`Pcb.OpKey.eq_of_beq`).
    #[kernel("Pcb.OpKey.eq_of_beq")]
    pub law eq_of_beq(a: OpKey, b: OpKey)
        requires a.beq(b) == true
        ensures a == b;
}

impl KeyOrd for OpKey {
    #[kernel("Pcb.OpKey.lt")]
    fn lt(a: OpKey, b: OpKey) -> bool;

    #[kernel("Pcb.OpKey.beq")]
    fn eq(a: OpKey, b: OpKey) -> bool;
}

/// Digest reference to a ghost kernel constant (extern answer function, spec helper, or rule side predicate; `Pcb.ExtRef`).
#[kernel("Pcb.ExtRef")]
pub ghost struct ExtRef(pub u64);

impl ExtRef {
    /// Extracts the underlying 64-bit constant digest.
    pub open(pub) fn raw(self) -> (w: u64)
        ensures w == self.0
    {
        self.0
    }

    /// Boolean equality on `ExtRef` digests (`Pcb.ExtRef.beq` in `Sim.lean`).
    #[kernel("Pcb.ExtRef.beq")]
    pub fn beq(self, other: ExtRef) -> (eq: bool)
        ensures eq <==> (self == other);

    /// `a.beq(b) == true` implies `a == b` (`Pcb.ExtRef.eq_of_beq` in `Sim.lean`).
    #[kernel("Pcb.ExtRef.eq_of_beq")]
    pub law eq_of_beq(a: ExtRef, b: ExtRef)
        requires a.beq(b) == true
        ensures a == b;
}

/// Extension table mapping each `OpKey` to its total ghost definition over `Val` shapes (`Pcb.Exts`).
#[kernel("Pcb.Exts")]
pub ghost trait Exts {
    /// Evaluates extension operation `key` on `args` (`None` if `key` is unregistered or arity/shapes mismatch).
    fn eval(key: OpKey, args: Seq<Val>) -> Option<Seq<Val>>;
}

/// Empty extension table rejecting every `OpKey` (for pure Core programs with zero `#[ext_op]` calls).
pub ghost struct EmptyExts;

impl Exts for EmptyExts {
    open(pub) fn eval(key: OpKey, args: Seq<Val>) -> Option<Seq<Val>> {
        let _ = (key, args);
        Option::None
    }
}

/// Structural check verifying that no value in `vs` carries a linear `Val::Tok`.
pub open(pub) ghost fn all_vals_no_tok(vs: Seq<Val>) -> bool
    decreases vs.len()
{
    if vs.len() == 0 {
        true
    } else {
        !val_has_tok_bool(vs.index_at(0)) && all_vals_no_tok(vs.subrange(1, vs.len()))
    }
}

/// Encodes masked `Nat` scalar inputs as `Val::Word(w, n % w.modulus())` arguments (`SymEnv.ofExts` in `Sim.lean`).
pub open(pub) ghost fn encode_ext_words(w: W, ns: Seq<Nat>) -> (vs: Seq<Val>)
    ensures vs.len() == ns.len() && all_vals_no_tok(vs)
    decreases ns.len()
{
    if ns.len() == 0 {
        Seq::empty()
    } else {
        Seq::cons(
            Val::Word(w, ns.index_at(0) % w.modulus()),
            encode_ext_words(w, ns.subrange(1, ns.len())),
        )
    }
}

/// Symbolic scalar reading of `SymOp::Ext(key)` over `Exts` (`SymEnv.ofExts` + `symEvalOp` in `Sim.lean`).
pub open(pub) ghost fn sym_eval_ext<X: Exts>(w_in: W, key: OpKey, ns: Seq<Nat>) -> Option<Nat> {
    let vs = encode_ext_words(w_in, ns);
    match X::eval(key, vs) {
        Option::Some(outs) => {
            if outs.len() == 1 {
                match outs.index_at(0) {
                    Val::Word(w_out, out) => Option::Some(out % w_out.modulus()),
                    Val::Bool(b) => Option::Some(if b { 1 } else { 0 }),
                    _ => Option::None,
                }
            } else {
                Option::None
            }
        }
        Option::None => Option::None,
    }
}

/// Operational stepping of `CoreOp::Ext(key)` under any userland definition `def_fn` registered at `key`.
pub law step_ext_def<X: Exts>(
    key: OpKey,
    tag: SurfTag,
    def_fn: ghost fn(Seq<Val>) -> Seq<Val>,
    args: Seq<Val>,
    s: CoreTrace,
)
    requires all_vals_no_tok(args)
        && X::eval(key, args) == Option::Some(def_fn(args))
        && all_vals_no_tok(def_fn(args))
    ensures core_step_op::<X>(Tagged { op: CoreOp::Ext(key), tag }, args, s)
        == Step::Next(def_fn(args), s)
    by crush([step_core_ext]);

/// **`translate_ext`:**
/// Generic per-construct Core instruction translation law for `CoreOp::Ext(key)`, parameterized over
/// any total ghost definition `def_fn: ghost fn(Seq<Val>) -> Seq<Val>` bound at `key` in `X`.
pub law translate_ext<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    n: Nat,
    f: FunId,
    fd: Fun<CoreD<Wo, X>>,
    b: Nat,
    blk: Block<CoreD<Wo, X>>,
    at_idx: Nat,
    num_params: Nat,
    num_res: Nat,
    env_tier: Nat,
    env: Radix<Val>,
    key: OpKey,
    tag: SurfTag,
    def_fn: ghost fn(Seq<Val>) -> Seq<Val>,
    arg_opnds: Seq<Opnd<CoreD<Wo, X>>>,
    arg_vals: Seq<Val>,
    res_tys: Seq<TyIx>,
    rest: Seq<(Inst<CoreD<Wo, X>>, Seq<TyIx>)>,
    s: CoreTrace,
)
    requires eval_opnds(num_params, num_res, env, arg_opnds) == Option::Some(arg_vals)
        && all_vals_no_tok(arg_vals)
        && X::eval(key, arg_vals) == Option::Some(def_fn(arg_vals))
        && all_vals_no_tok(def_fn(arg_vals))
        && def_fn(arg_vals).len() == res_tys.len()
    ensures run_insts(
        p,
        n + 1,
        f,
        fd,
        b,
        blk,
        at_idx,
        num_params,
        num_res,
        env_tier,
        env,
        Seq::cons((Inst::Op(Tagged { op: CoreOp::Ext(key), tag }, arg_opnds), res_tys), rest),
        s,
    ) == run_insts(
        p,
        n + 1,
        f,
        fd,
        b,
        blk,
        at_idx + 1,
        num_params,
        num_res + def_fn(arg_vals).len(),
        env_tier,
        bind_results(env_tier, num_params + num_res, def_fn(arg_vals), env),
        rest,
        s,
    )
    by crush([run_insts_cons_op, step_ext_def, CoreD::op]);

/// **`sym_ext`:**
/// Generic symbolic-evaluation correspondence law for `CoreOp::Ext(key)` and `SymOp::Ext(key)`:
/// for any word-returning userland ghost definition `def_fn`, `CoreD::op` and `sym_eval_ext` agree
/// on the masked `Nat` output word while leaving every existing proof and hash unchanged.
pub law sym_ext<X: Exts>(
    w_in: W,
    w_out: W,
    key: OpKey,
    tag: SurfTag,
    def_fn: ghost fn(Seq<Val>) -> Nat,
    ns: Seq<Nat>,
    s: CoreTrace,
)
    requires X::eval(key, encode_ext_words(w_in, ns))
        == Option::Some(Seq::singleton(Val::Word(w_out, def_fn(encode_ext_words(w_in, ns)) % w_out.modulus())))
    ensures core_step_op::<X>(
            Tagged { op: CoreOp::Ext(key), tag },
            encode_ext_words(w_in, ns),
            s,
        ) == Step::Next(
            Seq::singleton(Val::Word(w_out, def_fn(encode_ext_words(w_in, ns)) % w_out.modulus())),
            s,
        )
        && sym_eval_ext::<X>(w_in, key, ns)
            == Option::Some((def_fn(encode_ext_words(w_in, ns)) % w_out.modulus()) as Nat)
    by crush([sym_eval_ext, encode_ext_words, step_core_ext, all_vals_no_tok, Seq::singleton, val_has_tok_word]);
