//! Fuel-indexed block calculus evaluator for every `pcb` dialect (`pcb/blk/sem.tl`).
//!
//! Ghost-only operational semantics bound 1-to-1 to `pcb/lean/Run.lean` (`Pcb.Out`,
//! `Pcb.RunTag`, `Pcb.runCore`, `Pcb.run_fun`, `Pcb.run_block`, `Pcb.run_insts`).
//! All three entry points project from one `Nat.rec` recursion over fuel (`run_core`),
//! storing block parameters and sequential instruction outputs in a fixed-height 16-way
//! `Radix<D::Val>` so `Opnd::Res(k)` reads in O(log_16 k) with zero list walks.

use crate::blk::syntax::{Block, Fun, Inst, Opnd, Prog, Pt};
use crate::dialect::{Dialect, FunId, TrapCode};
use crate::radix::Radix;
use crate::tree::Tree;
use lang::ghost_num::Nat;
use lang::option::Option;
use lang::seq::Seq;

/// Terminal outcome of a finished `pcb` execution (`Option::None` from `run_fun` denotes fuel exhaustion, `Pcb.Out`).
#[kernel("Pcb.Out")]
pub ghost enum Out<D: Dialect> {
    /// Clean function return carrying return values and final dialect state.
    Ret(Seq<D::Val>, D::St),
    /// Execution trapped at located site `TrapCode { kind, fun, site }`.
    Trapped(TrapCode),
    /// Physical stack-guard access (`a64.phys` / `x64.phys` only).
    Exhausted,
    /// Undefined / ill-typed configuration (unreachable under `safe_req`).
    Stuck,
}

impl<D: Dialect> Out<D> {
    /// Whether `self` is `Out::Stuck` (`Pcb.Out.isStuck` in `Rel.lean`).
    #[kernel("Pcb.Out.isStuck")]
    pub fn is_stuck(self) -> (b: bool)
        ensures b <==> (self == Out::Stuck);

    /// Whether `self` is a normal return `Out::Ret(..)`.
    pub open(pub) fn is_ret(self) -> (b: bool)
        ensures b <==> (match self { Out::Ret(_, _) => true, _ => false })
    {
        match self {
            Out::Ret(_, _) => true,
            _ => false,
        }
    }

    /// Whether `self` is a located trap `Out::Trapped(..)`.
    pub open(pub) fn is_trapped(self) -> (b: bool)
        ensures b <==> (match self { Out::Trapped(_) => true, _ => false })
    {
        match self {
            Out::Trapped(_) => true,
            _ => false,
        }
    }
}

/// Total number of output value slots produced across a block's straight-line instruction list (`Pcb.countBlockRes`).
#[kernel("Pcb.countBlockRes")]
pub ghost fn count_block_res<D: Dialect>(body: Seq<(Inst<D>, Seq<D::Ty>)>) -> Nat;

/// Evaluates one block-local operand against `env: Radix<D::Val>` (`0..num_params` are parameters,
/// `num_params..num_params + num_res` are instruction outputs in order; `Pcb.evalOpnd`).
#[kernel("Pcb.evalOpnd")]
pub ghost fn eval_opnd<D: Dialect>(
    num_params: Nat,
    num_res: Nat,
    env: Radix<D::Val>,
    opnd: Opnd<D>,
) -> Option<D::Val>;

/// Evaluates a sequence of block-local operands left to right against `env` (`Pcb.evalOpnds`).
#[kernel("Pcb.evalOpnds")]
pub ghost fn eval_opnds<D: Dialect>(
    num_params: Nat,
    num_res: Nat,
    env: Radix<D::Val>,
    opnds: Seq<Opnd<D>>,
) -> Option<Seq<D::Val>>;

/// Binds sequential instruction output values starting at `slot` into `env` at fixed `Radix` height `env_tier` (`Pcb.bindResults`).
#[kernel("Pcb.bindResults")]
pub ghost fn bind_results<D: Dialect>(
    env_tier: Nat,
    slot: Nat,
    vals: Seq<D::Val>,
    env: Radix<D::Val>,
) -> Radix<D::Val>;

/// Resolves program point `pt` to its numbered site ID in `sites` when an operation traps (`Pcb.findSite`).
#[kernel("Pcb.findSite")]
pub ghost fn find_site(sites: Tree<Nat, Pt>, pt: Pt) -> Option<Nat>;

/// Selector tag unifying `run_fun`, `run_block`, and `run_insts` into one `Nat.rec` (`Pcb.RunTag`).
#[kernel("Pcb.RunTag")]
pub ghost enum RunTag<D: Dialect> {
    /// Function entry `(f, args, s)` (`Pcb.RunTag.fun_`).
    Fun(FunId, Seq<D::Val>, D::St),
    /// Block entry `(f, b, ps, s)` (`Pcb.RunTag.block`).
    Block(FunId, Nat, Seq<D::Val>, D::St),
    /// Straight-line instruction suffix `(f, fd, b, blk, at_idx, num_params, num_res, env_tier, env, rem, s)` (`Pcb.RunTag.insts`).
    Insts(
        FunId,
        Fun<D>,
        Nat,
        Block<D>,
        Nat,
        Nat,
        Nat,
        Nat,
        Radix<D::Val>,
        Seq<(Inst<D>, Seq<D::Ty>)>,
        D::St,
    ),
}

/// Single tagged `Nat.rec` fuel evaluator underlying every dialect (`Pcb.runCore`).
#[kernel("Pcb.runCore")]
pub ghost fn run_core<D: Dialect>(p: &Prog<D>, n: Nat, tag: RunTag<D>) -> Option<Out<D>>;

/// Evaluates function `f` in program `p` with fuel `n`, entry arguments `args`, and state `s` (`Pcb.run_fun`).
/// Returns `Option::None` if `n` fuel steps are exhausted before termination.
#[kernel("Pcb.run_fun")]
pub ghost fn run_fun<D: Dialect>(
    p: &Prog<D>,
    n: Nat,
    f: FunId,
    args: Seq<D::Val>,
    s: D::St,
) -> (out: Option<Out<D>>)
    ensures n == 0 ==> out == Option::None;

/// Evaluates block `b` of function `f` in program `p` with fuel `n`, block parameters `ps`, and state `s` (`Pcb.run_block`).
#[kernel("Pcb.run_block")]
pub ghost fn run_block<D: Dialect>(
    p: &Prog<D>,
    n: Nat,
    f: FunId,
    b: Nat,
    ps: Seq<D::Val>,
    s: D::St,
) -> (out: Option<Out<D>>)
    ensures n == 0 ==> out == Option::None;

/// Evaluates remaining straight-line instructions `rem` (followed by `blk.term`) of block `b` in function `f`
/// at fuel `n` against `Radix` slot environment `env` (`Pcb.run_insts`).
#[kernel("Pcb.run_insts")]
pub ghost fn run_insts<D: Dialect>(
    p: &Prog<D>,
    n: Nat,
    f: FunId,
    fd: Fun<D>,
    b: Nat,
    blk: Block<D>,
    at_idx: Nat,
    num_params: Nat,
    num_res: Nat,
    env_tier: Nat,
    env: Radix<D::Val>,
    rem: Seq<(Inst<D>, Seq<D::Ty>)>,
    s: D::St,
) -> (out: Option<Out<D>>)
    ensures n == 0 ==> out == Option::None;
