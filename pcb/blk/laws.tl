//! Fuel monotonicity, determinism, and per-instruction / per-terminator unfolding laws (`pcb/blk/laws.tl`).
//!
//! Ghost-only metatheory laws bound 1-to-1 to machine-checked theorems in `pcb/lean/Run.lean`
//! (`Pcb.run_mono`, `Pcb.run_det`, `Pcb.run_fun_*`, `Pcb.run_block_*`, `Pcb.run_insts_*`).

use crate::blk::sem::{
    Out, RunTag, bind_results, count_block_res, eval_opnd, eval_opnds, find_site, run_block,
    run_core, run_fun, run_insts,
};
use crate::blk::syntax::{Block, Callee, Edge, ExternId, Fun, Inst, Opnd, Prog, Pt, Term};
use crate::dialect::{Dialect, FunId, Step, TrapCode};
use crate::radix::{Radix, radix_tier_for};
use crate::tree::Tree;
use lang::ghost_num::Nat;
use lang::option::Option;
use lang::seq::Seq;

/// `run_core` at fuel `0` always returns `Option::None` (`Pcb.runCore_zero`).
#[kernel("Pcb.runCore_zero")]
pub law run_core_zero<D: Dialect>(p: &Prog<D>, tag: RunTag<D>)
    ensures run_core(p, 0, tag) == Option::None;

/// `run_fun` at fuel `0` always returns `Option::None` (`Pcb.run_fun_zero`).
#[kernel("Pcb.run_fun_zero")]
pub law run_fun_zero<D: Dialect>(p: &Prog<D>, f: FunId, args: Seq<D::Val>, s: D::St)
    ensures run_fun(p, 0, f, args, s) == Option::None;

/// `run_block` at fuel `0` always returns `Option::None` (`Pcb.run_block_zero`).
#[kernel("Pcb.run_block_zero")]
pub law run_block_zero<D: Dialect>(p: &Prog<D>, f: FunId, b: Nat, ps: Seq<D::Val>, s: D::St)
    ensures run_block(p, 0, f, b, ps, s) == Option::None;

/// `run_insts` at fuel `0` always returns `Option::None` (`Pcb.run_insts_zero`).
#[kernel("Pcb.run_insts_zero")]
pub law run_insts_zero<D: Dialect>(
    p: &Prog<D>,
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
)
    ensures run_insts(p, 0, f, fd, b, blk, at_idx, num_params, num_res, env_tier, env, rem, s)
        == Option::None;

/// Unfolding of `run_fun` at successor fuel `n + 1` into entry block `fd.entry` (`Pcb.run_fun_succ`).
#[kernel("Pcb.run_fun_succ")]
pub law run_fun_succ<D: Dialect>(
    p: &Prog<D>,
    n: Nat,
    f: FunId,
    args: Seq<D::Val>,
    s: D::St,
)
    ensures run_fun(p, n + 1, f, args, s)
        == (match p.funs.get(f) {
            Option::None => Option::Some(Out::Stuck),
            Option::Some(fd) => {
                if Nat::beq(args.len(), fd.arity) {
                    run_block(p, n + 1, f, fd.entry, args, s)
                } else {
                    Option::Some(Out::Stuck)
                }
            }
        });

/// Unfolding of `run_block` at successor fuel `n + 1`, building the block's initial `Radix` environment (`Pcb.run_block_succ`).
#[kernel("Pcb.run_block_succ")]
pub law run_block_succ<D: Dialect>(
    p: &Prog<D>,
    n: Nat,
    f: FunId,
    b: Nat,
    ps: Seq<D::Val>,
    s: D::St,
)
    ensures run_block(p, n + 1, f, b, ps, s)
        == (match p.funs.get(f) {
            Option::None => Option::Some(Out::Stuck),
            Option::Some(fd) => match fd.blocks.get_nat(b) {
                Option::None => Option::Some(Out::Stuck),
                Option::Some(blk) => {
                    if Nat::beq(ps.len(), blk.params.len()) {
                        let d = radix_tier_for(ps.len() + count_block_res(blk.body));
                        run_insts(
                            p,
                            n + 1,
                            f,
                            fd,
                            b,
                            blk,
                            0,
                            ps.len(),
                            0,
                            d,
                            Radix::of_seq_at_tier(d, ps),
                            blk.body,
                            s,
                        )
                    } else {
                        Option::Some(Out::Stuck)
                    }
                }
            },
        });

/// Terminator unfolding for `Term::Jump(edge)`, consuming 1 unit of fuel (`Pcb.run_insts_nil_jump`).
#[kernel("Pcb.run_insts_nil_jump")]
pub law run_insts_nil_jump<D: Dialect>(
    p: &Prog<D>,
    n: Nat,
    f: FunId,
    fd: Fun<D>,
    b: Nat,
    params: Seq<D::Ty>,
    body: Seq<(Inst<D>, Seq<D::Ty>)>,
    edge: Edge<D>,
    at_idx: Nat,
    num_params: Nat,
    num_res: Nat,
    env_tier: Nat,
    env: Radix<D::Val>,
    s: D::St,
)
    ensures run_insts(
        p,
        n + 1,
        f,
        fd,
        b,
        Block { params, body, term: Term::Jump(edge) },
        at_idx,
        num_params,
        num_res,
        env_tier,
        env,
        Seq::empty(),
        s,
    ) == (match eval_opnds(num_params, num_res, env, edge.args) {
        Option::None => Option::Some(Out::Stuck),
        Option::Some(edge_vals) => run_block(p, n, f, edge.to, edge_vals, s),
    });

/// Terminator unfolding for `Term::Branch(cond, t_edge, f_edge)` (`Pcb.run_insts_nil_branch`).
#[kernel("Pcb.run_insts_nil_branch")]
pub law run_insts_nil_branch<D: Dialect>(
    p: &Prog<D>,
    n: Nat,
    f: FunId,
    fd: Fun<D>,
    b: Nat,
    params: Seq<D::Ty>,
    body: Seq<(Inst<D>, Seq<D::Ty>)>,
    cond: Opnd<D>,
    t_edge: Edge<D>,
    f_edge: Edge<D>,
    at_idx: Nat,
    num_params: Nat,
    num_res: Nat,
    env_tier: Nat,
    env: Radix<D::Val>,
    s: D::St,
)
    ensures run_insts(
        p,
        n + 1,
        f,
        fd,
        b,
        Block { params, body, term: Term::Branch(cond, t_edge, f_edge) },
        at_idx,
        num_params,
        num_res,
        env_tier,
        env,
        Seq::empty(),
        s,
    ) == (match eval_opnd(num_params, num_res, env, cond) {
        Option::None => Option::Some(Out::Stuck),
        Option::Some(cv) => match D::test(cv) {
            Option::Some(true) => match eval_opnds(num_params, num_res, env, t_edge.args) {
                Option::None => Option::Some(Out::Stuck),
                Option::Some(edge_vals) => run_block(p, n, f, t_edge.to, edge_vals, s),
            },
            Option::Some(false) => match eval_opnds(num_params, num_res, env, f_edge.args) {
                Option::None => Option::Some(Out::Stuck),
                Option::Some(edge_vals) => run_block(p, n, f, f_edge.to, edge_vals, s),
            },
            Option::None => Option::Some(Out::Stuck),
        },
    });

/// Terminator unfolding for `Term::Switch(scrut, cases_tree, dflt)` (`Pcb.run_insts_nil_switch`).
#[kernel("Pcb.run_insts_nil_switch")]
pub law run_insts_nil_switch<D: Dialect>(
    p: &Prog<D>,
    n: Nat,
    f: FunId,
    fd: Fun<D>,
    b: Nat,
    params: Seq<D::Ty>,
    body: Seq<(Inst<D>, Seq<D::Ty>)>,
    scrut: Opnd<D>,
    cases_tree: Tree<Nat, Edge<D>>,
    dflt: Edge<D>,
    at_idx: Nat,
    num_params: Nat,
    num_res: Nat,
    env_tier: Nat,
    env: Radix<D::Val>,
    s: D::St,
)
    ensures run_insts(
        p,
        n + 1,
        f,
        fd,
        b,
        Block { params, body, term: Term::Switch(scrut, cases_tree, dflt) },
        at_idx,
        num_params,
        num_res,
        env_tier,
        env,
        Seq::empty(),
        s,
    ) == (match eval_opnd(num_params, num_res, env, scrut) {
        Option::None => Option::Some(Out::Stuck),
        Option::Some(sv) => match D::key(sv) {
            Option::None => Option::Some(Out::Stuck),
            Option::Some(k) => {
                let edge = match cases_tree.get_nat(k) {
                    Option::Some(e) => e,
                    Option::None => dflt,
                };
                match eval_opnds(num_params, num_res, env, edge.args) {
                    Option::None => Option::Some(Out::Stuck),
                    Option::Some(edge_vals) => run_block(p, n, f, edge.to, edge_vals, s),
                }
            }
        },
    });

/// Terminator unfolding for direct `Term::TailCall(Callee::Direct(fid), arg_opnds)` (`Pcb.run_insts_nil_tailcall_direct`).
#[kernel("Pcb.run_insts_nil_tailcall_direct")]
pub law run_insts_nil_tailcall_direct<D: Dialect>(
    p: &Prog<D>,
    n: Nat,
    f: FunId,
    fd: Fun<D>,
    b: Nat,
    params: Seq<D::Ty>,
    body: Seq<(Inst<D>, Seq<D::Ty>)>,
    fid: FunId,
    arg_opnds: Seq<Opnd<D>>,
    at_idx: Nat,
    num_params: Nat,
    num_res: Nat,
    env_tier: Nat,
    env: Radix<D::Val>,
    s: D::St,
)
    ensures run_insts(
        p,
        n + 1,
        f,
        fd,
        b,
        Block { params, body, term: Term::TailCall(Callee::Direct(fid), arg_opnds) },
        at_idx,
        num_params,
        num_res,
        env_tier,
        env,
        Seq::empty(),
        s,
    ) == (match eval_opnds(num_params, num_res, env, arg_opnds) {
        Option::None => Option::Some(Out::Stuck),
        Option::Some(call_args) => run_fun(p, n, fid, call_args, s),
    });

/// Terminator unfolding for extern `Term::TailCall(Callee::Extern(eid), arg_opnds)` (`Pcb.run_insts_nil_tailcall_extern`).
#[kernel("Pcb.run_insts_nil_tailcall_extern")]
pub law run_insts_nil_tailcall_extern<D: Dialect>(
    p: &Prog<D>,
    n: Nat,
    f: FunId,
    fd: Fun<D>,
    b: Nat,
    params: Seq<D::Ty>,
    body: Seq<(Inst<D>, Seq<D::Ty>)>,
    eid: ExternId,
    arg_opnds: Seq<Opnd<D>>,
    at_idx: Nat,
    num_params: Nat,
    num_res: Nat,
    env_tier: Nat,
    env: Radix<D::Val>,
    s: D::St,
)
    ensures run_insts(
        p,
        n + 1,
        f,
        fd,
        b,
        Block { params, body, term: Term::TailCall(Callee::Extern(eid), arg_opnds) },
        at_idx,
        num_params,
        num_res,
        env_tier,
        env,
        Seq::empty(),
        s,
    ) == (match eval_opnds(num_params, num_res, env, arg_opnds) {
        Option::None => Option::Some(Out::Stuck),
        Option::Some(call_args) => match p.externs.get(eid) {
            Option::None => Option::Some(Out::Stuck),
            Option::Some(sig) => {
                if !Nat::beq(call_args.len(), sig.arity) {
                    Option::Some(Out::Stuck)
                } else {
                    match D::ext_call(eid, call_args, s) {
                        Step::Next(res_vals, s_next) => Option::Some(Out::Ret(res_vals, s_next)),
                        Step::Trap(kind) => match find_site(fd.sites, Pt { blk: b, at: at_idx }) {
                            Option::Some(site_id) => {
                                Option::Some(Out::Trapped(TrapCode { kind, fun: f, site: site_id }))
                            }
                            Option::None => Option::Some(Out::Stuck),
                        },
                        Step::Exhausted => Option::Some(Out::Exhausted),
                        Step::Stuck => Option::Some(Out::Stuck),
                    }
                }
            }
        },
    });

/// Terminator unfolding for `Term::Return(ret_opnds)` (`Pcb.run_insts_nil_return`).
#[kernel("Pcb.run_insts_nil_return")]
pub law run_insts_nil_return<D: Dialect>(
    p: &Prog<D>,
    n: Nat,
    f: FunId,
    fd: Fun<D>,
    b: Nat,
    params: Seq<D::Ty>,
    body: Seq<(Inst<D>, Seq<D::Ty>)>,
    ret_opnds: Seq<Opnd<D>>,
    at_idx: Nat,
    num_params: Nat,
    num_res: Nat,
    env_tier: Nat,
    env: Radix<D::Val>,
    s: D::St,
)
    ensures run_insts(
        p,
        n + 1,
        f,
        fd,
        b,
        Block { params, body, term: Term::Return(ret_opnds) },
        at_idx,
        num_params,
        num_res,
        env_tier,
        env,
        Seq::empty(),
        s,
    ) == (match eval_opnds(num_params, num_res, env, ret_opnds) {
        Option::None => Option::Some(Out::Stuck),
        Option::Some(ret_vals) => Option::Some(Out::Ret(ret_vals, s)),
    });

/// Terminator unfolding for explicit `Term::Trap(code)` (`Pcb.run_insts_nil_trap`).
#[kernel("Pcb.run_insts_nil_trap")]
pub law run_insts_nil_trap<D: Dialect>(
    p: &Prog<D>,
    n: Nat,
    f: FunId,
    fd: Fun<D>,
    b: Nat,
    params: Seq<D::Ty>,
    body: Seq<(Inst<D>, Seq<D::Ty>)>,
    code: TrapCode,
    at_idx: Nat,
    num_params: Nat,
    num_res: Nat,
    env_tier: Nat,
    env: Radix<D::Val>,
    s: D::St,
)
    ensures run_insts(
        p,
        n + 1,
        f,
        fd,
        b,
        Block { params, body, term: Term::Trap(code) },
        at_idx,
        num_params,
        num_res,
        env_tier,
        env,
        Seq::empty(),
        s,
    ) == Option::Some(Out::Trapped(code));

/// Instruction unfolding for straight-line `Inst::Op(o, arg_opnds)` (`Pcb.run_insts_cons_op`).
#[kernel("Pcb.run_insts_cons_op")]
pub law run_insts_cons_op<D: Dialect>(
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
    o: D::Op,
    arg_opnds: Seq<Opnd<D>>,
    res_tys: Seq<D::Ty>,
    rest: Seq<(Inst<D>, Seq<D::Ty>)>,
    s: D::St,
)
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
        Seq::cons((Inst::Op(o, arg_opnds), res_tys), rest),
        s,
    ) == (match eval_opnds(num_params, num_res, env, arg_opnds) {
        Option::None => Option::Some(Out::Stuck),
        Option::Some(arg_vals) => match D::op(o, arg_vals, s) {
            Step::Next(res_vals, s_next) => {
                if !Nat::beq(res_vals.len(), res_tys.len()) {
                    Option::Some(Out::Stuck)
                } else {
                    let env_next = bind_results(env_tier, num_params + num_res, res_vals, env);
                    run_insts(
                        p,
                        n + 1,
                        f,
                        fd,
                        b,
                        blk,
                        at_idx + 1,
                        num_params,
                        num_res + res_vals.len(),
                        env_tier,
                        env_next,
                        rest,
                        s_next,
                    )
                }
            }
            Step::Trap(kind) => match find_site(fd.sites, Pt { blk: b, at: at_idx }) {
                Option::Some(site_id) => {
                    Option::Some(Out::Trapped(TrapCode { kind, fun: f, site: site_id }))
                }
                Option::None => Option::Some(Out::Stuck),
            },
            Step::Exhausted => Option::Some(Out::Exhausted),
            Step::Stuck => Option::Some(Out::Stuck),
        },
    });

/// Instruction unfolding for direct `Inst::Call(Callee::Direct(fid), arg_opnds)` (`Pcb.run_insts_cons_call_direct`).
#[kernel("Pcb.run_insts_cons_call_direct")]
pub law run_insts_cons_call_direct<D: Dialect>(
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
    fid: FunId,
    arg_opnds: Seq<Opnd<D>>,
    res_tys: Seq<D::Ty>,
    rest: Seq<(Inst<D>, Seq<D::Ty>)>,
    s: D::St,
)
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
        Seq::cons((Inst::Call(Callee::Direct(fid), arg_opnds), res_tys), rest),
        s,
    ) == (match eval_opnds(num_params, num_res, env, arg_opnds) {
        Option::None => Option::Some(Out::Stuck),
        Option::Some(arg_vals) => match run_fun(p, n, fid, arg_vals, s) {
            Option::None => Option::None,
            Option::Some(Out::Ret(res_vals, s_next)) => {
                if !Nat::beq(res_vals.len(), res_tys.len()) {
                    Option::Some(Out::Stuck)
                } else {
                    let env_next = bind_results(env_tier, num_params + num_res, res_vals, env);
                    run_insts(
                        p,
                        n + 1,
                        f,
                        fd,
                        b,
                        blk,
                        at_idx + 1,
                        num_params,
                        num_res + res_vals.len(),
                        env_tier,
                        env_next,
                        rest,
                        s_next,
                    )
                }
            }
            Option::Some(Out::Trapped(code)) => Option::Some(Out::Trapped(code)),
            Option::Some(Out::Exhausted) => Option::Some(Out::Exhausted),
            Option::Some(Out::Stuck) => Option::Some(Out::Stuck),
        },
    });

/// Instruction unfolding for extern `Inst::Call(Callee::Extern(eid), arg_opnds)` (`Pcb.run_insts_cons_call_extern`).
#[kernel("Pcb.run_insts_cons_call_extern")]
pub law run_insts_cons_call_extern<D: Dialect>(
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
    eid: ExternId,
    arg_opnds: Seq<Opnd<D>>,
    res_tys: Seq<D::Ty>,
    rest: Seq<(Inst<D>, Seq<D::Ty>)>,
    s: D::St,
)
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
        Seq::cons((Inst::Call(Callee::Extern(eid), arg_opnds), res_tys), rest),
        s,
    ) == (match eval_opnds(num_params, num_res, env, arg_opnds) {
        Option::None => Option::Some(Out::Stuck),
        Option::Some(arg_vals) => match p.externs.get(eid) {
            Option::None => Option::Some(Out::Stuck),
            Option::Some(sig) => {
                if !Nat::beq(arg_vals.len(), sig.arity) {
                    Option::Some(Out::Stuck)
                } else {
                    match D::ext_call(eid, arg_vals, s) {
                        Step::Next(res_vals, s_next) => {
                            if !Nat::beq(res_vals.len(), res_tys.len()) {
                                Option::Some(Out::Stuck)
                            } else {
                                let env_next =
                                    bind_results(env_tier, num_params + num_res, res_vals, env);
                                run_insts(
                                    p,
                                    n + 1,
                                    f,
                                    fd,
                                    b,
                                    blk,
                                    at_idx + 1,
                                    num_params,
                                    num_res + res_vals.len(),
                                    env_tier,
                                    env_next,
                                    rest,
                                    s_next,
                                )
                            }
                        }
                        Step::Trap(kind) => match find_site(fd.sites, Pt { blk: b, at: at_idx }) {
                            Option::Some(site_id) => {
                                Option::Some(Out::Trapped(TrapCode { kind, fun: f, site: site_id }))
                            }
                            Option::None => Option::Some(Out::Stuck),
                        },
                        Step::Exhausted => Option::Some(Out::Exhausted),
                        Step::Stuck => Option::Some(Out::Stuck),
                    }
                }
            }
        },
    });

/// Instruction unfolding for indirect `Inst::CallInd(fn_opnd, arg_opnds)` (`Pcb.run_insts_cons_call_ind`).
#[kernel("Pcb.run_insts_cons_call_ind")]
pub law run_insts_cons_call_ind<D: Dialect>(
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
    fn_opnd: Opnd<D>,
    arg_opnds: Seq<Opnd<D>>,
    res_tys: Seq<D::Ty>,
    rest: Seq<(Inst<D>, Seq<D::Ty>)>,
    s: D::St,
)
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
        Seq::cons((Inst::CallInd(fn_opnd, arg_opnds), res_tys), rest),
        s,
    ) == (match (eval_opnd(num_params, num_res, env, fn_opnd), eval_opnds(num_params, num_res, env, arg_opnds)) {
        (Option::Some(fn_val), Option::Some(arg_vals)) => match D::fn_target(fn_val) {
            Option::None => Option::Some(Out::Stuck),
            Option::Some(fid) => match run_fun(p, n, fid, arg_vals, s) {
                Option::None => Option::None,
                Option::Some(Out::Ret(res_vals, s_next)) => {
                    if !Nat::beq(res_vals.len(), res_tys.len()) {
                        Option::Some(Out::Stuck)
                    } else {
                        let env_next = bind_results(env_tier, num_params + num_res, res_vals, env);
                        run_insts(
                            p,
                            n + 1,
                            f,
                            fd,
                            b,
                            blk,
                            at_idx + 1,
                            num_params,
                            num_res + res_vals.len(),
                            env_tier,
                            env_next,
                            rest,
                            s_next,
                        )
                    }
                }
                Option::Some(Out::Trapped(code)) => Option::Some(Out::Trapped(code)),
                Option::Some(Out::Exhausted) => Option::Some(Out::Exhausted),
                Option::Some(Out::Stuck) => Option::Some(Out::Stuck),
            },
        },
        _ => Option::Some(Out::Stuck),
    });

/// **Fuel Monotonicity (`run_mono`):**
/// Supplying additional fuel `m >= n` never alters a finished outcome `Option::Some(out)` (`Pcb.run_mono`).
#[kernel("Pcb.run_mono")]
pub law run_mono<D: Dialect>(
    p: &Prog<D>,
    n: Nat,
    m: Nat,
    f: FunId,
    args: Seq<D::Val>,
    s: D::St,
    out: Out<D>,
)
    requires n <= m && run_fun(p, n, f, args, s) == Option::Some(out)
    ensures run_fun(p, m, f, args, s) == Option::Some(out);

/// Fuel monotonicity for `run_block` (`Pcb.run_block_mono`).
#[kernel("Pcb.run_block_mono")]
pub law run_block_mono<D: Dialect>(
    p: &Prog<D>,
    n: Nat,
    m: Nat,
    f: FunId,
    b: Nat,
    ps: Seq<D::Val>,
    s: D::St,
    out: Out<D>,
)
    requires n <= m && run_block(p, n, f, b, ps, s) == Option::Some(out)
    ensures run_block(p, m, f, b, ps, s) == Option::Some(out);

/// Fuel monotonicity for `run_insts` (`Pcb.run_insts_mono`).
#[kernel("Pcb.run_insts_mono")]
pub law run_insts_mono<D: Dialect>(
    p: &Prog<D>,
    n: Nat,
    m: Nat,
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
    out: Out<D>,
)
    requires n <= m
        && run_insts(p, n, f, fd, b, blk, at_idx, num_params, num_res, env_tier, env, rem, s)
            == Option::Some(out)
    ensures run_insts(p, m, f, fd, b, blk, at_idx, num_params, num_res, env_tier, env, rem, s)
        == Option::Some(out);

/// **Run Determinism (`run_det`):**
/// Any two terminating runs of `(p, f, args, s)` across arbitrary fuel bounds `n1`, `n2` produce identical outcomes (`Pcb.run_det`).
#[kernel("Pcb.run_det")]
pub law run_det<D: Dialect>(
    p: &Prog<D>,
    n1: Nat,
    n2: Nat,
    f: FunId,
    args: Seq<D::Val>,
    s: D::St,
    o1: Out<D>,
    o2: Out<D>,
)
    requires run_fun(p, n1, f, args, s) == Option::Some(o1)
        && run_fun(p, n2, f, args, s) == Option::Some(o2)
    ensures o1 == o2;

/// Determinism of `run_block` across arbitrary fuel bounds `n1` and `n2` (`Pcb.run_block_det`).
#[kernel("Pcb.run_block_det")]
pub law run_block_det<D: Dialect>(
    p: &Prog<D>,
    n1: Nat,
    n2: Nat,
    f: FunId,
    b: Nat,
    ps: Seq<D::Val>,
    s: D::St,
    o1: Out<D>,
    o2: Out<D>,
)
    requires run_block(p, n1, f, b, ps, s) == Option::Some(o1)
        && run_block(p, n2, f, b, ps, s) == Option::Some(o2)
    ensures o1 == o2;

/// Determinism of `run_insts` across arbitrary fuel bounds `n1` and `n2` (`Pcb.run_insts_det`).
#[kernel("Pcb.run_insts_det")]
pub law run_insts_det<D: Dialect>(
    p: &Prog<D>,
    n1: Nat,
    n2: Nat,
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
    o1: Out<D>,
    o2: Out<D>,
)
    requires run_insts(p, n1, f, fd, b, blk, at_idx, num_params, num_res, env_tier, env, rem, s)
            == Option::Some(o1)
        && run_insts(p, n2, f, fd, b, blk, at_idx, num_params, num_res, env_tier, env, rem, s)
            == Option::Some(o2)
    ensures o1 == o2;
