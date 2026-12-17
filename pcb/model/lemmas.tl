//! Per-construct `translate_*` model-translation lemmas and Core₀ model links `core_eq` / `core_eq_safe` (`pcb/model/lemmas.tl`).
//!
//! Ghost-only definitions and laws bound 1-to-1 to `pcb/lean/Model.lean` (`Pcb.TagLinksFwdAt`,
//! `Pcb.TagLinksBwdAt`, `Pcb.TagLinks`, `Pcb.translate_*`, `Pcb.core_eq_safe_model`,
//! `Pcb.core_eq_model`, `Pcb.core_eq_safe`, `Pcb.core_eq`, `Pcb.core_eq.to_safe`).
//!
//! Every Core₀ function's link theorem `f.core_eq` is assembled linearly from these per-construct
//! lemmas.

use crate::blk::sem::{RunTag, bind_results, count_block_res, eval_opnd, eval_opnds, find_site};
use crate::blk::syntax::{Block, Callee, Edge, ExternId, ExternSig, Fun, Inst, Opnd, Prog, Pt, Term};
use crate::corelang::dialect::{CoreD, core_step_op, eval_cmp, eval_wrap_bin};
use crate::corelang::ext::{Exts, OpKey};
use crate::corelang::ops::{CoreOp, Tagged};
use crate::corelang::tags::{PrimKey, SurfTag};
use crate::corelang::tok::val_has_tok_bool;
use crate::corelang::trace::{CoreTrace, Oracle, TraceEvent};
use crate::corelang::types::TyIx;
use crate::corelang::val::{Bin, CmpRel, Sg, Val, Vals, W};
use crate::dialect::{Dialect, FunId, Step, TrapCode, TrapKind};
use crate::model::outcome::{CoreModelComp, CoreModelRes, Outcome, fuel_mono, model_delay, model_seq};
use crate::radix::{Radix, radix_tier_for};
use crate::refine::prog_req;
use crate::tree::Tree;
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;

// ============================================================================
// 1. Bidirectional Core₀ <-> Model Link (`TagLinks`)
// ============================================================================

/// Forward half of `TagLinks` at Core fuel `n`: non-stuck, non-exhausted, sub-calls requirement-safe,
/// and every finished Core₀ outcome matches model `m` at some model fuel `k` (`Pcb.TagLinksFwdAt`).
#[kernel("Pcb.TagLinksFwdAt")]
pub ghost fn tag_links_fwd_at<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    n: Nat,
    tag: RunTag<CoreD<Wo, X>>,
    m: CoreModelComp,
) -> Prop;

/// Backward half of `TagLinks` at model fuel `k`: every finished model outcome `m(k)` is produced
/// by Core₀ at some Core fuel `n` (`Pcb.TagLinksBwdAt`).
#[kernel("Pcb.TagLinksBwdAt")]
pub ghost fn tag_links_bwd_at<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    k: Nat,
    tag: RunTag<CoreD<Wo, X>>,
    m: CoreModelComp,
) -> Prop;

/// Complete bidirectional link between Core₀ execution configuration `tag` and model computation `m`
/// (`Pcb.TagLinks`): `fuel_mono(m)`, all-fuel `tag_links_fwd_at`, and all-fuel `tag_links_bwd_at`.
#[kernel("Pcb.TagLinks")]
pub ghost fn tag_links<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    tag: RunTag<CoreD<Wo, X>>,
    m: CoreModelComp,
) -> Prop;

/// `tag_links_fwd_at` holds vacuously at fuel `0` (`Pcb.TagLinksFwdAt.zero`).
#[kernel("Pcb.TagLinksFwdAt.zero")]
pub law tag_links_fwd_at_zero<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    tag: RunTag<CoreD<Wo, X>>,
    m: CoreModelComp,
)
    ensures tag_links_fwd_at(p, 0, tag, m);

// ============================================================================
// 2. Per-Construct `translate_*` Terminator Lemmas
// ============================================================================

/// `translate_return`: links `Term::Return(ret_opnds)` to `Outcome::Ok((ret_vals, s))` (`Pcb.translate_return`).
#[kernel("Pcb.translate_return")]
pub law translate_return<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    fd: Fun<CoreD<Wo, X>>,
    b: Nat,
    params: Seq<TyIx>,
    body: Seq<(Inst<CoreD<Wo, X>>, Seq<TyIx>)>,
    ret_opnds: Seq<Opnd<CoreD<Wo, X>>>,
    at_idx: Nat,
    np: Nat,
    nr: Nat,
    env_tier: Nat,
    env: Radix<Val>,
    s: CoreTrace,
    ret_vals: Seq<Val>,
)
    requires eval_opnds(np, nr, env, ret_opnds) == Option::Some(ret_vals)
    ensures tag_links(
        p,
        RunTag::Insts(
            f,
            fd,
            b,
            Block { params, body, term: Term::Return(ret_opnds) },
            at_idx,
            np,
            nr,
            env_tier,
            env,
            Seq::empty(),
            s,
        ),
        |_k: Nat| -> Option<CoreModelRes> { Option::Some(Outcome::Ok((ret_vals, s))) },
    );

/// `translate_trap`: links explicit `Term::Trap(code)` in a `trap` model to `Outcome::Trap(code)` (`Pcb.translate_trap`).
#[kernel("Pcb.translate_trap")]
pub law translate_trap<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    fd: Fun<CoreD<Wo, X>>,
    b: Nat,
    params: Seq<TyIx>,
    body: Seq<(Inst<CoreD<Wo, X>>, Seq<TyIx>)>,
    code: TrapCode,
    at_idx: Nat,
    np: Nat,
    nr: Nat,
    env_tier: Nat,
    env: Radix<Val>,
    s: CoreTrace,
)
    ensures tag_links(
        p,
        RunTag::Insts(
            f,
            fd,
            b,
            Block { params, body, term: Term::Trap(code) },
            at_idx,
            np,
            nr,
            env_tier,
            env,
            Seq::empty(),
            s,
        ),
        |_k: Nat| -> Option<CoreModelRes> { Option::Some(Outcome::Trap(code)) },
    );

/// `translate_unreachable`: in a non-`trap` function, an `unreachable()` site carries obligation `false`
/// in `obs.safe`, linking vacuously to any model computation `m` (`Pcb.translate_unreachable`).
#[kernel("Pcb.translate_unreachable")]
pub law translate_unreachable<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    tag: RunTag<CoreD<Wo, X>>,
    m: CoreModelComp,
)
    requires false
    ensures tag_links(p, tag, m);

/// `translate_jump`: links unconditional `Term::Jump(edge)` to its target block's model `m` (`Pcb.translate_jump`).
#[kernel("Pcb.translate_jump")]
pub law translate_jump<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    fd: Fun<CoreD<Wo, X>>,
    b: Nat,
    params: Seq<TyIx>,
    body: Seq<(Inst<CoreD<Wo, X>>, Seq<TyIx>)>,
    edge: Edge<CoreD<Wo, X>>,
    at_idx: Nat,
    np: Nat,
    nr: Nat,
    env_tier: Nat,
    env: Radix<Val>,
    s: CoreTrace,
    edge_vals: Seq<Val>,
    m: CoreModelComp,
)
    requires eval_opnds(np, nr, env, edge.args) == Option::Some(edge_vals)
        && tag_links(p, RunTag::Block(f, edge.to, edge_vals, s), m)
    ensures tag_links(
        p,
        RunTag::Insts(
            f,
            fd,
            b,
            Block { params, body, term: Term::Jump(edge) },
            at_idx,
            np,
            nr,
            env_tier,
            env,
            Seq::empty(),
            s,
        ),
        m,
    );

/// `translate_jump_delay`: `Term::Jump(edge)` charging one model fuel tick (`model_delay(m)`) on `div` loop back-edges (`Pcb.translate_jump_delay`).
#[kernel("Pcb.translate_jump_delay")]
pub law translate_jump_delay<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    fd: Fun<CoreD<Wo, X>>,
    b: Nat,
    params: Seq<TyIx>,
    body: Seq<(Inst<CoreD<Wo, X>>, Seq<TyIx>)>,
    edge: Edge<CoreD<Wo, X>>,
    at_idx: Nat,
    np: Nat,
    nr: Nat,
    env_tier: Nat,
    env: Radix<Val>,
    s: CoreTrace,
    edge_vals: Seq<Val>,
    m: CoreModelComp,
)
    requires eval_opnds(np, nr, env, edge.args) == Option::Some(edge_vals)
        && tag_links(p, RunTag::Block(f, edge.to, edge_vals, s), m)
    ensures tag_links(
        p,
        RunTag::Insts(
            f,
            fd,
            b,
            Block { params, body, term: Term::Jump(edge) },
            at_idx,
            np,
            nr,
            env_tier,
            env,
            Seq::empty(),
            s,
        ),
        model_delay(m),
    );

/// `translate_branch`: path-sensitive `Term::Branch`, supplying `c == true` on `t_edge` and `c == false` on `f_edge` (`Pcb.translate_branch`).
#[kernel("Pcb.translate_branch")]
pub law translate_branch<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    fd: Fun<CoreD<Wo, X>>,
    b: Nat,
    params: Seq<TyIx>,
    body: Seq<(Inst<CoreD<Wo, X>>, Seq<TyIx>)>,
    cond: Opnd<CoreD<Wo, X>>,
    t_edge: Edge<CoreD<Wo, X>>,
    f_edge: Edge<CoreD<Wo, X>>,
    at_idx: Nat,
    np: Nat,
    nr: Nat,
    env_tier: Nat,
    env: Radix<Val>,
    s: CoreTrace,
    c: bool,
    m_t: CoreModelComp,
    m_f: CoreModelComp,
)
    requires eval_opnd(np, nr, env, cond) == Option::Some(Val::Bool(c))
        && (c == true
            ==> exists t_vals: Seq<Val> {
                eval_opnds(np, nr, env, t_edge.args) == Option::Some(t_vals)
                    && tag_links(p, RunTag::Block(f, t_edge.to, t_vals, s), m_t)
            })
        && (c == false
            ==> exists f_vals: Seq<Val> {
                eval_opnds(np, nr, env, f_edge.args) == Option::Some(f_vals)
                    && tag_links(p, RunTag::Block(f, f_edge.to, f_vals, s), m_f)
            })
    ensures tag_links(
        p,
        RunTag::Insts(
            f,
            fd,
            b,
            Block { params, body, term: Term::Branch(cond, t_edge, f_edge) },
            at_idx,
            np,
            nr,
            env_tier,
            env,
            Seq::empty(),
            s,
        ),
        |k: Nat| -> Option<CoreModelRes> { if c { m_t(k) } else { m_f(k) } },
    );

/// `translate_switch`: multi-way `Term::Switch` dispatch over `Tree::get_nat` with default fallback (`Pcb.translate_switch`).
#[kernel("Pcb.translate_switch")]
pub law translate_switch<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    fd: Fun<CoreD<Wo, X>>,
    b: Nat,
    params: Seq<TyIx>,
    body: Seq<(Inst<CoreD<Wo, X>>, Seq<TyIx>)>,
    scrut: Opnd<CoreD<Wo, X>>,
    cases_tree: Tree<Nat, Edge<CoreD<Wo, X>>>,
    dflt: Edge<CoreD<Wo, X>>,
    at_idx: Nat,
    np: Nat,
    nr: Nat,
    env_tier: Nat,
    env: Radix<Val>,
    s: CoreTrace,
    sv: Val,
    key: Nat,
    edge_vals: Seq<Val>,
    m_arm: ghost fn(Nat) -> CoreModelComp,
)
    requires eval_opnd(np, nr, env, scrut) == Option::Some(sv)
        && CoreD::<Wo, X>::key(sv) == Option::Some(key)
        && eval_opnds(
            np,
            nr,
            env,
            match cases_tree.get_nat(key) { Option::Some(e) => e, Option::None => dflt }.args,
        ) == Option::Some(edge_vals)
        && tag_links(
            p,
            RunTag::Block(
                f,
                match cases_tree.get_nat(key) { Option::Some(e) => e, Option::None => dflt }.to,
                edge_vals,
                s,
            ),
            m_arm(key),
        )
    ensures tag_links(
        p,
        RunTag::Insts(
            f,
            fd,
            b,
            Block { params, body, term: Term::Switch(scrut, cases_tree, dflt) },
            at_idx,
            np,
            nr,
            env_tier,
            env,
            Seq::empty(),
            s,
        ),
        m_arm(key),
    );

/// `translate_tailcall`: direct `Term::TailCall(Callee::Direct(fid), ..)` carrying callee's `requires` proof (`Pcb.translate_tailcall`).
#[kernel("Pcb.translate_tailcall")]
pub law translate_tailcall<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    fd: Fun<CoreD<Wo, X>>,
    b: Nat,
    params: Seq<TyIx>,
    body: Seq<(Inst<CoreD<Wo, X>>, Seq<TyIx>)>,
    fid: FunId,
    arg_opnds: Seq<Opnd<CoreD<Wo, X>>>,
    at_idx: Nat,
    np: Nat,
    nr: Nat,
    env_tier: Nat,
    env: Radix<Val>,
    s: CoreTrace,
    call_args: Seq<Val>,
    m_callee: CoreModelComp,
)
    requires eval_opnds(np, nr, env, arg_opnds) == Option::Some(call_args)
        && prog_req(p, fid, call_args, s)
        && tag_links(p, RunTag::Fun(fid, call_args, s), m_callee)
    ensures tag_links(
        p,
        RunTag::Insts(
            f,
            fd,
            b,
            Block { params, body, term: Term::TailCall(Callee::Direct(fid), arg_opnds) },
            at_idx,
            np,
            nr,
            env_tier,
            env,
            Seq::empty(),
            s,
        ),
        m_callee,
    );

/// `translate_tailcall_delay`: direct `Term::TailCall` charging one model fuel tick (`div` SCCs; `Pcb.translate_tailcall_delay`).
#[kernel("Pcb.translate_tailcall_delay")]
pub law translate_tailcall_delay<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    fd: Fun<CoreD<Wo, X>>,
    b: Nat,
    params: Seq<TyIx>,
    body: Seq<(Inst<CoreD<Wo, X>>, Seq<TyIx>)>,
    fid: FunId,
    arg_opnds: Seq<Opnd<CoreD<Wo, X>>>,
    at_idx: Nat,
    np: Nat,
    nr: Nat,
    env_tier: Nat,
    env: Radix<Val>,
    s: CoreTrace,
    call_args: Seq<Val>,
    m_callee: CoreModelComp,
)
    requires eval_opnds(np, nr, env, arg_opnds) == Option::Some(call_args)
        && prog_req(p, fid, call_args, s)
        && tag_links(p, RunTag::Fun(fid, call_args, s), m_callee)
    ensures tag_links(
        p,
        RunTag::Insts(
            f,
            fd,
            b,
            Block { params, body, term: Term::TailCall(Callee::Direct(fid), arg_opnds) },
            at_idx,
            np,
            nr,
            env_tier,
            env,
            Seq::empty(),
            s,
        ),
        model_delay(m_callee),
    );

/// `translate_tailcall_extern`: `Term::TailCall(Callee::Extern(eid), ..)` appending one oracle interaction to `CoreTrace` (`Pcb.translate_tailcall_extern`).
#[kernel("Pcb.translate_tailcall_extern")]
pub law translate_tailcall_extern<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    fd: Fun<CoreD<Wo, X>>,
    b: Nat,
    params: Seq<TyIx>,
    body: Seq<(Inst<CoreD<Wo, X>>, Seq<TyIx>)>,
    eid: ExternId,
    sig: ExternSig,
    arg_opnds: Seq<Opnd<CoreD<Wo, X>>>,
    at_idx: Nat,
    np: Nat,
    nr: Nat,
    env_tier: Nat,
    env: Radix<Val>,
    s: CoreTrace,
    call_args: Seq<Val>,
)
    requires eval_opnds(np, nr, env, arg_opnds) == Option::Some(call_args)
        && p.externs.get(eid) == Option::Some(sig)
        && Nat::beq(call_args.len(), sig.arity) == true
    ensures tag_links(
        p,
        RunTag::Insts(
            f,
            fd,
            b,
            Block { params, body, term: Term::TailCall(Callee::Extern(eid), arg_opnds) },
            at_idx,
            np,
            nr,
            env_tier,
            env,
            Seq::empty(),
            s,
        ),
        |_k: Nat| -> Option<CoreModelRes> {
            let ans = Wo::answer(s, eid, call_args);
            let ev = TraceEvent {
                ext: eid,
                args: Vals::of_seq(call_args),
                answer: Vals::of_seq(ans),
            };
            Option::Some(Outcome::Ok((ans, s.push(ev))))
        },
    );

// ============================================================================
// 3. Per-Construct `translate_*` Core Operation & Call Lemmas
// ============================================================================

/// `translate_op_next`: any Core op stepping `Step::Next(res_vals, s_out)` binds `res_vals` and continues with `m_cont` (`Pcb.translate_op_next`).
#[kernel("Pcb.translate_op_next")]
pub law translate_op_next<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    fd: Fun<CoreD<Wo, X>>,
    b: Nat,
    blk: Block<CoreD<Wo, X>>,
    at_idx: Nat,
    np: Nat,
    nr: Nat,
    env_tier: Nat,
    env: Radix<Val>,
    tagged: Tagged,
    arg_opnds: Seq<Opnd<CoreD<Wo, X>>>,
    res_tys: Seq<TyIx>,
    rest: Seq<(Inst<CoreD<Wo, X>>, Seq<TyIx>)>,
    s: CoreTrace,
    arg_vals: Seq<Val>,
    res_vals: Seq<Val>,
    s_out: CoreTrace,
    m_cont: CoreModelComp,
)
    requires eval_opnds(np, nr, env, arg_opnds) == Option::Some(arg_vals)
        && core_step_op::<X>(tagged, arg_vals, s) == Step::Next(res_vals, s_out)
        && Nat::beq(res_vals.len(), res_tys.len()) == true
        && tag_links(
            p,
            RunTag::Insts(
                f,
                fd,
                b,
                blk,
                at_idx + 1,
                np,
                nr + res_vals.len(),
                env_tier,
                bind_results(env_tier, np + nr, res_vals, env),
                rest,
                s_out,
            ),
            m_cont,
        )
    ensures tag_links(
        p,
        RunTag::Insts(
            f,
            fd,
            b,
            blk,
            at_idx,
            np,
            nr,
            env_tier,
            env,
            Seq::cons((Inst::Op(tagged, arg_opnds), res_tys), rest),
            s,
        ),
        m_cont,
    );

/// `translate_chk_safe`: in a non-`trap` function, a checked op discharged by `obs.safe` never traps (`Pcb.translate_chk_safe`).
#[kernel("Pcb.translate_chk_safe")]
pub law translate_chk_safe<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    fd: Fun<CoreD<Wo, X>>,
    b: Nat,
    blk: Block<CoreD<Wo, X>>,
    at_idx: Nat,
    np: Nat,
    nr: Nat,
    env_tier: Nat,
    env: Radix<Val>,
    tagged: Tagged,
    arg_opnds: Seq<Opnd<CoreD<Wo, X>>>,
    res_tys: Seq<TyIx>,
    rest: Seq<(Inst<CoreD<Wo, X>>, Seq<TyIx>)>,
    s: CoreTrace,
    arg_vals: Seq<Val>,
    m_cont: ghost fn(Seq<Val>, CoreTrace) -> CoreModelComp,
)
    requires eval_opnds(np, nr, env, arg_opnds) == Option::Some(arg_vals)
        && core_step_op::<X>(tagged, arg_vals, s) != Step::Stuck
        && (forall kind: TrapKind { core_step_op::<X>(tagged, arg_vals, s) != Step::Trap(kind) })
        && (forall res_vals: Seq<Val>, s_out: CoreTrace {
            core_step_op::<X>(tagged, arg_vals, s) == Step::Next(res_vals, s_out)
                ==> Nat::beq(res_vals.len(), res_tys.len()) == true
        })
        && (forall res_vals: Seq<Val>, s_out: CoreTrace {
            core_step_op::<X>(tagged, arg_vals, s) == Step::Next(res_vals, s_out)
                ==> tag_links(
                    p,
                    RunTag::Insts(
                        f,
                        fd,
                        b,
                        blk,
                        at_idx + 1,
                        np,
                        nr + res_vals.len(),
                        env_tier,
                        bind_results(env_tier, np + nr, res_vals, env),
                        rest,
                        s_out,
                    ),
                    m_cont(res_vals, s_out),
                )
        })
    ensures exists res_vals: Seq<Val>, s_out: CoreTrace {
        core_step_op::<X>(tagged, arg_vals, s) == Step::Next(res_vals, s_out)
            && tag_links(
                p,
                RunTag::Insts(
                    f,
                    fd,
                    b,
                    blk,
                    at_idx,
                    np,
                    nr,
                    env_tier,
                    env,
                    Seq::cons((Inst::Op(tagged, arg_opnds), res_tys), rest),
                    s,
                ),
                m_cont(res_vals, s_out),
            )
    };

/// `translate_chk_trap`: in a `trap` function, a checked op keeps its `Outcome::Trap` branch at `site_id` (`Pcb.translate_chk_trap`).
#[kernel("Pcb.translate_chk_trap")]
pub law translate_chk_trap<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    fd: Fun<CoreD<Wo, X>>,
    b: Nat,
    blk: Block<CoreD<Wo, X>>,
    at_idx: Nat,
    np: Nat,
    nr: Nat,
    env_tier: Nat,
    env: Radix<Val>,
    tagged: Tagged,
    arg_opnds: Seq<Opnd<CoreD<Wo, X>>>,
    res_tys: Seq<TyIx>,
    rest: Seq<(Inst<CoreD<Wo, X>>, Seq<TyIx>)>,
    s: CoreTrace,
    arg_vals: Seq<Val>,
    site_id: Nat,
    m_cont: ghost fn(Seq<Val>, CoreTrace) -> CoreModelComp,
)
    requires eval_opnds(np, nr, env, arg_opnds) == Option::Some(arg_vals)
        && find_site(fd.sites, Pt { blk: b, at: at_idx }) == Option::Some(site_id)
        && core_step_op::<X>(tagged, arg_vals, s) != Step::Stuck
        && (forall res_vals: Seq<Val>, s_out: CoreTrace {
            core_step_op::<X>(tagged, arg_vals, s) == Step::Next(res_vals, s_out)
                ==> Nat::beq(res_vals.len(), res_tys.len()) == true
        })
        && (forall res_vals: Seq<Val>, s_out: CoreTrace {
            core_step_op::<X>(tagged, arg_vals, s) == Step::Next(res_vals, s_out)
                ==> tag_links(
                    p,
                    RunTag::Insts(
                        f,
                        fd,
                        b,
                        blk,
                        at_idx + 1,
                        np,
                        nr + res_vals.len(),
                        env_tier,
                        bind_results(env_tier, np + nr, res_vals, env),
                        rest,
                        s_out,
                    ),
                    m_cont(res_vals, s_out),
                )
        })
    ensures tag_links(
        p,
        RunTag::Insts(
            f,
            fd,
            b,
            blk,
            at_idx,
            np,
            nr,
            env_tier,
            env,
            Seq::cons((Inst::Op(tagged, arg_opnds), res_tys), rest),
            s,
        ),
        match core_step_op::<X>(tagged, arg_vals, s) {
            Step::Next(res_vals, s_out) => m_cont(res_vals, s_out),
            Step::Trap(kind) => |_k: Nat| -> Option<CoreModelRes> {
                Option::Some(Outcome::Trap(TrapCode { kind, fun: f, site: site_id }))
            },
            _ => |_k: Nat| -> Option<CoreModelRes> { Option::None },
        },
    );

/// `translate_wrap`: total wrapping binary word operation (`CoreOp::Wrap`; `Pcb.translate_wrap`).
#[kernel("Pcb.translate_wrap")]
pub law translate_wrap<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    fd: Fun<CoreD<Wo, X>>,
    b: Nat,
    blk: Block<CoreD<Wo, X>>,
    at_idx: Nat,
    np: Nat,
    nr: Nat,
    env_tier: Nat,
    env: Radix<Val>,
    bin: Bin,
    w: W,
    pk: PrimKey,
    tag: SurfTag,
    arg_opnds: Seq<Opnd<CoreD<Wo, X>>>,
    ty: TyIx,
    rest: Seq<(Inst<CoreD<Wo, X>>, Seq<TyIx>)>,
    s: CoreTrace,
    x: Nat,
    y: Nat,
    res: Nat,
    w2: W,
    m_cont: CoreModelComp,
)
    requires eval_opnds(np, nr, env, arg_opnds)
            == Option::Some(Seq::cons(Val::Word(w, x), Seq::singleton(Val::Word(w2, y))))
        && (match bin { Bin::Shl | Bin::Shr => w.beq(w), _ => w.beq(w) && w2.beq(w) } == true)
        && eval_wrap_bin(bin, w, pk, x, y) == Option::Some(res)
        && tag_links(
            p,
            RunTag::Insts(
                f,
                fd,
                b,
                blk,
                at_idx + 1,
                np,
                nr + 1,
                env_tier,
                bind_results(env_tier, np + nr, Seq::singleton(Val::Word(w, res)), env),
                rest,
                s,
            ),
            m_cont,
        )
    ensures tag_links(
        p,
        RunTag::Insts(
            f,
            fd,
            b,
            blk,
            at_idx,
            np,
            nr,
            env_tier,
            env,
            Seq::cons((Inst::Op(Tagged { op: CoreOp::Wrap(bin, w, pk), tag }, arg_opnds), Seq::singleton(ty)), rest),
            s,
        ),
        m_cont,
    );

/// `translate_cmp`: machine-word comparison (`CoreOp::Cmp`; `Pcb.translate_cmp`).
#[kernel("Pcb.translate_cmp")]
pub law translate_cmp<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    fd: Fun<CoreD<Wo, X>>,
    b: Nat,
    blk: Block<CoreD<Wo, X>>,
    at_idx: Nat,
    np: Nat,
    nr: Nat,
    env_tier: Nat,
    env: Radix<Val>,
    rel: CmpRel,
    sg: Sg,
    w: W,
    tag: SurfTag,
    arg_opnds: Seq<Opnd<CoreD<Wo, X>>>,
    ty: TyIx,
    rest: Seq<(Inst<CoreD<Wo, X>>, Seq<TyIx>)>,
    s: CoreTrace,
    x: Nat,
    y: Nat,
    m_cont: CoreModelComp,
)
    requires eval_opnds(np, nr, env, arg_opnds)
            == Option::Some(Seq::cons(Val::Word(w, x), Seq::singleton(Val::Word(w, y))))
        && tag_links(
            p,
            RunTag::Insts(
                f,
                fd,
                b,
                blk,
                at_idx + 1,
                np,
                nr + 1,
                env_tier,
                bind_results(env_tier, np + nr, Seq::singleton(Val::Bool(eval_cmp(rel, sg, w, x, y))), env),
                rest,
                s,
            ),
            m_cont,
        )
    ensures tag_links(
        p,
        RunTag::Insts(
            f,
            fd,
            b,
            blk,
            at_idx,
            np,
            nr,
            env_tier,
            env,
            Seq::cons((Inst::Op(Tagged { op: CoreOp::Cmp(rel, sg, w), tag }, arg_opnds), Seq::singleton(ty)), rest),
            s,
        ),
        m_cont,
    );

/// `translate_ext`: generic per-construct lemma for userland `#[ext_op(def)]` operations (`Pcb.translate_ext`).
#[kernel("Pcb.translate_ext")]
pub law translate_ext<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    fd: Fun<CoreD<Wo, X>>,
    b: Nat,
    blk: Block<CoreD<Wo, X>>,
    at_idx: Nat,
    np: Nat,
    nr: Nat,
    env_tier: Nat,
    env: Radix<Val>,
    op_key: OpKey,
    tag: SurfTag,
    arg_opnds: Seq<Opnd<CoreD<Wo, X>>>,
    res_tys: Seq<TyIx>,
    rest: Seq<(Inst<CoreD<Wo, X>>, Seq<TyIx>)>,
    s: CoreTrace,
    arg_vals: Seq<Val>,
    outs: Seq<Val>,
    m_cont: CoreModelComp,
)
    requires eval_opnds(np, nr, env, arg_opnds) == Option::Some(arg_vals)
        && (forall i: Nat { i < arg_vals.len() ==> val_has_tok_bool(arg_vals.index_at(i)) == false })
        && X::eval(op_key, arg_vals) == Option::Some(outs)
        && (forall i: Nat { i < outs.len() ==> val_has_tok_bool(outs.index_at(i)) == false })
        && Nat::beq(outs.len(), res_tys.len()) == true
        && tag_links(
            p,
            RunTag::Insts(
                f,
                fd,
                b,
                blk,
                at_idx + 1,
                np,
                nr + outs.len(),
                env_tier,
                bind_results(env_tier, np + nr, outs, env),
                rest,
                s,
            ),
            m_cont,
        )
    ensures tag_links(
        p,
        RunTag::Insts(
            f,
            fd,
            b,
            blk,
            at_idx,
            np,
            nr,
            env_tier,
            env,
            Seq::cons((Inst::Op(Tagged { op: CoreOp::Ext(op_key), tag }, arg_opnds), res_tys), rest),
            s,
        ),
        m_cont,
    );

/// `translate_call`: direct call `Inst::Call(Callee::Direct(fid), ..)`, discharging `prog_req` and sequencing `m_callee` into `m_cont` (`Pcb.translate_call`).
#[kernel("Pcb.translate_call")]
pub law translate_call<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    fd: Fun<CoreD<Wo, X>>,
    b: Nat,
    blk: Block<CoreD<Wo, X>>,
    at_idx: Nat,
    np: Nat,
    nr: Nat,
    env_tier: Nat,
    env: Radix<Val>,
    fid: FunId,
    arg_opnds: Seq<Opnd<CoreD<Wo, X>>>,
    res_tys: Seq<TyIx>,
    rest: Seq<(Inst<CoreD<Wo, X>>, Seq<TyIx>)>,
    s: CoreTrace,
    arg_vals: Seq<Val>,
    m_callee: CoreModelComp,
    m_cont: ghost fn(Seq<Val>, CoreTrace) -> CoreModelComp,
)
    requires eval_opnds(np, nr, env, arg_opnds) == Option::Some(arg_vals)
        && prog_req(p, fid, arg_vals, s)
        && tag_links(p, RunTag::Fun(fid, arg_vals, s), m_callee)
        && (forall k: Nat, res_vals: Seq<Val>, s_out: CoreTrace {
            m_callee(k) == Option::Some(Outcome::Ok((res_vals, s_out)))
                ==> Nat::beq(res_vals.len(), res_tys.len()) == true
        })
        && (forall res_vals: Seq<Val>, s_out: CoreTrace {
            ((exists k: Nat { m_callee(k) == Option::Some(Outcome::Ok((res_vals, s_out))) })
                && Nat::beq(res_vals.len(), res_tys.len()) == true)
                ==> tag_links(
                    p,
                    RunTag::Insts(
                        f,
                        fd,
                        b,
                        blk,
                        at_idx + 1,
                        np,
                        nr + res_vals.len(),
                        env_tier,
                        bind_results(env_tier, np + nr, res_vals, env),
                        rest,
                        s_out,
                    ),
                    m_cont(res_vals, s_out),
                )
        })
    ensures tag_links(
        p,
        RunTag::Insts(
            f,
            fd,
            b,
            blk,
            at_idx,
            np,
            nr,
            env_tier,
            env,
            Seq::cons((Inst::Call(Callee::Direct(fid), arg_opnds), res_tys), rest),
            s,
        ),
        model_seq(m_callee, m_cont),
    );

/// `translate_call_ind`: indirect call `Inst::CallInd(fn_opnd, arg_opnds)` through `Val::Fn(fid)` (`Pcb.translate_call_ind`).
#[kernel("Pcb.translate_call_ind")]
pub law translate_call_ind<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    fd: Fun<CoreD<Wo, X>>,
    b: Nat,
    blk: Block<CoreD<Wo, X>>,
    at_idx: Nat,
    np: Nat,
    nr: Nat,
    env_tier: Nat,
    env: Radix<Val>,
    fn_opnd: Opnd<CoreD<Wo, X>>,
    arg_opnds: Seq<Opnd<CoreD<Wo, X>>>,
    res_tys: Seq<TyIx>,
    rest: Seq<(Inst<CoreD<Wo, X>>, Seq<TyIx>)>,
    s: CoreTrace,
    fid: FunId,
    arg_vals: Seq<Val>,
    m_callee: CoreModelComp,
    m_cont: ghost fn(Seq<Val>, CoreTrace) -> CoreModelComp,
)
    requires eval_opnd(np, nr, env, fn_opnd) == Option::Some(Val::Fn(fid))
        && eval_opnds(np, nr, env, arg_opnds) == Option::Some(arg_vals)
        && prog_req(p, fid, arg_vals, s)
        && tag_links(p, RunTag::Fun(fid, arg_vals, s), m_callee)
        && (forall k: Nat, res_vals: Seq<Val>, s_out: CoreTrace {
            m_callee(k) == Option::Some(Outcome::Ok((res_vals, s_out)))
                ==> Nat::beq(res_vals.len(), res_tys.len()) == true
        })
        && (forall res_vals: Seq<Val>, s_out: CoreTrace {
            ((exists k: Nat { m_callee(k) == Option::Some(Outcome::Ok((res_vals, s_out))) })
                && Nat::beq(res_vals.len(), res_tys.len()) == true)
                ==> tag_links(
                    p,
                    RunTag::Insts(
                        f,
                        fd,
                        b,
                        blk,
                        at_idx + 1,
                        np,
                        nr + res_vals.len(),
                        env_tier,
                        bind_results(env_tier, np + nr, res_vals, env),
                        rest,
                        s_out,
                    ),
                    m_cont(res_vals, s_out),
                )
        })
    ensures tag_links(
        p,
        RunTag::Insts(
            f,
            fd,
            b,
            blk,
            at_idx,
            np,
            nr,
            env_tier,
            env,
            Seq::cons((Inst::CallInd(fn_opnd, arg_opnds), res_tys), rest),
            s,
        ),
        model_seq(m_callee, m_cont),
    );

/// `translate_call_extern`: `Inst::Call(Callee::Extern(eid), ..)` appending one oracle interaction to `CoreTrace` (`Pcb.translate_call_extern`).
#[kernel("Pcb.translate_call_extern")]
pub law translate_call_extern<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    fd: Fun<CoreD<Wo, X>>,
    b: Nat,
    blk: Block<CoreD<Wo, X>>,
    at_idx: Nat,
    np: Nat,
    nr: Nat,
    env_tier: Nat,
    env: Radix<Val>,
    eid: ExternId,
    sig: ExternSig,
    arg_opnds: Seq<Opnd<CoreD<Wo, X>>>,
    res_tys: Seq<TyIx>,
    rest: Seq<(Inst<CoreD<Wo, X>>, Seq<TyIx>)>,
    s: CoreTrace,
    arg_vals: Seq<Val>,
    m_cont: CoreModelComp,
)
    requires eval_opnds(np, nr, env, arg_opnds) == Option::Some(arg_vals)
        && p.externs.get(eid) == Option::Some(sig)
        && Nat::beq(arg_vals.len(), sig.arity) == true
        && Nat::beq(Wo::answer(s, eid, arg_vals).len(), res_tys.len()) == true
        && tag_links(
            p,
            RunTag::Insts(
                f,
                fd,
                b,
                blk,
                at_idx + 1,
                np,
                nr + Wo::answer(s, eid, arg_vals).len(),
                env_tier,
                bind_results(env_tier, np + nr, Wo::answer(s, eid, arg_vals), env),
                rest,
                s.push(TraceEvent {
                    ext: eid,
                    args: Vals::of_seq(arg_vals),
                    answer: Vals::of_seq(Wo::answer(s, eid, arg_vals)),
                }),
            ),
            m_cont,
        )
    ensures tag_links(
        p,
        RunTag::Insts(
            f,
            fd,
            b,
            blk,
            at_idx,
            np,
            nr,
            env_tier,
            env,
            Seq::cons((Inst::Call(Callee::Extern(eid), arg_opnds), res_tys), rest),
            s,
        ),
        m_cont,
    );

// ============================================================================
// 4. Block Entry, Function Entry, Loop Heads & `Nat.rec` SCC Recursors
// ============================================================================

/// `translate_block`: entering block `b` initializes its fixed-height `Radix` env and links to `blk.body` (`Pcb.translate_block`).
#[kernel("Pcb.translate_block")]
pub law translate_block<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    fd: Fun<CoreD<Wo, X>>,
    b: Nat,
    blk: Block<CoreD<Wo, X>>,
    ps: Seq<Val>,
    s: CoreTrace,
    m: CoreModelComp,
)
    requires p.funs.get(f) == Option::Some(fd)
        && fd.blocks.get_nat(b) == Option::Some(blk)
        && Nat::beq(ps.len(), blk.params.len()) == true
        && tag_links(
            p,
            RunTag::Insts(
                f,
                fd,
                b,
                blk,
                0,
                ps.len(),
                0,
                radix_tier_for(ps.len() + count_block_res(blk.body)),
                Radix::of_seq_at_tier(radix_tier_for(ps.len() + count_block_res(blk.body)), ps),
                blk.body,
                s,
            ),
            m,
        )
    ensures tag_links(p, RunTag::Block(f, b, ps, s), m);

/// `translate_fun_entry`: entering function `f` at `fd.entry` with `args.len() == fd.arity` (`Pcb.translate_fun_entry`).
#[kernel("Pcb.translate_fun_entry")]
pub law translate_fun_entry<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    fd: Fun<CoreD<Wo, X>>,
    args: Seq<Val>,
    s: CoreTrace,
    m: CoreModelComp,
)
    requires p.funs.get(f) == Option::Some(fd)
        && Nat::beq(args.len(), fd.arity) == true
        && tag_links(p, RunTag::Block(f, fd.entry, args, s), m)
    ensures tag_links(p, RunTag::Fun(f, args, s), m);

/// `translate_loop_head`: measure-bounded loop head recursor via pure `Nat.rec` carrying framed invariants (`Pcb.translate_loop_head`).
#[kernel("Pcb.translate_loop_head")]
pub law translate_loop_head<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    head_blk: Nat,
    inv: ghost fn(Seq<Val>, CoreTrace) -> Prop,
    ens: ghost fn(Seq<Val>, CoreTrace, CoreModelRes) -> Prop,
    measure: ghost fn(Seq<Val>, CoreTrace) -> Nat,
    m_loop: ghost fn(Seq<Val>, CoreTrace) -> CoreModelComp,
    ps: Seq<Val>,
    s: CoreTrace,
)
    requires (forall ps_cur: Seq<Val>, s_cur: CoreTrace {
            inv(ps_cur, s_cur)
                ==> (forall ps_next: Seq<Val>, s_next: CoreTrace {
                    (inv(ps_next, s_next) && measure(ps_next, s_next) < measure(ps_cur, s_cur))
                        ==> (tag_links(p, RunTag::Block(f, head_blk, ps_next, s_next), m_loop(ps_next, s_next))
                            && (forall k: Nat, out: CoreModelRes {
                                m_loop(ps_next, s_next)(k) == Option::Some(out) ==> ens(ps_next, s_next, out)
                            }))
                })
                ==> (tag_links(p, RunTag::Block(f, head_blk, ps_cur, s_cur), m_loop(ps_cur, s_cur))
                    && (forall k: Nat, out: CoreModelRes {
                        m_loop(ps_cur, s_cur)(k) == Option::Some(out) ==> ens(ps_cur, s_cur, out)
                    }))
        })
        && inv(ps, s)
    ensures tag_links(p, RunTag::Block(f, head_blk, ps, s), m_loop(ps, s))
        && (forall k: Nat, out: CoreModelRes {
            m_loop(ps, s)(k) == Option::Some(out) ==> ens(ps, s, out)
        });

/// `translate_scc_nat_rec`: terminating mutually-recursive SCC recursor via pure `Nat.rec` carrying intrinsic `ensures` (`Pcb.translate_scc_nat_rec`).
#[kernel("Pcb.translate_scc_nat_rec")]
pub law translate_scc_nat_rec<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    in_scc: ghost fn(FunId) -> bool,
    ens: ghost fn(FunId, Seq<Val>, CoreTrace, CoreModelRes) -> Prop,
    measure: ghost fn(FunId, Seq<Val>, CoreTrace) -> Nat,
    m_scc: ghost fn(FunId, Seq<Val>, CoreTrace) -> CoreModelComp,
    f: FunId,
    args: Seq<Val>,
    s: CoreTrace,
)
    requires (forall f_cur: FunId, a_cur: Seq<Val>, s_cur: CoreTrace {
            (in_scc(f_cur) == true && prog_req(p, f_cur, a_cur, s_cur))
                ==> (forall g: FunId, g_args: Seq<Val>, g_s: CoreTrace {
                    (in_scc(g) == true && prog_req(p, g, g_args, g_s)
                        && measure(g, g_args, g_s) < measure(f_cur, a_cur, s_cur))
                        ==> (tag_links(p, RunTag::Fun(g, g_args, g_s), m_scc(g, g_args, g_s))
                            && (forall k: Nat, out: CoreModelRes {
                                m_scc(g, g_args, g_s)(k) == Option::Some(out) ==> ens(g, g_args, g_s, out)
                            }))
                })
                ==> (tag_links(p, RunTag::Fun(f_cur, a_cur, s_cur), m_scc(f_cur, a_cur, s_cur))
                    && (forall k: Nat, out: CoreModelRes {
                        m_scc(f_cur, a_cur, s_cur)(k) == Option::Some(out) ==> ens(f_cur, a_cur, s_cur, out)
                    }))
        })
        && in_scc(f) == true
        && prog_req(p, f, args, s)
    ensures tag_links(p, RunTag::Fun(f, args, s), m_scc(f, args, s))
        && (forall k: Nat, out: CoreModelRes {
            m_scc(f, args, s)(k) == Option::Some(out) ==> ens(f, args, s, out)
        });

/// `translate_div_scc_rec`: fuel-indexed (`div`) mutually-recursive SCC recursor via pure `Nat.rec` (`Pcb.translate_div_scc_rec`).
#[kernel("Pcb.translate_div_scc_rec")]
pub law translate_div_scc_rec<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    in_scc: ghost fn(FunId) -> bool,
    m_scc: ghost fn(FunId, Seq<Val>, CoreTrace) -> CoreModelComp,
    f: FunId,
    args: Seq<Val>,
    s: CoreTrace,
)
    requires (forall g: FunId, ga: Seq<Val>, gs: CoreTrace {
            (in_scc(g) == true && prog_req(p, g, ga, gs)) ==> fuel_mono(m_scc(g, ga, gs))
        })
        && (forall n: Nat {
            (forall g: FunId, ga: Seq<Val>, gs: CoreTrace {
                (in_scc(g) == true && prog_req(p, g, ga, gs))
                    ==> tag_links_fwd_at(p, n, RunTag::Fun(g, ga, gs), m_scc(g, ga, gs))
            })
            ==> (forall g: FunId, ga: Seq<Val>, gs: CoreTrace {
                (in_scc(g) == true && prog_req(p, g, ga, gs))
                    ==> tag_links_fwd_at(p, n + 1, RunTag::Fun(g, ga, gs), m_scc(g, ga, gs))
            })
        })
        && (forall g: FunId, ga: Seq<Val>, gs: CoreTrace {
            (in_scc(g) == true && prog_req(p, g, ga, gs))
                ==> tag_links_bwd_at(p, 0, RunTag::Fun(g, ga, gs), m_scc(g, ga, gs))
        })
        && (forall k: Nat {
            (forall g: FunId, ga: Seq<Val>, gs: CoreTrace {
                (in_scc(g) == true && prog_req(p, g, ga, gs))
                    ==> tag_links_bwd_at(p, k, RunTag::Fun(g, ga, gs), m_scc(g, ga, gs))
            })
            ==> (forall g: FunId, ga: Seq<Val>, gs: CoreTrace {
                (in_scc(g) == true && prog_req(p, g, ga, gs))
                    ==> tag_links_bwd_at(p, k + 1, RunTag::Fun(g, ga, gs), m_scc(g, ga, gs))
            })
        })
        && in_scc(f) == true
        && prog_req(p, f, args, s)
    ensures tag_links(p, RunTag::Fun(f, args, s), m_scc(f, args, s));

// ============================================================================
// 5. Top-Level Model Link Predicates (`core_eq`, `core_eq_safe`)
// ============================================================================

/// Explicit safe model link tying function `f` in `p` to safe model `m` (`Pcb.core_eq_safe_model`).
#[kernel("Pcb.core_eq_safe_model")]
pub ghost fn core_eq_safe_model<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    m: ghost fn(Seq<Val>, CoreTrace) -> CoreModelComp,
) -> Prop;

/// Explicit full model link extending `core_eq_safe_model` with postcondition `ens` (`Pcb.core_eq_model`).
#[kernel("Pcb.core_eq_model")]
pub ghost fn core_eq_model<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    m: ghost fn(Seq<Val>, CoreTrace) -> CoreModelComp,
    ens: ghost fn(Seq<Val>, CoreTrace, Seq<Val>, CoreTrace) -> Prop,
) -> Prop;

/// **Safe Model Link (`core_eq_safe`):**
/// Function `f` in `p` is linked to a safe model `f.gen(.., f.obs.safe)` (`Pcb.core_eq_safe`).
#[kernel("Pcb.core_eq_safe")]
pub ghost fn core_eq_safe<Wo: Oracle, X: Exts>(p: &Prog<CoreD<Wo, X>>, f: FunId) -> Prop;

/// **Full Model Link (`core_eq`):**
/// Function `f` in `p` is linked to its full contracted model `f.gen(.., f.obs)` satisfying `ens` (`Pcb.core_eq`).
#[kernel("Pcb.core_eq")]
pub ghost fn core_eq<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    ens: ghost fn(Seq<Val>, CoreTrace, Seq<Val>, CoreTrace) -> Prop,
) -> Prop;

/// Every full `core_eq(p, f, ens)` implies `core_eq_safe(p, f)` by forgetting `ObsPost` (`Pcb.core_eq.to_safe`).
#[kernel("Pcb.core_eq.to_safe")]
pub law core_eq_to_safe<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    ens: ghost fn(Seq<Val>, CoreTrace, Seq<Val>, CoreTrace) -> Prop,
)
    requires core_eq(p, f, ens)
    ensures core_eq_safe(p, f);
