//! Simultaneous-effect execution of `Rtl` instructions (`tcb/spec/machine/exec.tl`).
//! Evaluates all expressions against pre-state `old`; any `Fault` dominates `Exhausted`,
//! which dominates committing all register, memory, and trap updates.

use crate::spec::machine::mapped::{AccessCheck, AccessKind, check_access};
use crate::spec::machine::rtl::{Eff, EvalRes, Rtl, eval_exp, exp_get};
use crate::spec::machine::state::{Reg, State, Status, mem_write, reg_get, reg_set};
use crate::spec::machine::word::{Size, Word, w_bytes, word_nat};

/// Resolved atomic effect evaluated in `old`, ready to commit when no effect faults or exhausts.
pub ghost enum CommitEff { SetReg(Reg, Word), WriteMem(Size, Word, Word), Noop, TrapAt(Word, u16, Word) }
/// Phase-1 evaluation outcome of an instruction's simultaneous effects against `old`.
pub ghost enum PrepRes { Ready(Seq<CommitEff>), Exhausted, Fault }
/// Returns `s` with `status` replaced and `regs`, `mem`, `mapped`, and `trace_log` preserved.
pub open(pub) ghost fn state_with_status(s: &State, status: Status) -> (out: State) ensures out.status == status && out.trace_log == s.trace_log { State { regs: s.regs, mem: s.mem, mapped: s.mapped, status, trace_log: s.trace_log } }
/// Evaluates one `Eff` against pre-state `old`, classifying `Fault` and `Exhausted`.
pub open(pub) ghost fn prep_one(e: &Eff, old: &State) -> (res: PrepRes) ensures (match e { Eff::Fault => res == PrepRes::Fault, _ => true }) {
    match e {
        Eff::Set(r, x) => match eval_exp(x, old) { EvalRes::Val(v) => PrepRes::Ready(Seq::from([CommitEff::SetReg(*r, v)])), EvalRes::Exhausted => PrepRes::Exhausted, EvalRes::Fault => PrepRes::Fault },
        Eff::Write(sz, addr, val) => match (eval_exp(addr, old), eval_exp(val, old)) {
            (EvalRes::Val(va), EvalRes::Val(vv)) => match check_access(&old.mapped, AccessKind::Store, va, w_bytes(*sz)) { AccessCheck::Ok => PrepRes::Ready(Seq::from([CommitEff::WriteMem(*sz, va, vv)])), AccessCheck::Exhausted => PrepRes::Exhausted, AccessCheck::Fault => PrepRes::Fault },
            (EvalRes::Fault, _) | (_, EvalRes::Fault) => PrepRes::Fault, _ => PrepRes::Exhausted,
        },
        Eff::TouchLoad(sz, addr) => match eval_exp(addr, old) { EvalRes::Val(va) => match check_access(&old.mapped, AccessKind::Load, va, w_bytes(*sz)) { AccessCheck::Ok => PrepRes::Ready(Seq::from([CommitEff::Noop])), AccessCheck::Exhausted => PrepRes::Exhausted, AccessCheck::Fault => PrepRes::Fault }, EvalRes::Exhausted => PrepRes::Exhausted, EvalRes::Fault => PrepRes::Fault },
        Eff::Trap { pc, imm, abort_arg } => match (eval_exp(pc, old), eval_exp(abort_arg, old)) { (EvalRes::Val(vpc), EvalRes::Val(vx0)) => PrepRes::Ready(Seq::from([CommitEff::TrapAt(vpc, *imm, vx0)])), (EvalRes::Fault, _) | (_, EvalRes::Fault) => PrepRes::Fault, _ => PrepRes::Exhausted },
        Eff::FaultIf(cond) => match eval_exp(cond, old) { EvalRes::Val(vc) => if word_nat(vc) != 0 { PrepRes::Fault } else { PrepRes::Ready(Seq::from([CommitEff::Noop])) }, EvalRes::Exhausted => PrepRes::Exhausted, EvalRes::Fault => PrepRes::Fault },
        Eff::Fault => PrepRes::Fault,
    }
}
/// Evaluates all effects against `old` (`Fault` dominates `Exhausted`, which dominates `Ready`).
pub open(pub) ghost fn prep_all(effs: Seq<Eff>, old: &State) -> (res: PrepRes) ensures effs.len() == 0 ==> res == PrepRes::Ready(Seq::empty()) decreases effs.len() {
    if effs.len() == 0 { PrepRes::Ready(Seq::empty()) } else { match (prep_one(&effs[0], old), prep_all(effs[1..], old)) { (PrepRes::Fault, _) | (_, PrepRes::Fault) => PrepRes::Fault, (PrepRes::Exhausted, _) | (_, PrepRes::Exhausted) => PrepRes::Exhausted, (PrepRes::Ready(a), PrepRes::Ready(b)) => PrepRes::Ready(a ++ b) } }
}
/// Commits pre-evaluated effects onto `acc` in order.
pub open(pub) ghost fn commit_all(cs: Seq<CommitEff>, acc: State) -> (out: State) ensures cs.len() == 0 ==> out == acc decreases cs.len() {
    if cs.len() == 0 { acc } else {
        let next = match cs[0] { CommitEff::SetReg(r, v) => State { regs: reg_set(acc.regs, r, v), ..acc }, CommitEff::WriteMem(sz, va, vv) => State { mem: mem_write(acc.mem, sz, va, vv), ..acc }, CommitEff::Noop => acc, CommitEff::TrapAt(vpc, imm, vx0) => State { status: Status::Trapped(vpc, imm, vx0), ..acc } };
        commit_all(cs[1..], next)
    }
}
/// Executes simultaneous `effs` from pre-state `s`.
pub open(pub) ghost fn exec_effects(effs: Seq<Eff>, s: State) -> (out: State) ensures out.trace_log == s.trace_log { match prep_all(effs, &s) { PrepRes::Ready(cs) => commit_all(cs, s), PrepRes::Exhausted => state_with_status(&s, Status::Exhausted), PrepRes::Fault => state_with_status(&s, Status::Fault) } }
/// Executes the pure simultaneous architectural effects of `rtl` from `s`.
pub open(pub) ghost fn exec_rtl(rtl: &Rtl, s: State) -> (out: State) ensures out.trace_log == s.trace_log { exec_effects(rtl.effects, s) }
/// An empty effect list is an exact identity on `State`.
pub law exec_empty(s: State) ensures exec_effects(Seq::empty(), s) == s by crush([exec_effects, prep_all, commit_all]);
/// An unconditional `Eff::Fault` stops the machine in `Status::Fault` with memory and trace intact.
pub law exec_fault_stops(s: State) ensures exec_effects(Seq::from([Eff::Fault]), s) == state_with_status(&s, Status::Fault) by crush([exec_effects, prep_all, prep_one]);
/// Simultaneous register swap reads both operands from pre-state `s`.
pub law exec_parallel_swap(s: State, a: Reg, b: Reg) requires a != b ensures { let s1 = exec_effects(Seq::from([Eff::Set(a, exp_get(b)), Eff::Set(b, exp_get(a))]), s); reg_get(&s1.regs, a) == reg_get(&s.regs, b) && reg_get(&s1.regs, b) == reg_get(&s.regs, a) } by crush([exec_effects, prep_all, prep_one, eval_exp, exp_get, commit_all, reg_get, reg_set]);
