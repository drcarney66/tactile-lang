//! Instruction fetch, single-step machine transition, and world events (`tcb/spec/machine/code.tl`).

use crate::spec::machine::exec::{exec_rtl, state_with_status};
use crate::spec::machine::mapped::{AccessCheck, AccessKind, AddrRange, Mapped, Perm, check_access, perm_at, range_contains};
use crate::spec::machine::rtl::{CallInfo, EvalRes, Exp, Rtl, RtlKind, eval_exp};
use crate::spec::machine::state::{ByteMem, Conv, MemWrite, Reg, RegFile, State, Status, WorldEvent, mem_apply_writes, mem_read_slice, mem_write, reg_get, reg_set, regs_read_many, regs_write_many};
use crate::spec::machine::word::{Size, Word, w_zero, word, word_nat};

/// Target operating system governing raw syscall availability.
pub ghost enum TargetOs { Linux, MacOs }
impl Eq for TargetOs { open(pub) fn eq(&self, o: &TargetOs) -> bool { match (self, o) { (TargetOs::Linux, TargetOs::Linux) | (TargetOs::MacOs, TargetOs::MacOs) => true, _ => false } } law eq_spec(a, b) by crush([Self::eq]); }
/// Extern symbol descriptor resolved from the binary image: symbol ID, writable footprint, and stack bound.
pub ghost struct ExternSym { pub sym_id: u32, pub footprint: Seq<AddrRange>, pub stack_bound: Nat }
/// Nondeterministic world response to a system-call trap (`svc #0` / `syscall`).
pub ghost enum SvcAns { Return { ret: Word, writes: Seq<MemWrite>, mapped_after: Mapped, clobbers: Seq<Word> }, Exit(u8), Fault }
/// Nondeterministic world response to an extern function call (`bl`/`blr`/`call` to an imported symbol).
pub ghost enum ExtAns { Return { rets: Seq<Word>, writes: Seq<MemWrite>, scratch: RegFile }, Exit(u8), Fault }
/// External environment oracle supplying responses to `svc` and extern calls (`ExeWorld`).
pub ghost struct WorldOracle { pub on_svc: ghost fn(State, Word, Seq<Word>) -> SvcAns, pub on_ext: ghost fn(State, ExternSym, Seq<Word>, Seq<MemWrite>) -> ExtAns }
/// Target-parameterized machine configuration pairing an ISA (`decode`, `lift`, `conv`) with image externs.
pub ghost struct MachineCfg<Insn> { pub os: TargetOs, pub conv: Conv, pub decode: ghost fn(Seq<u8>, Nat) -> Option<(Insn, Nat)>, pub lift: ghost fn(Insn) -> Rtl, pub extern_at: ghost fn(Word) -> Option<ExternSym>, pub max_insn_bytes: Nat }
/// Fetches and decodes one instruction at `PC`, requiring `Perm::RX` on every fetched byte.
pub open(pub) ghost fn fetch<Insn>(cfg: &MachineCfg<Insn>, s: &State) -> (res: Option<(Insn, Nat)>) ensures (match res { Some((_, len)) => len >= 1 && check_access(&s.mapped, AccessKind::Fetch, reg_get(&s.regs, cfg.conv.pc_reg), len) == AccessCheck::Ok, None => true }) {
    let pc = reg_get(&s.regs, cfg.conv.pc_reg); let win = Nat::min(cfg.max_insn_bytes, (2.pow(64) - word_nat(pc)) as Nat);
    match (cfg.decode)(mem_read_slice(&s.mem, word_nat(pc), win), 0) { Some((insn, len)) => if len >= 1 && len <= win && check_access(&s.mapped, AccessKind::Fetch, pc, len) == AccessCheck::Ok { Some((insn, len)) } else { None }, None => None }
}
/// Checks that every `MemWrite` slice in `ws` fits in `2^64` and lands on `Perm::RW` bytes of `m`.
pub open(pub) ghost fn writes_rw_ok(m: &Mapped, ws: Seq<MemWrite>) -> (ok: bool) ensures ws.len() == 0 ==> ok decreases ws.len() { if ws.len() == 0 { true } else { ws[0].base + ws[0].bytes.len() <= 2.pow(64) && (forall i in 0..ws[0].bytes.len() { perm_at(m, ws[0].base + i) == Perm::RW }) && writes_rw_ok(m, ws[1..]) } }
/// Checks that every byte written by `ws` lies inside at least one range of `fp`.
pub open(pub) ghost fn writes_in_footprint(fp: Seq<AddrRange>, ws: Seq<MemWrite>) -> (ok: bool) ensures ws.len() == 0 ==> ok decreases ws.len() { if ws.len() == 0 { true } else { (forall i in 0..ws[0].bytes.len() { exists j in 0..fp.len() { range_contains(fp[j], ws[0].base + i) } }) && writes_in_footprint(fp, ws[1..]) } }
/// Captures the pre-call byte contents of every range in `fp` from `m`.
pub open(pub) ghost fn snapshot_footprint(m: &ByteMem, fp: Seq<AddrRange>) -> (snaps: Seq<MemWrite>) ensures snaps.len() == fp.len() decreases fp.len() { if fp.len() == 0 { Seq::empty() } else { Seq::from([MemWrite { base: fp[0].base, bytes: mem_read_slice(m, fp[0].base, fp[0].len) }]) ++ snapshot_footprint(m, fp[1..]) } }
/// Restores `saved` registers from `src` onto `dst`, preserving other registers in `dst`.
pub open(pub) ghost fn restore_saved(dst: RegFile, src: &RegFile, saved: Seq<Reg>) -> (out: RegFile) ensures saved.len() == 0 ==> out == dst decreases saved.len() { if saved.len() == 0 { dst } else { restore_saved(reg_set(dst, saved[0], reg_get(src, saved[0])), src, saved[1..]) } }
/// Executes a raw `svc` / `syscall` transition under `cfg` and world oracle `w`.
pub open(pub) ghost fn step_svc<Insn>(cfg: &MachineCfg<Insn>, w: &WorldOracle, s: State, next_pc: Exp) -> (out: State) ensures out.trace_log.len() >= s.trace_log.len() {
    match (match cfg.os { TargetOs::Linux => cfg.conv.linux_syscall, TargetOs::MacOs => cfg.conv.macos_syscall }, eval_exp(&next_pc, &s)) {
        (_, EvalRes::Fault) | (None, _) => state_with_status(&s, Status::Fault), (Some(_), EvalRes::Exhausted) => state_with_status(&s, Status::Exhausted),
        (Some(sc), EvalRes::Val(npc)) => {
            let (sysno, args) = (reg_get(&s.regs, sc.sysno_reg), regs_read_many(&s.regs, sc.arg_regs));
            match (w.on_svc)(s, sysno, args) {
                SvcAns::Fault => state_with_status(&s, Status::Fault),
                SvcAns::Exit(code) => State { status: Status::Exited(code), trace_log: s.trace_log ++ Seq::from([WorldEvent::Svc { sysno, args, ret: w_zero(), writes: Seq::empty(), mapped_after: s.mapped }]), ..s },
                SvcAns::Return { ret, writes, mapped_after, clobbers } => if !writes_rw_ok(&mapped_after, writes) { state_with_status(&s, Status::Fault) } else { State { regs: reg_set(reg_set(regs_write_many(s.regs, sc.clobbered_regs, clobbers), sc.ret_reg, ret), cfg.conv.pc_reg, npc), mem: mem_apply_writes(s.mem, writes), mapped: mapped_after, status: Status::Running, trace_log: s.trace_log ++ Seq::from([WorldEvent::Svc { sysno, args, ret, writes, mapped_after }]) } },
            }
        }
    }
}
/// Executes an internal or extern `bl`/`blr`/`call` transition under `cfg` and world oracle `w`.
pub open(pub) ghost fn step_call<Insn>(cfg: &MachineCfg<Insn>, w: &WorldOracle, s: State, rtl: &Rtl, info: &CallInfo) -> (out: State) ensures out.trace_log.len() >= s.trace_log.len() {
    match (eval_exp(&info.target, &s), eval_exp(&info.ret_pc, &s), eval_exp(&info.caller_sp, &s)) {
        (EvalRes::Fault, _, _) | (_, EvalRes::Fault, _) | (_, _, EvalRes::Fault) => state_with_status(&s, Status::Fault),
        (EvalRes::Exhausted, _, _) | (_, EvalRes::Exhausted, _) | (_, _, EvalRes::Exhausted) => state_with_status(&s, Status::Exhausted),
        (EvalRes::Val(vt), EvalRes::Val(vret), EvalRes::Val(vsp)) => match (cfg.extern_at)(vt) {
            None => exec_rtl(rtl, s),
            Some(ext) => {
                let (spn, need) = (word_nat(vsp), (if cfg.conv.call_pushes_ret { 8 } else { 0 }) + ext.stack_bound);
                if cfg.conv.sp_align == 0 || (spn % cfg.conv.sp_align) != 0 || spn < need { state_with_status(&s, Status::Fault) }
                else {
                    match check_access(&s.mapped, AccessKind::Store, word((spn - need) as Nat), need) {
                        AccessCheck::Fault => state_with_status(&s, Status::Fault), AccessCheck::Exhausted => state_with_status(&s, Status::Exhausted),
                        AccessCheck::Ok => {
                            let entry_sp = if cfg.conv.call_pushes_ret { word((spn - 8) as Nat) } else { vsp };
                            let entry_regs = reg_set(reg_set(match cfg.conv.link_reg { Some(lr) => reg_set(s.regs, lr, vret), None => s.regs }, cfg.conv.sp_reg, entry_sp), cfg.conv.pc_reg, vt);
                            let mem0 = if cfg.conv.call_pushes_ret { mem_write(s.mem, Size::B64, entry_sp, vret) } else { s.mem };
                            let (entry_s, args, mem_before) = (State { regs: entry_regs, mem: mem0, ..s }, regs_read_many(&entry_regs, cfg.conv.arg_regs), snapshot_footprint(&mem0, ext.footprint));
                            match (w.on_ext)(entry_s, ext, args, mem_before) {
                                ExtAns::Fault => state_with_status(&s, Status::Fault),
                                ExtAns::Exit(code) => State { regs: entry_regs, mem: mem0, status: Status::Exited(code), trace_log: s.trace_log ++ Seq::from([WorldEvent::ExtCall { target: vt, sym: ext.sym_id, args, mem_before, mem_after: Seq::empty(), rets: Seq::empty() }]), ..s },
                                ExtAns::Return { rets, writes, scratch } => if !writes_in_footprint(ext.footprint, writes) || !writes_rw_ok(&s.mapped, writes) { state_with_status(&s, Status::Fault) } else {
                                    let rf1 = reg_set(reg_set(regs_write_many(restore_saved(scratch, &entry_regs, cfg.conv.callee_saved), cfg.conv.ret_regs, rets), cfg.conv.sp_reg, vsp), cfg.conv.pc_reg, vret);
                                    State { regs: rf1, mem: mem_apply_writes(mem0, writes), mapped: s.mapped, status: Status::Running, trace_log: s.trace_log ++ Seq::from([WorldEvent::ExtCall { target: vt, sym: ext.sym_id, args, mem_before, mem_after: writes, rets }]) }
                                },
                            }
                        }
                    }
                }
            }
        },
    }
}
/// Executes one architectural step from `s` under `cfg` and world oracle `w`.
pub open(pub) ghost fn step<Insn>(cfg: &MachineCfg<Insn>, w: &WorldOracle, s: State) -> (out: State) ensures (s.status != Status::Running) ==> out == s { if s.status != Status::Running { s } else { match fetch(cfg, &s) { None => state_with_status(&s, Status::Fault), Some((insn, _)) => { let rtl = (cfg.lift)(insn); match &rtl.kind { RtlKind::Normal => exec_rtl(&rtl, s), RtlKind::Svc { next_pc } => step_svc(cfg, w, s, *next_pc), RtlKind::Call(info) => step_call(cfg, w, s, &rtl, info) } } } } }
/// Executes `n` single-step transitions from `s`, stopping immediately once `s.status != Status::Running`.
pub open(pub) ghost fn run<Insn>(cfg: &MachineCfg<Insn>, w: &WorldOracle, s: State, n: Nat) -> (out: State) ensures n == 0 ==> out == s decreases n { if n == 0 { s } else { run(cfg, w, step(cfg, w, s), (n - 1) as Nat) } }
/// Non-running states (`Exhausted`, `Fault`, `Exited`, `Trapped`) are fixed points of `step`.
pub law step_stopped_idempotent<Insn>(cfg: MachineCfg<Insn>, w: WorldOracle, s: State) requires s.status != Status::Running ensures step(&cfg, &w, s) == s by crush([step]);
/// Any failed instruction fetch (including `PC` inside the stack guard) transitions to `Status::Fault`.
pub law step_bad_fetch_faults<Insn>(cfg: MachineCfg<Insn>, w: WorldOracle, s: State) requires s.status == Status::Running && fetch(&cfg, &s).is_none() ensures step(&cfg, &w, s).status == Status::Fault by crush([step, state_with_status]);
