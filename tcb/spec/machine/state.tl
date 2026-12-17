//! Architectural machine state, world trace events, and ISA convention record (`tcb/spec/machine/state.tl`).
//! Defines total register and byte-memory maps over `Word`/`Byte`, execution `Status`, `ExeTrace`
//! (`Svc`, `ExtCall`), and the shared `Conv` record.

use crate::spec::machine::mapped::Mapped;
use crate::spec::machine::word::{Byte, Size, Word, byte_nat, byte_of_nat, nat_lor, nat_shl, nat_shr, w_bytes, w_zero, word, word_nat};

/// Architectural register identifier (GPRs, stack pointer, program counter, flags, system counters).
pub ghost type Reg = Nat;
/// Total register file mapping every `Reg` to a 64-bit `Word`.
pub ghost struct RegFile { pub read_fn: ghost fn(Reg) -> Word }
/// Total byte-addressed memory mapping every 64-bit byte address `a < 2^64` to a `Byte`.
pub ghost struct ByteMem { pub read_fn: ghost fn(Nat) -> Byte }
/// One contiguous byte slice read from or written to memory by a syscall or foreign call.
pub ghost struct MemWrite { pub base: Nat, pub bytes: Seq<u8> }
/// Observable machine-level world interaction appended to `ExeTrace`.
pub ghost enum WorldEvent {
    Svc { sysno: Word, args: Seq<Word>, ret: Word, writes: Seq<MemWrite>, mapped_after: Mapped },
    ExtCall { target: Word, sym: u32, args: Seq<Word>, mem_before: Seq<MemWrite>, mem_after: Seq<MemWrite>, rets: Seq<Word> },
}
/// Machine-level trace of `svc` and extern `bl`/`blr`/`call` events observed during a run.
pub ghost type ExeTrace = Seq<WorldEvent>;
/// Execution status of the machine.
pub ghost enum Status { Running, Exhausted, Fault, Exited(u8), Trapped(Word, u16, Word) }
impl Eq for Status {
    open(pub) fn eq(&self, o: &Status) -> bool { match (self, o) { (Status::Running, Status::Running) | (Status::Exhausted, Status::Exhausted) | (Status::Fault, Status::Fault) => true, (Status::Exited(a), Status::Exited(b)) => *a == *b, (Status::Trapped(pa, ia, xa), Status::Trapped(pb, ib, xb)) => *pa == *pb && *ia == *ib && *xa == *xb, _ => false } }
    law eq_spec(a, b) by crush([Self::eq]);
}
/// Full architectural machine state.
pub ghost struct State { pub regs: RegFile, pub mem: ByteMem, pub mapped: Mapped, pub status: Status, pub trace_log: ExeTrace }
impl State {
    /// Observed machine-level world trace (`s.trace()`).
    pub open(pub) fn trace(&self) -> (t: ExeTrace) ensures t == self.trace_log { self.trace_log }
}
/// Per-OS raw system-call register convention (`None` on macOS where raw `svc` is forbidden).
pub ghost struct SyscallConv { pub sysno_reg: Reg, pub arg_regs: Seq<Reg>, pub ret_reg: Reg, pub clobbered_regs: Seq<Reg> }
/// Shared ISA calling, frame, trap, and syscall convention record (`Isa::conv`).
pub ghost struct Conv {
    pub pc_reg: Reg, pub sp_reg: Reg, pub fp_reg: Reg, pub link_reg: Option<Reg>,
    pub arg_regs: Seq<Reg>, pub ret_regs: Seq<Reg>, pub indirect_ret_reg: Option<Reg>,
    pub abort_code_reg: Reg, pub probe_scratch_reg: Reg, pub callee_saved: Seq<Reg>,
    pub sp_align: Nat, pub red_zone: Nat, pub call_pushes_ret: bool,
    pub linux_syscall: Option<SyscallConv>, pub macos_syscall: Option<SyscallConv>,
}
/// All-zero register file.
pub open(pub) ghost fn regs_zero() -> (rf: RegFile) ensures reg_get(&rf, 0) == w_zero() { RegFile { read_fn: |_r: Reg| w_zero() } }
/// Reads the 64-bit word stored in register `r`.
pub open(pub) ghost fn reg_get(rf: &RegFile, r: Reg) -> (v: Word) ensures v == (rf.read_fn)(r) { (rf.read_fn)(r) }
/// Returns a register file identical to `rf` except `r` holds `v`.
pub open(pub) ghost fn reg_set(rf: RegFile, r: Reg, v: Word) -> (out: RegFile) ensures reg_get(&out, r) == v { let prev = rf.read_fn; RegFile { read_fn: move |q: Reg| if q == r { v } else { prev(q) } } }
/// Reads a sequence of registers in order from `rf`.
pub open(pub) ghost fn regs_read_many(rf: &RegFile, rs: Seq<Reg>) -> (vs: Seq<Word>) ensures vs.len() == rs.len() decreases rs.len() { if rs.len() == 0 { Seq::empty() } else { Seq::from([reg_get(rf, rs[0])]) ++ regs_read_many(rf, rs[1..]) } }
/// Writes `vs[i]` to `rs[i]` in order across `rf`.
pub open(pub) ghost fn regs_write_many(rf: RegFile, rs: Seq<Reg>, vs: Seq<Word>) -> (out: RegFile) ensures rs.len() == 0 ==> out == rf decreases rs.len() { if rs.len() == 0 || vs.len() == 0 { rf } else { regs_write_many(reg_set(rf, rs[0], vs[0]), rs[1..], vs[1..]) } }
/// All-zero byte memory.
pub open(pub) ghost fn mem_zero() -> (m: ByteMem) ensures byte_nat(mem_get_byte(&m, 0)) == 0 { ByteMem { read_fn: |_a: Nat| byte_of_nat(0) } }
/// Reads the byte at `a mod 2^64`.
pub open(pub) ghost fn mem_get_byte(m: &ByteMem, a: Nat) -> (b: Byte) ensures byte_nat(b) < 256 { (m.read_fn)(a % 2.pow(64)) }
/// Stores byte `b` at `a mod 2^64`.
pub open(pub) ghost fn mem_set_byte(m: ByteMem, a: Nat, b: Byte) -> (out: ByteMem) ensures mem_get_byte(&out, a) == b { let (k, prev) = (a % 2.pow(64), m.read_fn); ByteMem { read_fn: move |q: Nat| if (q % 2.pow(64)) == k { b } else { prev(q % 2.pow(64)) } } }
/// Recursive little-endian byte reader over `idx..count`.
pub open(pub) ghost fn mem_read_le_rec(m: &ByteMem, base: Nat, count: Nat, idx: Nat) -> (v: Nat) ensures idx >= count ==> v == 0 decreases count.saturating_sub(idx) { if idx >= count { 0 } else { nat_lor(nat_shl(byte_nat(mem_get_byte(m, base + idx)), 8 * idx), mem_read_le_rec(m, base, count, idx + 1)) } }
/// Recursive little-endian byte writer over `idx..count`.
pub open(pub) ghost fn mem_write_le_rec(m: ByteMem, base: Nat, val: Nat, count: Nat, idx: Nat) -> (out: ByteMem) ensures idx >= count ==> out == m decreases count.saturating_sub(idx) { if idx >= count { m } else { mem_write_le_rec(mem_set_byte(m, base + idx, byte_of_nat(nat_shr(val, 8 * idx) % 256)), base, val, count, idx + 1) } }
/// Little-endian read of `w_bytes(sz)` bytes at `addr`, zero-extended to `Word`.
pub open(pub) ghost fn mem_read(m: &ByteMem, sz: Size, addr: Word) -> (v: Word) ensures word_nat(v) < 2.pow(64) { word(mem_read_le_rec(m, word_nat(addr), w_bytes(sz), 0)) }
/// Little-endian write of the low `w_bytes(sz)` bytes of `val` at `addr`.
pub open(pub) ghost fn mem_write(m: ByteMem, sz: Size, addr: Word, val: Word) -> (out: ByteMem) ensures w_bytes(sz) >= 1 { mem_write_le_rec(m, word_nat(addr), word_nat(val), w_bytes(sz), 0) }
/// Reads `len` consecutive bytes starting at `base` as `Seq<u8>`.
pub open(pub) ghost fn mem_read_slice(m: &ByteMem, base: Nat, len: Nat) -> (bs: Seq<u8>) ensures bs.len() == len decreases len { if len == 0 { Seq::empty() } else { Seq::from([u8::narrow(byte_nat(mem_get_byte(m, base)))]) ++ mem_read_slice(m, base + 1, (len - 1) as Nat) } }
/// Writes `bytes` consecutively starting at `base`.
pub open(pub) ghost fn mem_write_slice(m: ByteMem, base: Nat, bytes: Seq<u8>) -> (out: ByteMem) ensures bytes.len() == 0 ==> out == m decreases bytes.len() { if bytes.len() == 0 { m } else { mem_write_slice(mem_set_byte(m, base, byte_of_nat(bytes[0] as Nat)), base + 1, bytes[1..]) } }
/// Applies a sequence of `MemWrite` slices in order to `m`.
pub open(pub) ghost fn mem_apply_writes(m: ByteMem, ws: Seq<MemWrite>) -> (out: ByteMem) ensures ws.len() == 0 ==> out == m decreases ws.len() { if ws.len() == 0 { m } else { mem_apply_writes(mem_write_slice(m, ws[0].base, ws[0].bytes), ws[1..]) } }
/// Writing register `r` does not disturb any distinct register `q != r`.
pub law reg_get_set_other(rf: RegFile, r: Reg, q: Reg, v: Word) requires r != q ensures reg_get(&reg_set(rf, r, v), q) == reg_get(&rf, q) by crush([reg_get, reg_set]);
