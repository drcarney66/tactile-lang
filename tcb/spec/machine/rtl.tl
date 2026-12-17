//! Simultaneous-effect register-transfer IR (`Rtl`) targeted by every ISA lift (`tcb/spec/machine/rtl.tl`).

use crate::spec::machine::mapped::{AccessCheck, AccessKind, check_access};
use crate::spec::machine::state::{Reg, State, mem_read, reg_get};
use crate::spec::machine::word::{Size, Word, w_add, w_add_carry, w_add_overflow, w_and, w_ashr, w_bool, w_bswap, w_bytes, w_clz, w_crc32, w_ctz, w_lshr, w_merge_low, w_mul, w_neg, w_not, w_or, w_parity8, w_popcnt, w_rbit, w_ror, w_sdiv, w_sext, w_shl, w_sign, w_slt, w_smulhi, w_srem, w_sub, w_sub_borrow, w_sub_overflow, w_trunc, w_trunc_nat, w_udiv, w_umod, w_umulhi, w_wide_div, w_xor, word_nat};

/// IEEE 802.3 reflected CRC-32 polynomial (`0xEDB8_8320`, A64 `crc32{b,h,w,x}`).
pub ghost const CRC32_IEEE_POLY: u32 = 0xedb88320u32;
/// Castagnoli reflected CRC-32C polynomial (`0x82F6_3B78`, A64 `crc32c*` and x86-64 `crc32`).
pub ghost const CRC32C_POLY: u32 = 0x82f63b78u32;
/// Unary width-parameterized word operators.
pub ghost enum UnOp { Not, Neg, Sext, Zext, IsZero, SignBit, Clz, Ctz, Popcnt, Parity8, Rbit, Bswap }
/// Binary width-parameterized word operators.
pub ghost enum BinOp { Add, Sub, Mul, UMulHi, SMulHi, UDiv, UMod, SDiv, SRem, And, Or, Xor, Shl, LShr, AShr, Ror, MergeLow, CmpEq, CmpNe, CmpUlt, CmpUle, CmpSlt, CmpSle, AddCarry, SubBorrow, AddOverflow, SubOverflow, Crc32, Crc32c }
/// Result selector for x86-64 double-width `DIV`/`IDIV` (`Quo`, `Rem`, or `Fault` predicate).
pub ghost enum WideDivPart { Quo, Rem, Fault }
/// Algebraic payload of a pure register-transfer expression (`Exp` pairs it with explicit `Nat` height).
pub ghost enum ExpNode { Imm(Word), Get(Reg), Un(UnOp, Size, Exp), Bin(BinOp, Size, Exp, Exp), WideDiv(WideDivPart, bool, Size, Exp, Exp, Exp), Ite(Exp, Exp, Exp), Read(Size, Exp) }
/// Pure register-transfer expression evaluated against pre-state `State` with `Nat` height `depth`.
pub ghost struct Exp { pub depth: Nat, pub node: ExpNode }
/// One simultaneous effect of an `Rtl` instruction.
pub ghost enum Eff { Set(Reg, Exp), Write(Size, Exp, Exp), TouchLoad(Size, Exp), Trap { pc: Exp, imm: u16, abort_arg: Exp }, FaultIf(Exp), Fault }
/// Call-site descriptor attached to `bl`/`blr` (A64) and `call` (x64) for extern interception.
pub ghost struct CallInfo { pub target: Exp, pub ret_pc: Exp, pub caller_sp: Exp }
/// System/call interaction kind of a lifted instruction.
pub ghost enum RtlKind { Normal, Call(CallInfo), Svc { next_pc: Exp } }
/// Simultaneous-effect register-transfer instruction produced by `Isa::lift`.
pub ghost struct Rtl { pub effects: Seq<Eff>, pub kind: RtlKind }
/// Result of evaluating an `Exp` against a pre-state (propagating `Load` `Fault`/`Exhausted`).
pub ghost enum EvalRes { Val(Word), Exhausted, Fault }
/// Constant immediate `Exp` of depth `0`.
pub open(pub) ghost fn exp_imm(w: Word) -> (e: Exp) ensures e.depth == 0 { Exp { depth: 0, node: ExpNode::Imm(w) } }
/// Register read `Exp` of depth `0`.
pub open(pub) ghost fn exp_get(r: Reg) -> (e: Exp) ensures e.depth == 0 { Exp { depth: 0, node: ExpNode::Get(r) } }
/// Unary operator `Exp` of depth `a.depth + 1`.
pub open(pub) ghost fn exp_un(op: UnOp, sz: Size, a: Exp) -> (e: Exp) ensures e.depth == a.depth + 1 { Exp { depth: a.depth + 1, node: ExpNode::Un(op, sz, a) } }
/// Binary operator `Exp` of depth `max(a.depth, b.depth) + 1`.
pub open(pub) ghost fn exp_bin(op: BinOp, sz: Size, a: Exp, b: Exp) -> (e: Exp) ensures e.depth > a.depth && e.depth > b.depth { Exp { depth: Nat::max(a.depth, b.depth) + 1, node: ExpNode::Bin(op, sz, a, b) } }
/// Wide-division `Exp` (`Quo`, `Rem`, or `Fault`) of depth `max(hi, lo, d) + 1`.
pub open(pub) ghost fn exp_wdiv(part: WideDivPart, sg: bool, sz: Size, hi: Exp, lo: Exp, d: Exp) -> (e: Exp) ensures e.depth > hi.depth && e.depth > lo.depth && e.depth > d.depth { Exp { depth: Nat::max(hi.depth, Nat::max(lo.depth, d.depth)) + 1, node: ExpNode::WideDiv(part, sg, sz, hi, lo, d) } }
/// Conditional `Exp` (`c != 0 ? t : f`) of depth `max(c, t, f) + 1`.
pub open(pub) ghost fn exp_ite(c: Exp, t: Exp, f: Exp) -> (e: Exp) ensures e.depth > c.depth && e.depth > t.depth && e.depth > f.depth { Exp { depth: Nat::max(c.depth, Nat::max(t.depth, f.depth)) + 1, node: ExpNode::Ite(c, t, f) } }
/// Memory load `Exp` of depth `addr.depth + 1`.
pub open(pub) ghost fn exp_read(sz: Size, addr: Exp) -> (e: Exp) ensures e.depth == addr.depth + 1 { Exp { depth: addr.depth + 1, node: ExpNode::Read(sz, addr) } }
/// Builds a normal `Rtl` instruction from simultaneous effects.
pub open(pub) ghost fn rtl_normal(effects: Seq<Eff>) -> (r: Rtl) ensures r.effects == effects && r.kind == RtlKind::Normal { Rtl { effects, kind: RtlKind::Normal } }
/// Builds a call `Rtl` instruction carrying both internal effects and extern `CallInfo`.
pub open(pub) ghost fn rtl_call(effects: Seq<Eff>, info: CallInfo) -> (r: Rtl) ensures r.effects == effects && r.kind == RtlKind::Call(info) { Rtl { effects, kind: RtlKind::Call(info) } }
/// Builds a system-call `Rtl` instruction advancing PC to `next_pc`.
pub open(pub) ghost fn rtl_svc(next_pc: Exp) -> (r: Rtl) ensures r.effects.len() == 0 && r.kind == (RtlKind::Svc { next_pc }) { Rtl { effects: Seq::empty(), kind: RtlKind::Svc { next_pc } } }
/// Builds a single-effect `Trap` `Rtl` instruction (`brk #imm16` / `ud2`).
pub open(pub) ghost fn rtl_trap(pc: Exp, imm: u16, abort_arg: Exp) -> (r: Rtl) ensures r.effects.len() == 1 && r.kind == RtlKind::Normal { rtl_normal(Seq::from([Eff::Trap { pc, imm, abort_arg }])) }
/// Builds an unconditionally faulting `Rtl` instruction.
pub open(pub) ghost fn rtl_fault() -> (r: Rtl) ensures r.effects.len() == 1 && r.kind == RtlKind::Normal { rtl_normal(Seq::from([Eff::Fault])) }
/// Evaluates unary word operator `op` at width `sz`.
pub open(pub) ghost fn eval_un(op: UnOp, sz: Size, a: Word) -> (r: Word) ensures word_nat(r) < 2.pow(64) { match op { UnOp::Not => w_not(sz, a), UnOp::Neg => w_neg(sz, a), UnOp::Sext => w_sext(sz, a), UnOp::Zext => w_trunc(sz, a), UnOp::IsZero => w_bool(w_trunc_nat(sz, a) == 0), UnOp::SignBit => w_bool(w_sign(sz, a) == 1), UnOp::Clz => w_clz(sz, a), UnOp::Ctz => w_ctz(sz, a), UnOp::Popcnt => w_popcnt(sz, a), UnOp::Parity8 => w_parity8(a), UnOp::Rbit => w_rbit(sz, a), UnOp::Bswap => w_bswap(sz, a) } }
/// Evaluates binary word operator `op` at width `sz`.
pub open(pub) ghost fn eval_bin(op: BinOp, sz: Size, a: Word, b: Word) -> (r: Word) ensures word_nat(r) < 2.pow(64) {
    match op {
        BinOp::Add => w_add(sz, a, b), BinOp::Sub => w_sub(sz, a, b), BinOp::Mul => w_mul(sz, a, b), BinOp::UMulHi => w_umulhi(sz, a, b), BinOp::SMulHi => w_smulhi(sz, a, b), BinOp::UDiv => w_udiv(sz, a, b), BinOp::UMod => w_umod(sz, a, b), BinOp::SDiv => w_sdiv(sz, a, b), BinOp::SRem => w_srem(sz, a, b),
        BinOp::And => w_and(sz, a, b), BinOp::Or => w_or(sz, a, b), BinOp::Xor => w_xor(sz, a, b), BinOp::Shl => w_shl(sz, a, b), BinOp::LShr => w_lshr(sz, a, b), BinOp::AShr => w_ashr(sz, a, b), BinOp::Ror => w_ror(sz, a, b), BinOp::MergeLow => w_merge_low(sz, a, b),
        BinOp::CmpEq => w_bool(w_trunc_nat(sz, a) == w_trunc_nat(sz, b)), BinOp::CmpNe => w_bool(w_trunc_nat(sz, a) != w_trunc_nat(sz, b)), BinOp::CmpUlt => w_bool(w_trunc_nat(sz, a) < w_trunc_nat(sz, b)), BinOp::CmpUle => w_bool(w_trunc_nat(sz, a) <= w_trunc_nat(sz, b)), BinOp::CmpSlt => w_bool(w_slt(sz, a, b)), BinOp::CmpSle => w_bool(!w_slt(sz, b, a)),
        BinOp::AddCarry => w_add_carry(sz, a, b), BinOp::SubBorrow => w_sub_borrow(sz, a, b), BinOp::AddOverflow => w_add_overflow(sz, a, b), BinOp::SubOverflow => w_sub_overflow(sz, a, b), BinOp::Crc32 => w_crc32(CRC32_IEEE_POLY, sz, a, b), BinOp::Crc32c => w_crc32(CRC32C_POLY, sz, a, b),
    }
}
/// Combines two failing `EvalRes` outcomes (`Fault` dominates `Exhausted`).
pub open(pub) ghost fn merge_err2(a: EvalRes, b: EvalRes) -> (res: EvalRes) ensures res == EvalRes::Fault || res == EvalRes::Exhausted { match (a, b) { (EvalRes::Fault, _) | (_, EvalRes::Fault) => EvalRes::Fault, _ => EvalRes::Exhausted } }
/// Evaluates `e` in pre-state `s`, checking every `Read` against `s.mapped` (`Fault` dominates `Exhausted`).
pub open(pub) ghost fn eval_exp(e: &Exp, s: &State) -> (res: EvalRes) ensures (match &e.node { ExpNode::Imm(w) => res == EvalRes::Val(*w), _ => true }) decreases e.depth {
    match &e.node {
        ExpNode::Imm(w) => EvalRes::Val(*w), ExpNode::Get(r) => EvalRes::Val(reg_get(&s.regs, *r)),
        ExpNode::Un(op, sz, a) => if a.depth >= e.depth { EvalRes::Fault } else { match eval_exp(a, s) { EvalRes::Val(va) => EvalRes::Val(eval_un(*op, *sz, va)), err => err } },
        ExpNode::Bin(op, sz, a, b) => if a.depth >= e.depth || b.depth >= e.depth { EvalRes::Fault } else { match (eval_exp(a, s), eval_exp(b, s)) { (EvalRes::Val(va), EvalRes::Val(vb)) => EvalRes::Val(eval_bin(*op, *sz, va, vb)), (ra, rb) => merge_err2(ra, rb) } },
        ExpNode::WideDiv(part, sg, sz, hi, lo, d) => if hi.depth >= e.depth || lo.depth >= e.depth || d.depth >= e.depth { EvalRes::Fault } else { match (eval_exp(hi, s), eval_exp(lo, s), eval_exp(d, s)) { (EvalRes::Val(vh), EvalRes::Val(vl), EvalRes::Val(vd)) => { let (q, r, flt) = w_wide_div(*sg, *sz, vh, vl, vd); EvalRes::Val(match part { WideDivPart::Quo => q, WideDivPart::Rem => r, WideDivPart::Fault => w_bool(flt) }) } (rh, rl, rd) => merge_err2(merge_err2(rh, rl), rd) } },
        ExpNode::Ite(c, t, f) => if c.depth >= e.depth || t.depth >= e.depth || f.depth >= e.depth { EvalRes::Fault } else { match eval_exp(c, s) { EvalRes::Val(vc) => if word_nat(vc) != 0 { eval_exp(t, s) } else { eval_exp(f, s) }, err => err } },
        ExpNode::Read(sz, addr) => if addr.depth >= e.depth { EvalRes::Fault } else { match eval_exp(addr, s) { EvalRes::Val(va) => match check_access(&s.mapped, AccessKind::Load, va, w_bytes(*sz)) { AccessCheck::Ok => EvalRes::Val(mem_read(&s.mem, *sz, va)), AccessCheck::Exhausted => EvalRes::Exhausted, AccessCheck::Fault => EvalRes::Fault }, err => err } },
    }
}
