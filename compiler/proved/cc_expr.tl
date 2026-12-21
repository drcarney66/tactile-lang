//! A compiler from expressions over `u64` parameters and constants, with `+`, `-`, `wrapping_add`,
//! the six comparisons, `if`, `let`, a bounded `fold` and reads of a `&[u32]` argument, to x86_64
//! machine code, proven correct by contracts.
//!
//! The input is the expression in postfix order (`tags`: 0 constant, 1 parameter, 2 add, 3 sub,
//! 4 comparison, 5 to 7 `if`, 8 and 9 `let`, 10 to 13 `fold`, 14 an element of the slice, 15
//! `wrapping_add`;
//! `vals`: the constant, the parameter index, which comparison, in the order `<`, `<=`, `>`,
//! `>=`, `==`, `!=`, or how far down the stack a bound value is). A slice is the first argument,
//! its address in `rdi` and its length in `rsi`, which is parameter 1.
//! `compile` returns code that a System V caller can call with up to six `u64` arguments: it
//! returns the value of the expression, or stops on `ud2` where the expression traps. That is
//! `X64.Cc.Correct` of `machine/lean/X64/CcStatement.lean`; every function here carries its part
//! of it by contract and the composition is checked by the kernels. Nothing is certified per
//! output.
//!
//! `compile_sum` is M1 on this route: the code of `sum_u32_widened` returns `SumSpec.sumList`.
//! That is `X64.Cc.SumsU32` of `machine/lean/X64/CcSumStatement.lean`.

use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u64, usize};
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::cmp::View;

/// `code` computes every expression `(tags, vals)` encodes.
#[kernel("X64.Cc.Correct", contract)]
pub ghost fn correct(code: Seq<u8>, tags: Seq<u8>, vals: Seq<u64>) -> Prop;

/// `(tags, vals)` is `sum_u32_widened`.
#[kernel("X64.Cc.SumProgram", contract)]
pub ghost fn sum_program(tags: Seq<u8>, vals: Seq<u64>) -> Prop;

/// `code` returns `SumSpec.sumList` of its slice.
#[kernel("X64.Cc.SumsU32", contract)]
pub ghost fn sums_u32(code: Seq<u8>) -> Prop;

/// `code` returns what the Core0 program `tlc --emit-core` prints for `sum_u32_widened` returns.
#[kernel("X64.Cc.AgreesWithCore0", contract)]
pub ghost fn agrees_with_core0(code: Seq<u8>) -> Prop;

/// `code` is the code of the first `n` entries.
#[kernel("X64.Cc.Body", contract)]
pub ghost fn body(tags: Seq<u8>, vals: Seq<u64>, n: Nat, code: Seq<u8>) -> Prop;

/// `out` is `code` followed by the code of the entry `(t, v)`.
#[kernel("X64.Cc.OpStep", contract)]
pub ghost fn op_step(t: u8, v: u64, code: Seq<u8>, out: Seq<u8>) -> Prop;

#[kernel("X64.Cc.Body.nil", contract)]
law body_nil(tags: Seq<u8>, vals: Seq<u64>)
    ensures body(tags, vals, 0, Seq::empty().push(0x45u8).push(0x31u8).push(0xDBu8));

#[kernel("X64.Cc.Body.step", contract)]
law body_step(tags: Seq<u8>, vals: Seq<u64>, n: Nat, code: Seq<u8>, out: Seq<u8>)
    requires body(tags, vals, n, code)
    requires n < tags.len()
    requires op_step(tags.index_at(n), vals.index_at(n), code, out)
    ensures body(tags, vals, n + 1, out);

#[kernel("X64.Cc.Correct.of_body", contract)]
law correct_of_body(tags: Seq<u8>, vals: Seq<u64>, n: Nat, code: Seq<u8>, out: Seq<u8>)
    requires body(tags, vals, n, code)
    requires n == tags.len()
    requires out == code.push(0x58u8).push(0xC3u8)
    ensures correct(out, tags, vals);

#[kernel("X64.Cc.OpStep.const", contract)]
law op_const(t: u8, v: u64, code: Seq<u8>, out: Seq<u8>)
    requires t == 0u8
    requires out == code.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(11u8).push(0x48u8).push(0xB8u8).push(u8::truncate(v)).push(u8::truncate(v / 256u64))
        .push(u8::truncate(v / 65536u64)).push(u8::truncate(v / 16777216u64))
        .push(u8::truncate(v / 4294967296u64)).push(u8::truncate(v / 1099511627776u64))
        .push(u8::truncate(v / 281474976710656u64)).push(u8::truncate((v / 72057594037927936u64) % 256u64))
        .push(0x50u8)
    ensures op_step(t, v, code, out);

#[kernel("X64.Cc.OpStep.param0", contract)]
law op_param0(t: u8, v: u64, code: Seq<u8>, out: Seq<u8>)
    requires t == 1u8
    requires v == 0u64
    requires out == code.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(1u8).push(0x57u8)
    ensures op_step(t, v, code, out);

#[kernel("X64.Cc.OpStep.param1", contract)]
law op_param1(t: u8, v: u64, code: Seq<u8>, out: Seq<u8>)
    requires t == 1u8
    requires v == 1u64
    requires out == code.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(1u8).push(0x56u8)
    ensures op_step(t, v, code, out);

#[kernel("X64.Cc.OpStep.param2", contract)]
law op_param2(t: u8, v: u64, code: Seq<u8>, out: Seq<u8>)
    requires t == 1u8
    requires v == 2u64
    requires out == code.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(1u8).push(0x52u8)
    ensures op_step(t, v, code, out);

#[kernel("X64.Cc.OpStep.param3", contract)]
law op_param3(t: u8, v: u64, code: Seq<u8>, out: Seq<u8>)
    requires t == 1u8
    requires v == 3u64
    requires out == code.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(1u8).push(0x51u8)
    ensures op_step(t, v, code, out);

#[kernel("X64.Cc.OpStep.param4", contract)]
law op_param4(t: u8, v: u64, code: Seq<u8>, out: Seq<u8>)
    requires t == 1u8
    requires v == 4u64
    requires out == code.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(2u8).push(0x41u8).push(0x50u8)
    ensures op_step(t, v, code, out);

#[kernel("X64.Cc.OpStep.param5", contract)]
law op_param5(t: u8, v: u64, code: Seq<u8>, out: Seq<u8>)
    requires t == 1u8
    requires v != 0u64
    requires v != 1u64
    requires v != 2u64
    requires v != 3u64
    requires v != 4u64
    requires out == code.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(2u8).push(0x41u8).push(0x51u8)
    ensures op_step(t, v, code, out);

#[kernel("X64.Cc.OpStep.add", contract)]
law op_add(t: u8, v: u64, code: Seq<u8>, out: Seq<u8>)
    requires t != 0u8
    requires t != 1u8
    requires t != 3u8
    requires t != 4u8
    requires t != 5u8
    requires t != 6u8
    requires t != 7u8
    requires t != 8u8
    requires t != 9u8
    requires t != 10u8
    requires t != 11u8
    requires t != 12u8
    requires t != 13u8
    requires t != 14u8
    requires t != 15u8
    requires out == code.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(11u8).push(0x41u8).push(0x5Au8).push(0x58u8).push(0x4Cu8).push(0x01u8).push(0xD0u8)
        .push(0x73u8).push(0x02u8).push(0x0Fu8).push(0x0Bu8).push(0x50u8)
    ensures op_step(t, v, code, out);

#[kernel("X64.Cc.OpStep.wadd", contract)]
law op_wadd(t: u8, v: u64, code: Seq<u8>, out: Seq<u8>)
    requires t == 15u8
    requires out == code.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(7u8).push(0x41u8).push(0x5Au8).push(0x58u8).push(0x4Cu8).push(0x01u8).push(0xD0u8).push(0x50u8)
    ensures op_step(t, v, code, out);

#[kernel("X64.Cc.Correct.sums_u32", contract)]
law sums_of_correct(code: Seq<u8>, tags: Seq<u8>, vals: Seq<u64>)
    requires correct(code, tags, vals)
    requires sum_program(tags, vals)
    ensures sums_u32(code);

#[kernel("X64.Cc.SumsU32.agrees_with_core0", contract)]
law core_of_sums(code: Seq<u8>)
    requires sums_u32(code)
    ensures agrees_with_core0(code);

#[kernel("X64.Cc.OpStep.sub", contract)]
law op_sub(t: u8, v: u64, code: Seq<u8>, out: Seq<u8>)
    requires t == 3u8
    requires out == code.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(11u8).push(0x41u8).push(0x5Au8).push(0x58u8).push(0x4Cu8).push(0x29u8).push(0xD0u8)
        .push(0x73u8).push(0x02u8).push(0x0Fu8).push(0x0Bu8).push(0x50u8)
    ensures op_step(t, v, code, out);

#[kernel("X64.Cc.OpStep.lt", contract)]
law op_lt(t: u8, v: u64, code: Seq<u8>, out: Seq<u8>)
    requires t == 4u8
    requires v == 0u64
    requires out == code.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(13u8).push(0x41u8).push(0x5Au8).push(0x58u8).push(0x4Cu8).push(0x39u8).push(0xD0u8)
        .push(0x0Fu8).push(0x92u8).push(0xC0u8).push(0x0Fu8).push(0xB6u8).push(0xC0u8).push(0x50u8)
    ensures op_step(t, v, code, out);

#[kernel("X64.Cc.OpStep.le", contract)]
law op_le(t: u8, v: u64, code: Seq<u8>, out: Seq<u8>)
    requires t == 4u8
    requires v == 1u64
    requires out == code.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(13u8).push(0x41u8).push(0x5Au8).push(0x58u8).push(0x4Cu8).push(0x39u8).push(0xD0u8)
        .push(0x0Fu8).push(0x96u8).push(0xC0u8).push(0x0Fu8).push(0xB6u8).push(0xC0u8).push(0x50u8)
    ensures op_step(t, v, code, out);

#[kernel("X64.Cc.OpStep.gt", contract)]
law op_gt(t: u8, v: u64, code: Seq<u8>, out: Seq<u8>)
    requires t == 4u8
    requires v == 2u64
    requires out == code.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(13u8).push(0x41u8).push(0x5Au8).push(0x58u8).push(0x4Cu8).push(0x39u8).push(0xD0u8)
        .push(0x0Fu8).push(0x97u8).push(0xC0u8).push(0x0Fu8).push(0xB6u8).push(0xC0u8).push(0x50u8)
    ensures op_step(t, v, code, out);

#[kernel("X64.Cc.OpStep.ge", contract)]
law op_ge(t: u8, v: u64, code: Seq<u8>, out: Seq<u8>)
    requires t == 4u8
    requires v == 3u64
    requires out == code.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(13u8).push(0x41u8).push(0x5Au8).push(0x58u8).push(0x4Cu8).push(0x39u8).push(0xD0u8)
        .push(0x0Fu8).push(0x93u8).push(0xC0u8).push(0x0Fu8).push(0xB6u8).push(0xC0u8).push(0x50u8)
    ensures op_step(t, v, code, out);

#[kernel("X64.Cc.OpStep.eq", contract)]
law op_eq(t: u8, v: u64, code: Seq<u8>, out: Seq<u8>)
    requires t == 4u8
    requires v == 4u64
    requires out == code.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(13u8).push(0x41u8).push(0x5Au8).push(0x58u8).push(0x4Cu8).push(0x39u8).push(0xD0u8)
        .push(0x0Fu8).push(0x94u8).push(0xC0u8).push(0x0Fu8).push(0xB6u8).push(0xC0u8).push(0x50u8)
    ensures op_step(t, v, code, out);

#[kernel("X64.Cc.OpStep.ne", contract)]
law op_ne(t: u8, v: u64, code: Seq<u8>, out: Seq<u8>)
    requires t == 4u8
    requires v != 0u64
    requires v != 1u64
    requires v != 2u64
    requires v != 3u64
    requires v != 4u64
    requires out == code.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(13u8).push(0x41u8).push(0x5Au8).push(0x58u8).push(0x4Cu8).push(0x39u8).push(0xD0u8)
        .push(0x0Fu8).push(0x95u8).push(0xC0u8).push(0x0Fu8).push(0xB6u8).push(0xC0u8).push(0x50u8)
    ensures op_step(t, v, code, out);

#[kernel("X64.Cc.OpStep.ite", contract)]
law op_ite(t: u8, v: u64, code: Seq<u8>, mid: Seq<u8>, out: Seq<u8>)
    requires t == 5u8
    requires mid == code.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x74u8).push(0x09u8).push(0x49u8).push(0x83u8).push(0xC3u8).push(0x01u8).push(0xE9u8).push(0x0Cu8).push(0x00u8).push(0x00u8)
    requires out == mid.push(0x00u8).push(0x58u8).push(0x48u8).push(0x85u8).push(0xC0u8).push(0x75u8).push(0x06u8).push(0x41u8).push(0xBBu8).push(0x01u8).push(0x00u8).push(0x00u8).push(0x00u8)
    ensures op_step(t, v, code, out);

#[kernel("X64.Cc.OpStep.else_", contract)]
law op_else_(t: u8, v: u64, code: Seq<u8>, mid: Seq<u8>, out: Seq<u8>)
    requires t == 6u8
    requires mid == code.push(0x49u8).push(0x83u8).push(0xFBu8).push(0x01u8).push(0x77u8).push(0x10u8).push(0x74u8).push(0x0Bu8).push(0x41u8).push(0xBBu8).push(0x01u8)
    requires out == mid.push(0x00u8).push(0x00u8).push(0x00u8).push(0xE9u8).push(0x03u8).push(0x00u8).push(0x00u8).push(0x00u8).push(0x45u8).push(0x31u8).push(0xDBu8)
    ensures op_step(t, v, code, out);

#[kernel("X64.Cc.OpStep.fi", contract)]
law op_fi(t: u8, v: u64, code: Seq<u8>, out: Seq<u8>)
    requires t == 7u8
    requires out == code.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x74u8).push(0x04u8).push(0x49u8)
        .push(0x83u8).push(0xEBu8).push(0x01u8)
    ensures op_step(t, v, code, out);

#[kernel("X64.Cc.OpStep.setup", contract)]
law op_setup(t: u8, v: u64, code: Seq<u8>, out: Seq<u8>)
    requires t == 10u8
    requires out == code.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(7u8).push(0x41u8).push(0x5Au8).push(0x31u8).push(0xC0u8).push(0x50u8).push(0x41u8).push(0x52u8)
    ensures op_step(t, v, code, out);

/// `out` is `code` followed by the head of a `fold` after its first 15 bytes.
#[kernel("X64.Cc.EnterTail", contract)]
pub ghost fn enter_tail(code: Seq<u8>, out: Seq<u8>) -> Prop;

#[kernel("X64.Cc.EnterTail.of", contract)]
law enter_tail_of(code: Seq<u8>, mid: Seq<u8>, out: Seq<u8>)
    requires mid == code.push(0x8Bu8).push(0x44u8).push(0x24u8).push(0x08u8).push(0x4Cu8).push(0x8Bu8).push(0x54u8).push(0x24u8).push(0x10u8).push(0x4Cu8).push(0x39u8).push(0xD0u8).push(0x72u8).push(0x0Bu8).push(0x41u8)
    requires out == mid.push(0xBBu8).push(0x01u8).push(0x00u8).push(0x00u8).push(0x00u8).push(0xE9u8).push(0x15u8).push(0x00u8).push(0x00u8).push(0x00u8).push(0xE8u8).push(0x10u8).push(0x00u8).push(0x00u8).push(0x00u8)
    ensures enter_tail(code, out);

#[kernel("X64.Cc.OpStep.enter", contract)]
law op_enter(t: u8, v: u64, code: Seq<u8>, mid: Seq<u8>, out: Seq<u8>)
    requires t == 11u8
    requires mid == code.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x74u8).push(0x09u8).push(0x49u8).push(0x83u8).push(0xC3u8).push(0x01u8).push(0xE9u8).push(0x2Fu8).push(0x00u8).push(0x00u8).push(0x00u8).push(0x48u8)
    requires enter_tail(mid, out)
    ensures op_step(t, v, code, out);

#[kernel("X64.Cc.OpStep.next", contract)]
law op_next(t: u8, v: u64, code: Seq<u8>, out: Seq<u8>)
    requires t == 12u8
    requires out == code.push(0x41u8).push(0x5Au8).push(0x41u8).push(0x5Au8).push(0x49u8).push(0x83u8).push(0xC2u8).push(0x01u8).push(0x41u8).push(0x52u8).push(0x50u8).push(0xE9u8).push(0xD1u8).push(0xFFu8).push(0xFFu8).push(0xFFu8)
    ensures op_step(t, v, code, out);

#[kernel("X64.Cc.OpStep.close", contract)]
law op_close(t: u8, v: u64, code: Seq<u8>, mid: Seq<u8>, out: Seq<u8>)
    requires t == 13u8
    requires mid == code.push(0x49u8).push(0x83u8).push(0xFBu8).push(0x01u8).push(0x77u8).push(0x0Au8).push(0x74u8).push(0x02u8).push(0x58u8).push(0xC3u8)
    requires out == mid.push(0x58u8).push(0x41u8).push(0x5Au8).push(0x41u8).push(0x5Au8).push(0x50u8).push(0x49u8).push(0x83u8).push(0xEBu8).push(0x01u8)
    ensures op_step(t, v, code, out);

#[kernel("X64.Cc.OpStep.get", contract)]
law op_get(t: u8, v: u64, code: Seq<u8>, mid: Seq<u8>, out: Seq<u8>)
    requires t == 14u8
    requires mid == code.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(20u8).push(0x58u8).push(0x48u8).push(0x39u8).push(0xF0u8).push(0x72u8).push(0x02u8).push(0x0Fu8).push(0x0Bu8)
    requires out == mid.push(0x48u8).push(0x01u8).push(0xC0u8).push(0x48u8).push(0x01u8).push(0xC0u8).push(0x48u8).push(0x01u8).push(0xF8u8).push(0x8Bu8).push(0x00u8).push(0x50u8)
    ensures op_step(t, v, code, out);

/// `test r11, r11; jnz +n`: skips an operator's `n` bytes while an `if` is skipping.
#[kernel("X64.Cc.OpStep.second", contract)]
law op_second(t: u8, v: u64, code: Seq<u8>, out: Seq<u8>)
    requires t == 8u8
    requires out == code.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(4u8).push(0x58u8).push(0x41u8).push(0x5Au8).push(0x50u8)
    ensures op_step(t, v, code, out);

#[kernel("X64.Cc.OpStep.var", contract)]
law op_var(t: u8, v: u64, code: Seq<u8>, mid: Seq<u8>, out: Seq<u8>)
    requires t == 9u8
    requires mid == code.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(26u8).push(0x48u8).push(0xB8u8).push(u8::truncate(v)).push(u8::truncate(v / 256u64)).push(u8::truncate(v / 65536u64)).push(u8::truncate(v / 16777216u64)).push(u8::truncate(v / 4294967296u64)).push(u8::truncate(v / 1099511627776u64)).push(u8::truncate(v / 281474976710656u64)).push(u8::truncate((v / 72057594037927936u64) % 256u64))
    requires out == mid.push(0x48u8).push(0x01u8).push(0xC0u8).push(0x48u8).push(0x01u8).push(0xC0u8).push(0x48u8).push(0x01u8).push(0xC0u8).push(0x48u8).push(0x01u8).push(0xE0u8).push(0x48u8).push(0x8Bu8).push(0x00u8).push(0x50u8)
    ensures op_step(t, v, code, out);

fn emit_guard(code: Vec<u8>, n: u8) -> (out: Vec<u8>) with Alloc
    ensures out.view() == code.view().push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(n)
{
    let mut out = code;
    out.push(0x4Du8);
    out.push(0x85u8);
    out.push(0xDBu8);
    out.push(0x75u8);
    out.push(n);
    out
}

/// `mov rax, v; push rax`
fn emit_const(code: Vec<u8>, t: u8, v: u64) -> (out: Vec<u8>) with Alloc
    requires t == 0u8
    ensures op_step(t, v, code.view(), out.view())
{
    let ghost c0 = code.view();
    let mut out = emit_guard(code, 11u8);
    out.push(0x48u8);
    out.push(0xB8u8);
    out.push(u8::truncate(v));
    out.push(u8::truncate(v / 256u64));
    out.push(u8::truncate(v / 65536u64));
    out.push(u8::truncate(v / 16777216u64));
    out.push(u8::truncate(v / 4294967296u64));
    out.push(u8::truncate(v / 1099511627776u64));
    out.push(u8::truncate(v / 281474976710656u64));
    out.push(u8::truncate(v / 72057594037927936u64));
    out.push(0x50u8);
    assert(op_step(t, v, c0, out.view())) by {
        op_const(t, v, c0, out.view());
        by crush
    };
    out
}

/// `push` of argument register `v` (rdi, rsi, rdx, rcx, r8, r9).
fn emit_param(code: Vec<u8>, t: u8, v: u64) -> (out: Vec<u8>) with Alloc
    requires t == 1u8
    ensures op_step(t, v, code.view(), out.view())
{
    let ghost c0 = code.view();
    let mut out = code;
    if v == 0u64 {
        out = emit_guard(out, 1u8);
        out.push(0x57u8);
        assert(op_step(t, v, c0, out.view())) by { op_param0(t, v, c0, out.view()); by crush };
    } else if v == 1u64 {
        out = emit_guard(out, 1u8);
        out.push(0x56u8);
        assert(op_step(t, v, c0, out.view())) by { op_param1(t, v, c0, out.view()); by crush };
    } else if v == 2u64 {
        out = emit_guard(out, 1u8);
        out.push(0x52u8);
        assert(op_step(t, v, c0, out.view())) by { op_param2(t, v, c0, out.view()); by crush };
    } else if v == 3u64 {
        out = emit_guard(out, 1u8);
        out.push(0x51u8);
        assert(op_step(t, v, c0, out.view())) by { op_param3(t, v, c0, out.view()); by crush };
    } else if v == 4u64 {
        out = emit_guard(out, 2u8);
        out.push(0x41u8);
        out.push(0x50u8);
        assert(op_step(t, v, c0, out.view())) by { op_param4(t, v, c0, out.view()); by crush };
    } else {
        out = emit_guard(out, 2u8);
        out.push(0x41u8);
        out.push(0x51u8);
        assert(op_step(t, v, c0, out.view())) by { op_param5(t, v, c0, out.view()); by crush };
    }
    out
}

/// `pop r10; pop rax; add rax, r10; jnc +2; ud2; push rax`
fn emit_add(code: Vec<u8>, t: u8, v: u64) -> (out: Vec<u8>) with Alloc
    requires t != 0u8
    requires t != 1u8
    requires t != 3u8
    requires t != 4u8
    requires t != 5u8
    requires t != 6u8
    requires t != 7u8
    requires t != 8u8
    requires t != 9u8
    requires t != 10u8
    requires t != 11u8
    requires t != 12u8
    requires t != 13u8
    requires t != 14u8
    requires t != 15u8
    ensures op_step(t, v, code.view(), out.view())
{
    let ghost c0 = code.view();
    let mut out = emit_guard(code, 11u8);
    out.push(0x41u8);
    out.push(0x5Au8);
    out.push(0x58u8);
    out.push(0x4Cu8);
    out.push(0x01u8);
    out.push(0xD0u8);
    out.push(0x73u8);
    out.push(0x02u8);
    out.push(0x0Fu8);
    out.push(0x0Bu8);
    out.push(0x50u8);
    assert(op_step(t, v, c0, out.view())) by { op_add(t, v, c0, out.view()); by crush };
    out
}

/// `pop r10; pop rax; sub rax, r10; jnc +2; ud2; push rax`: `sub` sets the carry on a borrow.
fn emit_sub(code: Vec<u8>, t: u8, v: u64) -> (out: Vec<u8>) with Alloc
    requires t == 3u8
    ensures op_step(t, v, code.view(), out.view())
{
    let ghost c0 = code.view();
    let mut out = emit_guard(code, 11u8);
    out.push(0x41u8);
    out.push(0x5Au8);
    out.push(0x58u8);
    out.push(0x4Cu8);
    out.push(0x29u8);
    out.push(0xD0u8);
    out.push(0x73u8);
    out.push(0x02u8);
    out.push(0x0Fu8);
    out.push(0x0Bu8);
    out.push(0x50u8);
    assert(op_step(t, v, c0, out.view())) by { op_sub(t, v, c0, out.view()); by crush };
    out
}

/// `pop r10; pop rax; cmp rax, r10; setcc al; movzx eax, al; push rax`, where `set` is the
/// second opcode byte of the `setcc`.
fn emit_setcc(code: Vec<u8>, set: u8) -> (out: Vec<u8>) with Alloc
    ensures out.view() == code.view().push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(13u8).push(0x41u8).push(0x5Au8).push(0x58u8).push(0x4Cu8)
        .push(0x39u8).push(0xD0u8)
        .push(0x0Fu8).push(set).push(0xC0u8).push(0x0Fu8).push(0xB6u8).push(0xC0u8).push(0x50u8)
{
    let mut out = emit_guard(code, 13u8);
    out.push(0x41u8);
    out.push(0x5Au8);
    out.push(0x58u8);
    out.push(0x4Cu8);
    out.push(0x39u8);
    out.push(0xD0u8);
    out.push(0x0Fu8);
    out.push(set);
    out.push(0xC0u8);
    out.push(0x0Fu8);
    out.push(0xB6u8);
    out.push(0xC0u8);
    out.push(0x50u8);
    out
}

/// The comparison `v` (`<`, `<=`, `>`, `>=`, `==`, `!=`, unsigned): `setb`, `setbe`, `seta`,
/// `setae`, `sete`, `setne`.
fn emit_cmp(code: Vec<u8>, t: u8, v: u64) -> (out: Vec<u8>) with Alloc
    requires t == 4u8
    ensures op_step(t, v, code.view(), out.view())
{
    let ghost c0 = code.view();
    if v == 0u64 {
        let out = emit_setcc(code, 0x92u8);
        assert(op_step(t, v, c0, out.view())) by { op_lt(t, v, c0, out.view()); by crush };
        out
    } else if v == 1u64 {
        let out = emit_setcc(code, 0x96u8);
        assert(op_step(t, v, c0, out.view())) by { op_le(t, v, c0, out.view()); by crush };
        out
    } else if v == 2u64 {
        let out = emit_setcc(code, 0x97u8);
        assert(op_step(t, v, c0, out.view())) by { op_gt(t, v, c0, out.view()); by crush };
        out
    } else if v == 3u64 {
        let out = emit_setcc(code, 0x93u8);
        assert(op_step(t, v, c0, out.view())) by { op_ge(t, v, c0, out.view()); by crush };
        out
    } else if v == 4u64 {
        let out = emit_setcc(code, 0x94u8);
        assert(op_step(t, v, c0, out.view())) by { op_eq(t, v, c0, out.view()); by crush };
        out
    } else {
        let out = emit_setcc(code, 0x95u8);
        assert(op_step(t, v, c0, out.view())) by { op_ne(t, v, c0, out.view()); by crush };
        out
    }
}

/// `if`'s code in two halves. `op_ite` takes the sequence between them, as one chain of 26 pushes
/// is deeper than a specification may be. Each half states its chain as the law does, because
/// `crush` does not match 26 appends against it.
fn push_if_head(code: Vec<u8>) -> (out: Vec<u8>) with Alloc
    ensures out.view() == code.view().push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x74u8).push(0x09u8).push(0x49u8).push(0x83u8).push(0xC3u8).push(0x01u8).push(0xE9u8).push(0x0Cu8).push(0x00u8).push(0x00u8)
{
    let mut out = code;
    out.push(0x4Du8);
    out.push(0x85u8);
    out.push(0xDBu8);
    out.push(0x74u8);
    out.push(0x09u8);
    out.push(0x49u8);
    out.push(0x83u8);
    out.push(0xC3u8);
    out.push(0x01u8);
    out.push(0xE9u8);
    out.push(0x0Cu8);
    out.push(0x00u8);
    out.push(0x00u8);
    out
}

fn push_if_tail(code: Vec<u8>) -> (out: Vec<u8>) with Alloc
    ensures out.view() == code.view().push(0x00u8).push(0x58u8).push(0x48u8).push(0x85u8).push(0xC0u8).push(0x75u8).push(0x06u8).push(0x41u8).push(0xBBu8).push(0x01u8).push(0x00u8).push(0x00u8).push(0x00u8)
{
    let mut out = code;
    out.push(0x00u8);
    out.push(0x58u8);
    out.push(0x48u8);
    out.push(0x85u8);
    out.push(0xC0u8);
    out.push(0x75u8);
    out.push(0x06u8);
    out.push(0x41u8);
    out.push(0xBBu8);
    out.push(0x01u8);
    out.push(0x00u8);
    out.push(0x00u8);
    out.push(0x00u8);
    out
}

/// `if`: unless skipping, pops the condition and skips the branch if it is 0; else one level
/// deeper.
fn emit_ite(code: Vec<u8>, t: u8, v: u64) -> (out: Vec<u8>) with Alloc
    requires t == 5u8
    ensures op_step(t, v, code.view(), out.view())
{
    let ghost c0 = code.view();
    let mid = push_if_head(code);
    let out = push_if_tail(mid);
    assert(op_step(t, v, c0, out.view())) by {
        op_ite(t, v, c0, c0.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x74u8).push(0x09u8).push(0x49u8).push(0x83u8).push(0xC3u8).push(0x01u8).push(0xE9u8).push(0x0Cu8).push(0x00u8).push(0x00u8), out.view());
        by crush
    };
    out
}

/// `else`'s code in two halves, as `if`'s is.
fn push_else_head(code: Vec<u8>) -> (out: Vec<u8>) with Alloc
    ensures out.view() == code.view().push(0x49u8).push(0x83u8).push(0xFBu8).push(0x01u8).push(0x77u8).push(0x10u8).push(0x74u8).push(0x0Bu8).push(0x41u8).push(0xBBu8).push(0x01u8)
{
    let mut out = code;
    out.push(0x49u8);
    out.push(0x83u8);
    out.push(0xFBu8);
    out.push(0x01u8);
    out.push(0x77u8);
    out.push(0x10u8);
    out.push(0x74u8);
    out.push(0x0Bu8);
    out.push(0x41u8);
    out.push(0xBBu8);
    out.push(0x01u8);
    out
}

fn push_else_tail(code: Vec<u8>) -> (out: Vec<u8>) with Alloc
    ensures out.view() == code.view().push(0x00u8).push(0x00u8).push(0x00u8).push(0xE9u8).push(0x03u8).push(0x00u8).push(0x00u8).push(0x00u8).push(0x45u8).push(0x31u8).push(0xDBu8)
{
    let mut out = code;
    out.push(0x00u8);
    out.push(0x00u8);
    out.push(0x00u8);
    out.push(0xE9u8);
    out.push(0x03u8);
    out.push(0x00u8);
    out.push(0x00u8);
    out.push(0x00u8);
    out.push(0x45u8);
    out.push(0x31u8);
    out.push(0xDBu8);
    out
}

/// `else`: toggles between running and skipping at this level.
fn emit_else_(code: Vec<u8>, t: u8, v: u64) -> (out: Vec<u8>) with Alloc
    requires t == 6u8
    ensures op_step(t, v, code.view(), out.view())
{
    let ghost c0 = code.view();
    let mid = push_else_head(code);
    let out = push_else_tail(mid);
    assert(op_step(t, v, c0, out.view())) by {
        op_else_(t, v, c0, c0.push(0x49u8).push(0x83u8).push(0xFBu8).push(0x01u8).push(0x77u8).push(0x10u8).push(0x74u8).push(0x0Bu8).push(0x41u8).push(0xBBu8).push(0x01u8), out.view());
        by crush
    };
    out
}

/// `end`: one level less skipped.
fn emit_fi(code: Vec<u8>, t: u8, v: u64) -> (out: Vec<u8>) with Alloc
    requires t == 7u8
    ensures op_step(t, v, code.view(), out.view())
{
    let ghost c0 = code.view();
    let mut out = code;
    out.push(0x4Du8);
    out.push(0x85u8);
    out.push(0xDBu8);
    out.push(0x74u8);
    out.push(0x04u8);
    out.push(0x49u8);
    out.push(0x83u8);
    out.push(0xEBu8);
    out.push(0x01u8);
    assert(op_step(t, v, c0, out.view())) by { op_fi(t, v, c0, out.view()); by crush };
    out
}

/// The end of a `let`: `pop rax; pop r10; push rax`, the body's value in place of the bound one.
fn emit_second(code: Vec<u8>, t: u8, v: u64) -> (out: Vec<u8>) with Alloc
    requires t == 8u8
    ensures op_step(t, v, code.view(), out.view())
{
    let ghost c0 = code.view();
    let mut out = emit_guard(code, 4u8);
    out.push(0x58u8);
    out.push(0x41u8);
    out.push(0x5Au8);
    out.push(0x50u8);
    assert(op_step(t, v, c0, out.view())) by { op_second(t, v, c0, out.view()); by crush };
    out
}

/// `var`'s code in two halves, as `if`'s is: the guard and `movabs rax, v` first.
fn push_var_head(code: Vec<u8>, v: u64) -> (out: Vec<u8>) with Alloc
    ensures out.view() == code.view().push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(26u8).push(0x48u8).push(0xB8u8).push(u8::truncate(v)).push(u8::truncate(v / 256u64)).push(u8::truncate(v / 65536u64)).push(u8::truncate(v / 16777216u64)).push(u8::truncate(v / 4294967296u64)).push(u8::truncate(v / 1099511627776u64)).push(u8::truncate(v / 281474976710656u64)).push(u8::truncate(v / 72057594037927936u64))
{
    let mut out = emit_guard(code, 26u8);
    out.push(0x48u8);
    out.push(0xB8u8);
    out.push(u8::truncate(v));
    out.push(u8::truncate(v / 256u64));
    out.push(u8::truncate(v / 65536u64));
    out.push(u8::truncate(v / 16777216u64));
    out.push(u8::truncate(v / 4294967296u64));
    out.push(u8::truncate(v / 1099511627776u64));
    out.push(u8::truncate(v / 281474976710656u64));
    out.push(u8::truncate(v / 72057594037927936u64));
    out
}

/// `add rax, rax` thrice; `add rax, rsp; mov rax, [rax]; push rax`.
fn push_var_tail(code: Vec<u8>) -> (out: Vec<u8>) with Alloc
    ensures out.view() == code.view().push(0x48u8).push(0x01u8).push(0xC0u8).push(0x48u8).push(0x01u8).push(0xC0u8).push(0x48u8).push(0x01u8).push(0xC0u8).push(0x48u8).push(0x01u8).push(0xE0u8).push(0x48u8).push(0x8Bu8).push(0x00u8).push(0x50u8)
{
    let mut out = code;
    out.push(0x48u8);
    out.push(0x01u8);
    out.push(0xC0u8);
    out.push(0x48u8);
    out.push(0x01u8);
    out.push(0xC0u8);
    out.push(0x48u8);
    out.push(0x01u8);
    out.push(0xC0u8);
    out.push(0x48u8);
    out.push(0x01u8);
    out.push(0xE0u8);
    out.push(0x48u8);
    out.push(0x8Bu8);
    out.push(0x00u8);
    out.push(0x50u8);
    out
}

/// A bound value: a copy of the one `v` down the stack.
fn emit_var(code: Vec<u8>, t: u8, v: u64) -> (out: Vec<u8>) with Alloc
    requires t == 9u8
    ensures op_step(t, v, code.view(), out.view())
{
    let ghost c0 = code.view();
    let mid = push_var_head(code, v);
    let out = push_var_tail(mid);
    assert(op_step(t, v, c0, out.view())) by {
        op_var(t, v, c0, c0.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(26u8).push(0x48u8).push(0xB8u8).push(u8::truncate(v)).push(u8::truncate(v / 256u64)).push(u8::truncate(v / 65536u64)).push(u8::truncate(v / 16777216u64)).push(u8::truncate(v / 4294967296u64)).push(u8::truncate(v / 1099511627776u64)).push(u8::truncate(v / 281474976710656u64)).push(u8::truncate(v / 72057594037927936u64)), out.view());
        by crush
    };
    out
}

/// A `fold`'s setup: `pop r10; xor eax, eax; push rax; push r10`, the index 0 under the first
/// accumulator.
fn emit_setup(code: Vec<u8>, t: u8, v: u64) -> (out: Vec<u8>) with Alloc
    requires t == 10u8
    ensures op_step(t, v, code.view(), out.view())
{
    let ghost c0 = code.view();
    let mut out = emit_guard(code, 7u8);
    out.push(0x41u8);
    out.push(0x5Au8);
    out.push(0x31u8);
    out.push(0xC0u8);
    out.push(0x50u8);
    out.push(0x41u8);
    out.push(0x52u8);
    assert(op_step(t, v, c0, out.view())) by {
        op_setup(t, v, c0, out.view());
        by crush
    };
    out
}

/// The head of a `fold` in three parts: the skip test first,
fn push_enter_skip(code: Vec<u8>) -> (out: Vec<u8>) with Alloc
    ensures out.view() == code.view().push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x74u8).push(0x09u8).push(0x49u8).push(0x83u8).push(0xC3u8).push(0x01u8).push(0xE9u8).push(0x2Fu8).push(0x00u8).push(0x00u8).push(0x00u8).push(0x48u8)
{
    let mut out = code;
    out.push(0x4Du8);
    out.push(0x85u8);
    out.push(0xDBu8);
    out.push(0x74u8);
    out.push(0x09u8);
    out.push(0x49u8);
    out.push(0x83u8);
    out.push(0xC3u8);
    out.push(0x01u8);
    out.push(0xE9u8);
    out.push(0x2Fu8);
    out.push(0x00u8);
    out.push(0x00u8);
    out.push(0x00u8);
    out.push(0x48u8);
    out
}

/// then the index and the count compared,
fn push_enter_test(code: Vec<u8>) -> (out: Vec<u8>) with Alloc
    ensures out.view() == code.view().push(0x8Bu8).push(0x44u8).push(0x24u8).push(0x08u8).push(0x4Cu8).push(0x8Bu8).push(0x54u8).push(0x24u8).push(0x10u8).push(0x4Cu8).push(0x39u8).push(0xD0u8).push(0x72u8).push(0x0Bu8).push(0x41u8)
{
    let mut out = code;
    out.push(0x8Bu8);
    out.push(0x44u8);
    out.push(0x24u8);
    out.push(0x08u8);
    out.push(0x4Cu8);
    out.push(0x8Bu8);
    out.push(0x54u8);
    out.push(0x24u8);
    out.push(0x10u8);
    out.push(0x4Cu8);
    out.push(0x39u8);
    out.push(0xD0u8);
    out.push(0x72u8);
    out.push(0x0Bu8);
    out.push(0x41u8);
    out
}

/// and the body skipped when done, else `call`ed.
fn push_enter_call(code: Vec<u8>) -> (out: Vec<u8>) with Alloc
    ensures out.view() == code.view().push(0xBBu8).push(0x01u8).push(0x00u8).push(0x00u8).push(0x00u8).push(0xE9u8).push(0x15u8).push(0x00u8).push(0x00u8).push(0x00u8).push(0xE8u8).push(0x10u8).push(0x00u8).push(0x00u8).push(0x00u8)
{
    let mut out = code;
    out.push(0xBBu8);
    out.push(0x01u8);
    out.push(0x00u8);
    out.push(0x00u8);
    out.push(0x00u8);
    out.push(0xE9u8);
    out.push(0x15u8);
    out.push(0x00u8);
    out.push(0x00u8);
    out.push(0x00u8);
    out.push(0xE8u8);
    out.push(0x10u8);
    out.push(0x00u8);
    out.push(0x00u8);
    out.push(0x00u8);
    out
}

/// The last two parts of the head.
fn push_enter_tail(code: Vec<u8>) -> (out: Vec<u8>) with Alloc
    ensures enter_tail(code.view(), out.view())
{
    let ghost c0 = code.view();
    let mid = push_enter_test(code);
    let out = push_enter_call(mid);
    assert(enter_tail(c0, out.view())) by {
        enter_tail_of(c0, c0.push(0x8Bu8).push(0x44u8).push(0x24u8).push(0x08u8).push(0x4Cu8).push(0x8Bu8).push(0x54u8).push(0x24u8).push(0x10u8).push(0x4Cu8).push(0x39u8).push(0xD0u8).push(0x72u8).push(0x0Bu8).push(0x41u8), out.view());
        by crush
    };
    out
}

/// The head of a `fold`, the top of its loop.
fn emit_enter(code: Vec<u8>, t: u8, v: u64) -> (out: Vec<u8>) with Alloc
    requires t == 11u8
    ensures op_step(t, v, code.view(), out.view())
{
    let ghost c0 = code.view();
    let mid = push_enter_skip(code);
    let out = push_enter_tail(mid);
    assert(op_step(t, v, c0, out.view())) by {
        op_enter(t, v, c0, c0.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x74u8).push(0x09u8).push(0x49u8).push(0x83u8).push(0xC3u8).push(0x01u8).push(0xE9u8).push(0x2Fu8).push(0x00u8).push(0x00u8).push(0x00u8).push(0x48u8), out.view());
        by crush
    };
    out
}

/// After the body returns: its value is the accumulator, the index goes up, `jmp` to the head.
fn emit_next(code: Vec<u8>, t: u8, v: u64) -> (out: Vec<u8>) with Alloc
    requires t == 12u8
    ensures op_step(t, v, code.view(), out.view())
{
    let ghost c0 = code.view();
    let mut out = code;
    out.push(0x41u8);
    out.push(0x5Au8);
    out.push(0x41u8);
    out.push(0x5Au8);
    out.push(0x49u8);
    out.push(0x83u8);
    out.push(0xC2u8);
    out.push(0x01u8);
    out.push(0x41u8);
    out.push(0x52u8);
    out.push(0x50u8);
    out.push(0xE9u8);
    out.push(0xD1u8);
    out.push(0xFFu8);
    out.push(0xFFu8);
    out.push(0xFFu8);
    assert(op_step(t, v, c0, out.view())) by {
        op_next(t, v, c0, out.view());
        by crush
    };
    out
}

/// The end of a `fold`'s body: `ret` while running; at the end, the index and the count go.
fn emit_close(code: Vec<u8>, t: u8, v: u64) -> (out: Vec<u8>) with Alloc
    requires t == 13u8
    ensures op_step(t, v, code.view(), out.view())
{
    let ghost c0 = code.view();
    let mut out = code;
    out.push(0x49u8);
    out.push(0x83u8);
    out.push(0xFBu8);
    out.push(0x01u8);
    out.push(0x77u8);
    out.push(0x0Au8);
    out.push(0x74u8);
    out.push(0x02u8);
    out.push(0x58u8);
    out.push(0xC3u8);
    out.push(0x58u8);
    out.push(0x41u8);
    out.push(0x5Au8);
    out.push(0x41u8);
    out.push(0x5Au8);
    out.push(0x50u8);
    out.push(0x49u8);
    out.push(0x83u8);
    out.push(0xEBu8);
    out.push(0x01u8);
    assert(op_step(t, v, c0, out.view())) by {
        op_close(t, v, c0, c0.push(0x49u8).push(0x83u8).push(0xFBu8).push(0x01u8).push(0x77u8).push(0x0Au8).push(0x74u8).push(0x02u8).push(0x58u8).push(0xC3u8), out.view());
        by crush
    };
    out
}

/// `get`, in two halves: `pop rax; cmp rax, rsi; jb +2; ud2` first.
fn push_get_check(code: Vec<u8>) -> (out: Vec<u8>) with Alloc
    ensures out.view() == code.view().push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(20u8).push(0x58u8).push(0x48u8).push(0x39u8).push(0xF0u8).push(0x72u8).push(0x02u8).push(0x0Fu8).push(0x0Bu8)
{
    let mut out = emit_guard(code, 20u8);
    out.push(0x58u8);
    out.push(0x48u8);
    out.push(0x39u8);
    out.push(0xF0u8);
    out.push(0x72u8);
    out.push(0x02u8);
    out.push(0x0Fu8);
    out.push(0x0Bu8);
    out
}

/// `add rax, rax; add rax, rax; add rax, rdi; mov eax, [rax]; push rax`.
fn push_get_load(code: Vec<u8>) -> (out: Vec<u8>) with Alloc
    ensures out.view() == code.view().push(0x48u8).push(0x01u8).push(0xC0u8).push(0x48u8).push(0x01u8).push(0xC0u8).push(0x48u8).push(0x01u8).push(0xF8u8).push(0x8Bu8).push(0x00u8).push(0x50u8)
{
    let mut out = code;
    out.push(0x48u8);
    out.push(0x01u8);
    out.push(0xC0u8);
    out.push(0x48u8);
    out.push(0x01u8);
    out.push(0xC0u8);
    out.push(0x48u8);
    out.push(0x01u8);
    out.push(0xF8u8);
    out.push(0x8Bu8);
    out.push(0x00u8);
    out.push(0x50u8);
    out
}

/// An element of the slice in rdi and rsi: the index, checked, then read and widened.
fn emit_get(code: Vec<u8>, t: u8, v: u64) -> (out: Vec<u8>) with Alloc
    requires t == 14u8
    ensures op_step(t, v, code.view(), out.view())
{
    let ghost c0 = code.view();
    let mid = push_get_check(code);
    let out = push_get_load(mid);
    assert(op_step(t, v, c0, out.view())) by {
        op_get(t, v, c0, c0.push(0x4Du8).push(0x85u8).push(0xDBu8).push(0x75u8).push(20u8).push(0x58u8).push(0x48u8).push(0x39u8).push(0xF0u8).push(0x72u8).push(0x02u8).push(0x0Fu8).push(0x0Bu8), out.view());
        by crush
    };
    out
}

/// `pop r10; pop rax; add rax, r10; push rax`
fn emit_wadd(code: Vec<u8>, t: u8, v: u64) -> (out: Vec<u8>) with Alloc
    requires t == 15u8
    ensures op_step(t, v, code.view(), out.view())
{
    let ghost c0 = code.view();
    let mut out = emit_guard(code, 7u8);
    out.push(0x41u8);
    out.push(0x5Au8);
    out.push(0x58u8);
    out.push(0x4Cu8);
    out.push(0x01u8);
    out.push(0xD0u8);
    out.push(0x50u8);
    assert(op_step(t, v, c0, out.view())) by { op_wadd(t, v, c0, out.view()); by crush };
    out
}

fn emit_op(code: Vec<u8>, t: u8, v: u64) -> (out: Vec<u8>) with Alloc
    ensures op_step(t, v, code.view(), out.view())
{
    if t == 0u8 {
        emit_const(code, t, v)
    } else if t == 1u8 {
        emit_param(code, t, v)
    } else if t == 3u8 {
        emit_sub(code, t, v)
    } else if t == 4u8 {
        emit_cmp(code, t, v)
    } else if t == 5u8 {
        emit_ite(code, t, v)
    } else if t == 6u8 {
        emit_else_(code, t, v)
    } else if t == 7u8 {
        emit_fi(code, t, v)
    } else if t == 8u8 {
        emit_second(code, t, v)
    } else if t == 9u8 {
        emit_var(code, t, v)
    } else if t == 10u8 {
        emit_setup(code, t, v)
    } else if t == 11u8 {
        emit_enter(code, t, v)
    } else if t == 12u8 {
        emit_next(code, t, v)
    } else if t == 13u8 {
        emit_close(code, t, v)
    } else if t == 14u8 {
        emit_get(code, t, v)
    } else if t == 15u8 {
        emit_wadd(code, t, v)
    } else {
        emit_add(code, t, v)
    }
}

/// The code of entry `i`, after that of the entries before it.
fn emit_entry(code: Vec<u8>, tags: &[u8], vals: &[u64], i: usize) -> (out: Vec<u8>) with Alloc
    requires i < tags.len()
    requires tags.len() == vals.len()
    requires body(tags.view(), vals.view(), i as Nat, code.view())
    ensures body(tags.view(), vals.view(), (i as Nat) + 1, out.view())
{
    let ghost c0 = code.view();
    let out = emit_op(code, tags[i], vals[i]);
    assert(body(tags.view(), vals.view(), (i as Nat) + 1, out.view())) by {
        body_step(tags.view(), vals.view(), i as Nat, c0, out.view());
        by crush
    };
    out
}

/// `pop rax; ret`, after the code of all `n` entries.
fn emit_ret(code: Vec<u8>, tags: &[u8], vals: &[u64], n: usize) -> (out: Vec<u8>) with Alloc
    requires n == tags.len()
    requires body(tags.view(), vals.view(), n as Nat, code.view())
    ensures correct(out.view(), tags.view(), vals.view())
{
    let ghost c0 = code.view();
    let mut out = code;
    out.push(0x58u8);
    out.push(0xC3u8);
    assert(correct(out.view(), tags.view(), vals.view())) by {
        correct_of_body(tags.view(), vals.view(), n as Nat, c0, out.view());
        by crush
    };
    out
}

/// The compiler: the code of every entry, then `pop rax; ret`.
pub fn compile(tags: &[u8], vals: &[u64]) -> (code: Vec<u8>) with Alloc
    requires tags.len() == vals.len()
    ensures correct(code.view(), tags.view(), vals.view())
{
    let mut code: Vec<u8> = Vec::new();
    code.push(0x45u8);
    code.push(0x31u8);
    code.push(0xDBu8);
    let mut i: usize = 0usize;
    assert(body(tags.view(), vals.view(), 0, code.view())) by {
        body_nil(tags.view(), vals.view());
        by crush
    };
    while i < tags.len()
        invariant (i as Nat) <= tags.view().len()
        invariant body(tags.view(), vals.view(), i as Nat, code.view())
        decreases tags.len() - i
    {
        code = emit_entry(code, tags, vals, i);
        i += 1usize;
    }
    emit_ret(code, tags, vals, i)
}

/// `compile` on `sum_u32_widened`: the code returns the sum of the slice, which is what the
/// elaborated Core0 program returns.
pub fn compile_sum(tags: &[u8], vals: &[u64]) -> (code: Vec<u8>) with Alloc
    requires tags.len() == vals.len()
    requires sum_program(tags.view(), vals.view())
    ensures sums_u32(code.view())
    ensures agrees_with_core0(code.view())
{
    let code = compile(tags, vals);
    assert(sums_u32(code.view())) by {
        sums_of_correct(code.view(), tags.view(), vals.view());
        by crush
    };
    assert(agrees_with_core0(code.view())) by {
        core_of_sums(code.view());
        by crush
    };
    code
}
