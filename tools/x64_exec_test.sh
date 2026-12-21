#!/usr/bin/env bash
# Execution tests for `tlc --target x86_64-linux`. Run on x86_64 Linux inside `nix develop`.
# Usage: tools/x64_exec_test.sh [tlc] [outdir]     (default build/native/tlc, build/x64_exec)
#
#   1. tests/core0_exec: known-answer exit codes; args9_verified through the certified path.
#   2. tests/x64_exec/*.tl: known-answer programs, each also built with the C backend. The x86_64
#      and C binaries must give the expected exit code and the same stdout.
#   3. Trap probes, one per checked operation kind: the x86_64 binary must die on `ud2` (SIGILL)
#      and the C binary by abort() (SIGABRT), naming the trap kind.
#   4. Unsupported constructs and flag misuse must fail and leave no binary.
#   5. The compiler's soundness fixtures run as written or are refused.
#   6. Verified builds; a `#[kernel]` clause is refused (there is no x86_64 certificate).
#   7. Negative control: with the `ud2` of a trap probe patched out, the probe must stop dying.
#   8. Shape v1: the `TL_X64_LAYOUT` listing of `sum_u32_widened` must equal the golden file, and its
#      code bytes must be the bytes of the binary. The v1 and not-v1 verdicts listed for
#      `shape_reasons.tl` must equal their golden file.
#   9. Seeded miscompiles of `sum_u32_widened` (index scale 8, the accumulating add turned into a
#      subtraction) must fail the check of its known-answer test that they break.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 2
root="$PWD"
tlc="${1:-$root/build/native/tlc}"
out="${2:-$root/build/x64_exec}"
[ "$(uname -sm)" = "Linux x86_64" ] || { echo "SKIP: needs an x86_64 Linux host"; exit 0; }
[ -x "$tlc" ] || { echo "no compiler at $tlc (run build/native/rebuild.sh)"; exit 2; }
ulimit -s unlimited
mkdir -p "$out" && work="$(mktemp -d "$out/run.XXXXXX")" || exit 2
export TL_REPLAY_BIN="${TL_REPLAY_BIN:-}" TL_NANODA="${TL_NANODA:-}"

pass=0
fail=0
ok() { pass=$((pass + 1)); }
bad() { fail=$((fail + 1)); echo "FAIL: $*"; }

# x64_build <src.tl> <bin>
x64_build() {
  timeout 60 "$tlc" --no-verify --target x86_64-linux "$1" -o "$2" >"$2.log" 2>&1
}

# c_build <src.tl> <exe>: wraps a standalone file in a one-module workspace.
c_build() {
  local d="$2.ws"
  mkdir -p "$d" && cp "$1" "$d/main.tl" || return 1
  printf '[package]\nname = "w"\nversion = "0.1.0"\nkind = "bin"\nentry = "main.tl"\n\n[dependencies]\nlang = { path = "%s/lang" }\n' "$root" >"$d/tl.toml"
  timeout 60 "$tlc" --no-verify --target c "$d/tl.toml" -o "$d/out.c" >"$2.log" 2>&1 || return 1
  timeout 60 clang -std=c99 -O2 -w std/os/rt/tl_rt_posix.c "$d/out.c" -o "$2" >>"$2.log" 2>&1
}

# run <bin>: sets rc, writes stdout to <bin>.out
run() {
  timeout 10 "$1" >"$1.out" 2>/dev/null
  rc=$?
}

echo "== core0_exec known answers"
for pair in args10:134 arr_swap_sort:99 enum_val_ref:200 option_match:168 signed_div_shr:139 \
    multi_payload_enum:165 nested_stack_args:109 two_arrays:48 short_circuit_oob:70 \
    struct_32b_abi:105 subword_alu_traps:148 repeat_6kb_probe:77; do
  n="${pair%%:*}" e="${pair##*:}"
  if x64_build "tests/core0_exec/$n.tl" "$work/$n"; then
    run "$work/$n"
    if [ "$rc" -eq "$e" ]; then ok; else bad "$n exited $rc (expected $e)"; fi
  else
    bad "$n did not compile: $(tail -1 "$work/$n.log")"
  fi
done
if timeout 120 "$tlc" tests/core0_exec/args9_verified.tl --target x86_64-linux --kernel internal \
    --no-ndjson -o "$work/args9" >"$work/args9.log" 2>&1 && grep -q "verdict=pass" "$work/args9.log"; then
  run "$work/args9"
  if [ "$rc" -eq 99 ]; then ok; else bad "args9_verified exited $rc (expected 99)"; fi
else
  bad "args9_verified did not verify and compile: $(tail -1 "$work/args9.log")"
fi

echo "== x86_64 vs C backend"
for src in tests/x64_exec/*.tl; do
  n="$(basename "$src" .tl)"
  e="$(sed -n 's/^\/\/! expect: \([0-9]*\)$/\1/p' "$src")"
  [ -n "$e" ] || { bad "$n has no 'expect:' header"; continue; }
  x="" c=""
  if x64_build "$src" "$work/x_$n"; then run "$work/x_$n"; x=$rc; else bad "$n (x86_64) did not compile: $(tail -1 "$work/x_$n.log")"; fi
  if c_build "$src" "$work/c_$n"; then run "$work/c_$n"; c=$rc; else bad "$n (C) did not compile: $(tail -1 "$work/c_$n.log")"; fi
  if [ -n "$x" ]; then
    if [ "$x" -eq "$e" ]; then ok; else bad "$n (x86_64) exited $x (expected $e)"; fi
  fi
  if [ -n "$c" ]; then
    if [ "$c" -eq "$e" ]; then ok; else bad "$n (C) exited $c (expected $e)"; fi
  fi
  if [ -n "$x" ] && [ -n "$c" ]; then
    if cmp -s "$work/x_$n.out" "$work/c_$n.out"; then ok; else bad "$n stdout differs between backends"; fi
  fi
done

echo "== trap probes"
# Each probe must stop in both binaries: x86_64 on `ud2` (SIGILL), C by abort() (SIGABRT) after
# the runtime names the trap kind, so that another stop cannot stand in for the check probed.
probe_head='use lang::int::{u8, u16, u32, u64, usize, i8, i16, i32, i64};'
# c_stops <name> <kind>: the C binary of $work/<name>.tl stops with trap kind <kind>.
c_stops() {
  if c_build "$work/$1.tl" "$work/c_$1"; then
    timeout 10 "$work/c_$1" >"$work/c_$1.out" 2>"$work/c_$1.err"
    rc=$?
    if [ "$rc" -eq 134 ] && grep -qF "(kind=$2)" "$work/c_$1.err"; then
      ok
    else
      bad "$1 (C) exited $rc $(head -c 80 "$work/c_$1.err") (expected SIGABRT, kind=$2)"
    fi
  else
    bad "$1 (C) did not compile: $(tail -1 "$work/c_$1.log")"
  fi
}
# probe <name> <C trap kind> <body of main, plus helpers>
probe() {
  printf '%s\n%s\n' "$probe_head" "$3" >"$work/$1.tl"
  if x64_build "$work/$1.tl" "$work/$1"; then
    run "$work/$1"
    if [ "$rc" -eq 132 ]; then ok; else bad "$1 (x86_64) exited $rc (expected SIGILL)"; fi
  else
    bad "$1 (x86_64) did not compile: $(tail -1 "$work/$1.log")"
  fi
  c_stops "$1" "$2"
}
# c_probe: as `probe`, for a primitive that single-file x86_64 does not compile.
c_probe() {
  printf '%s\n%s\n' "$probe_head" "$3" >"$work/$1.tl"
  c_stops "$1" "$2"
}
# Kinds of the C runtime's message.
dz=4 ov=5 oob=6 nw=7
done01='{ 0u8 } else { 1u8 }'
# Checked arithmetic.
probe u8_add $ov 'fn f(a: u8, b: u8) -> u8 { a + b }
pub fn main() -> u8 { if f(250u8, 10u8) == 0u8 '"$done01"' }'
probe u8_sub $ov 'fn f(a: u8, b: u8) -> u8 { a - b }
pub fn main() -> u8 { if f(3u8, 4u8) == 0u8 '"$done01"' }'
probe u16_mul $ov 'fn f(a: u16, b: u16) -> u16 { a * b }
pub fn main() -> u8 { if f(256u16, 256u16) == 0u16 '"$done01"' }'
probe u32_add $ov 'fn f(a: u32, b: u32) -> u32 { a + b }
pub fn main() -> u8 { if f(4294967295u32, 1u32) == 0u32 '"$done01"' }'
probe u32_mul $ov 'fn f(a: u32, b: u32) -> u32 { a * b }
pub fn main() -> u8 { if f(65536u32, 65536u32) == 0u32 '"$done01"' }'
probe i8_add $ov 'fn f(a: i8, b: i8) -> i8 { a + b }
pub fn main() -> u8 { if f(120i8, 20i8) == 0i8 '"$done01"' }'
probe i16_sub $ov 'fn f(a: i16, b: i16) -> i16 { a - b }
pub fn main() -> u8 { if f(-32767i16, 2i16) == 0i16 '"$done01"' }'
probe i32_mul $ov 'fn f(a: i32, b: i32) -> i32 { a * b }
pub fn main() -> u8 { if f(65536i32, 32768i32) == 0i32 '"$done01"' }'
probe u64_add $ov 'fn f(a: u64, b: u64) -> u64 { a + b }
pub fn main() -> u8 { if f(18446744073709551615u64, 8u64) == 0u64 '"$done01"' }'
probe u64_sub $ov 'fn f(a: u64, b: u64) -> u64 { a - b }
pub fn main() -> u8 { if f(3u64, 4u64) == 0u64 '"$done01"' }'
probe u64_mul $ov 'fn f(a: u64, b: u64) -> u64 { a * b }
pub fn main() -> u8 { if f(4294967296u64, 4294967296u64) == 0u64 '"$done01"' }'
probe i64_add $ov 'fn f(a: i64, b: i64) -> i64 { a + b }
pub fn main() -> u8 { if f(9223372036854775807i64, 1i64) == 0i64 '"$done01"' }'
probe i64_sub $ov 'fn f(a: i64, b: i64) -> i64 { a - b }
pub fn main() -> u8 { if f(-9223372036854775807i64, 2i64) == 0i64 '"$done01"' }'
probe i64_mul $ov 'fn f(a: i64, b: i64) -> i64 { a * b }
pub fn main() -> u8 { if f(3037000500i64, 3037000500i64) == 0i64 '"$done01"' }'
probe i64_mul_min $ov 'fn f(a: i64, b: i64) -> i64 { a * b }
pub fn main() -> u8 { let m: i64 = -9223372036854775807i64 - 1i64; if f(m, -1i64) == 0i64 '"$done01"' }'
# Compound assignment.
probe add_assign $ov 'fn f(a: u8, b: u8) -> u8 { let mut x = a; x += b; x }
pub fn main() -> u8 { if f(250u8, 10u8) == 0u8 '"$done01"' }'
probe sub_assign $ov 'fn f(a: u64, b: u64) -> u64 { let mut x = a; x -= b; x }
pub fn main() -> u8 { if f(1u64, 2u64) == 0u64 '"$done01"' }'
probe mul_assign $ov 'fn f(a: i32, b: i32) -> i32 { let mut x = a; x *= b; x }
pub fn main() -> u8 { if f(65536i32, 32768i32) == 0i32 '"$done01"' }'
probe div_assign_zero $dz 'fn f(a: u32, b: u32) -> u32 { let mut x = a; x /= b; x }
pub fn main() -> u8 { if f(1u32, 0u32) == 0u32 '"$done01"' }'
probe rem_assign_zero $dz 'fn f(a: u8, b: u8) -> u8 { let mut x = a; x %= b; x }
pub fn main() -> u8 { if f(1u8, 0u8) == 0u8 '"$done01"' }'
probe shl_assign $ov 'fn f(a: u16, b: u32) -> u16 { let mut x = a; x <<= b; x }
pub fn main() -> u8 { if f(1u16, 16u32) == 0u16 '"$done01"' }'
probe shr_assign $ov 'fn f(a: i64, b: u32) -> i64 { let mut x = a; x >>= b; x }
pub fn main() -> u8 { if f(1i64, 64u32) == 0i64 '"$done01"' }'
# A result nobody reads is still computed.
probe unused_add $ov 'fn f(a: u8, b: u8) -> u8 { let _sum = a + b; 7u8 }
pub fn main() -> u8 { f(250u8, 10u8) }'
probe unused_index $oob 'fn f(i: usize) -> u8 { let c: [u8; 2usize] = [1u8, 2u8]; let _elem = c[i]; 7u8 }
pub fn main() -> u8 { f(2usize) }'
# Evaluation order: the value of an assignment is computed before the place.
probe value_before_place $dz 'fn next(c: &mut u8) -> usize { *c += 1u8; 0usize }
pub fn main() -> u8 { let mut c = 0u8; let mut a: [u8; 1usize] = [0u8]; a[next(&mut c)] = 10u8 / c; a[0usize] }'
# Division.
probe div_zero $dz 'fn f(a: u32, b: u32) -> u32 { a / b }
pub fn main() -> u8 { if f(1u32, 0u32) == 0u32 '"$done01"' }'
probe rem_zero $dz 'fn f(a: i64, b: i64) -> i64 { a % b }
pub fn main() -> u8 { if f(1i64, 0i64) == 0i64 '"$done01"' }'
probe sdiv_min $ov 'fn f(a: i64, b: i64) -> i64 { a / b }
pub fn main() -> u8 { let m: i64 = -9223372036854775807i64 - 1i64; if f(m, -1i64) == 0i64 '"$done01"' }'
probe srem8_min $ov 'fn f(a: i8, b: i8) -> i8 { a % b }
pub fn main() -> u8 { let m: i8 = -127i8 - 1i8; if f(m, -1i8) == 0i8 '"$done01"' }'
probe sdiv_wrap_zero $dz 'fn f(a: i32, b: i32) -> i32 { a.wrapping_div(b) }
pub fn main() -> u8 { if f(1i32, 0i32) == 0i32 '"$done01"' }'
probe srem_wrap_zero $dz 'fn f(a: i8, b: i8) -> i8 { a.wrapping_rem(b) }
pub fn main() -> u8 { if f(1i8, 0i8) == 0i8 '"$done01"' }'
# Negation.
probe neg_min $ov 'fn f(a: i32) -> i32 { -a }
pub fn main() -> u8 { let m: i32 = -2147483647i32 - 1i32; if f(m) == 0i32 '"$done01"' }'
probe neg_min_literal $ov 'fn f() -> i8 { - -128i8 }
pub fn main() -> u8 { if f() == 0i8 '"$done01"' }'
# Shifts.
probe shl_over $ov 'fn f(a: u32, b: u32) -> u32 { a << b }
pub fn main() -> u8 { if f(1u32, 32u32) == 0u32 '"$done01"' }'
probe shr_over $ov 'fn f(a: u64, b: u64) -> u64 { a >> b }
pub fn main() -> u8 { if f(1u64, 64u64) == 0u64 '"$done01"' }'
probe sshl_over $ov 'fn f(a: i8, b: u32) -> i8 { a << b }
pub fn main() -> u8 { if f(1i8, 8u32) == 0i8 '"$done01"' }'
probe sshr_over $ov 'fn f(a: i16, b: u32) -> i16 { a >> b }
pub fn main() -> u8 { if f(-1i16, 16u32) == 0i16 '"$done01"' }'
# Narrowing.
probe narrow_wrapped $nw 'fn f(p: i8) -> usize { usize::narrow(p.wrapping_sub(1i8)) }
pub fn main() -> u8 { if f(0i8) == 0usize '"$done01"' }'
probe narrow_unsigned $nw 'fn f(x: u64) -> u8 { u8::narrow(x) }
pub fn main() -> u8 { if f(256u64) == 0u8 '"$done01"' }'
probe narrow_low $nw 'fn f(x: i32) -> i8 { i8::narrow(x) }
pub fn main() -> u8 { if f(-129i32) == 0i8 '"$done01"' }'
probe narrow_to_signed $nw 'fn f(x: u64) -> i64 { i64::narrow(x) }
pub fn main() -> u8 { if f(9223372036854775808u64) == 0i64 '"$done01"' }'
# Indexing, element update and slicing.
probe index_oob $oob 'fn pick(a: &[u64], i: usize) -> u64 { a[i] }
pub fn main() -> u8 { let a: [u64; 2usize] = [1u64, 2u64]; if pick(a.as_slice(), 2usize) == 0u64 '"$done01"' }'
probe array_oob $oob 'fn pick(i: usize) -> u64 { let a: [u64; 3usize] = [1u64, 2u64, 3u64]; a[i] }
pub fn main() -> u8 { if pick(3usize) == 0u64 '"$done01"' }'
probe update_oob $oob 'fn set(i: usize) -> u8 { let mut a: [u8; 4usize] = [0u8; 4usize]; a[i] = 1u8; a[0usize] }
pub fn main() -> u8 { if set(4usize) == 0u8 '"$done01"' }'
probe slice_update_oob $oob 'fn set(s: &mut [u8], i: usize) { s[i] = 1u8; }
pub fn main() -> u8 { let mut a: [u8; 2usize] = [0u8, 0u8]; set(&mut a, 2usize); a[0usize] }'
probe slice_past_end $oob 'fn f(s: &[u64], a: usize, b: usize) -> usize { let t: &[u64] = &s[a..b]; t.len() }
pub fn main() -> u8 { let a: [u64; 2usize] = [1u64, 2u64]; if f(a.as_slice(), 1usize, 3usize) == 0usize '"$done01"' }'
probe slice_reversed $oob 'fn f(s: &[u64], a: usize, b: usize) -> usize { let t: &[u64] = &s[a..b]; t.len() }
pub fn main() -> u8 { let a: [u64; 2usize] = [1u64, 2u64]; if f(a.as_slice(), 2usize, 1usize) == 0usize '"$done01"' }'
c_probe get_unchecked_oob $oob 'fn f(s: &[u64], i: usize) -> u64 { *s.get_unchecked(i) }
pub fn main() -> u8 { let a: [u64; 2usize] = [1u64, 2u64]; if f(a.as_slice(), 2usize) == 0u64 '"$done01"' }'
c_probe update_unchecked_oob $oob 'fn f(s: &mut [u8], i: usize) { s.update_unchecked(i, 1u8); }
pub fn main() -> u8 { let mut a: [u8; 2usize] = [0u8, 0u8]; f(&mut a, 2usize); a[0usize] }'
c_probe sub_slice_past_end $oob 'fn f(s: &[u64], a: usize, b: usize) -> usize { s.sub_slice(a, b).len() }
pub fn main() -> u8 { let a: [u64; 2usize] = [1u64, 2u64]; if f(a.as_slice(), 1usize, 3usize) == 0usize '"$done01"' }'
# `trap()` and `unreachable()` currently reach Core0 as extern calls, so they are rejected. A
# binary that runs past them would be a miscompile: accept only a rejection or SIGILL.
trap_or_reject() {
  printf '%s\n' "$2" >"$work/$1.tl"
  if x64_build "$work/$1.tl" "$work/$1"; then
    run "$work/$1"
    if [ "$rc" -eq 132 ]; then ok; else bad "$1 exited $rc (expected a rejection or SIGILL)"; fi
  elif [ -e "$work/$1" ]; then
    bad "$1 failed but left a binary"
  else
    ok
  fi
}
trap_or_reject explicit_trap 'use lang::int::{u8, u64};
use lang::trap::{trap, TrapKind};
fn f(x: u64) -> u64 with trap { if x == 0u64 { trap(TrapKind::Abort(7u16)) } x }
pub fn main() -> u8 with trap { if f(0u64) == 0u64 '"$done01"' }'
trap_or_reject unreachable 'use lang::int::{u8, u64};
use lang::trap::unreachable;
fn f(x: u64) -> u64 { if x == 0u64 { unreachable() } x }
pub fn main() -> u8 { if f(0u64) == 0u64 '"$done01"' }'


echo "== rejected programs and flags"
# reject <name> <text the diagnostic must contain> <source>: standalone x86_64 compile must fail
# for that reason and write nothing.
reject() {
  printf '%s\n' "$3" >"$work/$1.tl"
  if x64_build "$work/$1.tl" "$work/$1"; then
    bad "$1 compiled (expected an error)"
  elif [ -e "$work/$1" ]; then
    bad "$1 failed but left a binary"
  elif ! grep -qaF "$2" "$work/$1.log"; then
    bad "$1 failed for another reason: $(tail -1 "$work/$1.log")"
  else
    ok
  fi
}
# A program that reads an operand a later one writes is refused: no read while the `&mut` is live.
reject operand_before_write 'verdict=check_err' 'use lang::int::u8;
fn zero(n: &mut u8) -> u8 { *n = 0u8; 100u8 }
pub fn main() -> u8 { let mut n = 200u8; let r = &mut n; n + zero(r) }'
# answers <name> <exit code> <source>: compiles, and the binary gives the answer the source does.
answers() {
  printf '%s\n' "$3" >"$work/$1.tl"
  if x64_build "$work/$1.tl" "$work/$1"; then
    run "$work/$1"
    if [ "$rc" -eq "$2" ]; then ok; else bad "$1 exited $rc (expected $2)"; fi
  else
    bad "$1 did not compile: $(tail -1 "$work/$1.log")"
  fi
}
u64use='use lang::int::{u8, u64};'
opt="$u64use"'
use lang::option::Option;'
rec="$u64use"'
pub struct P { pub x: u64, pub y: u64 }
pub enum E { R { a: u64, b: u64 }, N }'
reject no_main 'no `main` function' 'pub fn helper() -> u64 { 1u64 }'
reject main_args '`main` must take no parameters' 'pub fn main(x: u64) -> u64 { x }'
reject unresolved_call 'verdict=check_err' 'pub fn main() -> u8 { nonexistent_fn(); 0u8 }'
reject extern_call 'external function' 'use lang::int::u8;
use std::os::io::{Fd, write_all};
pub fn main() -> u8 with World + div { let _ = write_all(Fd::from_raw(1i32), "x".as_bytes()); 0u8 }'
reject closure 'a closure' 'pub fn main() -> u8 { let k: u8 = 3u8; let f = |x: u8| x + k; f(1u8) }'
# A block may not pass itself a slice of one of its own array parameters. The array is sliced where
# it is assigned to the slice local, and the check of the storage it points into refuses that.
reject self_loop_slice 'still used when its storage is reused' 'use lang::int::{u8, u64, usize};
fn f(t: &[u64]) -> u64 with div {
    let a = [1u64, 2u64];
    let mut s: &[u64] = t;
    let mut i = 0u64;
    loop {
        i += s[0usize];
        s = &a;
    }
}
pub fn main() -> u8 with div { let x = [3u64]; let r = f(&x); u8::truncate(r) }'
# A byte string is an array where an array reference is expected, and is checked here on x86_64
# only: the C backend types it as a slice and refuses these.
answers byte_string_as_array 0 'use lang::int::{u8, usize};
use lang::option::Option;
struct Tag { t: &[u8; 3] }
fn last(x: &[u8; 3]) -> u8 { x[2usize] }
pub fn main() -> u8 {
    let x: &[u8; 3] = b"def";
    let t = Tag { t: b"ghi" };
    let o: Option<&[u8; 3]> = Option::Some(b"jkl");
    let pair: [&[u8; 2]; 2] = [b"mn", b"op"];
    let owned: [u8; 3] = *b"tuv";
    if last(x) != 102u8 || last(t.t) != 105u8 || last(b"123") != 51u8 { return 1u8; }
    match o { Option::Some(y) => if y[0usize] != 106u8 { return 2u8; }, Option::None => return 3u8 }
    if pair[1usize][0usize] != 111u8 || owned[2usize] != 118u8 { return 4u8; }
    0u8
}'
# Everything below is refused because Core0 elaboration does not carry it faithfully.
reject try_op '`?`' "$opt"'
fn h(x: u64) -> Option<u64> { if x == 0u64 { Option::None } else { Option::Some(x) } }
fn f(x: u64) -> Option<u64> { let v = h(x)?; Option::Some(v + 1u64) }
pub fn main() -> u8 { match f(0u64) { Option::Some(_) => 1u8, Option::None => 0u8 } }'
reject for_array '`for` over anything but a range' "$u64use"'
pub fn main() -> u8 { let a: [u64; 2usize] = [1u64, 2u64]; let mut s = 0u64; for x in a { s += x; } u8::truncate(s) }'
reject match_guard 'a `match` guard' "$opt"'
pub fn main() -> u8 { let o = Option::Some(1u64); match o { Option::Some(v) if v > 5u64 => 1u8, _ => 0u8 } }'
answers int_match 31 "$u64use"'
fn f(x: u64) -> u8 { match x { 0u64 => 1u8, 5u64 => 10u8, _ => 20u8 } }
pub fn main() -> u8 { f(0u64) + f(5u64) + f(7u64) }'
reject lit_subpattern 'a nested pattern' "$opt"'
pub fn main() -> u8 { let o = Option::Some(1u64); match o { Option::Some(3u64) => 1u8, _ => 0u8 } }'
reject const_pattern 'constant patterns are not supported' "$opt"'
pub const LIMIT: u64 = 5u64;
pub fn main() -> u8 { match Option::Some(7u64) { Option::Some(LIMIT) => 1u8, _ => 2u8 } }'
reject or_pattern 'an or-pattern' 'pub enum E { A, B, C }
pub fn main() -> u8 { let e = E::C; match e { E::A | E::C => 1u8, E::B => 2u8 } }'
reject at_pattern 'an `@` pattern' "$opt"'
pub fn main() -> u8 { let o: Option<u64> = Option::None; match o { n @ Option::Some(_) => 1u8, Option::None => 2u8 } }'
reject outer_continue 'to an outer loop or block' 'pub fn main() -> u8 {
    let mut t = 0u8;
    '"'"'outer: for _ in 0u8..3u8 { for _ in 0u8..3u8 { continue '"'"'outer; } t += 1u8; }
    t
}'
reject outer_break 'to an outer loop or block' 'pub fn main() -> u8 {
    let mut t = 0u8;
    '"'"'outer: for _ in 0u8..3u8 { for _ in 0u8..3u8 { break '"'"'outer; } t += 1u8; }
    t
}'
reject const_length 'an array length that is not a literal expression' "$u64use"'
pub const N: usize = 4usize;
pub fn main() -> u8 { let a = [3u64; N]; u8::truncate(a.len()) }'
reject divided_length 'an array length that is not a literal expression' "$u64use"'
pub fn main() -> u8 { let a = [1u8; 8usize / 2usize]; a[0usize] }'
reject defer '`defer`' "$u64use"'
pub fn main() -> u8 { let mut x = 1u8; { defer { x = 2u8; } } x }'
reject local_const 'unresolved name in executable code: `L`' "$u64use"'
pub fn main() -> u8 { const L: u64 = 9u64; u8::truncate(L) }'
# Paths the front end once resolved to nothing and lowered as `0`. A const parameter still is.
answers assoc_const 5 "$u64use"'
struct S {}
impl S { const K: u64 = 5u64; }
pub fn main() -> u8 { u8::truncate(S::K) }'
answers trait_const 9 "$u64use"'
struct S {}
trait T { const K: u64; }
impl T for S { const K: u64 = 9u64; }
pub fn main() -> u8 { u8::truncate(S::K) }'
reject const_param 'unresolved name in executable code: `N`' 'use lang::int::{u8, usize};
fn f<const N: usize>() -> usize { N }
pub fn main() -> u8 { u8::truncate(f::<3usize>()) }'
answers int_bits 32 'use lang::int::{u8, u32};
pub fn main() -> u8 { u8::truncate(u32::BITS) }'
answers neg_min 0 'use lang::int::{u8, i16};
pub fn main() -> u8 { let x = -32768i16; if x == -32767i16 - 1i16 { 0u8 } else { 1u8 } }'
# A method is looked up by `Type::name` alone, so same-named types share their methods.
reject same_type_name 'shares its `Type::name`' "$u64use"'
mod m { pub struct S { pub a: u64 } impl S { pub fn g(&self) -> u64 { 1u64 } } }
mod n { pub struct S { pub a: u64 } impl S { pub fn g(&self) -> u64 { 2u64 } } }
pub fn main() -> u8 { let s = n::S { a: 0u64 }; u8::truncate(s.g()) }'
reject trait_and_inherent 'shares its `Type::name`' "$u64use"'
mod m { pub struct S { pub a: u64 } pub trait T { fn g(&self) -> u64; } impl T for S { fn g(&self) -> u64 { 30u64 } } }
mod n { pub struct S { pub a: u64 } impl S { pub fn g(&self) -> u64 { 40u64 } } }
pub fn main() -> u8 { let s = m::S { a: 0u64 }; u8::truncate(s.g()) }'
# Signed results are widened (`as`) and compared as signed. An `as` cast does not give the result
# a type by inference, so these need the method's own type.
answers signed_method_results 42 'use lang::int::{u8, u32, u64, i8, i32, i64};
pub fn main() -> u8 {
    if ((i8::MIN).wrapping_add(1i8) as i32).cast_unsigned() != 4294967169u32 { return 1u8; }
    if (i8::MAX.wrapping_add(1i8) as i64).cast_unsigned() != 18446744073709551488u64 { return 2u8; }
    if i8::MAX.wrapping_add(1i8) >= 0i8 { return 3u8; }
    if (i32::MIN.saturating_add(0i32) as i64).cast_unsigned() != 18446744071562067968u64 { return 4u8; }
    if i64::MAX.wrapping_add(1i64) >= 0i64 { return 5u8; }
    if (u8::MAX.wrapping_sub(1u8) as u64) != 254u64 { return 6u8; }
    if i32::BITS.wrapping_add(10u32) != 42u32 { return 7u8; }
    if (i32::narrow(5i64).wrapping_neg() as i64).cast_unsigned() != 18446744073709551611u64 { return 8u8; }
    if (i32::truncate(4294967291u64).wrapping_add(0i32) as i64).cast_unsigned() != 18446744073709551611u64 { return 9u8; }
    42u8
}'
# The length of another module'"'"'s `Vec` may be signed: its type stays unknown.
reject untyped_method_result 'possibly signed result has no known type' 'use lang::int::{u8, u64, usize};
use mylib::list::Vec;
pub fn f(v: Vec) -> u64 { v.len().saturating_add(1usize) as u64 }
pub fn main() -> u8 { 0u8 }'
answers signed_range 5 'use lang::int::{u8, i8};
pub fn main() -> u8 { let mut n = 0u8; for i in -3i8..2i8 { n = n.wrapping_add(1u8); } n }'
reject range_to_max 'a 64-bit value that is not a literal' "$u64use"'
fn f(hi: u64) -> u64 { let mut n = 0u64; for i in 0u64..=hi { n = n.wrapping_add(1u64); } n }
pub fn main() -> u8 { u8::truncate(f(3u64)) }'
reject open_range '`for` over a range without an end' "$u64use"'
pub fn main() -> u8 { let mut n = 0u8; for i in 5u64.. { n = n.wrapping_add(1u8); } n }'
reject nested_pattern 'a nested pattern' "$opt"'
pub fn main() -> u8 { let o = Option::Some((1u64, (2u64, 3u64))); match o { Option::Some((_, (b, _))) => u8::truncate(b), Option::None => 0u8 } }'
reject tuple_arms 'several `match` arms on a tuple or struct' "$u64use"'
fn f(p: (u64, u64)) -> u64 { match p { (a, b) => a + b, _ => 0u64 } }
pub fn main() -> u8 { u8::truncate(f((1u64, 2u64))) }'
reject rest_first 'elements after `..` are not supported' "$u64use"'
pub fn main() -> u8 { let (.., b) = (1u64, 2u64); u8::truncate(b) }'
reject base_computed '`..base` must be a variable or a field of one' "$rec"'
fn mk() -> P { P { x: 1u64, y: 2u64 } }
pub fn main() -> u8 { let p = P { x: 3u64, ..mk() }; u8::truncate(p.y) }'
answers signed_truncate 0 'use lang::int::{u8, u64, i32};
fn f(x: i32) -> u64 { u64::truncate(x) }
pub fn main() -> u8 { if f(-2i32) == 18446744073709551614u64 { 0u8 } else { 1u8 } }'
refs="$u64use"'
use lang::int::usize;
use lang::option::Option;
pub struct P { pub x: u64, pub y: u64 }
impl P { fn add(&mut self, v: u64) { self.x += v; } fn count(&mut self) -> u64 { self.y += 1u64; 5u64 } }
fn bump(x: &mut u64) { *x += 1u64; }
fn next(c: &mut u64) -> usize { *c += 1u64; 0usize }'
reject twice_assign 'an index with side effects in a place that is written back' "$refs"'
pub fn main() -> u8 { let mut a = [P { x: 1u64, y: 2u64 }, P { x: 1u64, y: 2u64 }]; let mut n = 0u64; a[next(&mut n)].x = 5u64; u8::truncate(n) }'
reject twice_compound 'compound assignment to a place with effects' "$refs"'
pub fn main() -> u8 { let mut a = [1u64, 2u64]; let mut n = 0u64; a[next(&mut n)] += 1u64; u8::truncate(n) }'
reject twice_argument 'an index with side effects in a place that is written back' "$refs"'
pub fn main() -> u8 { let mut a = [1u64, 2u64]; let mut n = 0u64; bump(&mut a[next(&mut n)]); u8::truncate(n) }'
reject index_changed 'verdict=check_err' 'use lang::int::{u8, u64, usize};
fn g(n: &mut usize, x: &mut u64) { *x += 1u64; *n += 1usize; }
pub fn main() -> u8 { let mut a = [1u64, 2u64]; let mut n = 0usize; g(&mut n, &mut a[n]); u8::truncate(a[0usize]) }'
reject stale_argument 'already copied' "$refs"'
pub fn main() -> u8 { let mut p = P { x: 1u64, y: 0u64 }; p.add(p.count()); u8::truncate(p.y) }'
reject destructuring 'destructuring assignment is not supported' "$u64use"'
pub fn main() -> u8 { let mut a = 1u64; let mut b = 2u64; (a, b) = (b, a); u8::truncate(a * 10u64 + b) }'
reject borrow_in_branch 'writing to this place is not modelled' "$refs"'
pub fn main() -> u8 { let mut a = 1u64; let mut b = 2u64; bump(if a < b { &mut a } else { &mut b }); u8::truncate(a) }'
reject borrow_temporary 'not a variable, field or element' "$refs"'
fn mk() -> u64 { 3u64 }
pub fn main() -> u8 { bump(&mut mk()); 0u8 }'
reject match_borrow 'writing through a `&mut` binding into another value' "$refs"'
pub fn main() -> u8 { let mut o = Option::Some(1u64); match &mut o { Option::Some(v) => { *v += 1u64; } Option::None => {} } 0u8 }'
reject if_let_borrow 'writing through a `&mut` binding into another value' "$refs"'
pub fn main() -> u8 { let mut o = Option::Some(1u64); if let Option::Some(v) = &mut o { *v += 1u64; } 0u8 }'
reject self_match 'writing through a `&mut` binding into another value' 'use lang::int::{u8, u64};
pub enum E { A(u64), B }
impl E { fn inc(&mut self) { match self { E::A(v) => { *v += 1u64; } E::B => {} } } }
pub fn main() -> u8 { let mut e = E::A(1u64); e.inc(); 0u8 }'
# Only reads, but elaboration cannot tell: refused in every verifying mode, and here too.
reject match_read 'elaborated as a copy' 'use lang::int::{u8, u64};
pub enum E { A(u64), B }
impl E { fn get(&mut self) -> u64 { match self { E::A(v) => *v, E::B => 0u64 } } }
pub fn main() -> u8 { let mut e = E::A(1u64); u8::truncate(e.get()) }'
reject borrow_element 'writing through a `&mut` binding into another value' "$refs"'
pub fn main() -> u8 { let mut a = [P { x: 1u64, y: 2u64 }, P { x: 1u64, y: 2u64 }]; let e = &mut a[1usize].x; *e += 5u64; u8::truncate(a[1usize].x) }'
reject borrow_moved 'through a copy' "$refs"'
pub fn main() -> u8 { let mut n = 1u64; let r = &mut n; let q = r; *q += 1u64; u8::truncate(n) }'
reject borrow_destructured 'through a copy' "$refs"'
fn f(p: &mut P) { let P { x, y } = p; *x += *y; }
pub fn main() -> u8 { let mut p = P { x: 1u64, y: 2u64 }; f(&mut p); u8::truncate(p.x) }'
reject borrow_reseat 'verdict=check_err' "$refs"'
pub fn main() -> u8 { let mut n = 1u64; let mut m = 2u64; let mut r = &mut n; r = &mut m; *r += 1u64; u8::truncate(n) }'
# A `&mut` used as a `&` is a shared reference (tests/x64_exec/downgrade.tl runs the uses that
# compile). Nothing may write through one: the type checker or elaboration refuses it, whichever
# comes first. A `&mut` passed on as a value into a `&` elsewhere is refused.
# refused_view <name> <source>: a write through a `&` made from a `&mut` one.
refused_view() {
  printf '%s\n' "$2" >"$work/$1.tl"
  if x64_build "$work/$1.tl" "$work/$1"; then
    bad "$1 compiled (expected an error)"
  elif [ -e "$work/$1" ]; then
    bad "$1 failed but left a binary"
  elif ! grep -qaF -e 'verdict=check_err' -e 'a `&` reference made from a `&mut` one' "$work/$1.log"; then
    bad "$1 failed for another reason: $(tail -1 "$work/$1.log")"
  else
    ok
  fi
}
refused_view view_write "$refs"'
pub fn main() -> u8 { let mut a = 1u64; let s: &u64 = &mut a; *s = 5u64; u8::truncate(a) }'
refused_view view_method "$refs"'
pub fn main() -> u8 { let mut p = P { x: 1u64, y: 2u64 }; let s: &P = &mut p; s.add(5u64); u8::truncate(p.x) }'
reject view_assigned 'elaborated as a copy' "$refs"'
pub fn main() -> u8 { let x = 9u64; let mut b = 2u64; let mut s: &u64 = &x; s = &mut b; u8::truncate(*s) }'
reject view_moved 'elaborated as a copy' "$refs"'
fn view(r: &mut u64) -> u64 { let s: &u64 = r; *s }
pub fn main() -> u8 { let mut a = 1u64; u8::truncate(view(&mut a)) }'
reject view_field 'a `&mut` reference passed on as a value' "$refs"'
pub struct H<'"'"'a> { f: &'"'"'a u64 }
pub fn main() -> u8 { let mut a = 1u64; let h = H { f: &mut a }; u8::truncate(*h.f) }'
reject view_arm 'a `&mut` reference passed on as a value' "$refs"'
fn pick(c: bool) -> u64 { let mut a = 1u64; let mut b = 2u64; let s: &u64 = if c { &mut a } else { &mut b }; *s }
pub fn main() -> u8 { u8::truncate(pick(true)) }'
# The C backend cannot type `&_`, so this one runs on x86_64 only.
answers view_inferred 73 "$u64use"'
pub fn main() -> u8 { let mut a = 3u64; let b = 7u64; let mut t: &_ = &mut a; t = &b; u8::truncate(*t * 10u64 + a) }'
reject read_then_written 'a later operand writes a local that an earlier one reads' "$refs"'
fn step(x: &mut u64, n: &mut usize) { *x += 1u64; *n += 1usize; }
pub fn main() -> u8 { let mut a = [1u64, 2u64]; let mut k = 0usize; step(&mut a[k], &mut k); u8::truncate(a[0usize]) }'
reject two_fields 'a later operand writes a local that an earlier one reads' "$refs"'
fn two(x: &mut u64, y: &mut u64) { *x += 1u64; *y += 2u64; }
pub fn main() -> u8 { let mut p = P { x: 1u64, y: 2u64 }; two(&mut p.x, &mut p.y); u8::truncate(p.x) }'
reject struct_eq '`match` or `==` on a struct' "$rec"'
pub fn main() -> u8 { let p = P { x: 1u64, y: 2u64 }; let q = P { x: 1u64, y: 3u64 }; if p == q { 1u8 } else { 0u8 } }'
reject enum_eq '`==` on a struct or an enum with fields' 'pub enum E { A(u64), B }
pub fn main() -> u8 { let a = E::A(1u64); let b = E::A(2u64); if a == b { 1u8 } else { 0u8 } }'
# refused_by_both <name> <diagnostic> <source>: the C build fails for the reason x86_64 does.
refused_by_both() {
  reject "$1" "$2" "$3"
  if c_build "$work/$1.tl" "$work/c_$1"; then
    bad "$1 (C) compiled (expected an error)"
  elif ! grep -qaF -- "$2" "$work/c_$1.log"; then
    bad "$1 (C) failed for another reason: $(tail -1 "$work/c_$1.log")"
  else
    ok
  fi
}
# The C backend tags a variant with its discriminant, so two with one value were one variant there.
refused_by_both dup_discriminant 'same discriminant' 'pub enum E { A = 1, B = 0, C }
pub fn main() -> u8 { match E::C { E::A => 1u8, E::B => 2u8, E::C => 3u8 } }'
refused_by_both dup_payload_discriminant 'same discriminant' 'use lang::int::u8;
pub enum E { A(u8) = 5, B(u8) = 5 }
pub fn main() -> u8 { match E::B(7u8) { E::A(x) => x, E::B(y) => y } }'
# cli <name> <args...>: the command must fail and write no output file.
cli() {
  local n="$1"
  shift
  if timeout 60 "$tlc" "$@" >"$work/$n.log" 2>&1; then
    bad "$n succeeded (expected an error)"
  elif [ -e "$work/$n.bin" ]; then
    bad "$n failed but left a binary"
  else
    ok
  fi
}
cli emit_pcc tests/core0_exec/args9_verified.tl --target x86_64-linux --kernel internal --no-ndjson \
  --emit-pcc "$work/emit_pcc.lean" -o "$work/emit_pcc.bin"
cli bad_target tests/core0_exec/args9_verified.tl --target x86_64-macos -o "$work/bad_target.bin"
cli c_target_certified tests/core0_exec/args9_verified.tl --target c -o "$work/c_target_certified.bin"
cli ws_no_verify --no-verify --target x86_64-linux tests/alloc_oom/push_sum/tl.toml -o "$work/ws_no_verify.bin"

echo "== enums holding slices"
# A `&[u64; 4]` argument is a copy in the callee's frame: a value holding a slice of it, in whatever
# variant, must not be returned.
kept='use lang::int::{u8, u64, usize};
use lang::option::Option;
pub struct Big { pub a: u64, pub b: u64, pub c: u64, pub d: u64, pub e: u64, pub f: u64 }
pub struct Wr<'"'"'a> { pub s: &'"'"'a [u64], pub k: u64 }
pub enum E<'"'"'a> { A(Big), B(Wr<'"'"'a>) }
pub enum D<'"'"'a> { F(Big), In(E<'"'"'a>) }
pub enum P<'"'"'a> { L(Big), T((u64, Wr<'"'"'a>)) }
pub enum G<T> { Large(Big), Held(T) }'
# kept_ref <name> <return type> <value holding `a`>
kept_ref() {
  reject "$1" 'would return a pointer into its own stack frame' "$kept
fn hold(a: &[u64; 4usize]) -> $2 { $3 }
pub fn main() -> u8 { let a = [1u64, 2u64, 3u64, 4u64]; let _ = hold(&a); 0u8 }"
}
kept_ref kept_in_variant E 'E::B(Wr { s: a, k: 0u64 })'
kept_ref kept_in_nested D 'D::In(E::B(Wr { s: a, k: 0u64 }))'
kept_ref kept_in_tuple '(u64, P)' '(1u64, P::T((2u64, Wr { s: a, k: 0u64 })))'
kept_ref kept_in_generic 'G<Wr>' 'G::Held(Wr { s: a, k: 0u64 })'
kept_ref kept_in_option 'Option<E>' 'Option::Some(E::B(Wr { s: a, k: 0u64 }))'
kept_ref kept_in_array '[E; 2usize]' '[E::B(Wr { s: a, k: 0u64 }), E::B(Wr { s: a, k: 1u64 })]'
# `[a; 2]` holds the slice too. Only the arm64 check saw it.
kept_ref kept_in_repeat '[&[u64]; 2usize]' 'let s: [&[u64]; 2usize] = [a; 2usize]; s'
# A callee cannot rebind a `&mut [u64]`, so writing `d` back after `blit(d, &t)` carries no `t`.
answers same_slice_written_back 5 'use lang::int::{u8, u64, usize};
fn blit(d: &mut [u64], s: &[u64]) { if d.len() > 0usize && s.len() > 0usize { d[0usize] = s[0usize]; } }
fn fill(d: &mut [u64]) { let t: [u64; 2usize] = [5u64, 6u64]; blit(d, &t); }
pub fn main() -> u8 { let mut a: [u64; 2usize] = [0u64, 0u64]; fill(&mut a); u8::truncate(a[0usize]) }'
# A parameter pattern is not taken apart: the write through `x` was lost.
reject pattern_param 'a parameter pattern that binds names is not elaborated' 'use lang::int::{u8, u64};
pub struct P { pub x: u64, pub y: u64 }
fn set(P { x, .. }: &mut P) { *x = 5u64; }
pub fn main() -> u8 { let mut p: P = P { x: 1u64, y: 2u64 }; set(&mut p); u8::truncate(p.x) }'

echo "== soundness fixtures on x86_64"
# fixture <file> <exit code of the binary>: compiles, and runs as the source says.
fixture() {
  local n
  n="$(basename "$1" .tl)"
  if x64_build "$1" "$work/fx_$n"; then
    run "$work/fx_$n"
    if [ "$rc" -eq "$2" ]; then ok; else bad "$n exited $rc (expected $2)"; fi
  else
    bad "$n did not compile: $(tail -1 "$work/fx_$n.log")"
  fi
}
# refused <file> <text the diagnostic contains>: no binary.
refused() {
  local n
  n="$(basename "$1" .tl)"
  if x64_build "$1" "$work/fx_$n"; then
    bad "$n compiled (expected a refusal)"
  elif [ -e "$work/fx_$n" ]; then
    bad "$n failed but left a binary"
  elif ! grep -qaF -- "$2" "$work/fx_$n.log"; then
    bad "$n refused for another reason: $(tail -1 "$work/fx_$n.log")"
  else
    ok
  fi
}
fixture tests/L0_prim/narrow_signed_trap.tl 132
fixture tests/L0_prim/narrow_unsigned_trap.tl 132
fixture tests/L1_data/array_values.tl 0
fixture tests/L1_data/borrow_write_back.tl 0
fixture tests/L1_data/downgrade_shared_view.tl 0
fixture tests/certs/leaf_miscompiles.tl 0
fixture tests/certs/loop_literal_bound.tl 0
refused tests/L0_prim/trap_intrinsic.tl 'call to an external function is not supported'
refused tests/L1_data/aggregate_eq.tl 'on a struct or tuple'
refused tests/L1_data/enum_variant_compare.tl 'on a struct or an enum with fields'
refused tests/L1_data/variant_eq.tl 'on a struct or tuple'
refused tests/certs/widen_upper_bits.tl 'on a struct or tuple'
refused tests/L1_data/chosen_borrow_rejected.tl 'writing to this place is not modelled'
refused tests/L1_data/defer_skipped_rejected.tl '`defer`'
refused tests/L1_data/drop_skipped_rejected.tl 'verdict=check_err'
refused tests/L1_data/indexed_alias_rejected.tl 'writing through a `&mut` binding into another value'
refused tests/L1_data/moved_borrow_rejected.tl 'through a copy'
refused tests/L1_data/shared_slice_write_rejected.tl 'slice not borrowed `&mut`'
refused tests/L1_data/slice_kept_across_write_rejected.tl 'verdict=check_err'

echo "== verified builds"
# verified <name> <src> <args...>: tlc for x86_64-linux with the internal kernel; sets rc and log.
verified() {
  local n="$1" src="$2"
  shift 2
  log="$work/$n.log"
  timeout 120 "$tlc" "$src" --target x86_64-linux --kernel internal --no-ndjson "$@" >"$log" 2>&1
  rc=$?
}
verified mid_check examples/midpoint.tl
if [ "$rc" -eq 0 ] && grep -q ' verdict=pass ' "$log"; then ok; else bad "midpoint (no -o) did not verify: $(tail -1 "$log")"; fi
verified mid examples/midpoint.tl -o "$work/mid.bin"
if [ "$rc" -eq 0 ] && grep -q ' verdict=pass ' "$log" && [ -x "$work/mid.bin" ]; then
  run "$work/mid.bin"
  if [ "$rc" -eq 0 ]; then ok; else bad "midpoint exited $rc (expected 0)"; fi
else
  bad "midpoint did not verify and compile: $(tail -1 "$log")"
fi
# A `#[kernel]` clause has no x86_64 certificate yet: refused, never passed, with or without -o.
kspec=tests/certs/h1_honest_read_asserts_certified.tl
why=' verdict=unproved .*cert_status=refused detail=kernel-spec clauses cannot be certified for x86_64-linux '
verified kspec_check "$kspec"
if [ "$rc" -eq 3 ] && grep -q "$why" "$log"; then ok; else bad "kernel spec (no -o): rc=$rc $(tail -1 "$log")"; fi
verified kspec "$kspec" -o "$work/kspec.bin"
if [ "$rc" -eq 3 ] && grep -q "$why" "$log" && [ ! -e "$work/kspec.bin" ]; then ok; else bad "kernel spec: rc=$rc $(tail -1 "$log")"; fi
verified kspec_pcc "$kspec" --emit-pcc "$work/kspec.lean" -o "$work/kspec_pcc.bin"
if [ "$rc" -ne 0 ] && ! grep -q ' verdict=pass ' "$log" && [ ! -e "$work/kspec_pcc.bin" ] && [ ! -e "$work/kspec.lean" ]; then
  ok
else
  bad "kernel spec with --emit-pcc: rc=$rc $(tail -1 "$log")"
fi
# The proof reads signed method results as the binary does, and not as unsigned values.
cat >"$work/signed_verified.tl" <<'EOF'
use lang::int::{u8, u64, i8, i32, i64};

pub fn wrapped() -> (r: u64)
    ensures r == 18446744073709551488u64
{
    (i8::MAX.wrapping_add(1i8) as i64).cast_unsigned()
}

pub fn saturated() -> (r: u64)
    ensures r == 18446744071562067968u64
{
    (i32::MIN.saturating_add(0i32) as i64).cast_unsigned()
}

pub fn truncated() -> (r: u64)
    ensures r == 18446744073709551611u64
{
    (i32::truncate(4294967291u64).wrapping_add(0i32) as i64).cast_unsigned()
}

pub fn main() -> u8 {
    if wrapped() != 18446744073709551488u64 { return 1u8; }
    if truncated() != 18446744073709551611u64 { return 4u8; }
    if saturated() != 18446744071562067968u64 { return 2u8; }
    if i8::MAX.wrapping_add(1i8) >= 0i8 { return 3u8; }
    42u8
}
EOF
verified signed "$work/signed_verified.tl" -o "$work/signed.bin"
if [ "$rc" -eq 0 ] && grep -q ' verdict=pass ' "$log" && [ -x "$work/signed.bin" ]; then
  run "$work/signed.bin"
  if [ "$rc" -eq 42 ]; then ok; else bad "signed_verified exited $rc (expected 42)"; fi
else
  bad "signed_verified did not verify and compile: $(tail -1 "$log")"
fi
sed 's/r == 18446744073709551488u64$/r == 128u64/' "$work/signed_verified.tl" >"$work/signed_unsigned.tl"
verified signed_unsigned "$work/signed_unsigned.tl" -o "$work/signed_unsigned.bin"
if [ "$rc" -ne 0 ] && grep -q ' verdict=unproved .*`wrapped`' "$log" && [ ! -e "$work/signed_unsigned.bin" ]; then
  ok
else
  bad "the unsigned reading of a signed result was not refused: rc=$rc $(tail -1 "$log")"
fi
# `std`'s methods have no signature in a single file: `checked_*` returns the `Option` the unit
# imports, and its payload is widened as signed. (Verified only: a single file cannot link them.)
cat >"$work/signed_option.tl" <<'EOF'
use lang::int::{u64, i32, i64};
use std::option::Option;

pub fn next(x: i32) -> Option<i32> { x.checked_add(1i32) }

pub fn widened(x: i32) -> u64 {
    match x.checked_sub(x) {
        Option::Some(v) => (v as i64).cast_unsigned(),
        Option::None => 0u64,
    }
}
EOF
verified signed_option "$work/signed_option.tl"
if [ "$rc" -eq 0 ] && grep -q ' verdict=pass ' "$log"; then ok; else bad "signed_option did not verify: $(tail -1 "$log")"; fi

echo "== negative control"
# Remove every `ud2` (0f 0b) from a trap probe; the probe must then stop dying by SIGILL.
if [ -x "$work/u8_add" ]; then
  LC_ALL=C sed 's/\x0f\x0b/\xc9\xc3/g' "$work/u8_add" >"$work/u8_add_mutant" && chmod +x "$work/u8_add_mutant"
  run "$work/u8_add_mutant"
  if cmp -s "$work/u8_add" "$work/u8_add_mutant"; then
    bad "negative control: no ud2 found to patch"
  elif [ "$rc" -eq 132 ]; then
    bad "negative control: the patched probe still dies by SIGILL"
  else
    ok
  fi
else
  bad "negative control: no u8_add binary"
fi

echo "== shape v1 layout and seeded miscompiles"
shaped="$work/shape_sum"
if TL_X64_LAYOUT="$shaped.layout" x64_build tests/x64_exec/sum_widen.tl "$shaped"; then
  awk '/^fun /{ f = ($2 == "sum_u32_widened") } f' "$shaped.layout" >"$shaped.fun"
  if grep -v '^  at ' "$shaped.fun" | diff tests/x64_exec/golden/sum_u32_widened.layout - >"$shaped.diff"; then
    ok
  else
    bad "shape v1: the listing differs from the golden file (see $shaped.diff)"
  fi
  off="$(sed -n 's/^  at .* file_off=\([0-9]*\) .*/\1/p' "$shaped.fun")"
  len="$(sed -n 's/^fun sum_u32_widened len=\([0-9]*\) .*/\1/p' "$shaped.fun")"
  hex="$(awk '$1 == "code" { $1 = ""; printf "%s", $0 }' "$shaped.fun")"
  if [ -n "$off" ] && [ -n "$len" ] &&
    [ "$(echo $hex)" = "$(echo $(od -An -v -tx1 -j "$off" -N "$len" "$shaped"))" ]; then
    ok
  else
    bad "shape v1: the listed code is not the code in the binary"
  fi
  # mutant <name> <instruction bytes> <index of the byte to change> <new byte> <exit code>
  mutant() {
    local pre="${hex%%"$2"*}" m="$work/mutant_$1"
    if [ -z "$off" ] || [ "$pre" = "$hex" ]; then
      bad "seeded miscompile $1: no such instruction in sum_u32_widened"
      return
    fi
    cp "$shaped" "$m" &&
      printf "\\x$4" | dd of="$m" bs=1 seek=$((off + $(wc -w <<<"$pre") + $3)) conv=notrunc status=none
    run "$m"
    if cmp -s "$shaped" "$m"; then
      bad "seeded miscompile $1: the binary did not change"
    elif [ "$rc" -ne "$5" ]; then
      bad "seeded miscompile $1: the mutant exited $rc (expected $5)"
    else
      ok
    fi
  }
  # mov rax, 4; imul rdx, rax  ->  mov rax, 8; imul rdx, rax: the four-element sum (3) is wrong
  mutant index_scale ' 48 b8 04 00 00 00 00 00 00 00 48 0f af d0' 2 08 3
  # add rax, rcx; mov [..], rax  ->  sub rax, rcx; mov [..], rax: the one-element sum (2) is wrong
  mutant add_to_sub ' 48 01 c8 48 89' 1 29 2
else
  bad "shape v1: sum_widen did not compile: $(tail -1 "$shaped.log")"
fi

reasons="$work/shape_reasons"
if TL_X64_LAYOUT="$reasons.layout" x64_build tests/x64_exec/shape_reasons.tl "$reasons"; then
  sed -n -e 's/^fun \([a-z0-9_]*\) len=.*/\1 v1/p' -e 's/^fun \([a-z0-9_]*\) \(not-v1: .*\)/\1 \2/p' \
    "$reasons.layout" | grep -v '^main ' | LC_ALL=C sort >"$reasons.verdicts"
  if diff tests/x64_exec/golden/shape_reasons.layout "$reasons.verdicts" >"$reasons.diff"; then
    ok
  else
    bad "shape v1: the verdicts differ from the golden file (see $reasons.diff)"
  fi
else
  bad "shape v1: shape_reasons did not compile: $(tail -1 "$reasons.log")"
fi

echo "x64_exec: $pass passed, $fail failed (outputs in $work)"
[ "$fail" -eq 0 ]
