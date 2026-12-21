#!/usr/bin/env bash
# Tests of the proven compiler (compiler/proved/cc_expr.tl) against the base tools/cc_base/build.sh
# built in OUT (which runs this).
#
#   tests/cc_base/run.sh OUT          (UPDATE=1 rewrites the goldens)
#
# 1. statement.golden pins everything of ours the meaning of X64.Cc.Correct rests on.
# 2. tlc proves the compiler on the internal kernel, Lean and nanoda, and the theorem about
#    `compile` is the one pinned in compile.golden.
# 3. Every mutant of the compiler's code is refused, as are mutants of its contracts and of the
#    lemmas it names; Lean refuses its proof rewritten for a wrong opcode or a dropped trap.
# 4. The compiler, built natively, agrees with the CPU on random programs.
# Inside `nix develop`. Environment: TLC, TL_REPLAY_BIN, TL_NANODA, CC_JOBS (mutants proved in
# parallel, default 4), CC_PROGRAMS (random programs per seed, default 100000).
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(cd "$here/../.." && pwd)
out=$(cd "$1" && pwd)
base=$out/cc_base.ndjson
tlc=${TLC:-$root/build/native/tlc}
export TL_REPLAY_BIN=${TL_REPLAY_BIN:-$root/build/bin/tl_replay}
export TL_NANODA=${TL_NANODA:-$root/build/bin/nanoda_bin}
src=$root/compiler/proved/cc_expr.tl
jobs=${CC_JOBS:-4}
programs=${CC_PROGRAMS:-100000}
t=$out/tests
rm -rf "$t"
mkdir -p "$t/mutants" "$t/native" "$t/tmp"
export TMPDIR=$t/tmp
ulimit -s unlimited
ulimit -c 0

fail() { echo "cc_base tests: FAIL $*" >&2; exit 1; }

# --- 1. golden ---
golden() { LEAN_PATH=$out/lib lean --run "$root/tests/x64_base/Golden.lean" "$@"; }
{
  golden machine.lean.X64.CcStatement X64.Cc.Correct
  golden machine.lean.X64.CcSumStatement X64.Cc.SumProgram
  golden machine.lean.X64.CcSumStatement X64.Cc.SumsU32
  golden machine.lean.X64.CcCoreStatement X64.Cc.AgreesWithCore0
} | awk '!seen[$0]++' >"$t/golden.text"
while IFS=$'\t' read -r name text; do
  printf '%s  %s\n' "$(printf %s "$text" | sha256sum | cut -c1-64)" "$name"
done <"$t/golden.text" >"$t/statement.golden"
if [[ ${UPDATE:-0} == 1 ]]; then cp "$t/statement.golden" "$here/statement.golden"; fi
diff "$here/statement.golden" "$t/statement.golden" || fail "the statement, or what it rests on, changed"
echo "PASS golden: $(wc -l <"$t/statement.golden") constants"

# --- 2. the proof ---
prove() { # source, log, kernels, [ndjson prefix]
  local args=()
  if [[ -n ${4:-} ]]; then args=(--ndjson-out "$4.unit.ndjson" --merged-out "$4.merged.ndjson"); fi
  (cd "$root" && "$tlc" "$1" --base "$base" --kernel "$3" "${args[@]}") >"$2" 2>&1
}
prove "$src" "$t/proof.log" internal,lean,nanoda "$t/cc" || fail "the compiler is not proven (see $t/proof.log)"
grep -q ' verdict=pass ' "$t/proof.log" || fail "no verdict=pass (see $t/proof.log)"
for f in compile compile_sum; do
  lean --run "$here/Thm.lean" "$t/cc.merged.ndjson" "TactileUnit_cc_expr.$f.ensures"
done >"$t/compile.golden"
if [[ ${UPDATE:-0} == 1 ]]; then cp "$t/compile.golden" "$here/compile.golden"; fi
diff "$here/compile.golden" "$t/compile.golden" || fail "the theorem about compile changed"
echo "PASS proof on internal, Lean and nanoda: $(tail -n 1 "$t/compile.golden")"

# --- 3. mutants ---
# Each is `label<TAB>sed program`; a mutant must change the source and must not be proven.
mutants=$t/mutants/list
: >"$mutants"
add() { printf '%s\t%s\n' "$1" "$2" >>"$mutants"; }
# every line of a function body: delete or duplicate each push, bump each emitted byte and
# divisor, and change every comparison, loop step, index and call
awk '
  /^{/ { infn = 1 }
  /^}/ { infn = 0 }
  !infn { next }
  /^ +(out|code)\.push\(/ { print NR "\tdelete"; print NR "\tdup" }
  /^ +(out|code)\.push\(0x[0-9A-F]+u8\)/ { print NR "\tbyte" }
  /push\(u8::truncate/ { print NR "\tdivisor" }
  /(if|else if|while) .*(==|<) / { print NR "\tcond" }
  /i \+= 1usize/ { print NR "\tstep" }
  /let mut i: usize = 0usize/ { print NR "\tstart" }
  /emit_(const|param|add|sub|cmp|ite|else_|fi|second|var|setup|enter|next|close|get|wadd)\(code, t, v\)/ && !/^fn / { print NR "\tcall" }
  /emit_guard\((code|out), [0-9]+u8\)/ { print NR "\tlen" }
  /^ +out = emit_guard\(out, / { print NR "\tdelete" }
  /emit_setcc\(code, 0x[0-9A-F]+u8\)/ { print NR "\tbyte" }
  /emit_op\(code, tags\[i\], vals\[i\]\)/ { print NR "\ttag_index"; print NR "\tval_index" }
' "$src" >"$t/mutants/sites"
while IFS=$'\t' read -r line kind; do
  text=$(sed -n "${line}p" "$src")
  case $kind in
    delete) add "L$line delete" "${line}d" ;;
    dup) add "L$line duplicate" "${line}p" ;;
    byte)
      lit=$(grep -oE '0x[0-9A-F]+u8' <<<"$text")
      new=$(printf '0x%02Xu8' $(((${lit%u8} + 1) % 256)))
      add "L$line byte $lit->$new" "${line}s/$lit/$new/" ;;
    divisor)
      if [[ $text == *'/ '* ]]; then
        lit=$(sed -E 's|.*/ ([0-9]+)u64.*|\1|' <<<"$text")
        add "L$line divisor $lit" "${line}s|/ ${lit}u64|/ $((lit * 2))u64|"
      else
        add "L$line divisor none->2" "${line}s|truncate(v)|truncate(v / 2u64)|"
      fi ;;
    cond)
      if [[ $text == *'== '* ]]; then
        lit=$(sed -E 's/.*== ([0-9]+u[0-9]+).*/\1/' <<<"$text")
        n=${lit%u*}
        add "L$line cond == $lit" "${line}s/== $lit/== $((n + 1))u${lit#*u}/"
      else
        add "L$line cond < " "${line}s/ < / <= /"
      fi ;;
    step) add "L$line step" "${line}s/i += 1usize/i += 2usize/" ;;
    len)
      lit=$(sed -E 's/.*emit_guard\([a-z]+, ([0-9]+)u8\).*/\1/' <<<"$text")
      add "L$line guard length $lit" "${line}s/, ${lit}u8)/, $((lit + 1))u8)/" ;;
    start) add "L$line start" "${line}s/= 0usize/= 1usize/" ;;
    call)
      f=$(grep -oE 'emit_(const|param|add|sub|cmp|ite|else_|fi|second|var|setup|enter|next|close|get|wadd)' <<<"$text")
      case $f in
        emit_const) g=emit_param ;;
        emit_param) g=emit_const ;;
        emit_add) g=emit_const ;;
        emit_sub) g=emit_add ;;
        emit_cmp) g=emit_add ;;
        emit_ite) g=emit_fi ;;
        emit_else_) g=emit_fi ;;
        emit_fi) g=emit_else_ ;;
        emit_second) g=emit_add ;;
        emit_var) g=emit_const ;;
        emit_setup) g=emit_add ;;
        emit_enter) g=emit_next ;;
        emit_next) g=emit_close ;;
        emit_close) g=emit_setup ;;
        emit_get) g=emit_add ;;
        emit_wadd) g=emit_add ;;
      esac
      add "L$line call $f->$g" "${line}s/$f(/$g(/" ;;
    tag_index) add "L$line tag index" "${line}s/tags\[i\]/tags[0]/" ;;
    val_index) add "L$line val index" "${line}s/vals\[i\]/vals[0]/" ;;
  esac
done <"$t/mutants/sites"
# the contracts: what a function claims, and what the claims rest on
add "ensures of compile names the wrong slices" 's/^    ensures correct(code.view(), tags.view(), vals.view())$/    ensures correct(code.view(), tags.view(), tags.view())/'
add "requires of compile dropped" '/^pub fn compile/,/^{/s/^    requires tags.len() == vals.len()$//'
add "loop invariant about body dropped" '/^        invariant body(tags.view(), vals.view(), i as Nat, code.view())$/d'
add "loop bound invariant dropped" '/^        invariant (i as Nat) <= tags.view().len()$/d'
add "emit_op claims nothing" '/^fn emit_op/,/^{/s/^    ensures .*$//'
add "emit_add requires too little" '/^fn emit_add/,/^{/s/^    requires t != 1u8$//'
add "emit_add takes the tag of -" '/^fn emit_add/,/^{/s/^    requires t != 3u8$//'
add "emit_sub requires nothing" '/^fn emit_sub/,/^{/s/^    requires t == 3u8$//'
add "emit_add takes the tag of a comparison" '/^fn emit_add/,/^{/s/^    requires t != 4u8$//'
add "emit_cmp requires nothing" '/^fn emit_cmp/,/^{/s/^    requires t == 4u8$//'
add "emit_ite requires nothing" '/^fn emit_ite/,/^{/s/^    requires t == 5u8$//'
add "emit_add takes the tag of if" '/^fn emit_add/,/^{/s/^    requires t != 5u8$//'
add "emit_add takes the tag of a let's end" '/^fn emit_add/,/^{/s/^    requires t != 8u8$//'
add "emit_add takes the tag of a bound value" '/^fn emit_add/,/^{/s/^    requires t != 9u8$//'
add "emit_second requires nothing" '/^fn emit_second/,/^{/s/^    requires t == 8u8$//'
add "emit_var requires nothing" '/^fn emit_var/,/^{/s/^    requires t == 9u8$//'
add "emit_entry forgets the earlier entries" '/^fn emit_entry/,/^{/s/^    requires body(.*$//'
add "emit_ret requires too little" '/^fn emit_ret/,/^{/s/^    requires n == tags.len()$//'
# the lemmas: a statement the base does not prove is refused by the kernel, even when the code
# agrees with it
# a wrong compiler: the wrong opcode, or no trap, in the code alone and with a lemma to match
no_trap='/^    out\.push(0x73u8);$/,/^    out\.push(0x0Bu8);$/d'
add "wrong opcode: + emits sub" '/^fn emit_add(/,/^}/s/^    out\.push(0x01u8);$/    out.push(0x29u8);/'
add "wrong opcode: - emits add" '/^fn emit_sub(/,/^}/s/^    out\.push(0x29u8);$/    out.push(0x01u8);/'
add "lemma and code agree on sub for +" '/^law op_add(/,/ensures/s/push(0x01u8)\.push(0xD0u8)/push(0x29u8).push(0xD0u8)/; /^fn emit_add(/,/^}/s/^    out\.push(0x01u8);$/    out.push(0x29u8);/'
add "lemma and code agree on add for -" 's/push(0x29u8)\.push(0xD0u8)/push(0x01u8).push(0xD0u8)/; /^fn emit_sub(/,/^}/s/^    out\.push(0x29u8);$/    out.push(0x01u8);/'
for op in add sub; do
  add "dropped trap in $op: no jnc and ud2" "/^fn emit_$op(/,/^}/{$no_trap}"
  add "lemma and code agree on a dropped trap in $op" "/^law op_$op(/,/ensures/s/\.push(0x73u8)\.push(0x02u8)\.push(0x0Fu8)\.push(0x0Bu8)//; /^fn emit_$op(/,/^}/{$no_trap}"
done
add "lemma lets + take the tag of -" '/^law op_add(/,/ensures/s/^    requires t != 3u8$//'
add "lemma lets + take the tag of a comparison" '/^law op_add(/,/ensures/s/^    requires t != 4u8$//'
add "lemma lets + take the tag of if" '/^law op_add(/,/ensures/s/^    requires t != 5u8$//'
add "lemma lets + take the tag of a let's end" '/^law op_add(/,/ensures/s/^    requires t != 8u8$//'
add "lemma lets + take the tag of a bound value" '/^law op_add(/,/ensures/s/^    requires t != 9u8$//'
add "lemma and code agree: let keeps the bound value" '/^law op_second(/,/ensures/s/push(0x58u8)\.push(0x41u8)\.push(0x5Au8)/push(0x41u8).push(0x5Au8).push(0x58u8)/; /^fn emit_second(/,/^}/{/^    out\.push(0x58u8);$/d;s/^    out\.push(0x5Au8);$/&\n    out.push(0x58u8);/}'
add "lemma and code agree: a bound value read without rsp" 's/push(0xE0u8)/push(0xC0u8)/g; s/^    out\.push(0xE0u8);$/    out.push(0xC0u8);/'
add "lemma and code agree on setbe for <" '/^law op_lt(/,/ensures/s/push(0x92u8)/push(0x96u8)/; s/emit_setcc(code, 0x92u8)/emit_setcc(code, 0x96u8)/'
add "lemma and code agree on a wrong ret byte" '/^law correct_of_body/,/ensures/s/push(0x58u8)\.push(0xC3u8)/push(0x58u8).push(0xC2u8)/; /^fn emit_ret(/,/^}/s/^    out\.push(0xC3u8);$/    out.push(0xC2u8);/'
add "emit_add takes the tag of a fold's setup" '/^fn emit_add/,/^{/s/^    requires t != 10u8$//'
add "lemma lets + take the tag of a fold's setup" '/^law op_add(/,/ensures/s/^    requires t != 10u8$//'
add "emit_add takes the tag of a fold's head" '/^fn emit_add/,/^{/s/^    requires t != 11u8$//'
add "lemma lets + take the tag of a fold's head" '/^law op_add(/,/ensures/s/^    requires t != 11u8$//'
add "emit_add takes the tag of a fold's step" '/^fn emit_add/,/^{/s/^    requires t != 12u8$//'
add "lemma lets + take the tag of a fold's step" '/^law op_add(/,/ensures/s/^    requires t != 12u8$//'
add "emit_add takes the tag of a fold's end" '/^fn emit_add/,/^{/s/^    requires t != 13u8$//'
add "lemma lets + take the tag of a fold's end" '/^law op_add(/,/ensures/s/^    requires t != 13u8$//'
add "emit_setup requires nothing" '/^fn emit_setup(/,/^{/s/^    requires t == 10u8$//'
add "emit_enter requires nothing" '/^fn emit_enter(/,/^{/s/^    requires t == 11u8$//'
add "emit_next requires nothing" '/^fn emit_next(/,/^{/s/^    requires t == 12u8$//'
add "emit_close requires nothing" '/^fn emit_close(/,/^{/s/^    requires t == 13u8$//'
add "lemma and code agree: the index steps by 2" '/^law op_next(/,/ensures/s/push(0xC2u8)\.push(0x01u8)/push(0xC2u8).push(0x02u8)/; /^fn emit_next(/,/^}/{/^    out\.push(0xC2u8);$/{n;s/0x01u8/0x02u8/}}'
past_end='s/push(0x72u8)/push(0x76u8)/g; s/^    out\.push(0x72u8);$/    out.push(0x76u8);/'
add "lemma and code agree: one round too many, jbe for jb" "/^law enter_tail_of(/,/ensures/{$past_end}; /^fn push_enter_test(/,/^}/{$past_end}; /^fn push_enter_tail(/,/^}/{$past_end}"
add "lemma and code agree: the finished loop returns" 's/push(0x74u8)\.push(0x02u8)\.push(0x58u8)/push(0x74u8).push(0x00u8).push(0x58u8)/; /^fn emit_close(/,/^}/{/^    out\.push(0x74u8);$/{n;s/0x02u8/0x00u8/}}'
add "emit_add takes the tag of a slice element" '/^fn emit_add/,/^{/s/^    requires t != 14u8$//'
add "lemma lets + take the tag of a slice element" '/^law op_add(/,/ensures/s/^    requires t != 14u8$//'
add "emit_get requires nothing" '/^fn emit_get(/,/^{/s/^    requires t == 14u8$//'
add "lemma and code agree: get reads one past the end, jbe for jb" "/^law op_get(/,/ensures/{$past_end}; /^fn push_get_check(/,/^}/{$past_end}; /^fn emit_get(/,/^}/{$past_end}"
nops='s/push(0x72u8)\.push(0x02u8)\.push(0x0Fu8)\.push(0x0Bu8)/push(0x90u8).push(0x90u8).push(0x90u8).push(0x90u8)/g; s/^    out\.push(0x\(72\|02\|0F\|0B\)u8);$/    out.push(0x90u8);/'
add "lemma and code agree: get without the bounds check" "/^law op_get(/,/ensures/{$nops}; /^fn push_get_check(/,/^}/{$nops}; /^fn emit_get(/,/^}/{$nops}"
rsi='s/push(0xF8u8)/push(0xF0u8)/g; s/^    out\.push(0xF8u8);$/    out.push(0xF0u8);/'
add "lemma and code agree: get indexes from the length, not the address" "/^law op_get(/,/ensures/{$rsi}; /^fn push_get_load(/,/^}/{$rsi}"
add "emit_add takes the tag of wrapping_add" '/^fn emit_add/,/^{/s/^    requires t != 15u8$//'
add "lemma lets + take the tag of wrapping_add" '/^law op_add(/,/ensures/s/^    requires t != 15u8$//'
add "emit_wadd requires nothing" '/^fn emit_wadd(/,/^{/s/^    requires t == 15u8$//'
add "lemma and code agree: wrapping_add subtracts" '/^law op_wadd(/,/ensures/s/push(0x01u8)\.push(0xD0u8)/push(0x29u8).push(0xD0u8)/; /^fn emit_wadd(/,/^}/s/^    out\.push(0x01u8);$/    out.push(0x29u8);/'
add "compile_sum for any program" '/^pub fn compile_sum/,/^{/s/^    requires sum_program(.*$//'
add "the sum lemma assumes no correct code" '/^law sums_of_correct(/,/ensures/s/^    requires correct(.*$//'
add "the Core0 lemma assumes no sum" '/^law core_of_sums(/,/ensures/s/^    requires sums_u32(.*$//'
add "lemma drops a hypothesis" '/^law body_step/,/ensures/s/^    requires n < tags.len()$//'

n=0
while IFS=$'\t' read -r label prog; do
  n=$((n + 1))
  d=$t/mutants/m$n
  mkdir -p "$d"
  sed "$prog" "$src" >"$d/cc_expr.tl"
  printf '%s\n' "$label" >"$d/label"
  ! cmp -s "$d/cc_expr.tl" "$src" || fail "mutant did not apply: $label"
done <"$mutants"
try() { # mutant dir: refused means not proven
  if prove "$1/cc_expr.tl" "$1/log" internal; then echo survived >"$1/result"
  elif grep -qE ' verdict=(unproved|check_err|precheck_err|kernel_err) ' "$1/log"; then echo refused >"$1/result"
  else echo "broken: no verdict" >"$1/result"; fi
}
export -f try prove
export tlc base root
seq 1 "$n" | xargs -P "$jobs" -I{} bash -c 'try "$0"' "$t/mutants/m{}"
survived=0
for ((i = 1; i <= n; i++)); do
  d=$t/mutants/m$i
  r=$(cat "$d/result" 2>/dev/null || echo missing)
  if [[ $r != refused ]]; then
    echo "  mutant $r: $(cat "$d/label") (see $d/log)"
    survived=$((survived + 1))
  fi
done
[[ $survived -eq 0 ]] || fail "$survived of $n mutants were not refused"
echo "PASS all $n mutants refused"

# The same two wrong compilers with the Lean proof rewritten to match: Lean refuses it.
m=0
lean_mutant() { # label, sed program over CcProof.lean
  m=$((m + 1))
  local d=$t/lean/m$m src=$out/src/machine/lean/X64/CcProof.lean
  mkdir -p "$d/machine/lean/X64"
  sed "$2" "$src" >"$d/machine/lean/X64/CcProof.lean"
  ! cmp -s "$d/machine/lean/X64/CcProof.lean" "$src" || fail "mutant did not apply: $1"
  if LEAN_PATH=$out/lib lean -R "$d" -o "$d/CcProof.olean" "$d/machine/lean/X64/CcProof.lean" >"$d/log" 2>&1; then
    fail "Lean proved a wrong compiler: $1"
  fi
  grep -q 'error' "$d/log" || fail "Lean failed without an error: $1 (see $d/log)"
}
in_add='/^def addCode/{@};/^theorem OpStep\.add/,/subst h/{@};/^theorem run_plus/,/^theorem run_wadd/{@};/^theorem run_cmp/,/^theorem run_expr/{@}'
in_sub='/^def subCode/{@};/^theorem OpStep\.sub/,/subst ht h/{@};/^theorem run_minus/,/^theorem run_plus/{@}'
add_opcode='s/0x4C, 0x01/0x4C, 0x29/g;s/0x4C) 0x01/0x4C) 0x29/g'
sub_opcode='s/0x4C, 0x29/0x4C, 0x01/g;s/0x4C) 0x29/0x4C) 0x01/g'
trap='s/0x73, 0x02, 0x0F, 0x0B/0x90, 0x90, 0x90, 0x90/g;s/0x73) 0x02) 0x0F) 0x0B/0x90) 0x90) 0x90) 0x90/g'
lean_mutant "wrong opcode: + emits sub" "${in_add//@/$add_opcode}"
lean_mutant "wrong opcode: - emits add" "${in_sub//@/$sub_opcode}"
in_wadd='/^def waddCode/{@};/^theorem OpStep\.wadd/,/subst/{@};/^theorem run_wadd/,/^theorem run_cmp/{@}'
lean_mutant "wrong opcode: wrapping_add emits sub" "${in_wadd//@/$add_opcode}"
lean_mutant "dropped trap of +: nops for jnc and ud2" "${in_add//@/$trap}"
lean_mutant "dropped trap of -: nops for jnc and ud2" "${in_sub//@/$trap}"
in_lt='/^def setOp/,/^def subCode/{@};/^theorem OpStep\.lt/,/subst/{@}'
lean_mutant "wrong condition: < emits setbe" "${in_lt//@/s/| 0 => 0x92/| 0 => 0x96/;s/0x0F) 0x92/0x0F) 0x96/}"
# `if` with `jz` for `jnz` runs `else` when the condition holds
in_if='/^def ifCode/,/^def elseCode/{@};/^theorem OpStep\.ite /,/simp only/{@};/^theorem goes_if (/,/^theorem goes_else/{@}'
wrong_if='s/0x75, 0x06/0x74, 0x06/g;s/0x75) 0x06)/0x74) 0x06)/g;s/(cc := 5) (rel := 6)/(cc := 4) (rel := 6)/;s/flags.test 5 = some (!Nat.beq x 0)/flags.test 4 = some (Nat.beq x 0)/;s/^    show (match (step o (step o (step o (step o s)))).flags.zf with$/    exact hz4/;/^      | some v => some (!v) | none => none) = _$/d;/^    rw \[hz4\]$/d'
lean_mutant "wrong branch: if runs else when the condition holds" "${in_if//@/$wrong_if}"
# `let` popping in the other order keeps the bound value and drops the body's
keeps='s/\[0x58, 0x41, 0x5A, 0x50\]/[0x41, 0x5A, 0x58, 0x50]/;s/0x04) 0x58) 0x41) 0x5A) 0x50)/0x04) 0x41) 0x5A) 0x58) 0x50)/'
pops='s/\[0x58\] ++ (\[0x41, 0x5A\] ++/[0x41, 0x5A] ++ ([0x58] ++/;s/(pre ++ \[0x58\]) ++ \[0x41, 0x5A\] ++/(pre ++ [0x41, 0x5A]) ++ [0x58] ++/'
pops+=';s/(pre ++ \[0x58\] ++ \[0x41, 0x5A\])/(pre ++ [0x41, 0x5A] ++ [0x58])/g;s/(pre ++ \[0x58\]).length = pre.length + 1/(pre ++ [0x41, 0x5A]).length = pre.length + 2/'
pops+=';s/hdec1 : decode \[0x58\] = some (.pop 0, 1)/hdec1 : decode [0x41, 0x5A] = some (.pop 10, 2)/;s/hdec2 : decode \[0x41, 0x5A\] = some (.pop 10, 2)/hdec2 : decode [0x58] = some (.pop 0, 1)/'
pops+=';s/obtain ⟨h1, hr0, _⟩ := do_pop h0 hb o (r := 0) h /obtain ⟨h1, _, _⟩ := do_pop h0 hb o (r := 10) h /;s/hdec1 (by decide) (Or.inl rfl)/hdec1 (by decide) (Or.inr rfl)/'
pops+=';s/obtain ⟨h2, _, hkeep⟩ := do_pop h0 hb o (r := 10) h1/obtain ⟨h2, hr0, _⟩ := do_pop h0 hb o (r := 0) h1/;s/hdec2 (by decide) (Or.inr rfl)/hdec2 (by decide) (Or.inl rfl)/'
pops+=';s/(by rw \[hkeep 0 (by decide) (by decide)\]; exact hr0) hyb/(by exact hr0) hyb/'
# `jbe` for `jb` runs one round more than the count
in_loop='/^def enterCode/,/^def nextCode/{@};/^def enterTail/,/^theorem OpStep\.next/{@};/^theorem goes_call/,/^theorem goes_back/{@}'
jbe='s/0x72, 0x0B/0x76, 0x0B/g;s/0x72) 0x0B)/0x76) 0x0B)/g;s/(cc := 2)/(cc := 6)/g;s/flags.test 2 = some/flags.test 6 = some/g'
lean_mutant "one round too many: jbe for jb" "${in_loop//@/$jbe}"
in_get='/^def checkCode/,/^def loadCode/{@};/^theorem OpStep\.get/,/simp only/{@};/^theorem run_get/,/^theorem run_un/{@}'
past='s/0x72, 0x02/0x76, 0x02/g;s/0x72) 0x02)/0x76) 0x02)/g;s/(cc := 2)/(cc := 6)/g;s/flags.test 2 = some/flags.test 6 = some/g'
lean_mutant "get reads one past the end: jbe for jb" "${in_get//@/$past}"
lean_mutant "let keeps the bound value" "/^def secondCode/{$keeps};/^theorem OpStep\.second/,/simp/{$keeps};/^theorem run_second/,/^theorem run_const/{$pops}"
echo "PASS Lean refuses the proof of $m wrong compilers"

# The statement about Core0 is about the program tlc printed (SumCore.lean): with one literal of
# it changed, the proof must not go through.
d=$t/lean/core
mkdir -p "$d/lib"
cp -r "$out/lib/." "$d/lib/"
sed 's/\.Lit (\.Word \.W64 0), \.Res 0/.Lit (.Word .W64 1), .Res 0/' "$out/src/SumCore.lean" >"$d/SumCore.lean"
! cmp -s "$d/SumCore.lean" "$out/src/SumCore.lean" || fail "mutant did not apply: the Core0 program"
(LEAN_PATH=$d/lib lean -R "$d" -o "$d/lib/SumCore.olean" "$d/SumCore.lean" &&
  LEAN_PATH=$d/lib lean -R "$out/src" -o "$d/lib/machine/lean/X64/CcCoreStatement.olean" \
    "$out/src/machine/lean/X64/CcCoreStatement.lean") >"$d/log" 2>&1 || fail "the changed program does not load (see $d/log)"
if LEAN_PATH=$d/lib lean -R "$out/src" -o "$d/CcCore.olean" "$out/src/machine/lean/X64/CcCore.lean" >>"$d/log" 2>&1; then
  fail "Lean proved the theorem about a changed Core0 program"
fi
grep -q 'CcCore\.lean:[0-9]*:[0-9]*: error' "$d/log" || fail "Lean failed elsewhere (see $d/log)"
echo "PASS Lean refuses the proof about a changed Core0 program"

# --- 4. the compiler against the CPU ---
d=$t/native
cat "$src" "$here/driver.tl.in" >"$d/cc_driver.tl"
{
  printf '[package]\nname = "cc_driver"\nversion = "0.1.0"\nkind = "bin"\nentry = "cc_driver.tl"\n\n[dependencies]\n'
  for dep in door ir lang std tactics tactics_api tcb term; do printf '%s = { path = "%s/%s" }\n' "$dep" "$root" "$dep"; done
  printf '\n[proof]\ntactics = ["tactics"]\ndefault = "tactics::crush"\n'
} >"$d/tl.toml"
(cd "$root" && "$tlc" --no-verify --target c "$d/tl.toml" -o "$d/cc.c") >"$d/emit.log" 2>&1 || fail "cannot compile the driver (see $d/emit.log)"
clang -std=c99 -O2 -w "$root/std/os/rt/tl_rt_posix.c" "$d/cc.c" -o "$d/cc"
clang -std=gnu11 -O2 -Wall -Wextra -Werror "$here/harness.c" -o "$d/harness"
for seed in 1 2 3; do
  "$d/harness" gen "$seed" "$programs" "$d/cases.bin"
  "$d/cc" <"$d/cases.bin" >"$d/code.bin" || fail "the compiler failed on seed $seed"
  "$d/harness" run "$seed" "$programs" "$d/code.bin" || fail "seed $seed disagrees with the CPU"
done
# the control: the code of `sum_u32_widened` does not return the sum of another list
! "$d/harness" run "$seed" "$programs" "$d/code.bin" tail >"$d/tail.log" 2>&1 &&
  grep -q 'sum_u32_widened is wrong' "$d/tail.log" || fail "the control passed (see $d/tail.log)"
echo "PASS native differential"
