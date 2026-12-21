#!/usr/bin/env bash
# Tests of the x86_64 base built in OUT by tools/x64_base/build.sh (which runs this).
#
#   tests/x64_base/run.sh OUT        (UPDATE=1 rewrites statement.golden)
#
# 1. statement.golden pins everything of ours the meaning of the statement rests on.
# 2. M1Test.lean (non-vacuity, executables the statement is false of, files the loader
#    refuses) is replayed on the internal kernel, Lean and nanoda on top of the base.
# 3. Mutations that make the statement unsatisfiable or weaker fail the golden and M1Test.
# 4. tlc accepts the `#[kernel]` bindings of examples/sum_loop against the base and rejects
#    wrong ones by name.
# Inside `nix develop`. Environment: TLC, TL_REPLAY_BIN, TL_NANODA, and TL_LEAN_PATH (the Lean
# libraries of the certificates, with SumSpec; default build/lean_out).
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(cd "$here/../.." && pwd)
out=$(cd "$1" && pwd)
lib=$out/lib
base=$out/x64_base.ndjson
tlc=${TLC:-$root/build/native/tlc}
export TL_REPLAY_BIN=${TL_REPLAY_BIN:-$root/build/bin/tl_replay}
export TL_NANODA=${TL_NANODA:-$root/build/bin/nanoda_bin}
t=$out/tests
rm -rf "$t"
mkdir -p "$t/src" "$t/lib" "$t/tmp"
export TMPDIR=$t/tmp
ulimit -s unlimited
ulimit -c 0 # one of the programs below segfaults

fail() { echo "x64_base tests: FAIL $*" >&2; exit 1; }

# Independent checks run in parallel; `settle` fails if any of them failed.
pids=()
spawn() { "$@" & pids+=($!); }
settle() {
  local p bad=0
  for p in "${pids[@]}"; do wait "$p" || bad=1; done
  pids=()
  [[ $bad -eq 0 ]] || exit 1
}

# --- 1. golden ---
golden() { # lib dir: "sha256  name" lines
  LEAN_PATH=$1 lean --run "$here/Golden.lean" machine.lean.X64.M1Statement X64.M1.Statement >"$1.golden.text"
  while IFS=$'\t' read -r name text; do
    printf '%s  %s\n' "$(printf %s "$text" | sha256sum | cut -c1-64)" "$name"
  done <"$1.golden.text"
}
golden "$lib" >"$t/statement.golden"
if [[ ${UPDATE:-0} == 1 ]]; then cp "$t/statement.golden" "$here/statement.golden"; fi
diff "$here/statement.golden" "$t/statement.golden" || fail "the statement, or what it rests on, changed"
echo "PASS golden: $(wc -l <"$t/statement.golden") constants"

# --- 2. test executables ---
image() { # name, sed program ('' for none), native exit status, [source, default sum.s]
  local src=$here/${4:-sum.s}
  sed "$2" "$src" >"$t/$1.s"
  [[ -z $2 ]] || ! cmp -s "$t/$1.s" "$src" || fail "the mutation for $1 did not apply"
  as -o "$t/$1.o" "$t/$1.s"
  ld -T "$here/link.ld" --build-id=none -o "$t/$1.elf" "$t/$1.o"
  local rc=0
  { timeout 10 "$t/$1.elf"; } 2>/dev/null || rc=$? # some crash, one would spin if wrong
  [[ $rc -eq $3 ]] || fail "$1.elf exits $rc natively, expected $3"
}
image sum '' 100
image skip 's/^    xor ecx, ecx .*/    mov ecx, 1/' 90
image frame 's/^    sub rsp, 4096$/    sub rsp, 4104/' 100 # the real stack is larger
image push 's/^    ret$/    xor ecx, ecx\n    push rcx\n    ret/' 139
image rbx 's/^    ret$/    mov ebx, 1\n    ret/' 100
# write(1, 0, 0) before returning
image write 's/^    mov rax, \[rbp - 8\]$/    mov edi, 1\n    mov esi, 0\n    mov edx, 0\n    mov eax, 1\n    syscall\n&/' 100
# write(1, 0, 0) and spin, for the empty slice only
image write_spin 's/^    xor eax, eax .*/    cmp rsi, 0\n    jne 5f\n    mov edi, 1\n    mov esi, 0\n    mov edx, 0\n    mov eax, 1\n    syscall\n4:  {disp32} jmp 4b\n5:\n&/' 100
# Returning wrongly. The first two satisfied the statement when it ran the function with a
# return address of 0.
image ret_read '' 7 ret_read.s
image ret_write '' 139 ret_write.s
image caller 's/^    push rbp$/    mov rcx, [rsp]\n    lea rdx, [rip + after_call]\n    cmp rcx, rdx\n    je 3f\n    mov eax, 7\n    ret\n3:  push rbp/' 100
image away 's/^    ret$/    lea rcx, [rip + away]\n    mov [rsp], rcx\n    ret\naway:\n    mov edi, 9\n    mov eax, 60\n    syscall/' 9
# told to return to `spin` in `_start`, goes there without popping the address
image leave 's/^    push rbp$/    mov rcx, [rsp]\n    lea rdx, [rip + spin]\n    cmp rcx, rdx\n    jne 3f\n    push rcx\n    ret\n3:  push rbp/; s/^    syscall$/&\nspin:\n    {disp32} jmp spin/' 100
# memory the function may not touch, and jumps to what is not its code
image over 's/^    jae 2f$/    ja 2f/' 100 # reads one element past the slice: zeros follow natively
image write_slice 's/^    mov edx, \[rdx\]$/    mov [rdx], ecx\n&/' 139
image write_caller 's/^    mov rsp, rbp$/    mov [rbp + 16], rax\n&/' 100
image write_code 's/^    mov rsp, rbp$/    lea rdx, [rip + sum_u32_widened]\n    mov [rdx], rax\n&/' 139
image jump_data 's/^    mov rax, \[rbp - 8\]$/    jmp data/' 139
# into the immediate of a `movabs`, which holds `mov eax, 7; ret`
image jump_mid 's/^sum_u32_widened:$/&\n    {disp32} jmp 9f+2\n9:  movabs rax, 0x9090c300000007b8/' 7
# Accepted: reads its return address and puts it back.
image popret 's/^    ret$/    pop rcx\n    push rcx\n    ret/' 100

bytes() { # file [offset length]: comma-separated
  od -An -v -tu1 ${2:+-j "$2"} ${3:+-N "$3"} "$1" | tr -s ' \n' ' ' | sed 's/^ //; s/ $//; s/ /, /g'
}
segments() { # file: the PT_LOAD headers, as readelf reads them
  local sep='' type off vaddr paddr filesz memsz rest perm
  readelf -lW "$1" | while read -r type off vaddr paddr filesz memsz rest; do
    [[ $type == LOAD ]] || continue
    perm=${rest% 0x*}
    case ${perm// /} in R) perm=.r ;; RE) perm=.rx ;; RW) perm=.rw ;; *) fail "flags $perm" ;; esac
    printf '%s{ vaddr := %d, memsz := %d, bytes := [%s], perm := %s }' \
      "$sep" "$vaddr" "$memsz" "$(bytes "$1" $((off)) $((filesz)))" "$perm"
    sep=', '
  done
}
symbol() { # file, name: "value size", as readelf reads them
  readelf -sW "$1" | awk -v n="$2" '$8 == n { print $2, $3 }'
}
{
  echo "import machine.lean.X64.Load"
  echo "set_option maxRecDepth 100000"
  echo "namespace X64.M1.Test"
  echo "open X64"
  for name in sum skip frame push rbx write write_spin ret_read ret_write caller away leave popret \
      over write_slice write_caller write_code jump_data jump_mid; do
    f=$t/$name.elf
    read -r addr size <<<"$(symbol "$f" sum_u32_widened)"
    read -r ret _ <<<"$(symbol "$f" after_call)"
    echo "def ${name}Image : List Nat := [$(bytes "$f")]"
    echo "def ${name}Segs : List Segment := [$(segments "$f")]"
    echo "def ${name}Addr : Nat := $((16#$addr))"
    echo "def ${name}Size : Nat := $size"
    echo "def ${name}Ret : Nat := $((16#$ret))"
  done
  read -r spin _ <<<"$(symbol "$t/leave.elf" spin)"
  echo "def leaveSpin : Nat := $((16#$spin))"
  echo "end X64.M1.Test"
} >"$t/src/M1Images.lean"
cp "$here/M1Test.lean" "$t/src/"

lean -R "$out/src" -o "$lib/machine/lean/X64/KernelRfl.olean" "$out/src/machine/lean/X64/KernelRfl.lean"
for m in M1Images M1Test; do
  LEAN_PATH=$t/lib:$lib lean -R "$t/src" -o "$t/lib/$m.olean" "$t/src/$m.lean"
done

roots=$(printf 'X64.M1.Test.%s,' entry_ok sum_nonvacuous popret_accepted skip_refuted frame_refuted \
  push_refuted rbx_refuted write_refuted write_spin_refuted ret_read_refuted ret_write_refuted \
  caller_refuted away_refuted leave_refuted refuse_class refuse_shared_page refuse_bss refuse_short)
# A second batch, replayed after the first: with these in the same stream the internal kernel
# peaked at 136 GB instead of 80, and the first batch already runs two internal replays at once.
faults=$(printf 'X64.M1.Test.%s,' over_refuted write_slice_refuted write_caller_refuted \
  write_code_refuted jump_data_refuted jump_mid_refuted)
export_tests() { # out, roots, [--unit]
  LEAN_PATH=$t/lib:$lib lean --run "$root/tools/x64_base/Export.lean" "$base" "$1" M1Test "$2" ${3:-}
}
export_tests "$t/closed.ndjson" "$roots"
export_tests "$t/unit.ndjson" "$roots" --unit
export_tests "$t/faults.ndjson" "$faults"
export_tests "$t/faults-unit.ndjson" "$faults" --unit
check() { # label, tlc arguments
  local label=$1 start rc=0 log=$t/$1.log
  shift
  start=$(date +%s.%N)
  (cd "$root" && "$tlc" "$@") >"$log" 2>&1 || rc=$?
  awk -v l="$label" -v a="$start" -v b="$(date +%s.%N)" 'BEGIN { printf "  %-15s %.1fs\n", l, b - a }'
  [[ $rc -eq 0 ]] || { tail -n 5 "$log" | cut -c1-600 >&2; fail "$label (see $log)"; }
}
spawn check internal-closed --replay "$t/closed.ndjson" --kernel internal
spawn check lean-closed --replay "$t/closed.ndjson" --kernel lean
spawn check nanoda --replay "$t/closed.ndjson" --kernel nanoda
spawn check internal-unit --replay "$t/unit.ndjson" --base "$base" --kernel internal
spawn check lean-unit --replay "$t/unit.ndjson" --base "$base" --kernel lean
settle
spawn check internal-faults --replay "$t/faults-unit.ndjson" --base "$base" --kernel internal
spawn check lean-faults --replay "$t/faults.ndjson" --kernel lean
spawn check nanoda-faults --replay "$t/faults.ndjson" --kernel nanoda
settle
echo "PASS non-vacuity, refutations and loader refusals on internal, Lean and nanoda"

# --- 3. statement mutants ---
src=$out/src/machine/lean/X64/M1Statement.lean
# a control: the commands below accept the statement as it is
control() {
  mkdir -p "$t/mutants/control"
  cp -r "$lib" "$t/mutants/control/lib"
  LEAN_PATH=$t/lib:$t/mutants/control/lib lean "$t/src/M1Test.lean" >"$t/mutants/control/test.log" 2>&1 ||
    fail "M1Test fails on the unchanged statement (see $t/mutants/control/test.log)"
}
spawn control
mutant() { # label, sed program over M1Statement.lean
  local d=$t/mutants/$1
  mkdir -p "$d/src/machine/lean/X64"
  cp -r "$lib" "$d/lib"
  sed "$2" "$src" >"$d/src/machine/lean/X64/M1Statement.lean"
  ! cmp -s "$d/src/machine/lean/X64/M1Statement.lean" "$src" || fail "mutant $1 did not apply"
  LEAN_PATH=$d/lib lean -R "$d/src" -o "$d/lib/machine/lean/X64/M1Statement.olean" \
    "$d/src/machine/lean/X64/M1Statement.lean" || fail "mutant $1 does not compile"
  golden "$d/lib" >"$d/statement.golden" # (not in the condition: a failure to run must stop)
  ! cmp -s "$d/statement.golden" "$here/statement.golden" || fail "mutant $1 passes the golden"
  if LEAN_PATH=$t/lib:$d/lib lean "$t/src/M1Test.lean" >"$d/test.log" 2>&1; then
    fail "mutant $1 passes M1Test"
  fi
  echo "  caught $1"
}
spawn mutant unsatisfiable-length 's/^  len : s\.reg 6 = xs\.length$/  len : s.reg 6 = xs.length + 1 ∧ s.reg 6 = xs.length/'
spawn mutant unsatisfiable-stack 's/^def stackRoom : Nat := 4104$/def stackRoom : Nat := 18446744073709551616/'
spawn mutant fixed-return-address 's/^  slot : s\.retSlot = s\.reg 4$/  slot : s.retSlot = s.reg 4 ∧ loadLE s.mem (s.reg 4) 8 = 0/'
spawn mutant weaker-conclusion 's/(run o k s)\.rip < addr + size ∨$/(run o k s).rip < addr + size ∨ True ∨/'
spawn mutant weaker-premise 's/AtEntry segs addr xs s → ∀ k,$/AtEntry segs addr xs s → xs = [] → ∀ k,/'
spawn mutant any-code 's/addr ≤ (run o k s)\.rip ∧ (run o k s)\.rip < addr + size/True/'
spawn mutant any-return-address 's/(run o k s)\.rip = loadLE s\.mem (s\.reg 4) 8 ∧$/True ∧/'
spawn mutant any-rsp 's/(run o k s)\.reg 4 = s\.reg 4 + 8 ∧$/True ∧/'
spawn mutant any-saved-register 's/(∀ r ∈ savedRegs, (run o k s)\.reg r = s\.reg r))$/True)/'
spawn mutant any-output 's/(run o k s)\.trace = \[\] ∧$/True ∧/'
settle
echo "PASS statement mutants fail the golden and M1Test"

# --- 4. `#[kernel]` bindings ---
ex=$root/examples/sum_loop
# label, the diagnostic code ('' to pass) and function it names, sed program over main.tl,
# and the text of a submodule `specs` if there is one
binding() {
  local d=$t/bind/$1 rc=0
  mkdir -p "$d"
  sed "s|path = \"\\.\\./\\.\\./|path = \"$root/|" "$ex/tl.toml" >"$d/tl.toml"
  sed "$4" "$ex/main.tl" >"$d/main.tl"
  [[ -z $4 ]] || ! cmp -s "$d/main.tl" "$ex/main.tl" || fail "the mutation for $1 did not apply"
  [[ -z ${5:-} ]] || printf '%s\n' "$5" >"$d/specs.tl"
  (cd "$root" && "$tlc" "$d/tl.toml" --base "$base" --kernel "${kernel:-internal}" \
    --ndjson-out "$d/unit.ndjson") >"$d/log" 2>&1 || rc=$?
  if [[ -z $2 ]]; then
    [[ $rc -eq 0 ]] && grep -q ' verdict=pass ' "$d/log" || fail "binding $1 is rejected (see $d/log)"
  else # (the function may be named with its path)
    [[ $rc -ne 0 ]] && grep -qE "error\\[$2\\]: \`([A-Za-z0-9_]+::)*$3\` is bound to " "$d/log" ||
      fail "binding $1: no $2 for $3 (see $d/log)"
  fi
  echo "  binding $1"
}
# an extra, unused ghost binding before `sum_u32_widened`
before='/^\/\/\/ Computes the widening/i'
extra() { # constant, declaration
  printf '%s' "$before #[kernel(\"$1\")]\\npub ghost fn $2;\\n"
}
spawn binding declared '' '' ''
wrong_result='s/^\(pub ghost fn spec_sum_list(xs: &\[u32\]) -> \)u64;$/\1u32;/'
spawn binding wrong-result kernel-binding-type spec_sum_list "$wrong_result"
for k in lean none; do # whichever kernel replays the unit
  kernel=$k spawn binding "wrong-result-$k" kernel-binding-type spec_sum_list "$wrong_result"
done
spawn binding wrong-parameter kernel-binding-type spec_wide \
  "$(extra SumSpec.sumList 'spec_wide(xs: \&[u64]) -> u64')"
spawn binding unknown kernel-binding-unknown spec_sum_list \
  's/kernel("SumSpec\.sumList")\]$/kernel("SumSpec.sumLost")]/'
spawn binding unsupported kernel-binding-unsupported spec_narrow \
  "$(extra SumSpec.sumList 'spec_narrow(xs: \&[u16]) -> u64')"
export kernel=none # the check does not depend on the kernel
spawn binding prefix-for-list kernel-binding-type spec_sum_list \
  's/kernel("SumSpec\.sumList")\]$/kernel("SumSpec.sumPrefix")]/'
spawn binding index-type kernel-binding-type spec_index \
  "$(extra SumSpec.sumPrefix 'spec_index(xs: \&[u32], i: u64) -> u64')"
# bindings outside the items of the entry file
spawn binding impl-member kernel-binding-type spec_member \
  "$before pub struct Holder {}\\nimpl Holder {\\n    #[kernel(\"SumSpec.sumList\")]\\n    pub ghost fn spec_member(xs: \\&[u32]) -> u32;\\n}\\n"
spawn binding receiver kernel-binding-unsupported spec_receiver \
  "$before pub struct Holder {}\\nimpl Holder {\\n    #[kernel(\"SumSpec.sumList\")]\\n    pub ghost fn spec_receiver(self, xs: \\&[u32]) -> u64;\\n}\\n"
spawn binding trait-member kernel-binding-unsupported spec_method \
  "$before pub trait Specs {\\n    #[kernel(\"SumSpec.sumList\")]\\n    ghost fn spec_method(xs: \\&[u32]) -> u32;\\n}\\n"
spawn binding local-item kernel-binding-unsupported spec_local \
  "$before pub fn holder() -> u64 {\\n    #[kernel(\"SumSpec.sumList\")]\\n    ghost fn spec_local(xs: \\&[u32]) -> u64;\\n    0u64\\n}\\n"
spawn binding submodule kernel-binding-type spec_in_module "$before mod specs;\\n" \
  'use lang::int::{u32, u64};

#[kernel("SumSpec.sumList")]
pub ghost fn spec_in_module(xs: &[u32]) -> u32;'
settle
unset kernel
echo "PASS tlc accepts the declared bindings and rejects wrong ones by name"
