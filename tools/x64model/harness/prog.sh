#!/usr/bin/env bash
# Whole programs on this CPU and on the model: same stdout bytes and same way of ending.
# Usage: harness/prog.sh OUT [VARIANTS] [SEED]    (run through ../run.sh prog)
set -euo pipefail
M=$1
H=$(cd "$(dirname "$0")/.." && pwd)
shift
X=$M/native/bin/x64prog
O=$M/prog
mkdir -p "$O"
build() { # name, source
  as --64 -o "$O/$1.o" "$2"
  ld -static -z noexecstack -o "$O/$1" "$O/$1.o"
}
native() { # name -> exit status; stdout in $O/$1.native
  local rc=0
  # `recurse` runs until it falls off the stack, so bound the stack whatever the caller's limit
  { (ulimit -S -s 8192 && "$O/$1" >"$O/$1.native") || rc=$?; } 2>/dev/null
  echo "$rc"
}
fail=0
# faults: program, native status, model status
while read -r name want_rc want; do
  build "$name" "$H/examples/prog/$name.s"
  rc=$(native "$name")
  got=$("$X" "$O/$name" | head -1)
  if [[ $rc == "$want_rc" && $got == "$want" ]]; then echo "ok   $name native=$rc model=$got"
  else echo "FAIL $name native=$rc (want $want_rc) model=$got (want $want)"; fail=1; fi
done <<LIST
store_text 139 fault
store_rodata 139 fault
load_null 139 fault
exec_bss 139 fault
div_zero 136 fault
idiv_overflow 136 fault
trap 132 trapped
recurse 139 exhausted
LIST
# computation: random and boundary inputs
edge=(0 1 2 7 100 0x7fffffff 0x80000000 0xffffffff 0x100000000 0x7fffffffffffffff
  0x8000000000000000 0xffffffffffffffff)
RANDOM=${2:-1}
pick() { # sets V
  if ((RANDOM % 3 == 0)); then V=${edge[RANDOM % ${#edge[@]}]}
  else V=$(printf '0x%x' $(((RANDOM << 60) ^ (RANDOM << 45) ^ (RANDOM << 30) ^ (RANDOM << 15) ^ RANDOM)))
  fi
}
n=${1:-20} bytes=0 steps=0 bad=0
for ((k = 0; k < n; k++)); do
  pick; a=$V; pick; b=$V; pick; c=$V; pick; d=$V
  sed "s/IN0/$a/; s/IN1/$b/; s/IN2/$c/; s/IN3/$d/" "$H/examples/prog/mix.s" >"$O/mix$k.s"
  build "mix$k" "$O/mix$k.s"
  rc=$(native "mix$k")
  mapfile -t got < <("$X" "$O/mix$k")
  nat=$(od -An -v -tx1 "$O/mix$k.native" | tr -d ' \n')
  if [[ ${got[0]} != "exited $rc" || ${got[2]} != "$nat" ]]; then
    echo "FAIL mix$k inputs=$a,$b,$c,$d native=$rc model=${got[0]} ${got[1]}"
    cmp <(echo "$nat" | fold -w2) <(echo "${got[2]}" | fold -w2) | head -1 || true
    bad=$((bad + 1))
  fi
  bytes=$((bytes + ${#nat} / 2)) steps=$((steps + ${got[1]#steps }))
done
echo "mix variants=$n failed=$bad output_bytes=$bytes model_steps=$steps seed=${2:-1}"
[[ $fail -eq 0 && $bad -eq 0 ]]
