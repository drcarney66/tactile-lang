#!/usr/bin/env bash
# The kernel's verdict on every one-bit change to the sum, with `coreView`: refused unless
# `x64sweep` listed it.  Usage: harness/sweepk.sh OUT   (run through ../run.sh sweep)
set -euo pipefail
M=$1
S=$M/sweep
K=$S/kernel
bits=$((8 * $(wc -c <"$S/sum.bin")))
chunk=128
n=$(((bits + chunk - 1) / chunk))
rm -rf "$K"
mkdir -p "$K/machine/lean/X64"
for ((k = 0; k < n; k++)); do
  lo=$((k * chunk))
  len=$((bits - lo < chunk ? bits - lo : chunk))
  acc=$(awk -v lo="$lo" -v hi="$((lo + len))" \
    '{ b = $1 * 8 + $2; if (b >= lo && b < hi) { printf "%s%d", sep, b; sep = ", " } }' "$S/accepted.txt")
  cat >"$K/machine/lean/X64/Sweep$k.lean" <<EOF
import machine.lean.X64.SumCode
import machine.lean.X64.KernelRfl
namespace X64.Examples
open Pcb X64 X64.Chk
theorem sweep$k (Wo : Pcb.Oracle) (X : Exts) :
    (List.range' $lo $len).all (fun b =>
      checkFun (coreView Wo X) (sumProg Wo X) ⟨0⟩
          { sumCtx with code := sumCode.set (b / 8) (sumCode.getD (b / 8) 0 ^^^ (1 <<< (b % 8))) }
        == [$acc].contains b) = true := by kernel_rfl
#print axioms sweep$k
end X64.Examples
EOF
done
seq 0 $((n - 1)) | LEAN_PATH=$M/lean xargs -P 8 -I{} sh -c \
  'lean -R "$1" "$1/machine/lean/X64/Sweep$2.lean" >"$1/$2.out" 2>&1' sh "$K" {} ||
  { cat "$K"/*.out; exit 1; }
clean=$(cat "$K"/*.out |
  grep -cE "does not depend on any axioms|depends on axioms: \[(propext|Quot.sound|propext, Quot.sound)\]$" || true)
echo "kernel: bits=$bits chunks=$n proved=$clean accepted=$(wc -l <"$S/accepted.txt")"
[[ $clean -eq $n ]]
