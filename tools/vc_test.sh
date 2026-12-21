#!/usr/bin/env bash
# Tests of the block rule for Core0 (pcb/lean/VC.lean) and of the sum proof
# (examples/sum_loop/Proof.lean). Needs `lean`: run inside `nix develop`.
# Usage: tools/vc_test.sh [outdir]     (default build/vc)
#
#   1. VC.lean, the sum proof and the negative tests (tests/vc/SumNeg.lean) check.
#   2. No declaration of those three modules uses an axiom other than propext and Quot.sound
#      (this also rules out `sorry`).
#   3. The sum theorems (partial correctness and termination) still have the statements written
#      out below: an added hypothesis or another result is rejected.
#   4. Negative controls: with the postcondition, the accumulator invariant or the loop body
#      changed, the reference proof is rejected, at the theorem that depends on the change.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 2
out="${1:-$PWD/build/vc}"
command -v lean >/dev/null || { echo "no lean in PATH (run inside nix develop)"; exit 2; }
olean="$out/lean"
mkdir -p "$olean/pcb/lean" "$olean/examples/sum_loop" "$olean/tests/vc" &&
  work="$(mktemp -d "$out/run.XXXXXX")" || exit 2
export LEAN_PATH="$olean"

pass=0
fail=0
ok() { pass=$((pass + 1)); }
bad() { fail=$((fail + 1)); echo "FAIL: $*"; }

# build <src.lean> <module path>: a failure here ends the run.
build() {
  if lean -R . -o "$olean/$2.olean" "$1" >"$work/build.log" 2>&1; then
    ok
  else
    bad "$1 does not check"
    cat "$work/build.log"
    echo "vc: $pass passed, $fail failed"
    exit 1
  fi
}

echo "== check"
for m in Radix Blk Run Wf Rel VC; do
  build "pcb/lean/$m.lean" "pcb/lean/$m"
done
if lean -o "$olean/SumSpec.olean" examples/sum_loop/Spec.lean >"$work/spec.log" 2>&1; then
  ok
else
  bad "examples/sum_loop/Spec.lean does not check"
  cat "$work/spec.log"
  exit 1
fi
build examples/sum_loop/Proof.lean examples/sum_loop/Proof
build tests/vc/SumNeg.lean tests/vc/SumNeg

echo "== axioms"
cat >"$work/Audit.lean" <<'EOF'
import tests.vc.SumNeg
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean

run_cmd do
  let env ← getEnv
  for m in [`pcb.lean.VC, `examples.sum_loop.Proof, `tests.vc.SumNeg] do
    let some idx := env.getModuleIdx? m | throwError "no module {m}"
    let mut axs : NameSet := {}
    let mut count : Nat := 0
    for (n, _) in env.constants.map₁.toList do
      if env.getModuleIdxFor? n == some idx then
        count := count + 1
        for a in (← collectAxioms n) do
          axs := axs.insert a
    for a in axs.toList do
      unless a == ``propext || a == ``Quot.sound do throwError "{m} uses axiom {a}"
    logInfo m!"{m}: {count} declarations, axioms {axs.toList}"
EOF
if lean "$work/Audit.lean" >"$work/audit.log" 2>&1; then ok; else bad "axiom audit"; fi
cat "$work/audit.log"

echo "== statement"
cat >"$work/Statement.lean" <<'EOF'
import examples.sum_loop.Proof
open Pcb SumLoop

example (Wo : Oracle) (X : Exts) : (prog Wo X).funs.get fid = some (fn Wo X) := rfl

example (Wo : Oracle) (X : Exts) (xs : List UInt32) (hlen : xs.length < 2 ^ 62) (n : Nat)
    (out : Out (CoreD Wo X)) (h : run_fun (prog Wo X) n fid [encU32s xs] [] = some out) :
    out = .Ret [Val.Word .W64 (SumSpec.sumList xs).toNat] [] :=
  sum_u32_widened_correct Wo X xs hlen n out h

example (Wo : Oracle) (X : Exts) (xs : List UInt32) (hlen : xs.length < 2 ^ 62) :
    ∃ n, run_fun (prog Wo X) n fid [encU32s xs] []
      = some (.Ret [Val.Word .W64 (SumSpec.sumList xs).toNat] []) :=
  terminates_of_blocks Wo X (prog Wo X) fid (fn Wo X) rfl rfl rfl rfl xs hlen []
EOF
if lean "$work/Statement.lean" >"$work/statement.log" 2>&1; then
  ok
else
  bad "SumLoop.sum_u32_widened_correct does not have the expected statement"
  cat "$work/statement.log"
fi

echo "== negative controls"
# mutant <name> <declarations that may fail, the first of which must> <sed arguments...>
# Compiles a changed copy of the sum proof: it must be rejected, and every error must lie in one
# of the named declarations.
mutant() {
  local n="$1" want="$2" src="$work/$1.lean" first l d seen=0
  shift 2
  first="${want%% *}"
  sed "$@" examples/sum_loop/Proof.lean >"$src"
  if cmp -s examples/sum_loop/Proof.lean "$src"; then bad "$n: the mutation changed nothing"; return; fi
  if lean "$src" >"$work/$n.log" 2>&1; then bad "$n: the changed proof was accepted"; return; fi
  for l in $(sed -n "s/^.*\/$n\.lean:\([0-9]*\):[0-9]*: error.*/\1/p" "$work/$n.log"); do
    d="$(head -n "$l" "$src" | sed -n 's/^\(theorem\|def\) \([A-Za-z0-9_]*\).*/\2/p' | tail -1)"
    case " $want " in
      *" $d "*) ;;
      *) bad "$n: error at line $l, in $d (see $work/$n.log)"; return ;;
    esac
    [ "$d" = "$first" ] && seen=1
  done
  if [ "$seen" -eq 1 ]; then ok; else bad "$n: no error in $first (see $work/$n.log)"; fi
}
# `ensures acc == 0`
mutant acc0 "post_iff" \
  -e '/^def ensuresSum /,/^def invBound /s/(\.Call ⟨6828328107515217444⟩ (\.cons (\.Val (\.Param 0)) \.nil))/(.Val (.Lit (.Word .W64 0)))/'
# without `invariant acc == spec_sum_prefix(xs, i)`
mutant noinv "headInv_iff" \
  -e 's/^def headInvariants : List Clause := \[invBound, invAcc\]$/def headInvariants : List Clause := [invBound]/'
# `acc = xs[i] as u64`
mutant body "head_step sum_u32_widened_runs" \
  -e '/^      (\.Op ⟨\.Wrap \.Add /d' \
  -e 's/args := \[\.Param 0, \.Res 3, \.Res 2, \.Param 3\] } }$/args := [.Param 0, .Res 2, .Res 1, .Param 3] } }/'

echo "vc: $pass passed, $fail failed (outputs in $work)"
[ "$fail" -eq 0 ]
