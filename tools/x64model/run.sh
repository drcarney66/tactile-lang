#!/usr/bin/env bash
# x86_64 model: proofs, differential tests and checker tests.  Usage: tools/x64model/run.sh <target>
# Run inside `nix develop`.  Output goes to build/x64model/ (or $X64MODEL_OUT).
#   proofs   build every module and check that the theorems use only propext and Quot.sound
#   diff     [PER_FORM FUZZ SEED]  single instructions against this CPU
#   mutants  every seeded model bug must be detected by `diff`
#   prog     [VARIANTS SEED]  whole programs against this CPU and kernel
#   sweep    every one-bit change to the sum: refused, or accepted and behaving the same
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$H/../.." && pwd)
M=${X64MODEL_OUT:-$ROOT/build/x64model}
export LEAN_PATH=$M/lean
X=machine.lean.X64
MODEL_MODS="$X.Basic $X.Instr $X.Decode $X.Machine"
# what the checker needs beyond the model
CHECK_MODS="pcb.lean.Radix pcb.lean.Blk pcb.lean.Run $X.Sym $X.SymStep $X.Force $X.Check $X.SumCode"
# dependency order
PROOF_MODS="pcb.lean.Radix pcb.lean.Blk pcb.lean.Run $MODEL_MODS $X.Load $X.Sym $X.SymStep
  $X.Force $X.Check $X.SrcSound $X.CoreView $X.DecodePrefix $X.RunLemmas $X.WalkSound $X.Sound $X.KernelRfl
  $X.SumCode $X.Examples $X.Loaded"
THEOREMS="X64.Chk.check_sound X64.Chk.check_sound_core X64.memInv_load X64.memInv_load_at
  X64.decode_append X64.Examples.mid_next_rx X64.Examples.add3_mid_runs X64.Examples.add3_mid_sum
  X64.Examples.add3_checked X64.Examples.absdiff_checked X64.Examples.add3_runs
  X64.Examples.add3_sum X64.Examples.add3_overflow
  X64.Examples.add3_condition X64.Examples.add3_target X64.Examples.add3_sites
  X64.Examples.add3_unchecked X64.Examples.add3_register X64.Examples.add3_frame
  X64.Examples.absdiff_condition X64.Examples.absdiff_relocations X64.Examples.absdiff_setcc
  X64.Examples.absdiff_operands X64.Examples.absdiff_blocks
  X64.Examples.sum_checked X64.Examples.sum_reload_checked X64.Examples.sum_hoisted
  X64.Examples.sum_above X64.Examples.sum_scale X64.Examples.sum_trap_target
  X64.Examples.sum_branch_target X64.Examples.sum_back_edge
  X64.Examples.ident_checked X64.Examples.ident32_checked X64.Examples.ident_truncated
  X64.Examples.ident_narrowed X64.Examples.head_checked X64.Examples.head_wide
  X64.Examples.frame_checked X64.Examples.frame_too_large
  X64.Examples.rsp_checked X64.Examples.rsp_moved X64.Examples.slot_checked
  X64.Examples.slot_below_rsp X64.Examples.slot_moved_back X64.Examples.stub_checked
  X64.Examples.stub_rsp
  X64.Examples.sum_wrong_start X64.Examples.sum_subtracts X64.Examples.sum_stuck_index
  X64.Examples.add3_clobber X64.Examples.add3_unbalanced X64.Examples.add3_short_release
  X64.Examples.store_return_address X64.Examples.store_caller_frame
  X64.Examples.store_through_pointer X64.Examples.two_checked
  X64.Examples.jump_into_instruction_followed X64.Examples.jump_into_instruction
  X64.Examples.jump_out_of_code X64.Examples.spin_in_block X64.Examples.spin_on_edge
  X64.Examples.sum_entry X64.Examples.sum_runs X64.Examples.sum_returns"

build_mod() { # module, source root, output dir
  local rel=${1//.//}
  mkdir -p "$3/$(dirname "$rel")"
  lean -R "$2" -o "$3/$rel.olean" -c "$3/$rel.c" "$2/$rel.lean"
}

# compile a native program: model source root, out dir, program name, modules under harness/
build_native() {
  local src=$1 out=$2 name=$3 cs=() m
  shift 3
  mkdir -p "$out/bin"
  for m in $MODEL_MODS $X.Load ${EXTRA_MODS:-}; do
    LEAN_PATH=$out build_mod "$m" "$src" "$out" >/dev/null
    cs+=("$out/${m//.//}.c")
  done
  for m in "$@"; do
    LEAN_PATH=$out build_mod "$m" "$H/harness" "$out" >/dev/null
    cs+=("$out/$m.c")
  done
  leanc -O2 -o "$out/bin/$name" "${cs[@]}"
}

runner() {
  mkdir -p "$M/bin"
  clang -O2 -Wall -Wextra -o "$M/bin/x64run" "$H/harness/runner.c"
}

case "${1:-}" in
  mod) shift; for m in "$@"; do build_mod "$m" "$ROOT" "$M/lean"; done ;;
  proofs)
    for m in $PROOF_MODS; do build_mod "$m" "$ROOT" "$M/lean"; done
    mkdir -p "$M/audit"
    { echo "import $X.Loaded"; for t in $THEOREMS; do echo "#print axioms $t"; done; } \
      >"$M/audit/Audit.lean"
    lean "$M/audit/Audit.lean" >"$M/audit/axioms.txt"
    total=$(wc -w <<<"$THEOREMS")
    clean=$(grep -cE "does not depend on any axioms|depends on axioms: \[(propext|Quot.sound|propext, Quot.sound)\]$" \
      "$M/audit/axioms.txt" || true)
    echo "theorems=$total within_propext_quotsound=$clean"
    [[ $clean -eq $total ]] ;;
  diff) # diff [PER_FORM] [FUZZ] [SEED]
    build_native "$ROOT" "$M/native" x64gen Enc Gen; runner
    "$M/native/bin/x64gen" "$M/native/cases.bin" "${2:-4000}" "${3:-100000}" "${4:-1}"
    "$M/bin/x64run" "$M/native/cases.bin" ;;
  prog) # prog [VARIANTS] [SEED]
    build_native "$ROOT" "$M/native" x64prog Prog
    "$H/harness/prog.sh" "$M" "${2:-20}" "${3:-1}" ;;
  mutants) # every seeded model bug must be detected
    runner
    n=0; missed=0
    while IFS='~' read -r file expr what; do
      case "$file" in ''|'#'*) continue ;; esac
      n=$((n + 1)); d=$M/mutants/$n
      rm -rf "$d"; mkdir -p "$d/src/machine/lean/X64"
      cp "$ROOT"/machine/lean/X64/*.lean "$d/src/machine/lean/X64/"
      sed -i "$expr" "$d/src/machine/lean/X64/$file"
      if cmp -s "$d/src/machine/lean/X64/$file" "$ROOT/machine/lean/X64/$file"; then
        echo "mutant $n did not apply: $what"; exit 2
      fi
      build_native "$d/src" "$d" x64gen Enc Gen
      "$d/bin/x64gen" "$d/cases.bin" 600 6000 7 >"$d/gen.log" 2>&1 || true
      res=$("$M/bin/x64run" "$d/cases.bin" 2>/dev/null | head -1) || true
      if [[ $res == *"mismatches=0" ]]; then echo "MISSED  $n: $what ($res)"; missed=$((missed + 1))
      else echo "caught  $n: $what ($res)"; fi
      rm -f "$d/cases.bin"
    done <"$H/harness/mutants.txt"
    echo "mutants=$n missed=$missed"
    [[ $missed -eq 0 ]] ;;
  sweep) # every one-bit change to the sum is refused, or accepted and behaves the same
    EXTRA_MODS=$CHECK_MODS build_native "$ROOT" "$M/sweep" x64sweep Sweep
    "$M/sweep/bin/x64sweep" "$M/sweep"     # lists the accepted flips and runs them on the model
    clang -O2 -Wall -Wextra -o "$M/sweep/bin/sweeprun" "$H/harness/sweeprun.c"
    "$M/sweep/bin/sweeprun" "$M/sweep"     # and on this CPU
    for m in pcb.lean.Radix pcb.lean.Blk pcb.lean.Run $MODEL_MODS $X.Load $X.Sym $X.SymStep \
        $X.Force $X.Check $X.KernelRfl $X.SumCode; do
      build_mod "$m" "$ROOT" "$M/lean"
    done
    "$H/harness/sweepk.sh" "$M" ;;          # and has the kernel repeat every verdict
  *) echo "usage: $0 mod M... | proofs | diff [PER_FORM FUZZ SEED] | mutants | prog [N SEED] | sweep" >&2
    exit 2 ;;
esac
