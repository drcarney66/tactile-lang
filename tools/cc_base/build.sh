#!/usr/bin/env bash
# The base of the proven compiler: the pinned Init base followed by the closure of roots.txt.
# Builds it from machine/lean/X64, replays it on the internal kernel, Lean and nanoda, and checks
# its pinned sha256.
#
#   tools/cc_base/build.sh [--update] [OUT]          (OUT defaults to build/cc_base)
#
# --update records the new sha256 after a reviewed change to the sources. Run inside
# `nix develop`. Environment: TLC (default build/native/tlc), TL_REPLAY_BIN and TL_NANODA
# (default build/bin), and CC_MODEL, the Lean sources (default machine/lean/X64).
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(cd "$here/../.." && pwd)
update=0
if [[ ${1:-} == --update ]]; then update=1; shift; fi
mkdir -p "${1:-$root/build/cc_base}"
out=$(cd "${1:-$root/build/cc_base}" && pwd)
tlc=${TLC:-$root/build/native/tlc}
export TL_REPLAY_BIN=${TL_REPLAY_BIN:-$root/build/bin/tl_replay}
export TL_NANODA=${TL_NANODA:-$root/build/bin/nanoda_bin}
model=${CC_MODEL:-$root/machine/lean/X64}
init=$root/tcb/checker/base/init_closure.ndjson
base=$out/cc_base.ndjson
for f in "$tlc" "$TL_REPLAY_BIN" "$TL_NANODA" "$model/CcProof.lean" "$init"; do
  [[ -e $f ]] || { echo "cc_base: missing $f" >&2; exit 1; }
done

rm -rf "$out/src" "$out/lib" "$out/tmp"
mkdir -p "$out/src/machine/lean/X64" "$out/src/pcb/lean" "$out/src/examples/sum_loop" "$out/lib" "$out/tmp"
export TMPDIR=$out/tmp
ulimit -s unlimited
cp "$model"/*.lean "$out/src/machine/lean/X64/"
cp "$root/examples/sum_loop/Spec.lean" "$out/src/SumSpec.lean"
# Core0: its evaluator, the proof about the sum example, and the program itself as this tlc
# elaborates it, which machine/lean/X64/CcCoreStatement.lean is about.
cp "$root"/pcb/lean/*.lean "$out/src/pcb/lean/"
cp "$root/examples/sum_loop/Proof.lean" "$out/src/examples/sum_loop/"
(cd "$root" && "$tlc" --emit-core "$out/src/SumCore.lean" examples/sum_loop/main.tl) >"$out/emit-core.log" 2>&1 ||
  { echo "cc_base: tlc --emit-core failed; see $out/emit-core.log" >&2; exit 1; }

declare -A built=()
compile() { # module, after its imports
  local mod=$1 rel=${1//.//} dep
  [[ -z ${built[$mod]:-} ]] || return 0
  built[$mod]=1
  [[ -f $out/src/$rel.lean ]] || { echo "cc_base: no source for module $mod" >&2; exit 1; }
  for dep in $(sed -n 's/^import \([A-Za-z0-9_.]*\).*/\1/p' "$out/src/$rel.lean"); do
    case $dep in Init* | Std* | Lean*) ;; *) compile "$dep" ;; esac
  done
  mkdir -p "$(dirname "$out/lib/$rel")"
  LEAN_PATH=$out/lib lean -R "$out/src" -o "$out/lib/$rel.olean" "$out/src/$rel.lean"
}

mods=()
roots=()
while read -r mod name; do
  [[ -z $mod || $mod == \#* ]] && continue
  compile "$mod"
  mods+=("$mod")
  roots+=("$name")
done <"$here/roots.txt"

join() { local IFS=,; echo "$*"; }
LEAN_PATH=$out/lib lean --run "$root/tools/x64_base/Export.lean" "$init" "$base" "$(join "${mods[@]}")" "$(join "${roots[@]}")"
echo "cc_base: $base: $(wc -c <"$base") bytes, $(wc -l <"$base") lines"

ulimit -s unlimited
check() { # label, tlc arguments
  local label=$1 rc=0 log=$out/$1.log
  shift
  (cd "$root" && "$tlc" "$@") >"$log" 2>&1 || rc=$?
  grep -E 'verdict=|reject|rror' "$log" | cut -c1-300 || true
  [[ $rc -eq 0 ]] || { echo "cc_base: $label failed; see $log" >&2; exit 1; }
  echo "cc_base: $label ok"
}
check precheck --precheck "$base"
check internal --replay "$base" --base-mode --kernel internal
check lean --replay "$base" --kernel lean
check nanoda --replay "$base" --kernel nanoda

sum=$(sha256sum "$base" | cut -d' ' -f1)
if ((update)); then
  echo "$sum" >"$here/cc_base.sha256"
elif [[ $sum != $(cat "$here/cc_base.sha256") ]]; then
  echo "cc_base: sha256 $sum is not the pinned $(cat "$here/cc_base.sha256")" >&2
  exit 1
fi
echo "cc_base: sha256 $sum"

TLC=$tlc UPDATE=$update "$root/tests/cc_base/run.sh" "$out"
