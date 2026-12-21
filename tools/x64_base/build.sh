#!/usr/bin/env bash
# The x86_64 proof base: the pinned Init base followed by the closure of roots.txt.
# Builds it, replays it on the internal kernel, Lean and nanoda, checks its pinned sha256
# and runs tests/x64_base/run.sh on it.
#
#   tools/x64_base/build.sh [--update] [OUT]          (OUT defaults to build/x64_base)
#
# --update records the new sha256 and golden statement, after a reviewed change to the
# sources, instead of checking them. Run inside `nix develop`. Environment: TLC (default
# build/native/tlc), TL_REPLAY_BIN and TL_NANODA (default build/bin), TL_LEAN_PATH (the
# certificate libraries the binding tests need; default build/lean_out), and X64_MODEL, the
# model sources (default machine/lean/X64).
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(cd "$here/../.." && pwd)
update=0
if [[ ${1:-} == --update ]]; then update=1; shift; fi
mkdir -p "${1:-$root/build/x64_base}"
out=$(cd "${1:-$root/build/x64_base}" && pwd)
tlc=${TLC:-$root/build/native/tlc}
export TL_REPLAY_BIN=${TL_REPLAY_BIN:-$root/build/bin/tl_replay}
export TL_NANODA=${TL_NANODA:-$root/build/bin/nanoda_bin}
model=${X64_MODEL:-$root/machine/lean/X64}
init=$root/tcb/checker/base/init_closure.ndjson
base=$out/x64_base.ndjson
for f in "$tlc" "$TL_REPLAY_BIN" "$TL_NANODA" "$model/Sound.lean" "$init"; do
  [[ -e $f ]] || { echo "x64_base: missing $f" >&2; exit 1; }
done

# sources, laid out as their module names
rm -rf "$out/src" "$out/lib" "$out/tmp"
mkdir -p "$out/src/machine/lean/X64" "$out/src/pcb/lean" "$out/lib" "$out/tmp"
export TMPDIR=$out/tmp
cp "$root"/pcb/lean/*.lean "$out/src/pcb/lean/"
for f in "$model"/*.lean; do
  # (the rewrite lets X64_MODEL name sources whose modules are still called X64.*)
  sed 's/^import X64\./import machine.lean.X64./' "$f" >"$out/src/machine/lean/X64/${f##*/}"
done
cp "$root/machine/lean/X64/M1Statement.lean" "$out/src/machine/lean/X64/"
cp "$root/examples/sum_loop/Spec.lean" "$out/src/SumSpec.lean"

declare -A built=()
compile() { # module, after its imports
  local mod=$1 rel=${1//.//} dep
  [[ -z ${built[$mod]:-} ]] || return 0
  built[$mod]=1
  [[ -f $out/src/$rel.lean ]] || { echo "x64_base: no source for module $mod" >&2; exit 1; }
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
  if [[ $mod == \?* ]]; then
    mod=${mod#?}
    [[ -f $out/src/${mod//.//}.lean ]] || { echo "x64_base: skipping $name: no $mod yet"; continue; }
  fi
  compile "$mod"
  mods+=("$mod")
  roots+=("$name")
done <"$here/roots.txt"

join() { local IFS=,; echo "$*"; }
LEAN_PATH=$out/lib lean --run "$here/Export.lean" "$init" "$base" "$(join "${mods[@]}")" "$(join "${roots[@]}")"
echo "x64_base: $base: $(wc -c <"$base") bytes, $(wc -l <"$base") lines"

# all three kernels (nanoda and Lean take the file as a closed stream; tests replay units
# on top of it), plus the wire precheck every compiler stream goes through
ulimit -s unlimited
check() { # label, tlc arguments
  local label=$1 start rc=0 log=$out/$1.log
  shift
  start=$(date +%s.%N)
  (cd "$root" && "$tlc" "$@") >"$log" 2>&1 || rc=$?
  awk -v l="$label" -v a="$start" -v b="$(date +%s.%N)" -v rc="$rc" \
    'BEGIN { printf "x64_base: %-8s rc=%d %.1fs\n", l, rc, b - a }'
  grep -E 'verdict=|reject|rror' "$log" | cut -c1-300 || true
  [[ $rc -eq 0 ]] || { echo "x64_base: $label failed; see $log" >&2; exit 1; }
}
check precheck --precheck "$base"
check internal --replay "$base" --base-mode --kernel internal
check lean --replay "$base" --kernel lean
check nanoda --replay "$base" --kernel nanoda

sum=$(sha256sum "$base" | cut -d' ' -f1)
if ((update)); then
  echo "$sum" >"$here/x64_base.sha256"
elif [[ $sum != $(cat "$here/x64_base.sha256") ]]; then
  echo "x64_base: sha256 $sum is not the pinned $(cat "$here/x64_base.sha256")" >&2
  exit 1
fi
echo "x64_base: sha256 $sum"

TLC=$tlc UPDATE=$update "$root/tests/x64_base/run.sh" "$out"
