#!/usr/bin/env bash
# usage: tools/mirror/check.sh [--extract] TLC [KERNEL_DIR [OUT_DIR]]
#
# The drift check of kernel/spec against lean4lean (pinned in flake.nix): exports the spec unit of
# KERNEL_DIR with TLC, then elaborates Mirror.lean with it, which replays the unit in Lean's kernel
# and proves each mirrored definition equal to lean4lean's. Fails on any difference, and on any
# definition of the spec that Mirror.lean neither proves nor lists. With --extract it loads the whole
# kernel unit instead, proofs included, and Extract.lean restates the kernel's soundness laws over
# lean4lean's definitions. Run inside `nix develop`.
set -euo pipefail
extract=
if [ "${1:-}" = --extract ]; then extract=1; shift; fi
[ $# -ge 1 ] || { echo "usage: tools/mirror/check.sh [--extract] TLC [KERNEL_DIR [OUT_DIR]]" >&2; exit 2; }
[ -n "${TL_LEAN4LEAN:-}" ] || { echo "mirror: TL_LEAN4LEAN is not set: run inside nix develop" >&2; exit 2; }
cd "$(dirname "$0")/../.."
tlc="$1" kernel="${2:-kernel}" out="${3:-build/mirror}"
mkdir -p "$out"
ulimit -s unlimited

# unit NAME FILE_ARGS...: export those files of KERNEL_DIR as OUT_DIR/NAME.ndjson.
unit() {
  local name="$1"
  shift
  # The kernel's runtime checks are kept as traps; its contracts and laws are proven.
  "$tlc" "$kernel/tl.toml" "$@" --base tcb/checker/base/init_closure.ndjson --kernel internal --allow-traps \
    --ndjson-out "$out/$name.ndjson"
}
spec=(--file spec/level.tl --file spec/expr.tl --file spec/env.tl --file spec/typing.tl)
for f in "$kernel"/spec/*.tl; do # a spec file left out of the list would go unchecked
  [[ " ${spec[*]} " == *" spec/${f##*/} "* ]] || { echo "mirror: $f is not among the files exported" >&2; exit 1; }
done
unit spec "${spec[@]}"
loaded=spec
if [ -n "$extract" ]; then
  unit kernel "${spec[@]}" --file bignat.tl --file proofs/bignat_sound.tl --file level.tl \
    --file proofs/level_sound.tl --file expr.tl --file proofs/expr_sound.tl --file proofs/whnf_sound.tl
  loaded=kernel
fi

lean -R tcb/replay -o "$out/Replay.olean" tcb/replay/Replay.lean
export LEAN_PATH="$out:$TL_LEAN4LEAN"
for m in Load Coverage; do
  lean -R tools/mirror -o "$out/$m.olean" "tools/mirror/$m.lean"
done
TL_MIRROR_UNIT="$out/$loaded.ndjson" TL_MIRROR_SPEC="$out/spec.ndjson" \
  lean -R tools/mirror -o "$out/Mirror.olean" tools/mirror/Mirror.lean
[ -z "$extract" ] || lean tools/mirror/Extract.lean
