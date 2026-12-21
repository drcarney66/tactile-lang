#!/usr/bin/env bash
# Build tlc from this checkout quickly, for edit-and-test loops: the seed compiler emits one C file
# per module, compiled in parallel, and unchanged files come from an object cache.
# usage: tools/quickbuild.sh [jobs]     output: build/quick/tlc
# The result is the compiler built by the seed (stage1); the gate still builds the fixpoint.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
jobs="${1:-16}"
out=build/quick
export CACHE="$PWD/$out/obj" FLAGS="-std=c99 -O2 -w"
mkdir -p "$CACHE"
ulimit -s unlimited

compile() { # compile FILE: print the cached object for FILE
  local key obj
  key=$( { echo "$FLAGS"; cat "$1"; } | sha256sum | cut -c1-40)
  obj="$CACHE/$key.o"
  if [ ! -f "$obj" ]; then
    clang $FLAGS -c "$1" -o "$obj.$$" && mv "$obj.$$" "$obj"
  fi
  echo "$obj"
}
export -f compile

link() { # link OUTPUT C_FILES...
  local bin="$1" objs
  shift
  objs=$(printf '%s\n' "$@" | xargs -P "$jobs" -I{} bash -c 'set -e; compile "$1"' _ {})
  clang $FLAGS $objs -o "$bin"
}

stamp=$(cat seeds/c/*.c | sha256sum | cut -c1-40)
if [ ! -x "$out/tlc_seed" ] || [ "$(cat "$out/seed.stamp" 2>/dev/null)" != "$stamp" ]; then
  link "$out/tlc_seed" seeds/c/*.c
  echo "$stamp" > "$out/seed.stamp"
fi
rm -rf "$out/c"
"$out/tlc_seed" --no-certify --target c-dir compiler/tl.toml -o "$out/c" > "$out/emit.log" 2>&1 ||
  { tail -20 "$out/emit.log" >&2; exit 1; }
link "$out/tlc" "$out"/c/*.c
echo "built $out/tlc"
