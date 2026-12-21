#!/usr/bin/env bash
# Regenerate seeds/c on x86_64 Linux and update [bootstrap_route_2_c] in seeds/lock.toml.
#
# Run it after any change to compiler sources reachable from compiler/seed_tl.toml (merges
# included), from the dev shell:  nix develop --command tools/regen-c-seed.sh
#
# This is the C half of `TL_REGEN_C_SEED=1 tools/bootstrap.sh promote`; the arm64 object half of
# that command needs macOS. The current seed only builds stage 1; the new seed is emitted by a
# compiler that has itself been compiled from the working tree twice (stage 2), so the code that
# writes the seed does not depend on how the old seed compiled stage 1.
#
#   seeds/c (old) -> stage1 -> stage2 -> stage3        stage2 C == stage3 C
#   stage2 --target c-dir compiler/seed_tl.toml -> seeds/c
#   seeds/c (new) -> tlc_seed -> regenerates seeds/c byte for byte
#   tlc_seed -> full compiler -> regenerates seeds/c byte for byte
set -euo pipefail
cd "$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)"
ulimit -s unlimited

out=build/regen-c-seed
jobs="$(nproc)"
rm -rf "$out"
mkdir -p "$out"

# link_c BIN "CFLAGS" FILE.c...: compile in parallel, then link.
link_c() {
  local bin="$1" flags="$2"; shift 2
  mkdir -p "$bin.objs"
  printf '%s\0' "$@" | CFL="$flags" OBJ="$bin.objs" xargs -0 -n 1 -P "$jobs" \
    sh -c 'exec clang $CFL -c "$0" -o "$OBJ/$(basename "$0" .c).o"'
  # shellcheck disable=SC2086
  clang $flags "$bin.objs"/*.o -o "$bin"
}
# emit TLC FLAG MANIFEST OUTDIR: modular C. The seed compiler spells "do not verify" --no-certify
# and reports `pass`; a full compiler reports `unverified`.
emit() {
  local verdict=unverified
  [ "$2" != --no-certify ] || verdict=pass
  "$1" "$2" --target c-dir "$3" -o "$4" > "$4.emit" 2>&1 || { tail -5 "$4.emit"; exit 1; }
  grep -q "^C_DIR_EMIT .*verdict=$verdict" "$4.emit" || { tail -5 "$4.emit"; exit 1; }
}
seed_flags="-std=c99 -O2 -pedantic-errors -Wall -Wextra -Werror"
full_flags="-std=c99 -O2 -w"

echo "[1/5] old seed -> stage1 -> stage2 -> stage3"
link_c "$out/tlc_old" "$seed_flags" seeds/c/*.c
emit "$out/tlc_old" --no-certify compiler/tl.toml "$out/stage1.c.d"
link_c "$out/stage1" "$full_flags" "$out"/stage1.c.d/*.c
emit "$out/stage1" --no-verify compiler/tl.toml "$out/stage2.c.d"
link_c "$out/stage2" "$full_flags" "$out"/stage2.c.d/*.c
emit "$out/stage2" --no-verify compiler/tl.toml "$out/stage3.c.d"
diff -r "$out/stage2.c.d" "$out/stage3.c.d" > "$out/stage.diff" || { echo "FAIL: stage2 and stage3 C differ"; exit 1; }

echo "[2/5] stage2 writes seeds/c"
rm -rf seeds/c
emit "$out/stage2" --no-verify compiler/seed_tl.toml seeds/c
mv seeds/c.emit "$out/seed.emit"

echo "[3/5] audit seeds/c"
[ -z "$(find seeds/c -maxdepth 2 -type f ! -name '*.c' | head -n 1)" ] || { echo "FAIL: non-.c file under seeds/c"; exit 1; }
! LC_ALL=C grep -rn '[^ -~	]' seeds/c >/dev/null || { echo "FAIL: non-ASCII byte under seeds/c"; exit 1; }
! grep -rn '#include' seeds/c >/dev/null || { echo "FAIL: #include under seeds/c"; exit 1; }
! grep -rn '^[[:space:]]*#' seeds/c/m_*.c seeds/c/tl_core.c >/dev/null || { echo "FAIL: preprocessor directive in seeds/c/m_*.c or tl_core.c"; exit 1; }
! grep -rniE 'setjmp|longjmp|jmp_buf' seeds/c >/dev/null || { echo "FAIL: setjmp/longjmp under seeds/c"; exit 1; }
field() { sed -n "s/.* $1=\([0-9]*\).*/\1/p" "$out/seed.emit" | head -n 1; }
[ "$(cat seeds/c/*.c | wc -c)" -le 6500000 ] || { echo "FAIL: seeds/c exceeds 6500000 bytes"; exit 1; }
[ "$(field funs)" -le 4300 ] || { echo "FAIL: seeds/c has $(field funs) reachable funs (limit 4300)"; exit 1; }

echo "[4/5] the new seed regenerates itself, directly and through the full compiler"
link_c "$out/tlc_seed" "$seed_flags" seeds/c/*.c
emit "$out/tlc_seed" --no-certify compiler/seed_tl.toml "$out/regen1.c.d"
diff -r seeds/c "$out/regen1.c.d" > "$out/regen1.diff" || { echo "FAIL: tlc_seed does not regenerate seeds/c"; exit 1; }
emit "$out/tlc_seed" --no-certify compiler/tl.toml "$out/cold.c.d"
link_c "$out/cold" "$full_flags" "$out"/cold.c.d/*.c
emit "$out/cold" --no-verify compiler/seed_tl.toml "$out/regen2.c.d"
diff -r seeds/c "$out/regen2.c.d" > "$out/regen2.diff" || { echo "FAIL: the compiler built from the new seed does not regenerate seeds/c"; exit 1; }

echo "[5/5] seeds/lock.toml"
tree_sha="$(cd seeds/c && LC_ALL=C ls -1 -- *.c | LC_ALL=C sort | xargs sha256sum | sha256sum | awk '{print $1}')"
for kv in "c_seed_tree_sha256=\"$tree_sha\"" \
  "c_seed_files=$(ls seeds/c/*.c | wc -l | tr -d ' ')" \
  "c_seed_bytes=$(cat seeds/c/*.c | wc -c | tr -d ' ')" \
  "c_seed_lines=$(cat seeds/c/*.c | wc -l | tr -d ' ')" \
  "c_seed_funs=$(field funs)" \
  "c_seed_unique_funs=$(field unique_funs)" \
  "c_seed_rodata_bytes=$(field rodata)"; do
  awk -v key="${kv%%=*}" -v val="${kv#*=}" '
    /^\[/ { in_sec = ($0 ~ /^\[bootstrap_route_2_c\]/) }
    in_sec && $0 ~ "^" key "[[:space:]]*=" { print key " = " val; next }
    { print }' seeds/lock.toml > "$out/lock.toml"
  cp "$out/lock.toml" seeds/lock.toml
  grep -qF "${kv%%=*} = ${kv#*=}" seeds/lock.toml || { echo "FAIL: could not set ${kv%%=*} in seeds/lock.toml"; exit 1; }
done
sed -n '/^\[bootstrap_route_2_c\]/,/^c_seed_rodata_bytes/p' seeds/lock.toml
echo "PASS: seeds/c regenerated; commit seeds/c and seeds/lock.toml"
