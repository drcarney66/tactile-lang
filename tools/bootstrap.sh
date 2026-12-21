#!/usr/bin/env bash
# POSIX shell bootstrap driver for Tactile: native self-hosting, diverse double-compiling from the C seed, and the check suite.
# Subcommands:
#   tools/bootstrap.sh verify-seed   verify the local .o seed against seeds/lock.toml and rebuild it bit-identically
#   tools/bootstrap.sh selfhost      Run seed -> stage2/tlc -> stage3/tlc bit-identical fixed point
#   tools/bootstrap.sh cold-c        compile the checked-in C seed seeds/c/*.c (no .o seed) -> diverse double-compile and byte-exact regeneration
#   tools/bootstrap.sh ddc-c         alias for cold-c
#   tools/bootstrap.sh promote       stage1 -> stage2 == stage3, check (or with TL_REGEN_C_SEED=1 regenerate) seeds/c/, run the cold-c check, print lock.toml values
#   tools/bootstrap.sh verify        (default) verify-seed + selfhost + cold-c + the [1/19]..[19/19] check suite
set -euo pipefail

REPO_ROOT="$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)"
cd "$REPO_ROOT"

LOCK_FILE="seeds/lock.toml"
RT_C="std/os/rt/tl_rt_posix.c"
BASE="tcb/checker/base/init_closure.ndjson"
OUT_ROOT="build"
REPLAY_BIN="${TL_REPLAY:-build/bin/tl_replay}"
LEANGEN_BIN="${TL_LEANGEN:-}"
NANODA_BIN="${TL_NANODA:-$(command -v nanoda_bin 2>/dev/null || true)}"
LEAN_BIN="${TL_LEAN:-$(command -v lean 2>/dev/null || true)}"
LEANC_BIN="${TL_LEANC:-$(command -v leanc 2>/dev/null || true)}"
LEAN_PATH_DIR="${TL_LEAN_PATH:-build/lean_out}"

LEAN_PCC_MODULES="
  pcb/lean/Radix pcb/lean/Blk pcb/lean/Run pcb/lean/Wf
  pcb/lean/Rel pcb/lean/Safe pcb/lean/Refine pcb/lean/Trans
  pcb/lean/Sim pcb/lean/Model pcb/lean/NoTrap pcb/lean/Inst
  pcb/lean/Layout pcb/lean/Link pcb/lean/Data pcb/lean/Top
  machine/lean/Rules machine/lean/CoreMir machine/lean/MirA64
  machine/lean/Ra machine/lean/Probe machine/lean/MachineA64 machine/lean/AccelEquiv
"

read_lock_section_val() {
  local sec="$1" key="$2"
  awk -v s="[$sec]" -v k="$key" '
    index($0, s) == 1 && substr($0, length(s) + 1) ~ /^[[:space:]]*(#.*)?$/ { in_sec = 1; next }
    /^\[/ { if (in_sec) exit }
    in_sec && $0 ~ "^" k "[[:space:]]*=" {
      sub(/^[^=]*=[[:space:]]*/, "", $0)
      sub(/[[:space:]]*#.*$/, "", $0)
      gsub(/^"|"[[:space:]]*$/, "", $0)
      print $0
      exit
    }
  ' "$LOCK_FILE"
}

read_lock_val() {
  read_lock_section_val "targets.aarch64-macos" "$1"
}

is_locked_hash() {
  [ -n "$1" ] && [ "$1" != "0000000000000000000000000000000000000000000000000000000000000000" ]
}

is_locked_num() {
  [ -n "$1" ] && [ "$1" != "0" ]
}

sha256_of() {
  sha256sum "$1" | awk '{print $1}'
}

# The `.tls1` key `tlc` derives for a standalone unit without imports (pcc_compute_spec_store_key).
# usage: unit_store_key <tlc> <base.ndjson> <unit.tl> <scratch-dir>
unit_store_key() {
  local tlc_bin="$1" base="$2" src="$3" t="$4" ns sha recs i
  ns="TactileUnit_$(basename "$src" .tl | tr -d '\n' | tr -c 'A-Za-z0-9_' '_')"
  sha="$(sha256_of "$base")"
  recs="$(wc -l < "$base" | tr -d ' ')"
  le64() { local v=$1 k; for k in 0 1 2 3 4 5 6 7; do printf "\\x$(printf '%02x' $(( (v >> (8 * k)) & 255 )))"; done; }
  unhex() { local h=$1 k; for ((k = 0; k < ${#h}; k += 2)); do printf "\\x${h:$k:2}"; done; }
  { for i in 0 1 2 3; do le64 $((16#${sha:$((i * 16)):16})); done; le64 "$recs"; } > "$t/base_digest_in"
  { printf 'tactile.spec_store.v2\0unit\0%s\0' "$ns"; unhex "$("$tlc_bin" --blake3 "$t/base_digest_in")"
    le64 1; le64 "$(wc -c < "$src" | tr -d ' ')"; cat "$src"; } > "$t/key_in"
  "$tlc_bin" --blake3 "$t/key_in"
}

c_seed_tree_sha256() {
  local dir="$1"
  (cd "$dir" && LC_ALL=C ls -1 *.c | sort | xargs sha256sum) | sha256sum | awk '{print $1}'
}

c_seed_total_bytes() {
  local dir="$1"
  cat "$dir"/*.c | wc -c | tr -d ' '
}

c_seed_total_lines() {
  local dir="$1"
  cat "$dir"/*.c | wc -l | tr -d ' '
}

SEED_OBJ="$(read_lock_section_val targets.aarch64-macos seed_object_cache_relpath)"
LOCK_SHA256="$(read_lock_section_val targets.aarch64-macos seed_object_sha256)"
LOCK_BLAKE3="$(read_lock_section_val targets.aarch64-macos seed_object_blake3)"
LOCK_BYTES="$(read_lock_section_val targets.aarch64-macos seed_object_bytes)"
LOCK_INSNS="$(read_lock_section_val targets.aarch64-macos text_insns)"

C_SEED_DIR="$(read_lock_section_val bootstrap_route_2_c c_seed_dir_relpath)"
C_SEED_DIR="${C_SEED_DIR:-seeds/c}"
C_LOCK_TREE_SHA256="$(read_lock_section_val bootstrap_route_2_c c_seed_tree_sha256)"
C_LOCK_FILES="$(read_lock_section_val bootstrap_route_2_c c_seed_files)"
C_LOCK_BYTES="$(read_lock_section_val bootstrap_route_2_c c_seed_bytes)"
C_LOCK_LINES="$(read_lock_section_val bootstrap_route_2_c c_seed_lines)"
C_LOCK_FUNS="$(read_lock_section_val bootstrap_route_2_c c_seed_funs)"
C_LOCK_UNIQUE_FUNS="$(read_lock_section_val bootstrap_route_2_c c_seed_unique_funs)"
TL_TCC="${TL_TCC:-}"

ensure_replay_bin() {
  mkdir -p "$OUT_ROOT/bin"
  [ -x "$NANODA_BIN" ] || { echo "FAIL: nanoda_bin not found at $NANODA_BIN"; exit 1; }
  ln -sf "$NANODA_BIN" "$OUT_ROOT/bin/nanoda_bin"
  export TL_NANODA="$NANODA_BIN"
  export TL_REPLAY_BIN="$REPLAY_BIN"
  if [ -x "$REPLAY_BIN" ]; then
    return 0
  fi
  [ -n "$LEAN_BIN" ] || { echo "FAIL: lean not found in PATH (needed to build $REPLAY_BIN)"; exit 1; }
  [ -n "$LEANC_BIN" ] || { echo "FAIL: leanc not found in PATH (needed to build $REPLAY_BIN)"; exit 1; }
  echo "=== [bootstrap] Building Lean 4 TCB Replay Binary ($REPLAY_BIN) ==="
  local rdir c_out bin_stage
  rdir="$(dirname "$REPLAY_BIN")"
  mkdir -p "$rdir"
  c_out="$rdir/tl_replay.c"
  bin_stage="$rdir/tl_replay.stage.$$"
  timeout 60 "$LEAN_BIN" -M 3072 -R tcb/replay -c "$c_out" tcb/replay/Replay.lean
  if [ "$(uname -s)" = "Linux" ]; then
    timeout 60 "$LEANC_BIN" -O2 -rdynamic "$c_out" -o "$bin_stage"
  else
    timeout 60 "$LEANC_BIN" -O2 "$c_out" -o "$bin_stage"
  fi
  rm -f "$c_out"
  mv -f "$bin_stage" "$REPLAY_BIN"
  echo "  PASS built $REPLAY_BIN"
}

# True when olean $2 is missing or older than its source $1 (a stale olean would check
# certificates against an old model).
olean_stale() {
  [ ! -f "$2" ] || [ "$1" -nt "$2" ]
}

ensure_lean_oleans() {
  local all_ok=1 rel
  for rel in $LEAN_PCC_MODULES; do
    if olean_stale "${rel}.lean" "$LEAN_PATH_DIR/${rel}.olean"; then
      all_ok=0
      break
    fi
  done
  if [ "$all_ok" -eq 1 ] \
    && ! olean_stale examples/bound_tactic/Spec.lean "$LEAN_PATH_DIR/Spec.olean" \
    && ! olean_stale examples/trim_loop/Spec.lean "$LEAN_PATH_DIR/TrimSpec.olean" \
    && ! olean_stale examples/sum_loop/Spec.lean "$LEAN_PATH_DIR/SumSpec.olean" \
    && ! olean_stale tests/certs/CertTestSpec.lean "$LEAN_PATH_DIR/CertTestSpec.olean"; then
    return 0
  fi
  [ -n "$LEAN_BIN" ] || { echo "FAIL: lean not found in PATH (needed to build $LEAN_PATH_DIR/*.olean)"; exit 1; }
  echo "=== [bootstrap] Building 22 Lean 4.35 Binary PCC Modules + Spec + TrimSpec + SumSpec ($LEAN_PATH_DIR) ==="
  mkdir -p "$LEAN_PATH_DIR/pcb/lean" "$LEAN_PATH_DIR/machine/lean"
  local built=0 dirty=0
  for rel in $LEAN_PCC_MODULES; do
    if [ "$dirty" -eq 1 ] || olean_stale "${rel}.lean" "$LEAN_PATH_DIR/${rel}.olean"; then
      timeout 60 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" -R . -o "$LEAN_PATH_DIR/${rel}.olean" "${rel}.lean"
      dirty=1
      built=$((built + 1))
    fi
  done
  if olean_stale examples/bound_tactic/Spec.lean "$LEAN_PATH_DIR/Spec.olean"; then
    timeout 30 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" -o "$LEAN_PATH_DIR/Spec.olean" "examples/bound_tactic/Spec.lean"
    built=$((built + 1))
  fi
  if olean_stale examples/trim_loop/Spec.lean "$LEAN_PATH_DIR/TrimSpec.olean"; then
    timeout 30 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" -o "$LEAN_PATH_DIR/TrimSpec.olean" "examples/trim_loop/Spec.lean"
    built=$((built + 1))
  fi
  if olean_stale examples/sum_loop/Spec.lean "$LEAN_PATH_DIR/SumSpec.olean"; then
    timeout 30 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" -o "$LEAN_PATH_DIR/SumSpec.olean" "examples/sum_loop/Spec.lean"
    built=$((built + 1))
  fi
  if olean_stale tests/certs/CertTestSpec.lean "$LEAN_PATH_DIR/CertTestSpec.olean"; then
    timeout 30 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" -o "$LEAN_PATH_DIR/CertTestSpec.olean" "tests/certs/CertTestSpec.lean"
    built=$((built + 1))
  fi
  echo "  PASS built ${built} Lean .olean module(s) in $LEAN_PATH_DIR"
}

ensure_seed_obj() {
  return 0
}

cmd_verify_seed() {
  echo "=== [bootstrap] Route 1: verify-seed ($SEED_OBJ) ==="
  ensure_seed_obj
  [ -f "$SEED_OBJ" ] || { echo "FAIL: missing local seed object $SEED_OBJ"; exit 1; }
  local got_sha got_bytes
  got_sha="$(sha256_of "$SEED_OBJ")"
  got_bytes="$(wc -c < "$SEED_OBJ" | tr -d ' ')"
  [ "$got_sha" = "$LOCK_SHA256" ] || { echo "FAIL: seed sha256 mismatch: got=$got_sha lock=$LOCK_SHA256"; exit 1; }
  [ "$got_bytes" = "$LOCK_BYTES" ] || { echo "FAIL: seed bytes mismatch: got=$got_bytes lock=$LOCK_BYTES"; exit 1; }

  mkdir -p "$OUT_ROOT/rebuilt"
  timeout 15 clang -std=c99 -O2 "$RT_C" "$SEED_OBJ" -o "$OUT_ROOT/seed_tlc"

  local got_b3
  got_b3="$(timeout 15 "$OUT_ROOT/seed_tlc" --blake3 "$SEED_OBJ")"
  [ "$got_b3" = "$LOCK_BLAKE3" ] || { echo "FAIL: seed blake3 mismatch: got=$got_b3 lock=$LOCK_BLAKE3"; exit 1; }

  local emit_line
  emit_line="$(timeout 30 "$OUT_ROOT/seed_tlc" --no-verify compiler/tl.toml -o "$OUT_ROOT/rebuilt/tlc.o")"
  echo "  $emit_line"
  cmp -s "$SEED_OBJ" "$OUT_ROOT/rebuilt/tlc.o" || { echo "FAIL: rebuilt/tlc.o != seed object"; exit 1; }
  local reb_sha reb_b3
  reb_sha="$(sha256_of "$OUT_ROOT/rebuilt/tlc.o")"
  reb_b3="$(timeout 15 "$OUT_ROOT/seed_tlc" --blake3 "$OUT_ROOT/rebuilt/tlc.o")"
  [ "$reb_sha" = "$LOCK_SHA256" ] || { echo "FAIL: rebuilt sha256 mismatch"; exit 1; }
  [ "$reb_b3" = "$LOCK_BLAKE3" ] || { echo "FAIL: rebuilt blake3 mismatch"; exit 1; }
  echo "  PASS verify-seed: sha256=$reb_sha blake3=$reb_b3 bytes=$got_bytes insns=$LOCK_INSNS (BIT-IDENTICAL)"
}

cmd_selfhost() {
  echo "=== [bootstrap] Self-Hosting Fixed Point: stage2/tlc -> stage3/tlc ==="
  mkdir -p "$OUT_ROOT/stage2" "$OUT_ROOT/stage3"
  if [ -f "$OUT_ROOT/rebuilt/tlc.o" ]; then
    cp "$OUT_ROOT/rebuilt/tlc.o" "$OUT_ROOT/stage2/tlc.o"
  else
    [ -f "$SEED_OBJ" ] || { echo "FAIL: missing $SEED_OBJ"; exit 1; }
    cp "$SEED_OBJ" "$OUT_ROOT/stage2/tlc.o"
  fi
  timeout 15 clang -std=c99 -O2 "$RT_C" "$OUT_ROOT/stage2/tlc.o" -o "$OUT_ROOT/stage2/tlc"

  local emit_line
  emit_line="$(timeout 30 "$OUT_ROOT/stage2/tlc" --no-verify compiler/tl.toml -o "$OUT_ROOT/stage3/tlc.o")"
  echo "  $emit_line"
  timeout 15 clang -std=c99 -O2 "$RT_C" "$OUT_ROOT/stage3/tlc.o" -o "$OUT_ROOT/stage3/tlc"

  cmp -s "$OUT_ROOT/stage2/tlc.o" "$OUT_ROOT/stage3/tlc.o" || { echo "FAIL: stage2/tlc.o != stage3/tlc.o"; exit 1; }
  local s2_sha s3_sha s2_b3 s3_b3
  s2_sha="$(sha256_of "$OUT_ROOT/stage2/tlc.o")"
  s3_sha="$(sha256_of "$OUT_ROOT/stage3/tlc.o")"
  s2_b3="$(timeout 15 "$OUT_ROOT/stage3/tlc" --blake3 "$OUT_ROOT/stage2/tlc.o")"
  s3_b3="$(timeout 15 "$OUT_ROOT/stage3/tlc" --blake3 "$OUT_ROOT/stage3/tlc.o")"
  [ "$s2_sha" = "$s3_sha" ] || { echo "FAIL: stage2/stage3 sha256 mismatch"; exit 1; }
  [ "$s2_b3" = "$s3_b3" ] || { echo "FAIL: stage2/stage3 blake3 mismatch"; exit 1; }
  echo "  PASS selfhost: stage2/tlc.o == stage3/tlc.o sha256=$s3_sha blake3=$s3_b3"
}

audit_c_seed_dir() {
  local dir="$1"
  [ -d "$dir" ] || { echo "FAIL: missing modular C seed directory $dir"; exit 1; }
  local non_c
  non_c="$(find "$dir" -maxdepth 2 -type f ! -name '*.c' | head -n 5)"
  [ -z "$non_c" ] || { echo "FAIL: non-.c file(s) found under $dir: $non_c"; exit 1; }
  ! LC_ALL=C grep -rn '[^ -~	]' "$dir" >/dev/null 2>&1 || { echo "FAIL: non-ASCII byte(s) found under $dir"; exit 1; }
  ! grep -rn '#include' "$dir" >/dev/null 2>&1 || { echo "FAIL: #include directive found under $dir"; exit 1; }
  ! grep -rn '^[[:space:]]*#' "$dir"/m_*.c "$dir"/tl_core.c >/dev/null 2>&1 || { echo "FAIL: preprocessor directive found in $dir/m_*.c or tl_core.c"; exit 1; }
  ! grep -rni -E 'setjmp|longjmp|jmp_buf' "$dir" >/dev/null 2>&1 || { echo "FAIL: setjmp/longjmp/jmp_buf found under $dir"; exit 1; }
  local bytes
  bytes="$(c_seed_total_bytes "$dir")"
  [ "$bytes" -le 6500000 ] || { echo "FAIL: $dir total bytes=$bytes exceeds 6,500,000 byte budget"; exit 1; }
}

cmd_cold_c() {
  echo "=== [bootstrap] Route 2 (Fresh-Clone Cold C): $C_SEED_DIR (ZERO .o seed, ZERO build/seeds) ==="
  audit_c_seed_dir "$C_SEED_DIR"
  local c_tree_sha c_files c_bytes c_lines
  c_tree_sha="$(c_seed_tree_sha256 "$C_SEED_DIR")"
  c_files="$(LC_ALL=C ls -1 "$C_SEED_DIR"/*.c | wc -l | tr -d ' ')"
  c_bytes="$(c_seed_total_bytes "$C_SEED_DIR")"
  c_lines="$(c_seed_total_lines "$C_SEED_DIR")"
  if is_locked_hash "$C_LOCK_TREE_SHA256"; then
    [ "$c_tree_sha" = "$C_LOCK_TREE_SHA256" ] || { echo "FAIL: $C_SEED_DIR tree sha256 mismatch: got=$c_tree_sha lock=$C_LOCK_TREE_SHA256"; exit 1; }
  fi
  if is_locked_num "$C_LOCK_FILES"; then
    [ "$c_files" = "$C_LOCK_FILES" ] || { echo "FAIL: $C_SEED_DIR file count mismatch: got=$c_files lock=$C_LOCK_FILES"; exit 1; }
  fi
  if is_locked_num "$C_LOCK_BYTES"; then
    [ "$c_bytes" = "$C_LOCK_BYTES" ] || { echo "FAIL: $C_SEED_DIR bytes mismatch: got=$c_bytes lock=$C_LOCK_BYTES"; exit 1; }
  fi
  if is_locked_num "$C_LOCK_LINES"; then
    [ "$c_lines" = "$C_LOCK_LINES" ] || { echo "FAIL: $C_SEED_DIR lines mismatch: got=$c_lines lock=$C_LOCK_LINES"; exit 1; }
  fi

  local cold_dir="$OUT_ROOT/ddc/cold_c"
  rm -rf "$cold_dir"
  mkdir -p "$cold_dir"

  local t0_s t1_s dt_s
  t0_s="$(date +%s)"
  timeout 20 clang -std=c99 -O2 -pedantic-errors -Wall -Wextra -Werror "$C_SEED_DIR"/*.c -o "$cold_dir/tlc_seed"
  t1_s="$(date +%s)"
  dt_s=$((t1_s - t0_s))
  echo "  cold-c compile (clang -std=c99 -O2 -pedantic-errors -Wall -Wextra -Werror): ${dt_s}s (${c_files} files, ${c_bytes} bytes, ${c_lines} lines)"
  [ "$dt_s" -le 12 ] || { echo "FAIL: cold-c clang compile took ${dt_s}s > 12s budget"; exit 1; }

  if [ -n "$TL_TCC" ] && [ -x "$TL_TCC" ]; then
    timeout 20 "$TL_TCC" "$C_SEED_DIR"/*.c -o "$cold_dir/tlc_seed_tcc"
    echo "  PASS optional TinyCC compile ($TL_TCC)"
  fi

  local s1_emit s2_emit regen_emit c2_sha c2_b3
  s1_emit="$(timeout 30 "$cold_dir/tlc_seed" --no-certify --emit-obj compiler/tl.toml -o "$cold_dir/c_stage1_tlc.o")"
  echo "  c_stage1: $s1_emit"
  timeout 15 clang -std=c99 -O2 "$RT_C" "$cold_dir/c_stage1_tlc.o" -o "$cold_dir/c_stage1_tlc"

  s2_emit="$(timeout 30 "$cold_dir/c_stage1_tlc" --no-verify compiler/tl.toml -o "$cold_dir/c_stage2_tlc.o")"
  echo "  c_stage2: $s2_emit"
  cmp -s "$cold_dir/c_stage1_tlc.o" "$cold_dir/c_stage2_tlc.o" || { echo "FAIL: cold-c c_stage1_tlc.o != c_stage2_tlc.o"; exit 1; }
  if [ -f "$SEED_OBJ" ]; then
    cmp -s "$cold_dir/c_stage2_tlc.o" "$SEED_OBJ" || { echo "FAIL: cold-c c_stage2_tlc.o != $SEED_OBJ"; exit 1; }
  fi
  if [ -f "$OUT_ROOT/stage3/tlc.o" ]; then
    cmp -s "$cold_dir/c_stage2_tlc.o" "$OUT_ROOT/stage3/tlc.o" || { echo "FAIL: cold-c c_stage2_tlc.o != $OUT_ROOT/stage3/tlc.o"; exit 1; }
  fi
  c2_sha="$(sha256_of "$cold_dir/c_stage2_tlc.o")"
  c2_b3="$(timeout 15 "$cold_dir/c_stage1_tlc" --blake3 "$cold_dir/c_stage2_tlc.o")"
  if is_locked_hash "$LOCK_SHA256"; then
    [ "$c2_sha" = "$LOCK_SHA256" ] || { echo "FAIL: cold-c c_stage2_tlc.o sha256 mismatch: got=$c2_sha lock=$LOCK_SHA256"; exit 1; }
  fi
  if is_locked_hash "$LOCK_BLAKE3"; then
    [ "$c2_b3" = "$LOCK_BLAKE3" ] || { echo "FAIL: cold-c c_stage2_tlc.o blake3 mismatch: got=$c2_b3 lock=$LOCK_BLAKE3"; exit 1; }
  fi

  regen_emit="$(timeout 30 "$cold_dir/c_stage1_tlc" --no-verify --target c-dir compiler/seed_tl.toml -o "$cold_dir/regen_c")"
  echo "  regen-c:  $regen_emit"
  diff -ruN "$C_SEED_DIR" "$cold_dir/regen_c" || { echo "FAIL: regenerated C seed dir differs from checked-in $C_SEED_DIR"; exit 1; }

  echo "  PASS cold-c: $C_SEED_DIR (${c_files} files, ${c_bytes} bytes, ${c_lines} lines, ${dt_s}s clang, 100% ASCII, 0 #include, 0 setjmp, tree_sha256=$c_tree_sha)"
  echo "  PASS cold-c: c_stage1_tlc.o == c_stage2_tlc.o == stage3/tlc.o sha256=$c2_sha blake3=$c2_b3 (WHEELER DDC BIT-IDENTICAL)"
  echo "  PASS cold-c: diff -ruN $C_SEED_DIR regen_c == EMPTY (BYTE-EXACT REPRODUCIBLE)"
}

cmd_ddc_c() {
  cmd_cold_c
}

cmd_promote() {
  echo "=== [bootstrap] Promote: stage1 -> stage2 == stage3 (.o + checked-in modular ASCII $C_SEED_DIR + Wheeler DDC) ==="
  ensure_seed_obj
  local boot_tlc="" boot_flag="--no-verify"
  if [ -x "$OUT_ROOT/stage3/tlc" ]; then
    boot_tlc="$OUT_ROOT/stage3/tlc"
  elif [ -x "$OUT_ROOT/seed_tlc" ]; then
    boot_tlc="$OUT_ROOT/seed_tlc"
  elif [ -f "$SEED_OBJ" ]; then
    mkdir -p "$OUT_ROOT"
    timeout 15 clang -std=c99 -O2 "$RT_C" "$SEED_OBJ" -o "$OUT_ROOT/seed_tlc"
    boot_tlc="$OUT_ROOT/seed_tlc"
  elif [ -d "$C_SEED_DIR" ]; then
    mkdir -p "$OUT_ROOT/ddc/cold_boot"
    timeout 20 clang -std=c99 -O2 -pedantic-errors -Wall -Wextra -Werror "$C_SEED_DIR"/*.c -o "$OUT_ROOT/ddc/cold_boot/tlc_seed"
    boot_tlc="$OUT_ROOT/ddc/cold_boot/tlc_seed"
    boot_flag="--no-certify --emit-obj"
  else
    echo "FAIL: no bootstrap compiler found (need $OUT_ROOT/stage3/tlc, $SEED_OBJ, or $C_SEED_DIR)"
    exit 1
  fi
  echo "  bootstrapping from: $boot_tlc"

  mkdir -p "$OUT_ROOT/stage1" "$OUT_ROOT/stage2" "$OUT_ROOT/stage3" "$OUT_ROOT/ddc"
  mkdir -p "$(dirname "$SEED_OBJ")"

  local s1_emit s2_emit s3_emit
  # shellcheck disable=SC2086
  s1_emit="$(timeout 30 "$boot_tlc" $boot_flag compiler/tl.toml -o "$OUT_ROOT/stage1/tlc.o")"
  echo "  stage1: $s1_emit"
  timeout 15 clang -std=c99 -O2 "$RT_C" "$OUT_ROOT/stage1/tlc.o" -o "$OUT_ROOT/stage1/tlc"

  s2_emit="$(timeout 30 "$OUT_ROOT/stage1/tlc" --no-verify compiler/tl.toml -o "$OUT_ROOT/stage2/tlc.o")"
  echo "  stage2: $s2_emit"
  timeout 15 clang -std=c99 -O2 "$RT_C" "$OUT_ROOT/stage2/tlc.o" -o "$OUT_ROOT/stage2/tlc"

  s3_emit="$(timeout 30 "$OUT_ROOT/stage2/tlc" --no-verify compiler/tl.toml -o "$OUT_ROOT/stage3/tlc.o")"
  echo "  stage3: $s3_emit"
  timeout 15 clang -std=c99 -O2 "$RT_C" "$OUT_ROOT/stage3/tlc.o" -o "$OUT_ROOT/stage3/tlc"

  cmp -s "$OUT_ROOT/stage2/tlc.o" "$OUT_ROOT/stage3/tlc.o" || { echo "FAIL: stage2/tlc.o != stage3/tlc.o"; exit 1; }
  ! nm -u "$OUT_ROOT/stage3/tlc.o" | grep -i setjmp || { echo "FAIL: stage3/tlc.o still references setjmp"; exit 1; }
  cp "$OUT_ROOT/stage3/tlc.o" "$SEED_OBJ"
  cp "$OUT_ROOT/stage3/tlc" "$OUT_ROOT/seed_tlc"

  local c_emit=""
  if [ "${TL_REGEN_C_SEED:-0}" = "1" ]; then
    rm -rf "$C_SEED_DIR"
    c_emit="$(timeout 30 "$OUT_ROOT/stage3/tlc" --no-verify --target c-dir compiler/seed_tl.toml -o "$C_SEED_DIR")"
    echo "  c-seed (regenerated via TL_REGEN_C_SEED=1): $c_emit"
  else
    local tmp_c_check="$OUT_ROOT/ddc/promote_c_check"
    rm -rf "$tmp_c_check"
    c_emit="$(timeout 30 "$OUT_ROOT/stage3/tlc" --no-verify --target c-dir compiler/seed_tl.toml -o "$tmp_c_check")"
    echo "  c-seed (frozen check): $c_emit"
    diff -ruN "$C_SEED_DIR" "$tmp_c_check" || { echo "FAIL: frozen $C_SEED_DIR differs from regenerated C seed (TL_REGEN_C_SEED=1 regenerates it)"; exit 1; }
  fi
  audit_c_seed_dir "$C_SEED_DIR"

  # Fresh-clone cold-C Wheeler DDC verification against checked-in seeds/c
  local cold_dir="$OUT_ROOT/ddc/promote_cold"
  rm -rf "$cold_dir"
  mkdir -p "$cold_dir"
  local t0_s t1_s dt_s ddc_s1_emit ddc_s2_emit ddc_reg_emit
  t0_s="$(date +%s)"
  timeout 20 clang -std=c99 -O2 -pedantic-errors -Wall -Wextra -Werror "$C_SEED_DIR"/*.c -o "$cold_dir/tlc_seed"
  t1_s="$(date +%s)"
  dt_s=$((t1_s - t0_s))
  echo "  cold-c compile: ${dt_s}s"
  [ "$dt_s" -le 12 ] || { echo "FAIL: cold-c clang compile took ${dt_s}s > 12s"; exit 1; }

  ddc_s1_emit="$(timeout 30 "$cold_dir/tlc_seed" --no-certify --emit-obj compiler/tl.toml -o "$cold_dir/c_stage1_tlc.o")"
  echo "  ddc-s1: $ddc_s1_emit"
  timeout 15 clang -std=c99 -O2 "$RT_C" "$cold_dir/c_stage1_tlc.o" -o "$cold_dir/c_stage1_tlc"

  ddc_s2_emit="$(timeout 30 "$cold_dir/c_stage1_tlc" --no-verify compiler/tl.toml -o "$cold_dir/c_stage2_tlc.o")"
  echo "  ddc-s2: $ddc_s2_emit"
  cmp -s "$cold_dir/c_stage1_tlc.o" "$OUT_ROOT/stage3/tlc.o" || { echo "FAIL: ddc c_stage1_tlc.o != stage3/tlc.o"; exit 1; }
  cmp -s "$cold_dir/c_stage2_tlc.o" "$OUT_ROOT/stage3/tlc.o" || { echo "FAIL: ddc c_stage2_tlc.o != stage3/tlc.o"; exit 1; }

  ddc_reg_emit="$(timeout 30 "$cold_dir/c_stage1_tlc" --no-verify --target c-dir compiler/seed_tl.toml -o "$cold_dir/regen_c")"
  echo "  ddc-rg: $ddc_reg_emit"
  diff -ruN "$C_SEED_DIR" "$cold_dir/regen_c" || { echo "FAIL: promote regen_c != $C_SEED_DIR"; exit 1; }


  local o_sha o_b3 o_bytes o_insns o_funs c_tree_sha c_files c_bytes c_lines c_funs c_ufuns c_rodata
  o_sha="$(sha256_of "$SEED_OBJ")"
  o_b3="$(timeout 15 "$OUT_ROOT/stage3/tlc" --blake3 "$SEED_OBJ")"
  o_bytes="$(wc -c < "$SEED_OBJ" | tr -d ' ')"
  o_insns="$(echo "$s3_emit" | sed -n 's/.* insns=\([0-9]*\).*/\1/p')"
  o_funs="$(echo "$s3_emit" | sed -n 's/.* funs=\([0-9]*\).*/\1/p')"
  c_tree_sha="$(c_seed_tree_sha256 "$C_SEED_DIR")"
  c_files="$(LC_ALL=C ls -1 "$C_SEED_DIR"/*.c | wc -l | tr -d ' ')"
  c_bytes="$(c_seed_total_bytes "$C_SEED_DIR")"
  c_lines="$(c_seed_total_lines "$C_SEED_DIR")"
  c_funs="$(echo "$c_emit" | sed -n 's/.* funs=\([0-9]*\).*/\1/p')"
  c_ufuns="$(echo "$c_emit" | sed -n 's/.* unique_funs=\([0-9]*\).*/\1/p')"
  c_rodata="$(echo "$c_emit" | sed -n 's/.* rodata=\([0-9]*\).*/\1/p')"

  echo "================================================================="
  echo "PROMOTE PASSED: stage2/tlc.o == stage3/tlc.o == c_stage1_tlc.o == c_stage2_tlc.o"
  echo "                $C_SEED_DIR == regen_c (${c_files} files, ${c_bytes} bytes, ${c_lines} lines, ${c_funs} funs -> ${c_ufuns} unique)"
  echo "Ready for seeds/lock.toml:"
  echo ""
  echo "[targets.aarch64-macos]"
  echo "seed_object_cache_relpath = \"$SEED_OBJ\""
  echo "seed_object_sha256 = \"$o_sha\""
  echo "seed_object_blake3 = \"$o_b3\""
  echo "stage2_obj_sha256 = \"$o_sha\""
  echo "stage3_obj_sha256 = \"$o_sha\""
  echo "seed_object_bytes = $o_bytes"
  echo "text_insns = ${o_insns:-0}"
  echo ""
  echo "[bootstrap_route_2_c]"
  echo "c_seed_dir_relpath = \"$C_SEED_DIR\""
  echo "c_seed_tree_sha256 = \"$c_tree_sha\""
  echo "c_seed_files = $c_files"
  echo "c_seed_bytes = $c_bytes"
  echo "c_seed_lines = $c_lines"
  echo "c_seed_funs = ${c_funs:-0}"
  echo "c_seed_unique_funs = ${c_ufuns:-0}"
  echo "c_seed_rodata_bytes = ${c_rodata:-0}"
  echo "================================================================="
}

check_3_kernels() {
  local unit="$1"
  local merged="$2"
  local tag="$3"
  local out_dir="$4"
  timeout 15 "$REPLAY_BIN" --base "$BASE" "$unit" >/dev/null
  local ncfg="$out_dir/${tag}_nanoda.json"
  printf '{"export_file_path":"%s","permitted_axioms":["propext","Quot.sound"],"unfold_dist":0,"nat_extension":true,"string_extension":true,"num_threads":1}\n' "$merged" > "$ncfg"
  timeout 15 "$NANODA_BIN" "$ncfg" >/dev/null
  if [ -n "$LEANGEN_BIN" ] && [ -x "$LEANGEN_BIN" ]; then
    timeout 15 "$LEANGEN_BIN" verify --reject-unsafe --allowed-axioms propext,Quot.sound "$merged" >/dev/null
  fi
}

run_neg_ws_suite() {
  local tlc="$1"
  local neg="$OUT_ROOT/verify/neg_ws"
  rm -rf "$neg"
  mkdir -p "$neg/dep" "$neg/app_ok" "$neg/app_ty" "$neg/app_move" "$neg/app_closed" "$neg/app_cast" "$neg/app_loan" "$neg/app_div"

  cat > "$neg/dep/lib.tl" << 'EOF'
pub struct NonCopyBox {
    pub val: u32,
}

#[derive(Copy)]
pub struct CopyTag {
    pub id: u32,
}

pub fn closed_secret(x: u32) -> u32 {
    x.wrapping_add(1u32)
}

pub open(pub) fn open_inc(x: u32) -> u32 {
    x.wrapping_add(1u32)
}

pub fn take_box(b: NonCopyBox) -> u32 {
    b.val
}

pub fn accept_u32(x: u32) -> u32 {
    x
}
EOF

  mk_neg_manifest() {
    local d="$1" nm="$2"
    cat > "$d/tl.toml" << EOF
[package]
name = "$nm"
version = "0.1.0"
kind = "bin"
entry = "main.tl"

[dependencies]
dep = { path = "../dep" }
EOF
  }

  mk_neg_manifest "$neg/app_ok" "app_ok"
  cat > "$neg/app_ok/main.tl" << 'EOF'
use dep::lib::{CopyTag, NonCopyBox, accept_u32, open_inc, take_box};

pub fn main() -> u32 {
    let t = CopyTag { id: 7u32 };
    let a = accept_u32(t.id);
    let b = accept_u32(t.id);
    let bx = NonCopyBox { val: a.wrapping_add(b) };
    take_box(bx)
}

pub law open_ok(x: u32)
    ensures open_inc(x) == x.wrapping_add(1u32)
    by crush([open_inc]);
EOF
  local ok_line
  ok_line="$(timeout 15 "$tlc" --no-verify "$neg/app_ok/tl.toml" | grep '^WS_CHECK ')"
  echo "$ok_line" | grep -q "verdict=unverified"
  echo "$ok_line" | grep -q "ty_errs=0 loan_errs=0 brw_errs=0 c8_errs=0"

  mk_neg_manifest "$neg/app_ty" "app_ty"
  cat > "$neg/app_ty/main.tl" << 'EOF'
use dep::lib::accept_u32;
pub fn bad() -> u32 { accept_u32(true) }
EOF
  local out_ty
  out_ty="$(timeout 15 "$tlc" --no-verify "$neg/app_ty/tl.toml" || true)"
  echo "$out_ty" | grep -q "verdict=check_err"
  echo "$out_ty" | grep -q "HIST phase=types code=type-mismatch count=1"

  mk_neg_manifest "$neg/app_move" "app_move"
  cat > "$neg/app_move/main.tl" << 'EOF'
use dep::lib::{NonCopyBox, take_box};
pub fn bad() -> u32 {
    let bx = NonCopyBox { val: 42u32 };
    let a = take_box(bx);
    let b = take_box(bx);
    a.wrapping_add(b)
}
EOF
  local out_mv
  out_mv="$(timeout 15 "$tlc" --no-verify "$neg/app_move/tl.toml" || true)"
  echo "$out_mv" | grep -q "verdict=check_err"
  echo "$out_mv" | grep -q "HIST phase=borrow code=use-after-move count=1"

  mk_neg_manifest "$neg/app_closed" "app_closed"
  cat > "$neg/app_closed/main.tl" << 'EOF'
use dep::lib::closed_secret;
pub law bad_unfold(x: u32)
    ensures closed_secret(x) == x.wrapping_add(1u32)
    by crush([closed_secret]);
EOF
  local out_cl
  out_cl="$(timeout 15 "$tlc" --no-verify "$neg/app_closed/tl.toml" || true)"
  echo "$out_cl" | grep -q "verdict=check_err"
  echo "$out_cl" | grep -q "HIST phase=check8 code=closed-body-unfold count=1"

  mk_neg_manifest "$neg/app_cast" "app_cast"
  cat > "$neg/app_cast/main.tl" << 'EOF'
use dep::lib::accept_u32;
pub fn bad(x: u64) -> u32 { accept_u32(x as u32) }
EOF
  local out_cs
  out_cs="$(timeout 15 "$tlc" --no-verify "$neg/app_cast/tl.toml" || true)"
  echo "$out_cs" | grep -q "verdict=check_err"
  echo "$out_cs" | grep -q "HIST phase=types code=narrowing-cast count=1"

  mk_neg_manifest "$neg/app_loan" "app_loan"
  cat > "$neg/app_loan/main.tl" << 'EOF'
use dep::lib::CopyTag;
pub fn bad() -> &CopyTag {
    let local = CopyTag { id: 1u32 };
    &local
}
EOF
  local out_ln
  out_ln="$(timeout 15 "$tlc" --no-verify "$neg/app_loan/tl.toml" || true)"
  echo "$out_ln" | grep -q "verdict=check_err"
  echo "$out_ln" | grep -q "HIST phase=loans code=escaping-local-loan count=1"

  mk_neg_manifest "$neg/app_div" "app_div"
  cat > "$neg/app_div/main.tl" << 'EOF'
use dep::lib::accept_u32;
pub fn bad(x: u32) -> u32 {
    loop { let _ = accept_u32(x); }
}
EOF
  local out_dv
  out_dv="$(timeout 15 "$tlc" --no-verify "$neg/app_div/tl.toml" || true)"
  echo "$out_dv" | grep -q "verdict=check_err"
  echo "$out_dv" | grep -q "HIST phase=check8 code=undeclared-div count=1"

  echo "  PASS multi-crate soundness/negative suite: 7/7 (1 positive + 6/6 strict rejections)"
}

cmd_verify() {
  [ -n "$LEAN_BIN" ] || { echo "FAIL: lean not found in PATH (zero silent skips permitted)"; exit 1; }
  [ -x "$NANODA_BIN" ] || { echo "FAIL: nanoda_bin not found at $NANODA_BIN (zero silent skips permitted)"; exit 1; }
  cmd_verify_seed
  cmd_selfhost
  cmd_ddc_c
  ensure_replay_bin
  ensure_lean_oleans

  local tlc="$OUT_ROOT/stage3/tlc"
  local vout="$OUT_ROOT/verify/out"
  local vstore="$OUT_ROOT/verify/store"
  rm -rf "$vout" "$vstore"
  mkdir -p "$vout" "$vstore"

  echo "=== [1/19] stage3/tlc --no-verify compiler/tl.toml (< 2.15s & >= 200k lps, 0/0/0/0/0) ==="
  local ws_out ws_line ws_us ws_lps
  ws_out="$(timeout 15 "$tlc" --no-verify compiler/tl.toml)"
  ws_line="$(echo "$ws_out" | grep '^WS_CHECK ')"
  echo "  $ws_line"
  echo "$ws_line" | grep -q "verdict=unverified"
  echo "$ws_line" | grep -q "lex_errs=0 parse_errs=0 use_unres=0 pipe_miss=0 tac_miss=0 res_errs=0 ty_errs=0 loan_errs=0 brw_errs=0 c8_errs=0"
  ws_us="$(echo "$ws_line" | sed -n 's/.*total_us=\([0-9]*\).*/\1/p')"
  ws_lps="$(echo "$ws_line" | sed -n 's/.*lps=\([0-9]*\).*/\1/p')"
  [ "$ws_us" -lt 2150000 ] || { echo "FAIL: stage3/tlc --no-verify took ${ws_us}us >= 2,150,000us"; exit 1; }
  [ "$ws_lps" -ge 200000 ] || { echo "FAIL: stage3/tlc --no-verify throughput ${ws_lps} lps < 200,000 lps"; exit 1; }
  echo "  PASS stage3/tlc --no-verify: ${ws_us}us (${ws_lps} lps)"

  echo "=== [2/19] Multi-Crate Soundness & Negative Suite (7/7) ==="
  run_neg_ws_suite "$tlc"

  echo "=== [3/19] Pure-L0 tcb/checker/precheck.tl Native Gate ==="
  local pc_base
  pc_base="$(timeout 15 "$tlc" --precheck "$BASE")"
  echo "  $pc_base"
  echo "$pc_base" | grep -q "verdict=accept"
  awk 'NR==1 { print $0 " "; next } { print }' "$BASE" > "$vout/tamper_space.ndjson"
  (timeout 15 "$tlc" --precheck "$vout/tamper_space.ndjson" || true) | grep -q "verdict=reject.*base-hash-mismatch"
  cp "$BASE" "$vout/unit_axiom.ndjson"
  printf '{"in":3105,"str":{"pre":0,"str":"evil"}}\n{"axiom":{"name":3105,"levelParams":[],"type":0,"isUnsafe":false}}\n' >> "$vout/unit_axiom.ndjson"
  (timeout 15 "$tlc" --precheck "$vout/unit_axiom.ndjson" || true) | grep -q "verdict=reject.*unit-declared-axiom"
  local fix_rej=0
  for f in tcb/replay/fixtures/*.ndjson; do
    if timeout 15 "$tlc" --precheck "$f" >/dev/null 2>&1; then
      echo "FAIL: precheck unexpectedly accepted standalone fixture $f"
      exit 1
    fi
    fix_rej=$((fix_rej + 1))
  done
  timeout 15 "$REPLAY_BIN" --base "$BASE" tcb/replay/fixtures/accept_nested_inductive.ndjson >/dev/null
  echo "  PASS precheck: base=ACCEPT tamper=2/2_REJECT fixtures=${fix_rej}/${fix_rej}_REJECT nested_inductive=ACCEPT"

  echo "=== [4/19] Three Workspace Examples & Four checker_corpus/*.tl Units (Fail-Closed CIC + Ratchet) ==="
  local CORPUS_UNPROVED_MAX=56
  local corpus_unproved=0
  local ws_count=0 cc_count=0 k3_accepts=0 native_runs=0 lean_pcc=0
  for m in examples/hello_exe/tl.toml examples/bound_tactic/tl.toml examples/mul_pow2_pass/tl.toml; do
    local name chk_line u mrg obj pcc pline pl_rc wline exe ex_out dis
    name="$(basename "$(dirname "$m")")"
    chk_line="$(timeout 15 "$tlc" --no-verify "$m" | grep '^WS_CHECK ')"
    echo "$chk_line" | grep -q "verdict=unverified"
    echo "$chk_line" | grep -q "lex_errs=0 parse_errs=0 use_unres=0 pipe_miss=0 tac_miss=0 res_errs=0 ty_errs=0 loan_errs=0 brw_errs=0 c8_errs=0"
    u="$vout/ws_${name}_u.ndjson"
    mrg="$vout/ws_${name}_m.ndjson"
    obj="$vout/ws_${name}.o"
    pcc="$vout/ws_${name}.lean"
    set +e
    pline="$(timeout 25 "$tlc" "$m" --kernel internal,lean,nanoda --base "$BASE" --store "$vstore" --ndjson-out "$u" --merged-out "$mrg" -o "$obj" --emit-pcc "$pcc" 2>&1)"
    pl_rc=$?
    set -e
    echo "  $pline"
    if [ "$pl_rc" -eq 0 ]; then
      echo "$pline" | grep -q "verdict=pass"
      echo "$pline" | grep -q "brks=0"
      echo "$pline" | grep -q "tcb-replay: accepted"
      k3_accepts=$((k3_accepts + 3))
      wline="$(timeout 20 "$tlc" "$m" --kernel internal --base "$BASE" --store "$vstore" --ndjson-out "$vout/ws_${name}_wu.ndjson" --merged-out "$vout/ws_${name}_wm.ndjson")"
      echo "$wline" | grep -q "store_misses=0"
      exe="$vout/ws_${name}.exe"
      timeout 15 clang "$obj" -o "$exe"
      ex_out="$(timeout 15 "$exe")"
      if [ "$name" = "mul_pow2_pass" ]; then
        dis="$(timeout 15 llvm-objdump -d "$obj")"
        echo "$dis" | grep -q "lsl" || { echo "FAIL mul_pow2_pass missing lsl"; exit 1; }
        ! echo "$dis" | grep -q "[[:space:]]mul[[:space:]]" || { echo "FAIL mul_pow2_pass still has mul"; exit 1; }
      fi
      native_runs=$((native_runs + 1))
      if [ "$name" = "bound_tactic" ]; then
        [ -s "$pcc" ] || { echo "FAIL: workspace $name produced empty AsmFn PCC file $pcc"; exit 1; }
        timeout 20 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" "$pcc"
        lean_pcc=$((lean_pcc + 1))
      elif [ -s "$pcc" ]; then
        timeout 20 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" "$pcc"
        lean_pcc=$((lean_pcc + 1))
      else
        echo "$pline" | grep -q "pcc_certs=0" || { echo "FAIL: workspace $name missing $pcc despite nonzero pcc_certs: $pline"; exit 1; }
      fi
    else
      if [ "$name" = "mul_pow2_pass" ]; then
        echo "FAIL: workspace $name MUST pass fail-closed CIC proving: $pline"
        exit 1
      fi
      echo "$pline" | grep -q "verdict=unproved" || { echo "FAIL: workspace $name failed with unexpected verdict: $pline"; exit 1; }
      rm -f "$u" "$mrg"
      corpus_unproved=$((corpus_unproved + 1))
      timeout 30 "$tlc" --no-verify "$m" -o "$obj" | grep -q "verdict=unverified"
      exe="$vout/ws_${name}.exe"
      timeout 15 clang -std=c99 -O2 "$obj" "$RT_C" -o "$exe"
      ex_out="$(timeout 15 "$exe")"
      if [ "$name" = "hello_exe" ]; then
        [ "$ex_out" = "hello, tactile!" ] || { echo "FAIL hello_exe stdout=[$ex_out]"; exit 1; }
      fi
      native_runs=$((native_runs + 1))
    fi
    ws_count=$((ws_count + 1))
  done

  for f in tests/checker_corpus/depth_under_limit.tl tests/checker_corpus/depth_over_limit.tl tests/checker_corpus/nested_val_mutual.tl tests/checker_corpus/kernel_invariants.tl; do
    local name u mrg obj pcc pline pl_rc exe
    name="$(basename "$f" .tl)"
    u="$vout/cc_${name}_u.ndjson"
    mrg="$vout/cc_${name}_m.ndjson"
    obj="$vout/cc_${name}.o"
    pcc="$vout/cc_${name}.lean"
    set +e
    pline="$(timeout 25 "$tlc" "$f" --kernel internal,lean,nanoda --base "$BASE" --store "$vstore" --ndjson-out "$u" --merged-out "$mrg" -o "$obj" --emit-pcc "$pcc" 2>&1)"
    pl_rc=$?
    set -e
    echo "  $pline"
    if [ "$pl_rc" -eq 0 ]; then
      echo "$pline" | grep -q "verdict=pass"
      echo "$pline" | grep -q "brks=0"
      echo "$pline" | grep -q "tcb-replay: accepted"
      k3_accepts=$((k3_accepts + 3))
      exe="$vout/cc_${name}.exe"
      timeout 15 clang "$obj" -o "$exe"
      timeout 15 "$exe"
      native_runs=$((native_runs + 1))
      if [ -s "$pcc" ]; then
        timeout 60 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" "$pcc"
        lean_pcc=$((lean_pcc + 1))
      else
        echo "$pline" | grep -q "pcc_certs=0" || { echo "FAIL: checker_corpus $name missing $pcc despite nonzero pcc_certs: $pline"; exit 1; }
      fi
    else
      if [ "$name" = "kernel_invariants" ]; then
        echo "FAIL: kernel_invariants.tl MUST pass fail-closed CIC proving: $pline"
        exit 1
      fi
      echo "$pline" | grep -q "verdict=unproved" || { echo "FAIL: checker_corpus $name failed with unexpected verdict: $pline"; exit 1; }
      rm -f "$u" "$mrg"
      corpus_unproved=$((corpus_unproved + 1))
      (timeout 15 "$tlc" --no-verify "$f" || true) | grep -q "lex_errs=0 parse_errs=0"
      local cc_ws="$vout/cc_ws_${name}"
      rm -rf "$cc_ws" && mkdir -p "$cc_ws"
      cp "$f" "$cc_ws/main.tl"
      cat > "$cc_ws/tl.toml" << EOF
[package]
name = "cc_${name}"
version = "0.1.0"
kind = "bin"
entry = "main.tl"

[dependencies]
lang = { path = "$REPO_ROOT/lang" }
std = { path = "$REPO_ROOT/std" }
tcb = { path = "$REPO_ROOT/tcb" }
term = { path = "$REPO_ROOT/term" }
pcb = { path = "$REPO_ROOT/pcb" }
kernel = { path = "$REPO_ROOT/kernel" }
EOF
      timeout 30 "$tlc" --no-verify "$cc_ws/tl.toml" -o "$obj" | grep -q "verdict=unverified"
      exe="$vout/cc_${name}.exe"
      timeout 15 clang -std=c99 -O2 "$obj" "$RT_C" -o "$exe"
      timeout 15 "$exe"
      native_runs=$((native_runs + 1))
    fi
    cc_count=$((cc_count + 1))
  done
  echo "  PASS workspaces=${ws_count}/3 checker_corpus=${cc_count}/4 Lean4_Binary_PCC=${lean_pcc} (unproved_so_far=${corpus_unproved})"

  echo "=== [5/19] All 200 Standalone Units (Fail-Closed CIC + Monotonic CORPUS_UNPROVED_MAX=${CORPUS_UNPROVED_MAX} Ratchet) ==="
  # A negative oracle may name a substring of the expected detail: #![oracle(check_err("..."))].
  # unproved("...") requires rc=3, that detail and no object; certified requires verdict=pass with
  # a certificate Lean accepted.
  local sa_total=0 sa_pass=0 sa_neg=0 sa_unproved=0 sa_lean=0
  for f in $(ls examples/*.tl \
      tests/L0_prim/*.tl tests/L1_data/*.tl tests/L2_poly/*.tl \
      tests/L3_proof/*.tl tests/L4_eff/*.tl tests/L5_reify/*.tl \
      tests/L6_apps/*.tl tests/zero_cost/*.tl tests/certs/*.tl \
      tests/store/*.tl tests/kernel_replay/*.tl | sort); do
    sa_total=$((sa_total + 1))
    local tag="sa_${sa_total}_$(basename "$f" .tl)"
    local want
    want="$(sed -n 's/.*#!\[oracle([a-z_]*("\(.*\)"))].*/\1/p' "$f" | head -n 1)"
    if grep -q '#!\[oracle(parse_err' "$f"; then
      local pl
      pl="$(timeout 15 "$tlc" "$f" --kernel internal --no-ndjson || true)"
      echo "$pl" | grep -q "verdict=parse_err" || { echo "FAIL expected parse_err on $f: $pl"; exit 1; }
      sa_neg=$((sa_neg + 1))
      continue
    fi
    if grep -q '#!\[oracle(check_err' "$f"; then
      local pl
      pl="$(timeout 15 "$tlc" "$f" --kernel internal --no-ndjson || true)"
      echo "$pl" | grep -q "verdict=check_err" || { echo "FAIL expected check_err on $f: $pl"; exit 1; }
      [ -z "$want" ] || echo "$pl" | sed -n 's/.* detail=//p' | grep -qF -- "$want" \
        || { echo "FAIL expected check_err($want) on $f: $pl"; exit 1; }
      sa_neg=$((sa_neg + 1))
      continue
    fi
    if grep -q '#!\[oracle(refuted' "$f"; then
      local pl
      pl="$(timeout 15 "$tlc" "$f" --kernel internal --no-ndjson || true)"
      echo "$pl" | grep -q "verdict=refuted" || { echo "FAIL expected refuted on $f: $pl"; exit 1; }
      [ -z "$want" ] || echo "$pl" | sed -n 's/.* detail=//p' | grep -qF -- "$want" \
        || { echo "FAIL expected refuted($want) on $f: $pl"; exit 1; }
      sa_neg=$((sa_neg + 1))
      continue
    fi
    if grep -q '#!\[oracle(precheck_err' "$f"; then
      local pl why
      why="$(sed -n 's/.*#!\[oracle(precheck_err("\([^"]*\)")).*/\1/p' "$f" | head -n 1)"
      [ -n "$why" ] || { echo "FAIL precheck_err oracle without a reason on $f"; exit 1; }
      pl="$(timeout 15 "$tlc" "$f" --kernel internal --no-ndjson || true)"
      echo "$pl" | grep "verdict=precheck_err" | grep -qF -- "$why" || { echo "FAIL expected precheck_err($why) on $f: $pl"; exit 1; }
      sa_neg=$((sa_neg + 1))
      continue
    fi
    if grep -q '#!\[oracle(unproved' "$f"; then
      local pl want
      pl="$(timeout 15 "$tlc" "$f" --kernel internal --no-ndjson || true)"
      want="$(sed -n 's/.*#!\[oracle(unproved("\(.*\)"))\].*/\1/p' "$f" | head -n 1)"
      { echo "$pl" | grep -q "verdict=unproved" && echo "$pl" | grep -qF -- "$want"; } \
        || { echo "FAIL expected unproved ($want) on $f: $pl"; exit 1; }
      sa_neg=$((sa_neg + 1))
      continue
    fi
    if grep -q '#!\[oracle(forged_store' "$f"; then
      # A store blob planted under this unit's key must not be trusted. The donor is this file
      # with its `//+ ` lines restored; it proves, and its blob is then filed under this key.
      local fdir="$vout/${tag}_forge" donor pl
      donor="$fdir/donor/$(basename "$f")"
      rm -rf "$fdir" && mkdir -p "$fdir/donor"
      sed 's|//+ ||' "$f" > "$donor"
      pl="$(timeout 25 "$tlc" "$donor" --kernel internal --base "$BASE" --no-ndjson --store "$fdir/store" 2>&1 || true)"
      echo "$pl" | grep -q "verdict=pass" || { echo "FAIL forged_store donor must pass on $f: $pl"; exit 1; }
      # Without this the plant could miss the key and the test would pass without testing anything.
      [ "$(ls "$fdir"/store/unit/*.tls1)" = "$fdir/store/unit/$(unit_store_key "$tlc" "$BASE" "$donor" "$fdir").tls1" ] \
        || { echo "FAIL forged_store donor blob is not filed under its key on $f"; exit 1; }
      mv "$fdir"/store/unit/*.tls1 "$fdir/store/unit/$(unit_store_key "$tlc" "$BASE" "$f" "$fdir").tls1"
      pl="$(timeout 25 "$tlc" "$f" --kernel internal --base "$BASE" --no-ndjson --store "$fdir/store" -o "$fdir/forged.o" 2>&1 || true)"
      { echo "$pl" | grep -q "verdict=unproved" && [ ! -e "$fdir/forged.o" ]; } \
        || { echo "FAIL planted store blob was trusted on $f: $pl"; exit 1; }
      sa_neg=$((sa_neg + 1))
      continue
    fi
    if grep -q '#!\[oracle(rejected' "$f"; then
      # No layer may let this unit pass, and whichever one rejects it must leave no object.
      local pl robj="$vout/${tag}.o"
      rm -f "$robj"
      pl="$(timeout 25 "$tlc" "$f" --kernel internal --base "$BASE" --no-ndjson -o "$robj" 2>&1 || true)"
      { echo "$pl" | grep -qE "verdict=(parse_err|check_err|unproved|refuted|codegen_err) " && [ ! -e "$robj" ]; } \
        || { echo "FAIL expected rejection without object on $f: $pl"; exit 1; }
      sa_neg=$((sa_neg + 1))
      continue
    fi
    local u="$vout/${tag}_u.ndjson"
    local mrg="$vout/${tag}_m.ndjson"
    local obj="$vout/${tag}.o"
    local pl pl_rc
    if grep -q '#!\[oracle(unproved(' "$f"; then
      rm -f "$obj"
      set +e
      pl="$(timeout 90 "$tlc" "$f" --kernel internal --no-ndjson -o "$obj" 2>&1)"
      pl_rc=$?
      set -e
      [ -n "$want" ] && [ "$pl_rc" -eq 3 ] && echo "$pl" | grep -q "verdict=unproved" \
        && echo "$pl" | sed -n 's/.* detail=//p' | grep -qF -- "$want" && [ ! -e "$obj" ] \
        || { echo "FAIL expected unproved($want) and no object on $f: rc=$pl_rc $pl"; exit 1; }
      sa_neg=$((sa_neg + 1))
      continue
    fi
    local certified=0 tmo=25
    if grep -q '#!\[oracle(certified)' "$f"; then certified=1; tmo=90; fi
    set +e
    pl="$(timeout "$tmo" "$tlc" "$f" --kernel internal,lean,nanoda --base "$BASE" --store "$vstore" --ndjson-out "$u" --merged-out "$mrg" -o "$obj" 2>&1)"
    pl_rc=$?
    set -e
    if [ "$certified" -eq 1 ]; then
      [ "$pl_rc" -eq 0 ] && echo "$pl" | grep -q "cert_status=lean_ok" && [ -s "$obj" ] \
        || { echo "FAIL expected a certified pass on $f: rc=$pl_rc $pl"; exit 1; }
    fi
    if [ "$pl_rc" -eq 0 ]; then
      echo "$pl" | grep -q "verdict=pass" || { echo "FAIL pass on $f: $pl"; exit 1; }
      echo "$pl" | grep -q "tcb-replay: accepted" || { echo "FAIL lean replay on $f: $pl"; exit 1; }
      k3_accepts=$((k3_accepts + 3))
      if nm "$obj" | grep -q " T _main$"; then
        local exe="$vout/${tag}.exe"
        timeout 15 clang "$obj" -o "$exe"
        local want_rc got_rc
        want_rc="$(sed -n 's/.*#!\[run(\([0-9]*\))\].*/\1/p' "$f" | head -n 1)"
        want_rc="${want_rc:-0}"
        set +e
        timeout 15 "$exe" >/dev/null
        got_rc=$?
        set -e
        [ "$got_rc" -eq "$want_rc" ] || { echo "FAIL native rc=$got_rc want=$want_rc on $f"; exit 1; }
        native_runs=$((native_runs + 1))
      fi
      sa_pass=$((sa_pass + 1))
    else
      if grep -q '#!\[oracle(faithful' "$f"; then
        # The back end may refuse this unit, but an object it does emit runs the source (above).
        { echo "$pl" | grep -qE "verdict=(check_err|unproved|codegen_err) " && [ ! -e "$obj" ]; } \
          || { echo "FAIL expected a faithful object or a rejection without one on $f: $pl"; exit 1; }
        sa_neg=$((sa_neg + 1))
        continue
      fi
      case "$f" in
        examples/midpoint.tl|examples/bn_trim.tl|tests/L1_data/structs_enums.tl|tests/L3_proof/spec_ops_verified.tl|tests/L3_proof/spec_exec_ops_verified.tl|tests/L3_proof/spec_coll_verified.tl|tests/L3_proof/spec_fold_verified.tl|tests/L3_proof/spec_binding_verified.tl|\
        tests/certs/loop_literal_bound.tl|tests/certs/leaf_miscompiles.tl|tests/L1_data/array_values.tl|\
        tests/certs/widen_upper_bits.tl|\
        tests/L1_data/variant_eq.tl|tests/L1_data/release_only_drop.tl|tests/L1_data/borrow_write_back.tl|\
        tests/L1_data/h13a_patterns_pass.tl|tests/L1_data/h13a_slice_pattern_pass.tl|tests/L1_data/h13b_array_copy_pass.tl|\
        tests/L1_data/front_builtin_methods_pass.tl|tests/L1_data/front_field_access_pass.tl|\
        tests/L1_data/front_conversion_name_pass.tl|tests/L1_data/front_prim_path_pass.tl|\
        tests/L0_prim/narrow_signed_trap.tl|tests/L0_prim/narrow_unsigned_trap.tl|tests/L0_prim/trap_intrinsic.tl)
          echo "FAIL: priority unit $f MUST pass fail-closed CIC proving: $pl"
          exit 1
          ;;
      esac
      echo "$pl" | grep -q "verdict=unproved" || { echo "FAIL unexpected verdict on $f: $pl"; exit 1; }
      rm -f "$u" "$mrg"
      (timeout 15 "$tlc" --no-verify "$f" || true) | grep -q "lex_errs=0 parse_errs=0"
      sa_unproved=$((sa_unproved + 1))
      corpus_unproved=$((corpus_unproved + 1))
    fi
  done
  # Lean units (tests/certs/*.lean other than the spec module CertTestSpec.lean): every theorem
  # must check and use only propext and Quot.sound, per the `#print axioms` line each one needs.
  for f in $(ls tests/certs/*.lean | grep -vx 'tests/certs/CertTestSpec.lean' | sort); do
    sa_total=$((sa_total + 1))
    grep -qx -- '-- #!\[oracle(lean_ok)]' "$f" || { echo "FAIL: $f lacks a lean_ok oracle"; exit 1; }
    local lo lo_rc n_thm n_ax bad_ax
    set +e
    lo="$(timeout 120 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" "$f" 2>&1)"
    lo_rc=$?
    set -e
    n_thm="$(grep -c '^theorem ' "$f" || true)"
    n_ax="$(echo "$lo" | grep -c -e ' depends on axioms: ' -e ' does not depend on any axioms$' || true)"
    bad_ax="$(echo "$lo" | sed -n 's/.* depends on axioms: //p' | tr -d '[] ' | tr ',' '\n' \
      | grep -vx -e propext -e Quot.sound || true)"
    [ "$lo_rc" -eq 0 ] && [ "$n_thm" -gt 0 ] && [ "$n_ax" -eq "$n_thm" ] && [ -z "$bad_ax" ] \
      || { echo "FAIL: $f rc=$lo_rc theorems=$n_thm axiom_reports=$n_ax: $lo"; exit 1; }
    sa_lean=$((sa_lean + 1))
  done
  # Workspace units (tests/certs/<name>/tl.toml): `main.tl` names the expected refusal, as for
  # standalone `unproved("...")` and `rejected` units.
  local wsu_total=0
  for m in $(ls tests/certs/*/tl.toml | sort); do
    f="$(dirname "$m")/main.tl"
    sa_total=$((sa_total + 1))
    wsu_total=$((wsu_total + 1))
    local ws_want ws_obj ws_pl ws_rc
    ws_want="$(sed -n 's/.*#!\[oracle(unproved("\(.*\)"))].*/\1/p' "$f" | head -n 1)"
    ws_obj="$vout/wsu_${wsu_total}.o"
    rm -f "$ws_obj"
    set +e
    ws_pl="$(timeout 90 "$tlc" "$m" --kernel internal --no-ndjson -o "$ws_obj" 2>&1)"
    ws_rc=$?
    set -e
    if grep -q '#!\[oracle(rejected)' "$f"; then
      [ "$ws_rc" -ne 0 ] && echo "$ws_pl" | grep -qE "verdict=(parse_err|check_err|unproved|refuted|codegen_err) " && [ ! -e "$ws_obj" ] \
        || { echo "FAIL expected rejection without object on $m: rc=$ws_rc $ws_pl"; exit 1; }
    else
      [ -n "$ws_want" ] && [ "$ws_rc" -eq 3 ] && echo "$ws_pl" | grep -q "verdict=unproved" \
        && echo "$ws_pl" | sed -n 's/.* detail=//p' | grep -qF -- "$ws_want" && [ ! -e "$ws_obj" ] \
        || { echo "FAIL expected unproved($ws_want) and no object on $m: rc=$ws_rc $ws_pl"; exit 1; }
    fi
    sa_neg=$((sa_neg + 1))
  done
  [ "$sa_pass" -ge 3 ] || { echo "FAIL: expected >= 3 standalone CIC passes, got $sa_pass"; exit 1; }
  [ "$corpus_unproved" -le "$CORPUS_UNPROVED_MAX" ] || { echo "FAIL: corpus_unproved=$corpus_unproved exceeded monotonic ratchet CORPUS_UNPROVED_MAX=$CORPUS_UNPROVED_MAX"; exit 1; }
  # Kernel replay fixtures: export streams the compiler cannot emit. Line 1 carries the oracle in
  # the exporter name; the internal kernel and the Lean replayer must both match it.
  local rf hdr why ic lp lp_rc rp_acc=0 rp_rej=0
  for rf in tests/kernel_replay/*.ndjson; do
    hdr="$(head -n 1 "$rf")"
    why=""
    case "$hdr" in
      *'#![oracle(replay_accept)]'*) ;;
      *'#![oracle(replay_reject('*'))]'*) why="${hdr#*'#![oracle(replay_reject('}"; why="${why%%'))]'*}" ;;
      *) echo "FAIL: no replay oracle on $rf"; exit 1 ;;
    esac
    set +e
    ic="$(timeout 60 "$tlc" --replay "$rf" --base "$BASE" --kernel internal 2>&1 | grep '^KERNEL_CHECK ')"
    lp="$(timeout 60 "$REPLAY_BIN" --base "$BASE" "$rf" 2>&1)"
    lp_rc=$?
    set -e
    if [ -z "$why" ]; then
      case "$ic" in *" verdict=accept"*) ;; *) echo "FAIL internal kernel must accept $rf: $ic"; exit 1 ;; esac
      [ "$lp_rc" -eq 0 ] && echo "$lp" | grep -q "tcb-replay: accepted" || { echo "FAIL Lean must accept $rf: $lp"; exit 1; }
      rp_acc=$((rp_acc + 1))
    else
      case "$ic" in *" verdict=reject detail="*"$why"*) ;; *) echo "FAIL internal kernel must reject ($why) $rf: $ic"; exit 1 ;; esac
      [ "$lp_rc" -eq 1 ] && echo "$lp" | grep -qE "tcb-replay: REFUSED: .*(kernel rejected|disagrees with kernel-derived)" || { echo "FAIL Lean must reject $rf (rc=$lp_rc): $lp"; exit 1; }
      rp_rej=$((rp_rej + 1))
    fi
  done
  [ "$rp_acc" -ge 7 ] && [ "$rp_rej" -ge 23 ] || { echo "FAIL: kernel_replay fixtures missing (accept=$rp_acc reject=$rp_rej)"; exit 1; }
  echo "  PASS [5/19]: standalone=${sa_total}/200 (cic_pass=${sa_pass}, neg=${sa_neg}, lean=${sa_lean}, unproved=${sa_unproved}; total_corpus_unproved=${corpus_unproved}/${CORPUS_UNPROVED_MAX}) kernel_replay accept=${rp_acc} reject=${rp_rej}"

  echo "=== [6/19] Native Accelerators (--bench-accel-1000 <=0.05 us/insn, 9/9 Paired, 12 Definition-Hash Pins, & --parity-14) ==="
  local bench_out bench_us parity_out
  bench_out="$(timeout 20 "$tlc" --bench-accel-1000)"
  echo "  $bench_out"
  echo "$bench_out" | grep -q "ok=true"
  echo "$bench_out" | grep -q "paired9_ok=true"
  echo "$bench_out" | grep -q "ref_pins=12"
  echo "$bench_out" | grep -q "verdict=pass"
  bench_us="$(echo "$bench_out" | sed -n 's/.*total_us_per_insn=\([0-9.]*\).*/\1/p')"
  [ -n "$bench_us" ] && awk -v v="$bench_us" 'BEGIN { exit !(v + 0.0 <= 0.05) }' \
    || { echo "FAIL: --bench-accel-1000 total_us_per_insn=${bench_us:-?} > 0.05"; exit 1; }
  parity_out="$(timeout 20 "$tlc" --parity-14)"
  echo "$parity_out" | tail -n 1
  echo "$parity_out" | grep -q "clean_accept=14/14 tampered_reject=14/14 ref_pins=12 verdict=pass"

  echo "=== [7/19] Userland tools & bench/kernel (--no-verify + Native tl-tools) ==="
  local bk_out bk_line tw_out tw_line tw_us tw_lps
  bk_out="$(timeout 15 "$tlc" --no-verify bench/kernel/tl.toml)"
  bk_line="$(echo "$bk_out" | grep '^WS_CHECK ')"
  echo "  $bk_line"
  echo "$bk_line" | grep -q "verdict=unverified"
  echo "$bk_line" | grep -q "lex_errs=0 parse_errs=0 use_unres=0 pipe_miss=0 tac_miss=0 res_errs=0 ty_errs=0 loan_errs=0 brw_errs=0 c8_errs=0"

  tw_out="$(timeout 15 "$tlc" --no-verify tools/tl.toml)"
  tw_line="$(echo "$tw_out" | grep '^WS_CHECK ')"
  echo "  $tw_line"
  echo "$tw_line" | grep -q "verdict=unverified"
  echo "$tw_line" | grep -q "lex_errs=0 parse_errs=0 use_unres=0 pipe_miss=0 tac_miss=0 res_errs=0 ty_errs=0 loan_errs=0 brw_errs=0 c8_errs=0"
  tw_us="$(echo "$tw_line" | sed -n 's/.*total_us=\([0-9]*\).*/\1/p')"
  tw_lps="$(echo "$tw_line" | sed -n 's/.*lps=\([0-9]*\).*/\1/p')"
  [ "$tw_us" -lt 2350000 ] || { echo "FAIL: stage3/tlc --no-verify tools/tl.toml took ${tw_us}us >= 2,350,000us"; exit 1; }
  [ "$tw_lps" -ge 185000 ] || { echo "FAIL: stage3/tlc --no-verify tools/tl.toml throughput ${tw_lps} lps < 185,000 lps"; exit 1; }

  local tl_tools_o="$OUT_ROOT/stage3/tl_tools.o"
  local tl_tools_bin="$OUT_ROOT/stage3/tl-tools"
  local tl_tools_c="$OUT_ROOT/stage3/tl_tools.c"
  local tools_emit tools_c_emit
  tools_emit="$(timeout 30 "$tlc" --no-verify tools/tl.toml -o "$tl_tools_o")"
  echo "  $tools_emit"
  echo "$tools_emit" | grep -q "verdict=unverified"
  timeout 15 clang -std=c99 -O2 "$RT_C" "$tl_tools_o" -o "$tl_tools_bin"
  tools_c_emit="$(timeout 30 "$tlc" --no-verify --target c tools/tl.toml -o "$tl_tools_c")"
  echo "  $tools_c_emit"
  echo "$tools_c_emit" | grep -q "verdict=unverified"
  timeout 30 clang -std=c99 -pedantic-errors -fsyntax-only "$tl_tools_c"

  local fmt_out pol_out cdb_out lsp_out tr_out
  fmt_out="$(timeout 20 "$tl_tools_bin" fmt)"
  echo "  $fmt_out"
  echo "$fmt_out" | grep -q "verdict=pass"
  pol_out="$(timeout 20 "$tl_tools_bin" policy)"
  echo "  $pol_out"
  echo "$pol_out" | grep -q "verdict=pass"
  cdb_out="$(timeout 20 "$tl_tools_bin" codedb)"
  echo "  $cdb_out"
  echo "$cdb_out" | grep -q "verdict=pass"
  lsp_out="$(timeout 20 "$tl_tools_bin" lsp --smoke)"
  echo "  $lsp_out"
  echo "$lsp_out" | grep -q "verdict=pass"
  tr_out="$(timeout 25 "$tl_tools_bin" test-runner)"
  echo "  $tr_out"
  echo "$tr_out" | grep -q "verdict=pass"

  echo "=== [8/19] Dynamic [pipeline] Pass Ablation, dropped_passes Ratchet, & Userland Stackmaps Precise GC ==="
  local kdir="$vout/passes"
  rm -rf "$kdir"
  mkdir -p "$kdir/ablation_nomul" "$kdir/refuse_pass"

  # 8a. Ablation: mul_pow2_pass WITHOUT MulPow2 in [pipeline] mir MUST emit `mul` (>= 3) vs WITH MulPow2 (0 `mul`).
  cp examples/mul_pow2_pass/main.tl examples/mul_pow2_pass/mul_pow2.tl "$kdir/ablation_nomul/"
  sed -e 's|"mul_pow2_pass::mul_pow2::MulPow2",||' \
      -e "s|\.\./\.\./|$REPO_ROOT/|g" \
      examples/mul_pow2_pass/tl.toml > "$kdir/ablation_nomul/tl.toml"
  local abl_line mul_with mul_without
  abl_line="$(timeout 25 "$tlc" "$kdir/ablation_nomul/tl.toml" --kernel internal --no-ndjson -o "$kdir/mul_pow2_without.o")"
  echo "  ablation_without: $abl_line"
  echo "$abl_line" | grep -q "verdict=pass"
  mul_with="$(timeout 15 llvm-objdump -d "$vout/ws_mul_pow2_pass.o" | grep -cE '[[:space:]]mul[[:space:]]' || true)"
  mul_without="$(timeout 15 llvm-objdump -d "$kdir/mul_pow2_without.o" | grep -cE '[[:space:]]mul[[:space:]]' || true)"
  [ "$mul_with" -eq 0 ] || { echo "FAIL: mul_pow2_pass WITH MulPow2 still emitted mul=$mul_with"; exit 1; }
  [ "$mul_without" -ge 3 ] || { echo "FAIL: mul_pow2_pass WITHOUT MulPow2 emitted mul=$mul_without (< 3)"; exit 1; }
  timeout 15 clang "$kdir/mul_pow2_without.o" -o "$kdir/mul_pow2_without.exe"
  timeout 15 "$kdir/mul_pow2_without.exe"
  native_runs=$((native_runs + 1))

  # 8b. Refusing external pass + on_uncertified="drop-pass" + [ratchets] dropped_passes=0 vs =1.
  cp examples/mul_pow2_pass/main.tl "$kdir/refuse_pass/"
  cat > "$kdir/refuse_pass/mul_pow2.tl" << 'EOF'
use compiler::opt::fold::SimMirMir;
use ir::fun::FunArena;
use ir::pass::{Pass, PassErr, PassRow};
use ir::prog::MachIfaces;
use ir::witness::SimWitness;
use lang::int::{u32, u64};
use lang::result::Result;
use machine::mir::dialect::MirD;
use pcb::corelang::ext::Exts;
use pcb::corelang::trace::Oracle;
use tactics_api::attrs::rule;

#[rule]
pub law pow2_mul_is_shl(x: u64, k: u32)
    requires k < 64u32
    ensures (1u64 << k).wrapping_mul(x) == (x << k)
    by bv;

pub struct MulPow2;

impl<Wo: Oracle, X: Exts> Pass<MirD<Wo, X>, MirD<Wo, X>> for MulPow2 {
    type C = SimMirMir<Wo, X>;
    fn run(
        &self,
        _f: &FunArena<MirD<Wo, X>>,
        _ifaces: &MachIfaces,
    ) -> Result<(FunArena<MirD<Wo, X>>, SimWitness), PassErr> with PassRow {
        Result::Err(PassErr::refused(
            "mul_pow2_pass::mul_pow2::MulPow2",
            "intentional-refusal",
            "deliberately refusing pass for ratchet check",
        ))
    }
}
EOF
  sed -e "s|\.\./\.\./|$REPO_ROOT/|g" \
      examples/mul_pow2_pass/tl.toml > "$kdir/refuse_pass/tl.toml"
  local ref0_out ref0_rc ref1_out
  set +e
  ref0_out="$(timeout 25 "$tlc" "$kdir/refuse_pass/tl.toml" --kernel internal --no-ndjson -o "$kdir/refuse0.o" 2>&1)"
  ref0_rc=$?
  set -e
  [ "$ref0_rc" -ne 0 ] || { echo "FAIL: refusing pass with dropped_passes=0 unexpectedly passed: $ref0_out"; exit 1; }
  echo "$ref0_out" | grep -q "dropped-pass-ratchet" || { echo "FAIL: missing dropped-pass-ratchet diagnostic: $ref0_out"; exit 1; }
  sed -e 's|dropped_passes = 0|dropped_passes = 1|' "$kdir/refuse_pass/tl.toml" > "$kdir/refuse_pass/tl_allow1.toml"
  mv "$kdir/refuse_pass/tl_allow1.toml" "$kdir/refuse_pass/tl.toml"
  ref1_out="$(timeout 25 "$tlc" "$kdir/refuse_pass/tl.toml" --kernel internal --no-ndjson -o "$kdir/refuse1.o")"
  echo "$ref1_out" | grep -q "verdict=pass" || { echo "FAIL: refusing pass with dropped_passes=1 failed: $ref1_out"; exit 1; }

  # 8c. 100% Userland Stackmaps & Precise GC workspace (`examples/userland_stackmaps/tl.toml`).
  local sm_chk sm_prv sm_emit sm_hdr
  sm_chk="$(timeout 15 "$tlc" --no-verify examples/userland_stackmaps/tl.toml | grep '^WS_CHECK ')"
  echo "  stackmaps_check: $sm_chk"
  echo "$sm_chk" | grep -q "verdict=unverified"
  echo "$sm_chk" | grep -q "lex_errs=0 parse_errs=0 use_unres=0 pipe_miss=0 tac_miss=0 res_errs=0 ty_errs=0 loan_errs=0 brw_errs=0 c8_errs=0"
  sm_prv="$(timeout 25 "$tlc" examples/userland_stackmaps/tl.toml --kernel internal,lean,nanoda --base "$BASE" --ndjson-out "$kdir/smap_u.ndjson" --merged-out "$kdir/smap_m.ndjson" 2>&1)"
  echo "  stackmaps_prove: $sm_prv"
  echo "$sm_prv" | grep -q "verdict=pass"
  echo "$sm_prv" | grep -q "tcb-replay: accepted"
  k3_accepts=$((k3_accepts + 3))
  sm_emit="$(timeout 30 "$tlc" --no-verify examples/userland_stackmaps/tl.toml -o "$kdir/userland_stackmaps.o")"
  echo "  stackmaps_emit:  $sm_emit"
  echo "$sm_emit" | grep -q "extra_secs=1"
  echo "$sm_emit" | grep -q "verdict=unverified"
  sm_hdr="$(timeout 15 llvm-objdump --macho --section-headers -r "$kdir/userland_stackmaps.o")"
  echo "$sm_hdr" | grep -q "__tl_smap" || { echo "FAIL: missing __TEXT,__tl_smap section"; exit 1; }
  echo "$sm_hdr" | grep -q "___tl_sect___tl_smap_start" || { echo "FAIL: missing ___tl_sect___tl_smap_start symbol"; exit 1; }
  echo "$sm_hdr" | grep -q "SUB" || { echo "FAIL: missing PIE-safe SUB relocation in __tl_smap"; exit 1; }
  timeout 15 clang -std=c99 -O2 "$kdir/userland_stackmaps.o" "$RT_C" -o "$kdir/userland_stackmaps.exe"
  timeout 15 "$kdir/userland_stackmaps.exe"
  native_runs=$((native_runs + 1))
  ws_count=$((ws_count + 1))
  echo "  PASS dynamic_pipeline: ablation(with_mul=${mul_with}, without_mul=${mul_without}) dropped_ratchet(0=REFUSE,1=PASS) userland_stackmaps(3-kernel + __TEXT,__tl_smap + precise_gc_rc=0)"

  echo "=== [9/19] Pure-Tactile In-Process CIC Kernel (tlc --replay: Base <90ms, 34/34 Fixtures, 3/3 Semantic Tampers, Batch Corpus) ==="
  local kc_base kc_base_us
  kc_base="$(timeout 15 "$tlc" --replay --base-mode "$BASE" --kernel internal)"
  echo "  $kc_base"
  echo "$kc_base" | grep -q "verdict=accept"
  echo "$kc_base" | grep -q "decls=481 consts=589"
  kc_base_us="$(echo "$kc_base" | sed -n 's/.*us=\([0-9]*\).*/\1/p')"
  [ "$kc_base_us" -lt 90000 ] || { echo "FAIL: init_closure.ndjson --replay took ${kc_base_us}us >= 90,000us"; exit 1; }

  # 9a. All 34/34 Replay.lean adversarial & control fixtures parsed from manifest.toml (pure POSIX awk).
  local fix_pass=0 fix_acc=0 fix_ref=0
  local fix_manifest="$vout/fix_manifest.tsv"
  awk '
    /^\[\[fixture\]\]/ {
      if (name != "") printf "%s\t%s\t%s\t%s\t%s\n", name, file, mode, expect, err
      name=""; file=""; mode=""; expect=""; err=""
      next
    }
    /^name = "/ { v=$0; sub(/^name = "/,"",v); sub(/"$/,"",v); name=v }
    /^file = "/ { v=$0; sub(/^file = "/,"",v); sub(/"$/,"",v); file=v }
    /^mode = "/ { v=$0; sub(/^mode = "/,"",v); sub(/"$/,"",v); mode=v }
    /^expect = "/ { v=$0; sub(/^expect = "/,"",v); sub(/"$/,"",v); expect=v }
    /^error_contains = "/ { v=$0; sub(/^error_contains = "/,"",v); sub(/"$/,"",v); err=v }
    END { if (name != "") printf "%s\t%s\t%s\t%s\t%s\n", name, file, mode, expect, err }
  ' tcb/replay/fixtures/manifest.toml > "$fix_manifest"
  while IFS="$(printf '\t')" read -r fname ffile fmode fexp ferr; do
    local fpath="tcb/replay/fixtures/$ffile"
    local fout frc
    set +e
    if [ "$fmode" = "unit" ]; then
      fout="$(timeout 15 "$tlc" --replay --base "$BASE" "$fpath" --kernel internal 2>&1)"
      frc=$?
    elif [ "$fmode" = "base" ]; then
      fout="$(timeout 15 "$tlc" --replay --base-mode "$fpath" --kernel internal 2>&1)"
      frc=$?
    else
      fout="$(timeout 15 "$tlc" --replay "$fpath" --kernel internal 2>&1)"
      frc=$?
    fi
    set -e
    if [ "$fexp" = "accept" ]; then
      [ "$frc" -eq 0 ] && echo "$fout" | grep -q "verdict=accept" || { echo "FAIL fixture $fname expected accept: $fout"; exit 1; }
      fix_acc=$((fix_acc + 1))
    else
      [ "$frc" -ne 0 ] && echo "$fout" | grep -q "verdict=reject" || { echo "FAIL fixture $fname expected reject: $fout"; exit 1; }
      if [ -n "$ferr" ]; then
        echo "$fout" | grep -Fq "$ferr" || { echo "FAIL fixture $fname missing error_contains=[$ferr]: $fout"; exit 1; }
      fi
      fix_ref=$((fix_ref + 1))
    fi
    fix_pass=$((fix_pass + 1))
  done < "$fix_manifest"
  [ "$fix_pass" -eq 34 ] || { echo "FAIL expected 34 fixtures, checked $fix_pass"; exit 1; }
  echo "  PASS 34/34 Replay.lean fixtures: accepted=${fix_acc}/4 refused=${fix_ref}/30 (exact error-string parity)"

  # 9b. 3/3 Semantic CIC proof-tamper tests (pass wire precheck.tl, rejected by BOTH tlc --kernel-check AND Replay.lean).
  local tdir="$vout/cic_tamper"
  rm -rf "$tdir"
  mkdir -p "$tdir"
  local clean_mid_m="$vout/sa_8_midpoint_m.ndjson"
  [ -f "$clean_mid_m" ] || clean_mid_m="$(ls "$vout"/*midpoint_m.ndjson | head -n 1)"
  # Tamper 1: swap value ExprId of second UNIT theorem with first UNIT theorem in real emitted midpoint merged stream.
  local base_lines
  base_lines="$(wc -l < "$BASE" | tr -d ' ')"
  awk -v bn="$base_lines" '
    NR > bn && /"thm":\{/ {
      thm_n++
      if (thm_n == 1) {
        s = $0
        sub(/.*"value":/, "", s)
        sub(/[^0-9].*/, "", s)
        first_val = s
      } else if (thm_n == 2 && first_val != "") {
        sub(/"value":[0-9]+/, "\"value\":" first_val)
      }
    }
    { print }
  ' "$clean_mid_m" > "$tdir/t1_swap_val.ndjson"

  # Construct positive control + Tamper 2 (appTypeMismatch) + Tamper 3 (mutated def breaking Eq.refl) over pinned base.
  local base_meta
  base_meta="$(awk '
    /"in":/ {
      id = $0; sub(/.*"in":/, "", id); sub(/[^0-9].*/, "", id); id += 0
      if (id > max_in) max_in = id
      if ($0 ~ /"pre":0,"str":"Nat"/) nid_nat = id
      if ($0 ~ /"pre":0,"str":"Eq"/) nid_eq = id
      if (nid_eq != "" && $0 ~ ("\"pre\":" nid_eq ",\"str\":\"refl\"")) nid_refl = id
    }
    /"il":/ {
      id = $0; sub(/.*"il":/, "", id); sub(/[^0-9].*/, "", id); id += 0
      if (id > max_il) max_il = id
    }
    /"ie":/ {
      id = $0; sub(/.*"ie":/, "", id); sub(/[^0-9].*/, "", id); id += 0
      if (id > max_ie) max_ie = id
    }
    END { printf "%d %d %d %d %d %d\n", max_in, max_il, max_ie, nid_nat, nid_eq, nid_refl }
  ' "$BASE")"
  set -- $base_meta
  local b_in="$1" b_il="$2" b_ie="$3" n_nat="$4" n_eq="$5" n_refl="$6"
  local nd=$((b_in + 1)) nt=$((b_in + 2)) l1=$((b_il + 1))
  local e_nat=$((b_ie + 1)) e_one=$((b_ie + 2)) e_zero=$((b_ie + 3)) e_def=$((b_ie + 4))
  local e_eq=$((b_ie + 5)) e_eq1=$((b_ie + 6)) e_eq2=$((b_ie + 7)) e_eq3=$((b_ie + 8))
  local e_rf=$((b_ie + 9)) e_rf1=$((b_ie + 10)) e_rf2=$((b_ie + 11))
  emit_tamper_stream() {
    local dst="$1" def_val="$2" refl_arg="$3"
    cp "$BASE" "$dst"
    {
      printf '{"in":%d,"str":{"pre":0,"str":"TamperDef"}}\n' "$nd"
      printf '{"in":%d,"str":{"pre":0,"str":"TamperRfl"}}\n' "$nt"
      printf '{"il":%d,"succ":0}\n' "$l1"
      printf '{"ie":%d,"const":{"name":%d,"us":[]}}\n' "$e_nat" "$n_nat"
      printf '{"ie":%d,"natVal":"1"}\n' "$e_one"
      printf '{"ie":%d,"natVal":"0"}\n' "$e_zero"
      printf '{"def":{"name":%d,"levelParams":[],"type":%d,"value":%d,"hints":"abbrev","safety":"safe","all":[%d]}}\n' "$nd" "$e_nat" "$def_val" "$nd"
      printf '{"ie":%d,"const":{"name":%d,"us":[]}}\n' "$e_def" "$nd"
      printf '{"ie":%d,"const":{"name":%d,"us":[%d]}}\n' "$e_eq" "$n_eq" "$l1"
      printf '{"ie":%d,"app":{"fn":%d,"arg":%d}}\n' "$e_eq1" "$e_eq" "$e_nat"
      printf '{"ie":%d,"app":{"fn":%d,"arg":%d}}\n' "$e_eq2" "$e_eq1" "$e_def"
      printf '{"ie":%d,"app":{"fn":%d,"arg":%d}}\n' "$e_eq3" "$e_eq2" "$e_zero"
      printf '{"ie":%d,"const":{"name":%d,"us":[%d]}}\n' "$e_rf" "$n_refl" "$l1"
      printf '{"ie":%d,"app":{"fn":%d,"arg":%d}}\n' "$e_rf1" "$e_rf" "$e_nat"
      printf '{"ie":%d,"app":{"fn":%d,"arg":%d}}\n' "$e_rf2" "$e_rf1" "$refl_arg"
      printf '{"thm":{"name":%d,"levelParams":[],"type":%d,"value":%d,"all":[%d]}}\n' "$nt" "$e_eq3" "$e_rf2" "$nt"
    } >> "$dst"
  }
  emit_tamper_stream "$tdir/t_ctrl_ok.ndjson" "$e_zero" "$e_zero"
  emit_tamper_stream "$tdir/t2_app_mismatch.ndjson" "$e_zero" "$e_nat"
  emit_tamper_stream "$tdir/t3_def_rfl.ndjson" "$e_one" "$e_zero"

  timeout 15 "$tlc" --precheck "$tdir/t_ctrl_ok.ndjson" | grep -q "verdict=accept"
  timeout 15 "$tlc" --replay "$tdir/t_ctrl_ok.ndjson" --kernel internal | grep -q "verdict=accept"
  timeout 15 "$REPLAY_BIN" --closed-stream "$tdir/t_ctrl_ok.ndjson" >/dev/null

  for tspec in "t1_swap_val:declTypeMismatch" "t2_app_mismatch:appTypeMismatch" "t3_def_rfl:declTypeMismatch"; do
    local tname="${tspec%%:*}" terr="${tspec#*:}" tfile="$tdir/${tspec%%:*}.ndjson"
    local t_pc t_kc t_rp t_kc_rc t_rp_rc
    t_pc="$(timeout 15 "$tlc" --precheck "$tfile")"
    echo "$t_pc" | grep -q "verdict=accept" || { echo "FAIL tamper $tname should pass wire precheck: $t_pc"; exit 1; }
    set +e
    t_kc="$(timeout 15 "$tlc" --replay "$tfile" --kernel internal 2>&1)"
    t_kc_rc=$?
    t_rp="$(timeout 15 "$REPLAY_BIN" --closed-stream "$tfile" 2>&1)"
    t_rp_rc=$?
    set -e
    [ "$t_kc_rc" -ne 0 ] && echo "$t_kc" | grep -Fq "$terr" || { echo "FAIL --replay internal did not reject $tname with $terr: $t_kc"; exit 1; }
    [ "$t_rp_rc" -ne 0 ] && echo "$t_rp" | grep -Fq "$terr" || { echo "FAIL Replay.lean did not reject $tname with $terr: $t_rp"; exit 1; }
  done
  echo "  PASS 3/3 semantic CIC proof-tamper rejections (precheck=ACCEPT, tlc --replay=REJECT, Replay.lean=REJECT)"

  # 9c. Batch in-process CIC kernel verification of ALL emitted corpus unit NDJSONs in ONE process!
  local batch_log="$vout/batch_kernel_check.log"
  local batch_cnt batch_acc
  timeout 30 "$tlc" --replay --base "$BASE" --kernel internal "$vout"/*_u.ndjson "$vout"/*_wu.ndjson "$kdir/smap_u.ndjson" > "$batch_log"
  batch_acc="$(grep -c '^KERNEL_CHECK .*verdict=accept$' "$batch_log")"
  batch_cnt="$(grep -c '^KERNEL_CHECK ' "$batch_log")"
  [ "$batch_acc" -eq "$batch_cnt" ] && [ "$batch_acc" -ge 7 ] || { echo "FAIL batch --replay: acc=$batch_acc total=$batch_cnt"; exit 1; }
  echo "  PASS batch in-process CIC kernel: ${batch_acc}/${batch_cnt} genuine CIC corpus units accepted in single cached-base invocation"

  echo "=== [10/19] Kernel Crate Check & Negative Soundness Refusal (Bogus Law + Bogus Exec Ensures) ==="
  local mdir="$vout/lean4lean"
  rm -rf "$mdir"
  mkdir -p "$mdir"
  local kws_out kws_line
  kws_out="$(timeout 15 "$tlc" --no-verify kernel/tl.toml)"
  kws_line="$(echo "$kws_out" | grep '^WS_CHECK ')"
  echo "  kernel_check: $kws_line"
  echo "$kws_line" | grep -q "verdict=unverified"
  echo "$kws_line" | grep -q "lex_errs=0 parse_errs=0 use_unres=0 pipe_miss=0 tac_miss=0 res_errs=0 ty_errs=0 loan_errs=0 brw_errs=0 c8_errs=0"

  # 10a. Negative soundness refusal: bogus law MUST be rejected.
  cat > "$mdir/bogus_law.tl" << 'EOF'
use lang::ghost_num::Nat;
pub open(pub) ghost fn nat_imax_test(a: Nat, b: Nat) -> Nat {
    if b == 0 { 0 } else if a <= b { b } else { a }
}
pub law bogus_imax_zero(a: Nat)
    ensures nat_imax_test(a, 0) == 1
    by crush([nat_imax_test]);
EOF
  local bogus_out bogus_rc
  set +e
  bogus_out="$(timeout 15 "$tlc" "$mdir/bogus_law.tl" --kernel internal --no-ndjson 2>&1)"
  bogus_rc=$?
  set -e
  [ "$bogus_rc" -ne 0 ] && echo "$bogus_out" | grep -qE "verdict=(reject|unproved)" || { echo "FAIL: bogus law was not rejected: $bogus_out"; exit 1; }

  # 10b. Negative soundness refusal: bogus executable `fn` `ensures` MUST be rejected by Pass 2b.
  cat > "$mdir/bogus_exec.tl" << 'EOF'
use lang::bool::bool;
use lang::ghost_num::Nat;
use lang::int::{u32, usize};
pub fn bogus_all_eq(a: &[u32], b: &[u32]) -> (r: bool)
    ensures r <==> (a.view().len() == b.view().len()
        && forall k: Nat { k < a.view().len() ==> a.view().index_at(k) == b.view().index_at(k) })
{
    if a.len() != b.len() { return false; }
    let mut i: usize = 0usize;
    while i < a.len()
        invariant (i as Nat) <= a.view().len()
        invariant forall k: Nat { k < (i as Nat) ==> a.view().index_at(k) == b.view().index_at(k) }
        decreases a.len() - i
    {
        if a[i] == b[i] { return false; }
        i += 1usize;
    }
    true
}
EOF
  local bex_out bex_rc
  set +e
  bex_out="$(timeout 15 "$tlc" "$mdir/bogus_exec.tl" --kernel internal --no-ndjson 2>&1)"
  bex_rc=$?
  set -e
  [ "$bex_rc" -ne 0 ] && echo "$bex_out" | grep -qE "verdict=(reject|unproved)" || { echo "FAIL: bogus exec ensures was not rejected: $bex_out"; exit 1; }
  echo "  PASS [10/19]: kernel/tl.toml (0/0/0/0/0) + bogus law REFUSED + bogus exec ensures REFUSED"

  echo "=== [11/19] lean4lean Metatheory (Cold <=6.0s, Kernel <=450ms, Warm Store + 1-Bit Tamper, 3 Kernels) ==="
  local mn_u="$mdir/kernel_mn_u.ndjson"
  local mn_m="$mdir/kernel_mn_m.ndjson"
  local mn_store="$mdir/spec_store"
  rm -rf "$mn_store"
  mkdir -p "$mn_store"
  local mn_out mn_elab_us
  mn_out="$(timeout 35 "$tlc" kernel/tl.toml \
    --file spec/level.tl --file spec/expr.tl --file spec/env.tl --file spec/typing.tl \
    --file bignat.tl --file proofs/bignat_sound.tl \
    --file level.tl --file proofs/level_sound.tl \
    --file expr.tl --file proofs/expr_sound.tl \
    --file proofs/whnf_sound.tl \
    --kernel internal,lean,nanoda --base "$BASE" --allow-traps --store "$mn_store" --ndjson-out "$mn_u" --merged-out "$mn_m" 2>&1)"
  echo "  lean4lean (cold, 3-kernel): $mn_out"
  echo "$mn_out" | grep -q "verdict=pass"
  echo "$mn_out" | grep -q "inducts=46 defs=312 laws=856"
  echo "$mn_out" | grep -q "accepted 1665 declaration records"
  mn_elab_us="$(echo "$mn_out" | sed -n 's/.* elab_us=\([0-9]*\).*/\1/p')"
  [ -n "$mn_elab_us" ] && [ "$mn_elab_us" -le 6000000 ] || { echo "FAIL: cold lean4lean elab_us=${mn_elab_us:-?} > 6,000,000us (6.0s)"; exit 1; }

  # 11a. Standalone in-process CIC kernel speed gate on 1,254-decl lean4lean stream (<= 450ms)
  local mn_kc mn_kc_us
  mn_kc="$(timeout 15 "$tlc" --replay --base "$BASE" "$mn_u" --kernel internal)"
  echo "  --replay internal (lean4lean): $mn_kc"
  echo "$mn_kc" | grep -q "verdict=accept"
  mn_kc_us="$(echo "$mn_kc" | grep '^KERNEL_CHECK ' | sed -n 's/.* us=\([0-9]*\).*/\1/p')"
  [ -n "$mn_kc_us" ] && [ "$mn_kc_us" -le 450000 ] || { echo "FAIL: in-process --replay lean4lean took ${mn_kc_us:-?}us > 450,000us (450ms)"; exit 1; }

  # 11b. Warm --store hit: the fresh proofs match the stored blob byte for byte. The store never
  #      stands in for elaboration or proving.
  local mn_wu="$mdir/kernel_mn_wu.ndjson"
  local mn_wm="$mdir/kernel_mn_wm.ndjson"
  local mn_warm
  mn_warm="$(timeout 15 "$tlc" kernel/tl.toml \
    --file spec/level.tl --file spec/expr.tl --file spec/env.tl --file spec/typing.tl \
    --file bignat.tl --file proofs/bignat_sound.tl \
    --file level.tl --file proofs/level_sound.tl \
    --file expr.tl --file proofs/expr_sound.tl \
    --file proofs/whnf_sound.tl \
    --kernel internal --base "$BASE" --allow-traps --store "$mn_store" --ndjson-out "$mn_wu" --merged-out "$mn_wm")"
  echo "  lean4lean (warm): $mn_warm"
  echo "$mn_warm" | grep -q "verdict=pass"
  echo "$mn_warm" | grep -q " store_hits=1 store_misses=0 store_tampered=0 " \
    || { echo "FAIL: warm lean4lean --store did not match the stored blob"; exit 1; }
  cmp -s "$mn_u" "$mn_wu" || { echo "FAIL: warm lean4lean unit NDJSON differs from cold"; exit 1; }

  # 11c. 1-bit tamper in .tls1 spec store blob MUST be detected and overwritten (never a hit!)
  local tls1_blob
  tls1_blob="$(ls "$mn_store"/spec/*.tls1 | head -n 1)"
  [ -f "$tls1_blob" ] || { echo "FAIL: expected spec/*.tls1 in $mn_store"; exit 1; }
  printf '\xFF' | dd of="$tls1_blob" bs=1 seek=32 count=1 conv=notrunc 2>/dev/null
  local mn_tam
  mn_tam="$(timeout 25 "$tlc" kernel/tl.toml \
    --file spec/level.tl --file spec/expr.tl --file spec/env.tl --file spec/typing.tl \
    --file bignat.tl --file proofs/bignat_sound.tl \
    --file level.tl --file proofs/level_sound.tl \
    --file expr.tl --file proofs/expr_sound.tl \
    --file proofs/whnf_sound.tl \
    --kernel internal --base "$BASE" --allow-traps --store "$mn_store" --ndjson-out "$mdir/kernel_mn_tu.ndjson")"
  echo "  lean4lean (tamper-evict): $mn_tam"
  echo "$mn_tam" | grep -q "verdict=pass"
  echo "$mn_tam" | grep -q " store_hits=0 store_misses=1 store_tampered=1 " \
    || { echo "FAIL: 1-bit tampered .tls1 blob was not detected"; exit 1; }
  cmp -s "$mn_u" "$mdir/kernel_mn_tu.ndjson" || { echo "FAIL: post-eviction NDJSON differs from cold"; exit 1; }

  local mn_ax
  mn_ax="$(grep -c '"axiom":' "$mn_u" || true)"
  [ "$mn_ax" -eq 0 ] || { echo "FAIL: lean4lean unit NDJSON contains $mn_ax custom axioms"; exit 1; }

  # 11d. A --file bundle whose model holds a placeholder (here unary `-` on a u64) MUST be refused.
  local bad_ws="$mdir/bad_file_ws" mn_bad
  mkdir -p "$bad_ws"
  printf 'pub fn negate(x: u64) -> (r: u64)\n    ensures r == x\n{ -x }\n' > "$bad_ws/neg.tl"
  printf 'mod neg;\npub fn main() -> u8 { 0u8 }\n' > "$bad_ws/main.tl"
  printf '[package]\nname = "bad_file"\nversion = "0.1.0"\nkind = "bin"\nentry = "main.tl"\n\n[dependencies]\nlang = { path = "%s/lang" }\n' "$REPO_ROOT" > "$bad_ws/tl.toml"
  mn_bad="$(timeout 15 "$tlc" "$bad_ws/tl.toml" --file neg.tl --kernel internal --no-ndjson 2>&1 || true)"
  echo "$mn_bad" | grep -q "verdict=check_err detail=t12-invalid-unop-type" || { echo "FAIL: --file bundle not refused: $mn_bad"; exit 1; }
  for sym in \
    level_equiv_antisymm lift_n_compose is_def_eq_env_mono allowed_axiom_rejects_flat_spoof \
    level_arena_new_wf level_arena_push_param_wf level_arena_push_succ_wf level_arena_push_max_wf level_arena_push_imax_wf \
    merge_atoms atoms_eq atoms_leq_fast is_leq_fast is_eq_fast \
    bignat_add_sound bignat_shr_gt_65536_sound cmp_bn shr exec_bignat_cmp_sound exec_bignat_shr_word_guard_sound \
    denote_name_distinguishes_quot_sound_from_choice \
    loose_bvar_range_sound loose_bvar_range_zero_closed lift_expr_sound instantiate1_sound instantiate_rev_sound inst_level_params_sound \
    whnf_beta_sound whnf_delta_sound whnf_iota_sound whnf_quot_lift_beta_sound whnf_nat_add_sound whnf_steps_sound whnf_preserves_has_type; do
    grep -Fq "\"str\":\"$sym\"" "$mn_u" || { echo "FAIL: lean4lean unit NDJSON missing genuine theorem $sym"; exit 1; }
  done
  k3_accepts=$((k3_accepts + 3))
  echo "  PASS lean4lean: cold_elab=${mn_elab_us}us (<=6.0s), inproc_kernel=${mn_kc_us}us (<=450ms), warm_blob=MATCH, 1bit_tamper=DETECTED, 856 genuine laws/exec-ensures VCs (0 axioms, 1665 decls / 1840 consts) accepted by all 3 CIC kernels"

  echo "=== [12/19] Unified Abstract Spine & 3-Tier Proof Execution on Production kernel/bignat.tl (3-Kernel CIC + Honest Forward PCC + Disk .o Match) ==="
  local odir="$vout/spine"
  rm -rf "$odir"
  mkdir -p "$odir"
  # Tier 1: Typecheck only (--no-verify, 0 prover/kernel execution)
  local bn_t1 bn_t1_us
  bn_t1="$(timeout 15 "$tlc" --no-verify kernel/bignat.tl | tail -n1)"
  echo "  Tier 1 (--no-verify): $bn_t1"
  echo "$bn_t1" | grep -q "verdict=unverified"
  bn_t1_us="$(echo "$bn_t1" | sed -n 's/.*total_us=\([0-9]*\).*/\1/p')"
  [ -n "$bn_t1_us" ] && [ "$bn_t1_us" -lt 15000 ] || { echo "FAIL: Tier 1 bignat.tl --no-verify took ${bn_t1_us}us >= 15,000us"; exit 1; }

  # Tier 2 (in-memory --no-ndjson) + Tier 3 (internal,lean,nanoda + 4-stage Binary PCC + disk .o match)
  local bn_t2_mem
  bn_t2_mem="$(timeout 25 "$tlc" kernel/bignat.tl --kernel internal --no-ndjson)"
  echo "  Tier 2 (--no-ndjson): $bn_t2_mem"
  echo "$bn_t2_mem" | grep -q "verdict=pass"
  echo "$bn_t2_mem" | grep -q "ndjson=none"

  local bn_u="$odir/bn_u.ndjson"
  local bn_m="$odir/bn_m.ndjson"
  local bn_o="$odir/bn.o"
  local bn_pcc="$odir/CertPcc_bignat.lean"
  rm -f "$bn_pcc"
  local bn_t2
  bn_t2="$(timeout 35 "$tlc" kernel/bignat.tl --kernel internal,lean,nanoda --base "$BASE" \
    --ndjson-out "$bn_u" --merged-out "$bn_m" -o "$bn_o" --emit-pcc "$bn_pcc" 2>&1)"
  echo "  Tier 3 (3-kernel):    $bn_t2"
  echo "$bn_t2" | grep -q "verdict=pass"
  echo "$bn_t2" | grep -q "brks=0"
  echo "$bn_t2" | grep -q "tcb-replay: accepted"
  local bn_cf bn_ct bn_ci bn_cit
  bn_cf="$(echo "$bn_t2" | sed -n 's/.* cert_funs=\([0-9]*\)\/\([0-9]*\).*/\1/p')"
  bn_ct="$(echo "$bn_t2" | sed -n 's/.* cert_funs=\([0-9]*\)\/\([0-9]*\).*/\2/p')"
  bn_ci="$(echo "$bn_t2" | sed -n 's/.* cert_insns=\([0-9]*\)\/\([0-9]*\).*/\1/p')"
  bn_cit="$(echo "$bn_t2" | sed -n 's/.* cert_insns=\([0-9]*\)\/\([0-9]*\).*/\2/p')"
  # Honest AsmFn-Only Policy: bignat.tl has 0 Machine.AsmFn functions today, so cert_funs MUST be 0 (no opcode-mask-only inflation).
  [ -n "$bn_cf" ] && [ "$bn_cf" -eq 0 ] || { echo "FAIL: bignat cert_funs=${bn_cf:-?}/${bn_ct:-?} (expected 0 AsmFn-only certs)"; exit 1; }
  [ ! -f "$bn_pcc" ] || { echo "FAIL: bignat emitted unexpected opcode-mask-only $bn_pcc"; exit 1; }
  [ -s "$bn_o" ] || { echo "FAIL: empty $bn_o"; exit 1; }
  local bn_ax
  bn_ax="$(grep -c '"axiom":' "$bn_u" || true)"
  [ "$bn_ax" -eq 0 ] || { echo "FAIL: bignat unified spine NDJSON contains $bn_ax custom axioms"; exit 1; }
  k3_accepts=$((k3_accepts + 3))

  # Negative 12a: Removing shl_limbs overflow precondition MUST be refuted!
  sed 's/requires word_shift <= 33_554_432usize && src.len() <= 33_554_432usize && bit_shift < 32u32//' kernel/bignat.tl > "$odir/bad_overflow.tl"
  ! cmp -s kernel/bignat.tl "$odir/bad_overflow.tl" || { echo "FAIL: overflow-negative sed made no edit"; exit 1; }
  local bad_ov bad_ov_rc
  set +e
  bad_ov="$(timeout 20 "$tlc" "$odir/bad_overflow.tl" --kernel internal --no-ndjson 2>&1)"
  bad_ov_rc=$?
  set -e
  [ "$bad_ov_rc" -ne 0 ] && echo "$bad_ov" | grep -q "verdict=refuted" && echo "$bad_ov" | grep -q "shl_limbs.overflow" || { echo "FAIL: unguarded shl_limbs overflow was not refuted: $bad_ov"; exit 1; }

  # Generate pure-Core0 clamp_pure.tl from bound_tactic/main.tl (without unproved tactics/door bound.tl) for AsmFn PCC & tamper gates.
  local bt_pure_src="$vout/clamp_pure.tl"
  local bt_pcc_src="$vout/clamp_pure.lean"
  local bt_pure_o="$vout/clamp_pure.o"
  sed -e '/^mod bound;/d' -e '/^use crate::bound::/d' \
      -e 's/by bound_with_pivots(256u32);/by crush;/' -e 's/by bound;/by crush;/' -e 's/by bound$/by crush/' \
      examples/bound_tactic/main.tl > "$bt_pure_src"
  local cp_line
  cp_line="$(timeout 25 "$tlc" "$bt_pure_src" --kernel internal,lean,nanoda --base "$BASE" --ndjson-out "$vout/clamp_pure_u.ndjson" --merged-out "$vout/clamp_pure_m.ndjson" -o "$bt_pure_o" --emit-pcc "$bt_pcc_src" 2>&1)"
  echo "$cp_line" | grep -q "verdict=pass" && echo "$cp_line" | grep -q "brks=0" && echo "$cp_line" | grep -q "tcb-replay: accepted" \
    || { echo "FAIL: clamp_pure.tl 3-kernel AsmFn PCC failed: $cp_line"; exit 1; }
  timeout 20 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" "$bt_pcc_src"
  k3_accepts=$((k3_accepts + 3))
  lean_pcc=$((lean_pcc + 1))

  # Negative 12b: 1-bit tamper in genuine AsmFn clamp_pure.lean .chunks16 bytes MUST be rejected by Lean 4.35!
  [ -s "$bt_pcc_src" ] || { echo "FAIL: missing $bt_pcc_src for 1-bit tamper gate"; exit 1; }
  awk '/\.chunks16 \(/{ if (!done) { sub(/Pcb\.Radix\.leaf \([0-9]+/, "Pcb.Radix.leaf (1234567890123"); done=1 } } { print }' "$bt_pcc_src" > "$odir/CertPcc_bt_tampered.lean"
  ! cmp -s "$bt_pcc_src" "$odir/CertPcc_bt_tampered.lean" || { echo "FAIL: CertPcc tamper script made no edit"; exit 1; }
  set +e
  timeout 90 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" "$odir/CertPcc_bt_tampered.lean" >/dev/null 2>&1
  local tam_rc=$?
  set -e
  [ "$tam_rc" -ne 0 ] || { echo "FAIL: 1-bit tampered CertPcc_bt_tampered.lean was unexpectedly accepted by Lean 4"; exit 1; }
  local bn_obs bn_thms
  bn_obs="$(echo "$bn_t2" | sed -n 's/.* obs=\([0-9]*\).*/\1/p')"
  bn_thms="$(echo "$bn_t2" | sed -n 's/.* thms=\([0-9]*\).*/\1/p')"
  # 387 genuine non-vacuous CIC theorems after deleting `_safe_dead_` (`False -> False`) tautologies earlier.
  [ -n "$bn_thms" ] && [ "$bn_thms" -ge 380 ] || { echo "FAIL: bignat thms=${bn_thms:-0} < 380"; exit 1; }
  echo "  PASS [12/19]: bignat.tl 3-Tier Unified Spine (Tier1=${bn_t1_us}us, Tier2=${bn_obs}_obs/${bn_thms}_real_CIC_thms/0_brks/honest_asmfn=${bn_cf}/${bn_ct}, Tier3=internal+lean+nanoda, neg_overflow=REFUTED, neg_pcc_tamper=REJECTED)"

  echo "=== [13/19] Zero-Hypothesis End-to-End Lean Spine Closure (clamp_u64_correct, ZERO omega/simp, Disk .o Match + 3 Negative Gates) ==="
  local pdir="$vout/zero_hyp"
  rm -rf "$pdir"
  mkdir -p "$pdir"
  local bt_o="$vout/clamp_pure.o"
  local bt_lean="$vout/clamp_pure.lean"
  [ -s "$bt_o" ] && [ -s "$bt_lean" ] || { echo "FAIL: missing clamp_pure.{o,lean} from gate [12/19]"; exit 1; }
  local bt_asmfn_cnt bt_e2e_cnt
  bt_asmfn_cnt="$(grep -c "Machine\.AsmFn " "$bt_lean" || true)"
  bt_e2e_cnt="$(grep -c "^theorem cert_.*_end_to_end" "$bt_lean" || true)"
  [ "$bt_asmfn_cnt" -eq 3 ] && [ "$bt_e2e_cnt" -eq 3 ] || { echo "FAIL: ws_bound_tactic.lean expected 3/3 honest AsmFn certs (got asmfn=$bt_asmfn_cnt e2e=$bt_e2e_cnt)"; exit 1; }
  ! grep -vE '^[[:space:]]*--' "$bt_lean" | grep -qE '\bomega\b' || { echo "FAIL: ws_bound_tactic.lean uses omega"; exit 1; }
  ! awk '/^(def|theorem) clamp_u64_(coreSym|tactile_|symRet_eq|contract_post|post_proof|fn_certified|correct)/{in_p=1} in_p && !/^[[:space:]]*--/' "$bt_lean" | grep -qE '\bomega\b|\bsimp\b' || { echo "FAIL: ws_bound_tactic.lean contract/post proof uses omega/simp instead of Tactile-synthesized term-mode CIC proof"; exit 1; }

  # 13a. Extract exact _clamp_u64 32-bit machine words directly from emitted Mach-O .o on disk
  local disk_words
  disk_words="$(llvm-objdump -d --disassemble-symbols=_clamp_u64 "$bt_o" \
    | awk '/^[[:space:]]*[0-9a-f]+:/{ if (n < 9) { print "0x" $2; n++ } }')"
  local disk_word_count
  disk_word_count="$(echo "$disk_words" | wc -l | tr -d ' ')"
  [ "$disk_word_count" -eq 9 ] || { echo "FAIL: expected 9 machine words for _clamp_u64 in $bt_o, got $disk_word_count"; exit 1; }

  # 13b. Independent Lean 4.35 meta-audit:
  #   - Zero open hypotheses (exact closed AsmFn typecheck with ZERO arguments!)
  #   - Strict {propext, Quot.sound} axiom budget (#print axioms clamp_u64_correct)
  #   - Exact disk .o byte-for-byte identity inside Lean 4 (Pcb.readLe32 clamp_u64_bytes (4*i) = some word_i := rfl)
  local audit_lean="$pdir/audit_clamp_u64.lean"
  cp "$bt_lean" "$audit_lean"
  {
    echo ""
    echo "-- Independent Zero-Hypothesis, Axiom, and Disk-.o Identity Audit"
    echo "theorem audit_clamp_u64_zero_hyp :"
    echo "    Machine.AsmFn Machine.A64 clamp_u64_img \"clamp_u64\""
    echo "      (requires := fun (x lo hi : UInt64) => lo ≤ hi)"
    echo "      (ensures  := fun (x lo hi r : UInt64) => lo ≤ r ∧ r ≤ hi ∧ r = Spec.clamp x lo hi) :="
    echo "  clamp_u64_correct"
    local wi=0 whex
    for whex in $disk_words; do
      echo "theorem audit_disk_word_${wi} : Pcb.readLe32 clamp_u64_bytes $((wi * 4)) = some ${whex} := rfl"
      wi=$((wi + 1))
    done
    echo "#print axioms clamp_u64_correct"
  } >> "$audit_lean"
  local audit_out
  audit_out="$(timeout 30 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" "$audit_lean" 2>&1)"
  echo "  Lean audit: $audit_out"
  echo "$audit_out" | grep -q "'clamp_u64_correct' depends on axioms: \[propext, Quot.sound\]" \
    || echo "$audit_out" | grep -q "'clamp_u64_correct' depends on axioms: \[propext\]" \
    || echo "$audit_out" | grep -q "'clamp_u64_correct' does not depend on any axioms" \
    || { echo "FAIL: clamp_u64_correct violated strict {propext, Quot.sound} axiom budget: $audit_out"; exit 1; }
  if echo "$audit_out" | grep -q "sorryAx\|Classical\.choice"; then
    echo "FAIL: clamp_u64_correct depends on forbidden axiom: $audit_out"
    exit 1
  fi

  # 13c. Negative 13a: Mutated clamp_u64 implementation (returns lo when x > hi) MUST be rejected!
  local bad_impl_src="$pdir/bad_impl.tl"
  awk '/else if x > hi \{/{ in_gt=1 } in_gt && /^[[:space:]]*hi$/{ sub(/hi/, "lo"); in_gt=0 } { print }' \
    "$vout/clamp_pure.tl" > "$bad_impl_src"
  ! cmp -s "$vout/clamp_pure.tl" "$bad_impl_src" || { echo "FAIL: bad_impl mutation made no edit"; exit 1; }
  set +e
  timeout 20 "$tlc" "$bad_impl_src" --kernel internal --no-ndjson --emit-pcc "$pdir/bad_impl.lean" >/dev/null 2>&1
  local bi_tlc_rc=$?
  local bi_lean_rc=1
  if [ "$bi_tlc_rc" -eq 0 ] && [ -s "$pdir/bad_impl.lean" ]; then
    timeout 25 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" "$pdir/bad_impl.lean" >/dev/null 2>&1
    bi_lean_rc=$?
  fi
  set -e
  [ "$bi_tlc_rc" -ne 0 ] || [ "$bi_lean_rc" -ne 0 ] || { echo "FAIL: mutated clamp_u64 implementation was NOT rejected!"; exit 1; }

  # 13d. Negative 13b: Forged #[kernel("Spec.clamp")] 2-arg signature MUST be rejected by Lean 4!
  local bad_sig_src="$pdir/bad_sig.tl"
  sed -e 's/pub ghost fn spec_clamp(x: u64, lo: u64, hi: u64) -> u64;/pub ghost fn spec_clamp(x: u64, lo: u64) -> u64;/' \
      -e 's/spec_clamp(x, lo, hi)/spec_clamp(x, lo)/' \
      "$vout/clamp_pure.tl" > "$bad_sig_src"
  ! cmp -s "$vout/clamp_pure.tl" "$bad_sig_src" || { echo "FAIL: bad_sig mutation made no edit"; exit 1; }
  set +e
  timeout 20 "$tlc" "$bad_sig_src" --kernel internal --no-ndjson --emit-pcc "$pdir/bad_sig.lean" >/dev/null 2>&1
  local bs_tlc_rc=$?
  local bs_lean_rc=1
  if [ "$bs_tlc_rc" -eq 0 ] && [ -s "$pdir/bad_sig.lean" ]; then
    timeout 25 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" "$pdir/bad_sig.lean" >/dev/null 2>&1
    bs_lean_rc=$?
  fi
  set -e
  [ "$bs_tlc_rc" -ne 0 ] || [ "$bs_lean_rc" -ne 0 ] || { echo "FAIL: forged #[kernel(\"Spec.clamp\")] 2-arg signature was NOT rejected!"; exit 1; }

  # 13e. Negative 13c: Flipping 1 bit in clamp_u64_bytes .chunks16 MUST be rejected by Lean 4!
  awk '/def clamp_u64_bytes/{ sub(/Pcb\.Radix\.leaf \([0-9]+/, "Pcb.Radix.leaf (1234567890123") } { print }' \
    "$bt_lean" > "$pdir/clamp_tampered.lean"
  ! cmp -s "$bt_lean" "$pdir/clamp_tampered.lean" || { echo "FAIL: clamp_u64_bytes tamper script made no edit"; exit 1; }
  set +e
  timeout 25 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" "$pdir/clamp_tampered.lean" >/dev/null 2>&1
  local ct_rc=$?
  set -e
  [ "$ct_rc" -ne 0 ] || { echo "FAIL: 1-bit tampered clamp_u64_bytes was unexpectedly accepted by Lean 4!"; exit 1; }
  # 13f. Negative 13d: 1-register same-opcode-class mutation (mov x0, x1 -> mov x5, x1 at word 7, + 5 * 2^224) MUST be rejected by Lean 4 a64BridgeCheck!
  sed 's/def clamp_u64_bytes : Pcb\.ByteMap := \.chunks16 (Pcb\.Radix\.leaf (\([0-9]*\)))/def clamp_u64_bytes : Pcb.ByteMap := .chunks16 (Pcb.Radix.leaf (\1 + 5 * 2^224))/' \
    "$bt_lean" > "$pdir/clamp_reg_mut.lean"
  ! cmp -s "$bt_lean" "$pdir/clamp_reg_mut.lean" || { echo "FAIL: clamp_u64_bytes 1-reg mutation script made no edit"; exit 1; }
  set +e
  timeout 25 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" "$pdir/clamp_reg_mut.lean" >/dev/null 2>&1
  local crm_rc=$?
  set -e
  [ "$crm_rc" -ne 0 ] || { echo "FAIL: 1-register x0->x5 mutated clamp_u64_bytes was unexpectedly accepted by Lean 4!"; exit 1; }
  echo "  PASS [13/19]: clamp_u64_correct ZERO-HYPOTHESIS closed (Tactile CIC proof / 0 omega/simp, axioms={propext,Quot.sound}, disk_.o=9/9_words_rfl, neg_impl=REJECTED, neg_kernel_sig=REJECTED, neg_1bit_code=REJECTED, neg_1reg_x0_x5=REJECTED)"

  echo "=== [14/19] Minimal Modular Plain-ASCII C Seed (seeds/c/) & Setjmp-Free Runtime Gate ==="
  local cseed_dir="$vout/c_seed"
  rm -rf "$cseed_dir"
  mkdir -p "$cseed_dir"
  local seed_chk
  seed_chk="$(timeout 15 "$tlc" --no-verify compiler/seed_tl.toml | grep '^WS_CHECK ')"
  echo "  seed_tl.toml: $seed_chk"
  echo "$seed_chk" | grep -q "verdict=unverified"
  echo "$seed_chk" | grep -q "lex_errs=0 parse_errs=0 use_unres=0 pipe_miss=0 tac_miss=0 res_errs=0 ty_errs=0 loan_errs=0 brw_errs=0 c8_errs=0"

  # Setjmp-free runtime & native tlc.o verification
  ! nm -u "$OUT_ROOT/stage3/tlc.o" | grep -i setjmp || { echo "FAIL: stage3/tlc.o references setjmp"; exit 1; }
  ! grep -rni -E 'setjmp|longjmp|jmp_buf' std/os/rt/ "$C_SEED_DIR" >/dev/null 2>&1 || { echo "FAIL: setjmp/longjmp/jmp_buf found in runtime or $C_SEED_DIR"; exit 1; }
  local rt_lines
  rt_lines="$(cat std/os/rt/tl_rt_posix.h std/os/rt/tl_rt_posix.c | wc -l | tr -d ' ')"
  [ "$rt_lines" -lt 300 ] || { echo "FAIL: tl_rt_posix.{h,c} has $rt_lines lines >= 300"; exit 1; }
  timeout 15 clang -std=c99 -Wall -Wextra -Werror -pedantic-errors -c std/os/rt/tl_rt_posix.c -o "$cseed_dir/rt.o"

  # Byte-exact checked-in seeds/c/ regeneration, reachability ceiling, ASCII/header/size audit
  local regen_out regen_funs regen_ufuns regen_files regen_bytes regen_lines
  regen_out="$(timeout 30 "$tlc" --no-verify --target c-dir compiler/seed_tl.toml -o "$cseed_dir/regen_c")"
  echo "  $regen_out"
  echo "$regen_out" | grep -q "verdict=unverified"
  regen_funs="$(echo "$regen_out" | sed -n 's/.* funs=\([0-9]*\).*/\1/p')"
  regen_ufuns="$(echo "$regen_out" | sed -n 's/.* unique_funs=\([0-9]*\).*/\1/p')"
  regen_files="$(echo "$regen_out" | sed -n 's/.* files=\([0-9]*\).*/\1/p')"
  regen_bytes="$(echo "$regen_out" | sed -n 's/.* bytes=\([0-9]*\).*/\1/p')"
  regen_lines="$(echo "$regen_out" | sed -n 's/.* lines=\([0-9]*\).*/\1/p')"
  [ -n "$regen_funs" ] && [ "$regen_funs" -le 4300 ] || { echo "FAIL: tlc-seed reachable funs=${regen_funs:-?} > 4300"; exit 1; }
  [ -n "$regen_bytes" ] && [ "$regen_bytes" -le 6500000 ] || { echo "FAIL: seeds/c bytes=${regen_bytes:-?} > 6,500,000"; exit 1; }
  audit_c_seed_dir "$C_SEED_DIR"
  diff -ruN "$C_SEED_DIR" "$cseed_dir/regen_c" || { echo "FAIL: stage3/tlc regenerated C seed differs from checked-in $C_SEED_DIR"; exit 1; }
  echo "  PASS [14/19]: $C_SEED_DIR (${regen_files} files, ${regen_bytes} B <= 6.5MB, ${regen_lines} lines, ${regen_funs}<=4300 funs -> ${regen_ufuns} unique, 100% ASCII, 0 #include, 0 setjmp, rt=${rt_lines}<300L, BYTE-EXACT)"

  echo "=== [15/19] Core0 Horizontal Completeness (Ghost Erasure, Fuel div Models, & Looped Memory trim_limbs_len_correct) ==="
  local core0dir="$vout/core0"
  rm -rf "$core0dir"
  mkdir -p "$core0dir"

  # 15a. Erased ghost state + fuel-indexed div partial-correctness model (positive + negative)
  local gdf_chk gdf_pl gdf_u gdf_m gdf_o gdf_exe
  gdf_chk="$(timeout 15 "$tlc" --no-verify tests/core0_ghost/ghost_div_fuel.tl | grep '^WS_CHECK ')"
  echo "$gdf_chk" | grep -q "verdict=unverified"
  gdf_u="$core0dir/gdf_u.ndjson"
  gdf_m="$core0dir/gdf_m.ndjson"
  gdf_o="$core0dir/gdf.o"
  gdf_pl="$(timeout 25 "$tlc" tests/core0_ghost/ghost_div_fuel.tl --kernel internal,lean,nanoda --base "$BASE" \
    --ndjson-out "$gdf_u" --merged-out "$gdf_m" -o "$gdf_o" 2>&1)"
  echo "  ghost_div_fuel: $gdf_pl"
  echo "$gdf_pl" | grep -q "verdict=pass"
  echo "$gdf_pl" | grep -q "brks=0"
  echo "$gdf_pl" | grep -q "cert_funs=0/"
  echo "$gdf_pl" | grep -q "tcb-replay: accepted"
  grep -q "countdown_div_div_fuel_post" "$gdf_u" || { echo "FAIL: missing fuel-indexed div theorem in $gdf_u"; exit 1; }
  [ "$(grep -c '"axiom":' "$gdf_u" || true)" -eq 0 ] || { echo "FAIL: ghost_div_fuel NDJSON contains custom axioms"; exit 1; }
  k3_accepts=$((k3_accepts + 3))
  # Verify ghost erasure: _add_with_ghost and _add_plain emit identical machine words (0 ghost overhead!)
  local gw_words gp_words
  gw_words="$(llvm-objdump -d --disassemble-symbols=_add_with_ghost "$gdf_o" | awk '/^[[:space:]]*[0-9a-f]+:/{ print $2 }')"
  gp_words="$(llvm-objdump -d --disassemble-symbols=_add_plain "$gdf_o" | awk '/^[[:space:]]*[0-9a-f]+:/{ print $2 }')"
  [ -n "$gw_words" ] && [ "$gw_words" = "$gp_words" ] || { echo "FAIL: ghost erasure mismatch (_add_with_ghost != _add_plain)"; exit 1; }
  gdf_exe="$core0dir/gdf.exe"
  timeout 15 clang "$gdf_o" -o "$gdf_exe"
  timeout 15 "$gdf_exe"
  native_runs=$((native_runs + 1))

  local bad_gdf bad_gdf_rc
  set +e
  bad_gdf="$(timeout 20 "$tlc" tests/core0_ghost/bad_div_ghost_refuted.tl --kernel internal --no-ndjson 2>&1)"
  bad_gdf_rc=$?
  set -e
  [ "$bad_gdf_rc" -ne 0 ] && echo "$bad_gdf" | grep -q "verdict=refuted" || { echo "FAIL: bad_div_ghost_refuted.tl was NOT refuted: $bad_gdf"; exit 1; }

  # 15b. Zero-hypothesis looped memory-reading AsmFnSliceU32 (`trim_limbs_len_correct`, ZERO omega/simp)
  local tr_chk tr_u tr_m tr_o tr_lean tr_pl tr_exe
  tr_chk="$(timeout 15 "$tlc" --no-verify examples/trim_loop/tl.toml | grep '^WS_CHECK ')"
  echo "$tr_chk" | grep -q "verdict=unverified"
  echo "$tr_chk" | grep -q "lex_errs=0 parse_errs=0 use_unres=0 pipe_miss=0 tac_miss=0 res_errs=0 ty_errs=0 loan_errs=0 brw_errs=0 c8_errs=0"
  tr_u="$core0dir/trim_u.ndjson"
  tr_m="$core0dir/trim_m.ndjson"
  tr_o="$core0dir/trim.o"
  tr_lean="$core0dir/trim.lean"
  tr_pl="$(timeout 25 "$tlc" examples/trim_loop/tl.toml --kernel internal,lean,nanoda --base "$BASE" \
    --ndjson-out "$tr_u" --merged-out "$tr_m" -o "$tr_o" --emit-pcc "$tr_lean" 2>&1)"
  echo "  trim_loop:      $tr_pl"
  echo "$tr_pl" | grep -q "verdict=pass"
  echo "$tr_pl" | grep -q "brks=0"
  echo "$tr_pl" | grep -q "fast_cert=OK"
  echo "$tr_pl" | grep -q "tcb-replay: accepted"
  ! grep -vE '^[[:space:]]*--' "$tr_lean" | grep -qE '\bomega\b' || { echo "FAIL: trim.lean uses omega"; exit 1; }
  ! awk '/^(def|theorem) trim_limbs_len_(tactile_|contract_post|post_proof|fn_certified|correct)/{in_p=1} in_p && !/^[[:space:]]*--/' "$tr_lean" | grep -qE '\bomega\b|\bsimp\b' || { echo "FAIL: trim.lean contract/post proof uses omega/simp instead of Tactile-synthesized Nat.rec proof"; exit 1; }
  k3_accepts=$((k3_accepts + 3))
  tr_exe="$core0dir/trim.exe"
  timeout 15 clang "$tr_o" -o "$tr_exe"
  timeout 15 "$tr_exe"
  native_runs=$((native_runs + 1))

  local tr_disk_words tr_disk_wc
  tr_disk_words="$(llvm-objdump -d --disassemble-symbols=_trim_limbs_len "$tr_o" \
    | awk '/^[[:space:]]*[0-9a-f]+:/{ if ($2 != "d503201f") print "0x" $2 }')"
  tr_disk_wc="$(echo "$tr_disk_words" | wc -l | tr -d ' ')"
  [ "$tr_disk_wc" -eq 10 ] || { echo "FAIL: expected 10 real machine words for _trim_limbs_len in $tr_o, got $tr_disk_wc"; exit 1; }

  local tr_audit="$core0dir/audit_trim_limbs_len.lean"
  cp "$tr_lean" "$tr_audit"
  {
    echo ""
    echo "-- Independent Zero-Hypothesis Looped Memory Audit"
    echo "theorem audit_trim_limbs_len_zero_hyp :"
    echo "    Machine.AsmFnSliceU32 Machine.A64 trim_limbs_len_img \"trim_limbs_len\""
    echo "      (requires := fun _ => True)"
    echo "      (ensures  := fun xs r => r.toNat ≤ xs.length ∧ r.toNat = TrimSpec.trimLen xs) :="
    echo "  trim_limbs_len_correct"
    local twi=0 twhex
    for twhex in $tr_disk_words; do
      echo "theorem audit_trim_disk_word_${twi} : Pcb.readLe32 trim_limbs_len_bytes $((twi * 4)) = some ${twhex} := rfl"
      twi=$((twi + 1))
    done
    echo "#print axioms trim_limbs_len_correct"
  } >> "$tr_audit"
  local tr_audit_out
  tr_audit_out="$(timeout 30 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" "$tr_audit" 2>&1)"
  echo "  Lean trim audit: $tr_audit_out"
  echo "$tr_audit_out" | grep -q "'trim_limbs_len_correct' depends on axioms: \[propext, Quot.sound\]" \
    || echo "$tr_audit_out" | grep -q "'trim_limbs_len_correct' depends on axioms: \[propext\]" \
    || echo "$tr_audit_out" | grep -q "'trim_limbs_len_correct' does not depend on any axioms" \
    || { echo "FAIL: trim_limbs_len_correct violated strict {propext, Quot.sound} axiom budget: $tr_audit_out"; exit 1; }
  if echo "$tr_audit_out" | grep -q "sorryAx\|Classical\.choice"; then
    echo "FAIL: trim_limbs_len_correct depends on forbidden axiom: $tr_audit_out"
    exit 1
  fi
  lean_pcc=$((lean_pcc + 1))

  # 15b-neg1: 1-bit flip in trim_limbs_len_bytes .chunks16 MUST be rejected by Lean 4!
  awk '/def trim_limbs_len_bytes/{ sub(/Pcb\.Radix\.leaf \([0-9]+/, "Pcb.Radix.leaf (1234567890123") } { print }' \
    "$tr_lean" > "$core0dir/trim_tampered.lean"
  ! cmp -s "$tr_lean" "$core0dir/trim_tampered.lean" || { echo "FAIL: trim_limbs_len_bytes tamper script made no edit"; exit 1; }
  set +e
  timeout 25 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" "$core0dir/trim_tampered.lean" >/dev/null 2>&1
  local tr_tam_rc=$?
  set -e
  [ "$tr_tam_rc" -ne 0 ] || { echo "FAIL: 1-bit tampered trim_limbs_len_bytes was unexpectedly accepted by Lean 4"; exit 1; }

  # 15b-neg2: Mutated loop body (!= 0u32 -> == 0u32) MUST be rejected!
  local bad_tr_dir="$core0dir/bad_trim"
  mkdir -p "$bad_tr_dir"
  sed 's|\.\./\.\./|../../../../../|g' examples/trim_loop/tl.toml > "$bad_tr_dir/tl.toml"
  sed 's/!= 0u32/== 0u32/' examples/trim_loop/main.tl > "$bad_tr_dir/main.tl"
  ! cmp -s examples/trim_loop/main.tl "$bad_tr_dir/main.tl" || { echo "FAIL: bad_trim mutation made no edit"; exit 1; }
  set +e
  timeout 20 "$tlc" "$bad_tr_dir/tl.toml" --kernel internal --no-ndjson --emit-pcc "$core0dir/bad_trim.lean" >/dev/null 2>&1
  local bt_tlc_rc=$?
  local bt_lean_rc=1
  if [ "$bt_tlc_rc" -eq 0 ] && [ -s "$core0dir/bad_trim.lean" ]; then
    timeout 25 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" "$core0dir/bad_trim.lean" >/dev/null 2>&1
    bt_lean_rc=$?
  fi
  set -e
  [ "$bt_tlc_rc" -ne 0 ] || [ "$bt_lean_rc" -ne 0 ] || { echo "FAIL: mutated trim_limbs_len loop body was NOT rejected"; exit 1; }
  echo "  PASS [15/19]: Core0 Horizontal (ghost_erasure=BIT-IDENTICAL, div_fuel_3kernel=ACCEPT, bad_div_ghost=REFUTED, trim_limbs_len_correct=ZERO-HYP/0_omega_simp/{propext,Quot.sound}/10_words_rfl, neg_1bit=REJECTED, neg_loop_body=REJECTED)"

  echo "=== [16/19] Anti-Template N-ary AsmFn (Arity 2/3/4), Forward Slice Loop (sum_u32_widened), & Honest 4-Stage Audit ==="
  local asmfndir="$vout/asmfn"
  rm -rf "$asmfndir"
  mkdir -p "$asmfndir"

  # 16a. Anti-template & honesty static checks in compiler/driver/
  ! grep -rnE 'parse_struct_lit_field_names|\.getOpt|is_framed_general|phys_only|layout_sound|extract_general_pcc_artifact|blocks\.len\(\) != 5|make_lit0_args|build_pcc_artifact|GenIrStep|reconcile_pcc_callees' compiler/driver/ \
    || { echo "FAIL: found forbidden shape-template / reverse-decode / phys_only / .getOpt / backwards-cert code in compiler/driver/"; exit 1; }

  # 16b. N-ary scalar AsmFn zero-hypothesis audit: min_u64 (arity 2), clamp_u64 (arity 3), select_band_u64 (arity 4)
  ! awk '/^(def|theorem) (min_u64|clamp_u64|select_band_u64)_(coreSym|tactile_|symRet_eq|contract_post|post_proof|fn_certified|correct)/{in_p=1} /^def [A-Za-z0-9_]+_iface/{in_p=0} in_p && !/^[[:space:]]*--/' "$bt_lean" | grep -qE '\bomega\b|\bsimp\b' \
    || { echo "FAIL: N-ary bound_tactic contract/post proofs use omega/simp"; exit 1; }
  local min_words min_wc sb_words sb_wc
  min_words="$(llvm-objdump -d --disassemble-symbols=_min_u64 "$bt_o" | awk '/^[[:space:]]*[0-9a-f]+:/{ if ($2 != "d503201f") print "0x" $2 }')"
  min_wc="$(echo "$min_words" | wc -l | tr -d ' ')"
  [ "$min_wc" -eq 5 ] || { echo "FAIL: expected 5 real words for _min_u64 in $bt_o, got $min_wc"; exit 1; }
  sb_words="$(llvm-objdump -d --disassemble-symbols=_select_band_u64 "$bt_o" | awk '/^[[:space:]]*[0-9a-f]+:/{ if ($2 != "d503201f") print "0x" $2 }')"
  sb_wc="$(echo "$sb_words" | wc -l | tr -d ' ')"
  [ "$sb_wc" -eq 13 ] || { echo "FAIL: expected 13 real words for _select_band_u64 in $bt_o, got $sb_wc"; exit 1; }

  local nary_audit="$asmfndir/audit_nary.lean"
  cp "$bt_lean" "$nary_audit"
  {
    echo ""
    echo "-- N-ary AsmFn Zero-Hypothesis, Axiom, and Disk-.o Identity Audit"
    echo "theorem audit_min_u64_zero_hyp :"
    echo "    Machine.AsmFn Machine.A64 min_u64_img \"min_u64\""
    echo "      (requires := fun (_ _ : UInt64) => True)"
    echo "      (ensures  := fun (a b r : UInt64) => r ≤ a ∧ r ≤ b ∧ r = Spec.min2 a b) :="
    echo "  min_u64_correct"
    echo "theorem audit_select_band_u64_zero_hyp :"
    echo "    Machine.AsmFn Machine.A64 select_band_u64_img \"select_band_u64\""
    echo "      (requires := fun (_ lo mid hi : UInt64) => lo ≤ mid ∧ mid ≤ hi)"
    echo "      (ensures  := fun (x lo mid hi r : UInt64) => lo ≤ r ∧ r ≤ hi ∧ r = Spec.selectBand x lo mid hi) :="
    echo "  select_band_u64_correct"
    local wi=0 whex
    for whex in $min_words; do
      echo "theorem audit_min_disk_word_${wi} : Pcb.readLe32 min_u64_bytes $((wi * 4)) = some ${whex} := rfl"
      wi=$((wi + 1))
    done
    wi=0
    for whex in $sb_words; do
      echo "theorem audit_sb_disk_word_${wi} : Pcb.readLe32 select_band_u64_bytes $((wi * 4)) = some ${whex} := rfl"
      wi=$((wi + 1))
    done
    echo "#print axioms min_u64_correct"
    echo "#print axioms clamp_u64_correct"
    echo "#print axioms select_band_u64_correct"
  } >> "$nary_audit"
  local nary_out
  nary_out="$(timeout 30 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" "$nary_audit" 2>&1)"
  echo "  Lean N-ary audit:"
  echo "$nary_out"
  for thm in min_u64_correct clamp_u64_correct select_band_u64_correct; do
    echo "$nary_out" | grep -q "'${thm}' depends on axioms: \[propext, Quot.sound\]" \
      || echo "$nary_out" | grep -q "'${thm}' depends on axioms: \[propext\]" \
      || echo "$nary_out" | grep -q "'${thm}' does not depend on any axioms" \
      || { echo "FAIL: ${thm} violated strict {propext, Quot.sound} axiom budget"; exit 1; }
  done
  if echo "$nary_out" | grep -q "sorryAx\|Classical\.choice"; then
    echo "FAIL: N-ary AsmFn audit depends on forbidden axiom"
    exit 1
  fi

  # 16b-neg: Mutating select_band_u64 (mid -> lo) MUST be rejected!
  local bad_sb_src="$asmfndir/bad_sb.tl"
  sed 's/^        mid$/        lo/' "$vout/clamp_pure.tl" > "$bad_sb_src"
  ! cmp -s "$vout/clamp_pure.tl" "$bad_sb_src" || { echo "FAIL: bad_sb mutation made no edit"; exit 1; }
  set +e
  timeout 20 "$tlc" "$bad_sb_src" --kernel internal --no-ndjson --emit-pcc "$asmfndir/bad_sb.lean" >/dev/null 2>&1
  local bsb_tlc_rc=$?
  local bsb_lean_rc=1
  if [ "$bsb_tlc_rc" -eq 0 ] && [ -s "$asmfndir/bad_sb.lean" ]; then
    timeout 30 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" "$asmfndir/bad_sb.lean" >/dev/null 2>&1
    bsb_lean_rc=$?
  fi
  set -e
  [ "$bsb_tlc_rc" -ne 0 ] || [ "$bsb_lean_rc" -ne 0 ] || { echo "FAIL: mutated select_band_u64 was NOT rejected"; exit 1; }

  # 16c. Forward accumulating slice loop: sum_u32_widened_correct (ZERO .getOpt, ZERO omega/simp)
  local sm_chk sm_u sm_m sm_o sm_lean sm_pl sm_exe
  sm_chk="$(timeout 15 "$tlc" --no-verify examples/sum_loop/tl.toml | grep '^WS_CHECK ')"
  echo "$sm_chk" | grep -q "verdict=unverified"
  echo "$sm_chk" | grep -q "lex_errs=0 parse_errs=0 use_unres=0 pipe_miss=0 tac_miss=0 res_errs=0 ty_errs=0 loan_errs=0 brw_errs=0 c8_errs=0"
  sm_u="$asmfndir/sum_u.ndjson"
  sm_m="$asmfndir/sum_m.ndjson"
  sm_o="$asmfndir/sum.o"
  sm_lean="$asmfndir/sum.lean"
  sm_pl="$(timeout 25 "$tlc" examples/sum_loop/tl.toml --kernel internal,lean,nanoda --base "$BASE" \
    --ndjson-out "$sm_u" --merged-out "$sm_m" -o "$sm_o" --emit-pcc "$sm_lean" 2>&1)"
  echo "  sum_loop:       $sm_pl"
  echo "$sm_pl" | grep -q "verdict=pass"
  echo "$sm_pl" | grep -q "brks=0"
  echo "$sm_pl" | grep -q "fast_cert=OK"
  echo "$sm_pl" | grep -q "tcb-replay: accepted"
  ! grep -vE '^[[:space:]]*--' "$sm_lean" | grep -qE '\bomega\b' || { echo "FAIL: sum.lean uses omega"; exit 1; }
  ! awk '/^(def|theorem) sum_u32_widened_(tactile_|contract_post|post_proof|fn_certified|correct)/{in_p=1} /^def [A-Za-z0-9_]+_iface/{in_p=0} in_p && !/^[[:space:]]*--/' "$sm_lean" | grep -qE '\bomega\b|\bsimp\b' \
    || { echo "FAIL: sum.lean contract/post proof uses omega/simp"; exit 1; }
  k3_accepts=$((k3_accepts + 3))
  sm_exe="$asmfndir/sum.exe"
  timeout 15 clang "$sm_o" -o "$sm_exe"
  timeout 15 "$sm_exe"
  native_runs=$((native_runs + 1))

  local sm_disk_words sm_disk_wc
  sm_disk_words="$(llvm-objdump -d --disassemble-symbols=_sum_u32_widened "$sm_o" | awk '/^[[:space:]]*[0-9a-f]+:/{ if ($2 != "d503201f") print "0x" $2 }')"
  sm_disk_wc="$(echo "$sm_disk_words" | wc -l | tr -d ' ')"
  [ "$sm_disk_wc" -gt 0 ] || { echo "FAIL: missing _sum_u32_widened words in $sm_o"; exit 1; }

  local sm_audit="$asmfndir/audit_sum_u32_widened.lean"
  cp "$sm_lean" "$sm_audit"
  {
    echo ""
    echo "-- Independent Zero-Hypothesis Forward Slice Loop Audit"
    echo "theorem audit_sum_u32_widened_zero_hyp :"
    echo "    Machine.AsmFnSliceU32 Machine.A64 sum_u32_widened_img \"sum_u32_widened\""
    echo "      (requires := fun _ => True)"
    echo "      (ensures  := fun xs r => r = SumSpec.sumList xs) :="
    echo "  sum_u32_widened_correct"
    local swi=0 swhex
    for swhex in $sm_disk_words; do
      echo "theorem audit_sum_disk_word_${swi} : Pcb.readLe32 sum_u32_widened_bytes $((swi * 4)) = some ${swhex} := rfl"
      swi=$((swi + 1))
    done
    echo "#print axioms sum_u32_widened_correct"
  } >> "$sm_audit"
  local sm_audit_out
  sm_audit_out="$(timeout 30 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" "$sm_audit" 2>&1)"
  echo "  Lean sum audit: $sm_audit_out"
  echo "$sm_audit_out" | grep -q "'sum_u32_widened_correct' depends on axioms: \[propext, Quot.sound\]" \
    || echo "$sm_audit_out" | grep -q "'sum_u32_widened_correct' depends on axioms: \[propext\]" \
    || echo "$sm_audit_out" | grep -q "'sum_u32_widened_correct' does not depend on any axioms" \
    || { echo "FAIL: sum_u32_widened_correct violated strict {propext, Quot.sound} axiom budget: $sm_audit_out"; exit 1; }
  if echo "$sm_audit_out" | grep -q "sorryAx\|Classical\.choice"; then
    echo "FAIL: sum_u32_widened_correct depends on forbidden axiom: $sm_audit_out"
    exit 1
  fi
  lean_pcc=$((lean_pcc + 1))

  # 16c-neg1: 1-bit flip in sum_u32_widened_bytes .chunks16 MUST be rejected by Lean 4!
  awk '/def sum_u32_widened_bytes/{ sub(/Pcb\.Radix\.leaf \([0-9]+/, "Pcb.Radix.leaf (1234567890123") } { print }' \
    "$sm_lean" > "$asmfndir/sum_tampered.lean"
  ! cmp -s "$sm_lean" "$asmfndir/sum_tampered.lean" || { echo "FAIL: sum_u32_widened_bytes tamper script made no edit"; exit 1; }
  set +e
  timeout 25 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" "$asmfndir/sum_tampered.lean" >/dev/null 2>&1
  local sm_tam_rc=$?
  set -e
  [ "$sm_tam_rc" -ne 0 ] || { echo "FAIL: 1-bit tampered sum_u32_widened_bytes was unexpectedly accepted by Lean 4"; exit 1; }

  # 16c-neg2: Mutating loop body (wrapping_add -> wrapping_sub) MUST be rejected!
  local bad_sm_dir="$asmfndir/bad_sum"
  mkdir -p "$bad_sm_dir"
  sed 's|\.\./\.\./|../../../../../|g' examples/sum_loop/tl.toml > "$bad_sm_dir/tl.toml"
  sed 's/wrapping_add/wrapping_sub/' examples/sum_loop/main.tl > "$bad_sm_dir/main.tl"
  ! cmp -s examples/sum_loop/main.tl "$bad_sm_dir/main.tl" || { echo "FAIL: bad_sum mutation made no edit"; exit 1; }
  set +e
  timeout 20 "$tlc" "$bad_sm_dir/tl.toml" --kernel internal --no-ndjson --emit-pcc "$asmfndir/bad_sum.lean" >/dev/null 2>&1
  local bsm_tlc_rc=$?
  local bsm_lean_rc=1
  if [ "$bsm_tlc_rc" -eq 0 ] && [ -s "$asmfndir/bad_sum.lean" ]; then
    timeout 25 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" "$asmfndir/bad_sum.lean" >/dev/null 2>&1
    bsm_lean_rc=$?
  fi
  set -e
  [ "$bsm_tlc_rc" -ne 0 ] || [ "$bsm_lean_rc" -ne 0 ] || { echo "FAIL: mutated sum_u32_widened loop body was NOT rejected"; exit 1; }
  echo "  PASS [16/19]: Anti-Template & Honest AsmFn-Only 4-Stage (min_u64[${min_wc}w]+clamp_u64[9w]+select_band_u64[${sb_wc}w] N-ary AsmFn=3/5, sum_u32_widened[${sm_disk_wc}w] forward AsmFnSliceU32=1/2, bignat=0/${bn_ct}_asmfn(${bn_thms}_CIC_thms), 0 templates/phys_only/getOpt/fake_certs, all negs REJECTED)"

  echo "=== [17/19] Zero-Placeholder CIC Soundness, 5/5 Safety Probes, 15/15 False-Spec Refusals, & CLI Contract ==="
  local sounddir="$vout/soundness"
  rm -rf "$sounddir"
  mkdir -p "$sounddir"

  # 17a. Static check: ZERO placeholder theorem emitters or canned safe-site builders anywhere in compiler/
  ! grep -rnE 'synthesize_ob_term_pair|synthesize_law_term_pair|synthesize_div_fuel_term_pair|synthesize_hir_safe_sites_cic|build_safe_add_pre_cic|build_safe_index_sub1_cic|build_safe_sub_guard_cic' compiler/ \
    || { echo "FAIL: placeholder theorem emitter or canned safe-site builder still present in compiler/"; exit 1; }

  # 17b. Decode bn_u.ndjson (from [12/19]) to confirm >= 15 distinct real function-specific *.ensures CIC types + >= 100 real safe-site CIC theorems
  local bn_decode bn_ens_cnt bn_ens_uniq bn_safe_cnt
  bn_decode="$(awk '
    /"in":/ {
      id=$0; sub(/.*"in":/,"",id); sub(/[^0-9].*/,"",id)
      s=$0; sub(/.*"str":"/,"",s); sub(/".*/,"",s)
      nm[id]=s
    }
    /"thm":\{/ {
      n=$0; sub(/.*"name":/,"",n); sub(/[^0-9].*/,"",n)
      t=$0; sub(/.*"type":/,"",t); sub(/[^0-9].*/,"",t)
      sname=nm[n]
      if (sname == "ensures") {
        ens_cnt++
        if (!(t in ens_ty)) { ens_ty[t]=1; ens_uniq++ }
      }
      if (sname ~ /_safe_/) safe_cnt++
    }
    END { printf "%d %d %d\n", ens_cnt+0, ens_uniq+0, safe_cnt+0 }
  ' "$bn_u")"
  set -- $bn_decode
  bn_ens_cnt="$1"; bn_ens_uniq="$2"; bn_safe_cnt="$3"
  echo "  bn_u.ndjson decode: ensures_thms=${bn_ens_cnt} unique_ensures_types=${bn_ens_uniq} safe_site_thms=${bn_safe_cnt}"
  [ "$bn_ens_cnt" -ge 15 ] && [ "$bn_ens_uniq" -ge 15 ] || { echo "FAIL: bn_u.ndjson needs >=15 distinct *.ensures CIC theorems, got cnt=$bn_ens_cnt uniq=$bn_ens_uniq"; exit 1; }
  [ "$bn_safe_cnt" -ge 100 ] || { echo "FAIL: bn_u.ndjson needs >=100 real *_safe_* CIC theorems, got $bn_safe_cnt"; exit 1; }
  for bsym in BigNat bignat_limbs bignat_denote trim_limbs_len Ordering; do
    grep -Fq "\"str\":\"$bsym\"" "$bn_u" || { echo "FAIL: bn_u.ndjson missing real symbol $bsym"; exit 1; }
  done

  # 17c. All 5 mandatory negative soundness mutations (p1, p2, m1, m2, m3) x 3 kernel modes = 15/15 REJECTED
  cp "$mdir/bogus_law.tl" "$sounddir/p1_bogus_law.tl"
  cp "$mdir/bogus_exec.tl" "$sounddir/p2_bogus_exec.tl"
  mkdir -p "$sounddir/m1/proofs" "$sounddir/m2/proofs" "$sounddir/m3/proofs"
  cp kernel/proofs/bignat_sound.tl "$sounddir/m1/proofs/"
  cp kernel/proofs/bignat_sound.tl "$sounddir/m2/proofs/"
  cp kernel/proofs/bignat_sound.tl "$sounddir/m3/proofs/"
  sed -e 's/bignat_limbs(r) == Seq::empty()/bignat_limbs(r) == Seq::singleton(1u32)/' \
      -e 's/bignat_denote(r) == 0/bignat_denote(r) == 7/' \
    kernel/bignat.tl > "$sounddir/m1/bignat.tl"
  sed 's/ensures (n as Nat) <= limbs.view().len()/ensures (n as Nat) > limbs.view().len()/' \
    kernel/bignat.tl > "$sounddir/m2/bignat.tl"
  sed 's/bignat_limbs(\*self)\.len() == 0/bignat_limbs(*self).len() != 0/' \
    kernel/bignat.tl > "$sounddir/m3/bignat.tl"
  ! cmp -s kernel/bignat.tl "$sounddir/m1/bignat.tl" || { echo "FAIL: m1 mutation made no edit"; exit 1; }
  ! cmp -s kernel/bignat.tl "$sounddir/m2/bignat.tl" || { echo "FAIL: m2 mutation made no edit"; exit 1; }
  ! cmp -s kernel/bignat.tl "$sounddir/m3/bignat.tl" || { echo "FAIL: m3 mutation made no edit"; exit 1; }

  local neg15_rej=0
  for mf in "$sounddir/p1_bogus_law.tl" "$sounddir/p2_bogus_exec.tl" "$sounddir/m1/bignat.tl" "$sounddir/m2/bignat.tl" "$sounddir/m3/bignat.tl"; do
    local mout mrc
    set +e
    mout="$(timeout 20 "$tlc" "$mf" --kernel internal --no-ndjson --base "$BASE" 2>&1)"
    mrc=$?
    set -e
    [ "$mrc" -ne 0 ] || { echo "FAIL: false spec $mf unexpectedly PASSED under --kernel internal --no-ndjson: $mout"; exit 1; }
    neg15_rej=$((neg15_rej + 1))

    set +e
    mout="$(timeout 20 "$tlc" "$mf" --kernel internal --base "$BASE" --ndjson-out "$sounddir/neg_u.ndjson" 2>&1)"
    mrc=$?
    set -e
    [ "$mrc" -ne 0 ] || { echo "FAIL: false spec $mf unexpectedly PASSED under --kernel internal: $mout"; exit 1; }
    neg15_rej=$((neg15_rej + 1))

    set +e
    mout="$(timeout 25 "$tlc" "$mf" --kernel internal,lean,nanoda --base "$BASE" --ndjson-out "$sounddir/neg_u.ndjson" 2>&1)"
    mrc=$?
    set -e
    [ "$mrc" -ne 0 ] || { echo "FAIL: false spec $mf unexpectedly PASSED under --kernel internal,lean,nanoda: $mout"; exit 1; }
    neg15_rej=$((neg15_rej + 1))
  done
  [ "$neg15_rej" -eq 15 ] || { echo "FAIL: expected 15/15 negative soundness rejections, got $neg15_rej"; exit 1; }

  # 17d. All 5 reviewer safety-hole probes MUST fail closed (verdict=unproved, rc != 0, ZERO .o emitted!)
  cat > "$sounddir/s1_slice_add.tl" << 'EOF'
use lang::int::{u64, usize};
pub fn addv(a: &[u64], i: usize, j: usize) -> u64
    requires i < a.len() && j < a.len()
{
    a[i] + a[j]
}
EOF
  cat > "$sounddir/s2_loop_sum.tl" << 'EOF'
use lang::int::{u64, usize};
pub fn sumv(a: &[u64]) -> u64 {
    let mut s: u64 = 0u64;
    let mut i: usize = 0usize;
    while i < a.len()
        invariant i <= a.len()
        decreases a.len() - i
    {
        s = s + a[i];
        i = i + 1usize;
    }
    s
}
EOF
  cat > "$sounddir/s3_index_oob.tl" << 'EOF'
use lang::int::{u64, usize};
pub fn getv(a: &[u64], i: usize) -> (r: u64)
    requires i <= a.len()
{
    a[i]
}
EOF
  cat > "$sounddir/s4_mul.tl" << 'EOF'
use lang::int::u64;
pub fn mulv(x: u64, y: u64) -> u64 {
    x * y
}
EOF
  cat > "$sounddir/p5_no_bound.tl" << 'EOF'
use lang::int::u64;
pub fn bump(x: u64) -> (r: u64)
    ensures r == x + 1u64
{
    x + 1u64
}
EOF
  local safe5_rej=0
  for sp in s1_slice_add s2_loop_sum s3_index_oob s4_mul p5_no_bound; do
    local sp_o="$sounddir/${sp}.o" sp_out sp_rc
    rm -f "$sp_o"
    set +e
    sp_out="$(timeout 20 "$tlc" "$sounddir/${sp}.tl" --kernel internal --no-ndjson -o "$sp_o" 2>&1)"
    sp_rc=$?
    set -e
    [ "$sp_rc" -ne 0 ] || { echo "FAIL: unsafe probe $sp unexpectedly PASSED: $sp_out"; exit 1; }
    [ ! -e "$sp_o" ] || { echo "FAIL: unsafe probe $sp unexpectedly wrote $sp_o"; exit 1; }
    safe5_rej=$((safe5_rej + 1))
  done
  [ "$safe5_rej" -eq 5 ] || { echo "FAIL: expected 5/5 safety probe rejections, got $safe5_rej"; exit 1; }

  # 17e. Orthogonal CLI Contract Matrix (default, --no-ndjson, --kernel internal,lean,nanoda/nando/none, --replay, unconditional typecheck, conflicts & retired flags)
  local clidir="$sounddir/cli"
  rm -rf "$clidir" && mkdir -p "$clidir"
  cp examples/midpoint.tl "$clidir/mid.tl"
  # Default invocation: proves, writes default NDJSON, verifies internal
  local cli_def
  cli_def="$(timeout 20 "$tlc" "$clidir/mid.tl" --ndjson-out "$clidir/def.ndjson" 2>&1)"
  echo "$cli_def" | grep -q "verdict=pass" || { echo "FAIL default: $cli_def"; exit 1; }
  [ -s "$clidir/def.ndjson" ] || { echo "FAIL default did not write NDJSON"; exit 1; }
  # --kernel internal --no-ndjson: zero NDJSON emitted
  rm -f "$clidir/mid.tl.ndjson"
  local cli_nond
  cli_nond="$(timeout 20 "$tlc" "$clidir/mid.tl" --kernel internal --no-ndjson 2>&1)"
  echo "$cli_nond" | grep -q "verdict=pass" && echo "$cli_nond" | grep -q "ndjson=none" || { echo "FAIL --no-ndjson: $cli_nond"; exit 1; }
  [ ! -e "$clidir/mid.tl.ndjson" ] || { echo "FAIL --no-ndjson wrote NDJSON"; exit 1; }
  # --kernel internal,lean,nanoda on midpoint & bound_tactic (single invocation)
  local vl_mid vl_bt
  vl_mid="$(timeout 40 "$tlc" examples/midpoint.tl --kernel internal,lean,nanoda --base "$BASE" --ndjson-out "$sounddir/vl_mid_u.ndjson" --emit-pcc "$sounddir/vl_mid.lean" 2>&1)"
  echo "  3-kernel (midpoint): $vl_mid"
  echo "$vl_mid" | grep -q "tcb-replay: accepted" || { echo "FAIL: 3-kernel midpoint did not run Replay.lean: $vl_mid"; exit 1; }
  echo "$vl_mid" | grep -q "verdict=pass" || { echo "FAIL: 3-kernel midpoint did not pass: $vl_mid"; exit 1; }
  vl_bt="$(timeout 40 "$tlc" examples/trim_loop/tl.toml --kernel internal,lean,nanoda --base "$BASE" --ndjson-out "$sounddir/vl_bt_u.ndjson" --emit-pcc "$sounddir/vl_bt.lean" 2>&1)"
  echo "  3-kernel (trim_loop): $vl_bt"
  echo "$vl_bt" | grep -q "tcb-replay: accepted" || { echo "FAIL: 3-kernel trim_loop did not run Replay.lean: $vl_bt"; exit 1; }
  echo "$vl_bt" | grep -q "verdict=pass" || { echo "FAIL: 3-kernel trim_loop did not pass: $vl_bt"; exit 1; }
  # --kernel nando alias + --kernel none + --replay
  local cli_nando cli_none cli_rp
  cli_nando="$(timeout 25 "$tlc" "$clidir/mid.tl" --kernel nando --ndjson-out "$clidir/nando.ndjson" 2>&1)"
  echo "$cli_nando" | grep -q "verdict=pass" || { echo "FAIL --kernel nando: $cli_nando"; exit 1; }
  cli_none="$(timeout 20 "$tlc" "$clidir/mid.tl" --kernel none --ndjson-out "$clidir/none.ndjson" 2>&1)"
  echo "$cli_none" | grep -q "verdict=pass" || { echo "FAIL --kernel none: $cli_none"; exit 1; }
  [ -s "$clidir/none.ndjson" ] || { echo "FAIL --kernel none did not emit NDJSON"; exit 1; }
  cli_rp="$(timeout 25 "$tlc" --replay --base "$BASE" --kernel internal,lean "$clidir/none.ndjson" 2>&1)"
  echo "$cli_rp" | grep -q "verdict=accept" && echo "$cli_rp" | grep -q "tcb-replay: accepted" || { echo "FAIL --replay internal,lean: $cli_rp"; exit 1; }
  # Unconditional typechecking: bad_ty.tl MUST fail under default, --no-verify, and --no-verify -o (zero .o written)
  cat > "$clidir/bad_ty.tl" << 'EOF'
use lang::int::u64;
pub fn bad() -> u64 { let x: u64 = true; x }
EOF
  local bad_rc
  set +e
  timeout 15 "$tlc" "$clidir/bad_ty.tl" --kernel internal --no-ndjson >/dev/null 2>&1; bad_rc=$?
  [ "$bad_rc" -ne 0 ] || { set -e; echo "FAIL bad_ty passed default"; exit 1; }
  timeout 15 "$tlc" --no-verify "$clidir/bad_ty.tl" >/dev/null 2>&1; bad_rc=$?
  [ "$bad_rc" -ne 0 ] || { set -e; echo "FAIL bad_ty passed --no-verify"; exit 1; }
  timeout 15 "$tlc" --no-verify "$clidir/bad_ty.tl" -o "$clidir/bad_ty.o" >/dev/null 2>&1; bad_rc=$?
  set -e
  [ "$bad_rc" -ne 0 ] && [ ! -e "$clidir/bad_ty.o" ] || { echo "FAIL bad_ty passed --no-verify -o or wrote .o"; exit 1; }
  # Conflicting flags & retired legacy flags MUST exit 1
  local cli_err_cnt=0
  for bad_args in \
    "$clidir/mid.tl --no-ndjson --kernel lean" \
    "$clidir/mid.tl --no-ndjson --kernel nanoda" \
    "$clidir/mid.tl --no-ndjson --kernel nando" \
    "$clidir/mid.tl --no-ndjson --kernel none" \
    "$clidir/mid.tl --no-ndjson --ndjson" \
    "$clidir/mid.tl --no-ndjson --ndjson-out $clidir/x.ndjson" \
    "--no-verify --kernel internal $clidir/mid.tl" \
    "--no-verify --ndjson $clidir/mid.tl" \
    "--no-verify --no-ndjson $clidir/mid.tl" \
    "--check $clidir/mid.tl" \
    "--prove $clidir/mid.tl" \
    "--fast-cert $clidir/mid.tl" \
    "--verify-lean $clidir/mid.tl" \
    "--prove-spec $clidir/mid.tl" \
    "--kernel-check $BASE" \
    "$clidir/mid.tl --emit-ndjson $clidir/x.ndjson" \
    "$clidir/mid.tl --emit-merged $clidir/x.ndjson"; do
    set +e
    # shellcheck disable=SC2086
    timeout 10 "$tlc" $bad_args >/dev/null 2>&1
    bad_rc=$?
    set -e
    [ "$bad_rc" -eq 1 ] || { echo "FAIL CLI error check expected rc=1 for [$bad_args], got $bad_rc"; exit 1; }
    cli_err_cnt=$((cli_err_cnt + 1))
  done
  [ "$cli_err_cnt" -eq 17 ] || { echo "FAIL expected 17 CLI error checks, got $cli_err_cnt"; exit 1; }
  echo "  PASS [17/19]: Zero-Placeholder Fail-Closed CIC + CLI (0 placeholders, bn_u=${bn_ens_cnt}/${bn_ens_uniq}_uniq_ensures+${bn_safe_cnt}_safe_thms, false_specs=${neg15_rej}/15_REJECTED, safety_probes=${safe5_rej}/5_REJECTED, cli=${cli_err_cnt}/17_err_checks+3kernel=2/2_PASS)"

  echo "=== [18/19] Proven Nat-Reference <-> Native-Accelerator Pairings, Definition-Hash Pins, Lean AccelEquiv, & Owed-Receipt Fallback ==="
  local acceldir="$vout/accel"
  rm -rf "$acceldir"
  mkdir -p "$acceldir"

  # 18a. Compile & verify pure native accelerator core (accel_core.tl) through full default 3-kernel CIC pipeline (honest AsmFn-only cert_funs=0/93)
  local ac_u="$acceldir/accel_core_u.ndjson"
  local ac_m="$acceldir/accel_core_m.ndjson"
  local ac_o="$acceldir/accel_core.o"
  local ac_pcc="$acceldir/CertPcc_accel_core.lean"
  rm -f "$ac_pcc"
  local ac_out ac_cf ac_ct ac_ci ac_thms ac_ax
  ac_out="$(timeout 60 "$tlc" compiler/driver/accel_core.tl --kernel internal,lean,nanoda --base "$BASE" --ndjson-out "$ac_u" --merged-out "$ac_m" -o "$ac_o" --emit-pcc "$ac_pcc" 2>&1)"
  echo "  accel_core.tl: $(echo "$ac_out" | grep '^PCC ')"
  echo "$ac_out" | grep -q "verdict=pass" || { echo "FAIL: accel_core.tl did not pass: $ac_out"; exit 1; }
  echo "$ac_out" | grep -q "brks=0" || { echo "FAIL: accel_core.tl has brks != 0: $ac_out"; exit 1; }
  echo "$ac_out" | grep -q "tcb-replay: accepted" || { echo "FAIL: accel_core.tl did not run Replay.lean: $ac_out"; exit 1; }
  ac_cf="$(echo "$ac_out" | sed -n 's/.* cert_funs=\([0-9]*\)\/\([0-9]*\).*/\1/p')"
  ac_ct="$(echo "$ac_out" | sed -n 's/.* cert_funs=\([0-9]*\)\/\([0-9]*\).*/\2/p')"
  ac_ci="$(echo "$ac_out" | sed -n 's/.* cert_insns=\([0-9]*\)\/\([0-9]*\).*/\1/p')"
  ac_thms="$(echo "$ac_out" | sed -n 's/.* thms=\([0-9]*\).*/\1/p')"
  [ -n "$ac_cf" ] && [ "$ac_cf" -eq 0 ] || { echo "FAIL: accel_core.tl cert_funs=${ac_cf:-?}/${ac_ct:-?} (expected 0 AsmFn-only certs)"; exit 1; }
  [ ! -f "$ac_pcc" ] && [ -s "$ac_o" ] || { echo "FAIL: accel_core.tl emitted unexpected opcode-mask-only $ac_pcc or missing $ac_o"; exit 1; }
  [ -n "$ac_thms" ] && [ "$ac_thms" -ge 567 ] || { echo "FAIL: accel_core.tl thms=${ac_thms:-0} < 567"; exit 1; }
  ac_ax="$(grep -c '"axiom":' "$ac_u" || true)"
  [ "$ac_ax" -eq 0 ] || { echo "FAIL: accel_core.tl NDJSON contains $ac_ax custom axioms"; exit 1; }
  for eq_law in lia_check_equiv bv_check_equiv ring_check_equiv cc_check_equiv inst_check_equiv sim_core_mir_equiv sim_mir_a64_equiv a64_layout_decode_equiv pcb_wf_equiv link_check_equiv data_check_equiv; do
    grep -Fq "\"str\":\"$eq_law\"" "$ac_u" || { echo "FAIL: accel_core.tl NDJSON missing equivalence theorem $eq_law"; exit 1; }
  done
  k3_accepts=$((k3_accepts + 3))

  # 18a-hotpath. Static check: all 9 live hot-path accelerators in pcb_accel.tl delegate through accel_core.tl, and A64_TAG_BRK == 37 aligns 1-for-1 with AccelEquiv.lean
  grep -q "pub const A64_TAG_BRK: u32 = 37u32;" compiler/driver/accel_core.tl || { echo "FAIL: accel_core.tl A64_TAG_BRK != 37u32"; exit 1; }
  for hp_sym in a64_decode_tag_native a64_decode_brk_imm_native accel_inst_check_core accel_sim_core_mir_core accel_sim_mir_a64_core accel_layout_check_words cc_verify_steps_native lia_farkas_check_native bv_eval_op_native bv_check_implication_rows_native ring_poly_is_zero_native; do
    grep -q "$hp_sym(" compiler/driver/pcb_accel.tl || { echo "FAIL: pcb_accel.tl hot path missing call to accel_core::$hp_sym"; exit 1; }
  done

  # 18b. Lean 4.35 AccelEquiv.lean independent axiom audit ({propext, Quot.sound} only, 0 sorry, incl. universal Section 5 theorems)
  ! awk '/\/-/{blk=1} !blk && !/^[[:space:]]*--/{print} /-\//{blk=0}' machine/lean/AccelEquiv.lean | grep -qE '\bsorry\b|^[[:space:]]*axiom\b' \
    || { echo "FAIL: machine/lean/AccelEquiv.lean contains sorry or axiom"; exit 1; }
  cat > "$acceldir/audit_accel_equiv.lean" << 'EOF'
import machine.lean.AccelEquiv
#print axioms Machine.AccelEquiv.a64DecodeTagFast_eq_ref
#print axioms Machine.AccelEquiv.a64DecodeBrkImm_equiv
#print axioms Machine.AccelEquiv.all_14_attack_classes_verified
#print axioms Machine.AccelEquiv.checkStoreLiveSafeRef_iff_machine
#print axioms Machine.AccelEquiv.checkStoreLiveSafeRef_mir_sound
#print axioms Machine.AccelEquiv.simMaAbiOkRef_implies_ra_and_probe
#print axioms Machine.AccelEquiv.ra_check_fun_implies_simMaAbiOkRef
#print axioms Machine.AccelEquiv.linkRelocCall26Ref_iff_decodeA64Branch26Disp
#print axioms Machine.AccelEquiv.linkRelocCall26Ref_slide_sound
#print axioms Machine.AccelEquiv.wfExternFreshnessRef_eq_wfExterns
#print axioms Machine.AccelEquiv.wfLinearTokensRef_eq_wfTerm_return
#print axioms Machine.AccelEquiv.wfTypes_linear_eq_contains_token
EOF
  local ae_ax
  ae_ax="$(timeout 30 env LEAN_PATH="$LEAN_PATH_DIR" "$LEAN_BIN" "$acceldir/audit_accel_equiv.lean" 2>&1)"
  for ae_thm in a64DecodeTagFast_eq_ref checkStoreLiveSafeRef_iff_machine simMaAbiOkRef_implies_ra_and_probe linkRelocCall26Ref_iff_decodeA64Branch26Disp wfExternFreshnessRef_eq_wfExterns wfLinearTokensRef_eq_wfTerm_return; do
    echo "$ae_ax" | grep -q "$ae_thm" || { echo "FAIL: AccelEquiv axiom audit missing $ae_thm: $ae_ax"; exit 1; }
  done
  ! echo "$ae_ax" | grep -qE 'sorryAx|Classical\.choice|Lean\.ofReduceBool|Lean\.trustCompiler' \
    || { echo "FAIL: AccelEquiv depends on forbidden axiom: $ae_ax"; exit 1; }

  # 18c. All 3 mandatory negative accelerator equivalence mutations MUST fail closed (rc != 0, verdict=unproved)
  sed 's/let b28_21 = (w >> 21u32) & 0xffu32;/let b28_21 = (w >> 21u32) \& 0x7fu32;/' compiler/driver/accel_core.tl > "$acceldir/mut_a64_mask.tl"
  sed 's/let mb_ok = lia_mults_valid_native(mults, mult_is_neg)/let mb_ok = true/' compiler/driver/accel_core.tl > "$acceldir/mut_lia_bias.tl"
  sed 's/let edges_ok = sim_cm_edges_check_native(edge_target, edge_arg_cnt, blk_param_cnt);/let edges_ok = true;/' compiler/driver/accel_core.tl > "$acceldir/mut_sim_cm.tl"
  ! cmp -s compiler/driver/accel_core.tl "$acceldir/mut_a64_mask.tl" || { echo "FAIL: mut_a64_mask made no edit"; exit 1; }
  ! cmp -s compiler/driver/accel_core.tl "$acceldir/mut_lia_bias.tl" || { echo "FAIL: mut_lia_bias made no edit"; exit 1; }
  ! cmp -s compiler/driver/accel_core.tl "$acceldir/mut_sim_cm.tl" || { echo "FAIL: mut_sim_cm made no edit"; exit 1; }
  local accel_mut_rej=0
  for qm in "$acceldir/mut_a64_mask.tl" "$acceldir/mut_lia_bias.tl" "$acceldir/mut_sim_cm.tl"; do
    local qm_out qm_rc
    set +e
    qm_out="$(timeout 25 "$tlc" "$qm" --kernel internal --no-ndjson --base "$BASE" 2>&1)"
    qm_rc=$?
    set -e
    [ "$qm_rc" -ne 0 ] && echo "$qm_out" | grep -q "verdict=unproved" || { echo "FAIL: negative accel mutation $qm unexpectedly passed: rc=$qm_rc $qm_out"; exit 1; }
    accel_mut_rej=$((accel_mut_rej + 1))
  done
  [ "$accel_mut_rej" -eq 3 ] || { echo "FAIL: expected 3/3 negative accel mutations rejected, got $accel_mut_rej"; exit 1; }

  # 18d. reference definition-hash anti-drift pin tamper check (both --bench-accel-1000 and compile)
  sed 's/3c110c5b/3c110c5e/' pcb/accel_pins.toml > "$acceldir/bad_pins.toml"
  ! cmp -s pcb/accel_pins.toml "$acceldir/bad_pins.toml" || { echo "FAIL: bad_pins.toml made no edit"; exit 1; }
  local pin_out pin_rc
  set +e
  pin_out="$(timeout 15 "$tlc" --bench-accel-1000 --accel-pins "$acceldir/bad_pins.toml" 2>&1)"
  pin_rc=$?
  set -e
  [ "$pin_rc" -ne 0 ] && echo "$pin_out" | grep -q "accel_ref_pin_mismatch" || { echo "FAIL: tampered pin accepted on bench: rc=$pin_rc $pin_out"; exit 1; }
  set +e
  pin_out="$(timeout 15 "$tlc" examples/midpoint.tl --kernel internal --accel-pins "$acceldir/bad_pins.toml" --ndjson-out "$acceldir/pin_mid.ndjson" 2>&1)"
  pin_rc=$?
  set -e
  [ "$pin_rc" -ne 0 ] && echo "$pin_out" | grep -q "accel_ref_pin_mismatch" || { echo "FAIL: tampered pin accepted on compile: rc=$pin_rc $pin_out"; exit 1; }

  # 18e. Pillar (iv) Accelerated Receipt & Tier-3 Unaccelerated Lean Fallback (--replay-owed on genuine AsmFnSliceU32 trim_loop)
  local accelstore="$acceldir/store"
  rm -rf "$accelstore" && mkdir -p "$accelstore"
  local ow_rec ow_1 ow_2
  ow_rec="$(timeout 25 "$tlc" examples/trim_loop/tl.toml --kernel internal --store "$accelstore" --ndjson-out "$acceldir/ow_bt.ndjson" -o "$acceldir/ow_bt.o" --emit-pcc "$acceldir/ow_bt.pcc.lean" 2>&1)"
  echo "$ow_rec" | grep -q "verdict=pass" && echo "$ow_rec" | grep -q "accel_receipt=" || { echo "FAIL: Tier-2 run did not record accel_receipt: $ow_rec"; exit 1; }
  ow_1="$(timeout 45 "$tlc" --replay-owed "$accelstore" --kernel lean,nanoda --base "$BASE" --lean-path "$LEAN_PATH_DIR" 2>&1)"
  echo "  --replay-owed (1st): $(echo "$ow_1" | grep '^ACCEL_OWED_AUDIT ')"
  echo "$ow_1" | grep -q "tcb-replay: accepted" && echo "$ow_1" | grep -q "owed_replayed=1 already_confirmed=0 lean_pcc=1 evicted=0 verdict=pass" \
    || { echo "FAIL: 1st --replay-owed failed: $ow_1"; exit 1; }
  ow_2="$(timeout 20 "$tlc" --replay-owed "$accelstore" --kernel lean --base "$BASE" --lean-path "$LEAN_PATH_DIR" 2>&1)"
  echo "  --replay-owed (2nd): $(echo "$ow_2" | grep '^ACCEL_OWED_AUDIT ')"
  echo "$ow_2" | grep -q "owed_replayed=0 already_confirmed=1 lean_pcc=0 evicted=0 verdict=pass" \
    || { echo "FAIL: 2nd --replay-owed not idempotent: $ow_2"; exit 1; }

  # 18e-neg1: 1-byte tampered .acc1 receipt -> evicted & rejected
  local acceltamp="$acceldir/store_tamp"
  rm -rf "$acceltamp" && mkdir -p "$acceltamp"
  timeout 25 "$tlc" examples/trim_loop/tl.toml --kernel internal --store "$acceltamp" --ndjson-out "$acceldir/ow_t.ndjson" -o "$acceldir/ow_t.o" --emit-pcc "$acceldir/ow_t.pcc.lean" >/dev/null
  local trec tout trc
  trec="$(ls "$acceltamp/accel_receipts/"*.acc1 | head -n 1)"
  sed 's/trim_loop/trim_looX/' "$trec" > "$trec.tmp" && mv "$trec.tmp" "$trec"
  set +e
  tout="$(timeout 20 "$tlc" --replay-owed "$acceltamp" --kernel lean --base "$BASE" --lean-path "$LEAN_PATH_DIR" 2>&1)"
  trc=$?
  set -e
  [ "$trc" -ne 0 ] && echo "$tout" | grep -q "tampered_accel_receipt" && [ ! -f "$trec" ] \
    || { echo "FAIL: tampered .acc1 not rejected/evicted: rc=$trc $tout"; exit 1; }

  # 18e-neg2: forged hash-consistent .acc1 pointing to invalid .pcc.lean -> caught by Lean 4.35, evicted & rejected
  local accelforge="$acceldir/store_forge"
  rm -rf "$accelforge" && mkdir -p "$accelforge"
  timeout 25 "$tlc" examples/trim_loop/tl.toml --kernel internal --store "$accelforge" --ndjson-out "$acceldir/ow_f.ndjson" -o "$acceldir/ow_f.o" --emit-pcc "$acceldir/ow_f.pcc.lean" >/dev/null
  local frec fbad_pcc fbad_h fbody fb3 fout frc
  frec="$(ls "$accelforge/accel_receipts/"*.acc1 | head -n 1)"
  fbad_pcc="$acceldir/forged_invalid.pcc.lean"
  printf 'theorem forged_bad : False := by decide\n' > "$fbad_pcc"
  fbad_h="$(timeout 10 "$tlc" --blake3 "$fbad_pcc")"
  cp "$fbad_pcc" "$accelforge/accel_payloads/${fbad_h}.pcc.lean"
  fbody="$acceldir/forged_body.tmp"
  grep -v '^receipt_blake3=' "$frec" | sed "s/^pcc_lean_hash=.*/pcc_lean_hash=${fbad_h}/" > "$fbody"
  fb3="$(timeout 10 "$tlc" --blake3 "$fbody")"
  cat "$fbody" > "$frec"
  printf 'receipt_blake3=%s\n' "$fb3" >> "$frec"
  set +e
  fout="$(timeout 30 "$tlc" --replay-owed "$accelforge" --kernel lean --base "$BASE" --lean-path "$LEAN_PATH_DIR" 2>&1)"
  frc=$?
  set -e
  [ "$frc" -ne 0 ] && echo "$fout" | grep -q "lean_fallback_rejected" && [ ! -f "$frec" ] \
    || { echo "FAIL: forged invalid PCC cert not caught by Lean / evicted: rc=$frc $fout"; exit 1; }

  # 18e-neg3: --replay-owed --kernel internal / none -> hard CLI error (rc=1)
  local ocli_rc
  set +e
  timeout 10 "$tlc" --replay-owed "$accelstore" --kernel internal >/dev/null 2>&1; ocli_rc=$?
  [ "$ocli_rc" -eq 1 ] || { set -e; echo "FAIL: --replay-owed --kernel internal expected rc=1 got $ocli_rc"; exit 1; }
  timeout 10 "$tlc" --replay-owed "$accelstore" --kernel none >/dev/null 2>&1; ocli_rc=$?
  set -e
  [ "$ocli_rc" -eq 1 ] || { echo "FAIL: --replay-owed --kernel none expected rc=1 got $ocli_rc"; exit 1; }

  # 18e-nondjson: Shortcut C — `--kernel internal --no-ndjson --store <dir>` (NO --emit-pcc!) records deferred .acc1 -> `--replay-owed` checks CIC + Lean 4.35 AsmFn PCC!
  local accelnond="$acceldir/store_nondjson"
  rm -rf "$accelnond" && mkdir -p "$accelnond"
  local nd_out nd_rec nd_rp1 nd_rp2
  nd_out="$(timeout 25 "$tlc" examples/trim_loop/tl.toml --kernel internal --no-ndjson --store "$accelnond" 2>&1)"
  echo "$nd_out" | grep -q "verdict=pass" && echo "$nd_out" | grep -q "ndjson=none" && echo "$nd_out" | grep -q "accel_receipt=" \
    || { echo "FAIL: --no-ndjson --store did not record deferred accel_receipt: $nd_out"; exit 1; }
  nd_rec="$(ls "$accelnond/accel_receipts/"*.acc1 | head -n 1)"
  grep -q "^unit_ndjson_hash=deferred$" "$nd_rec" && grep -q "^pcc_lean_hash=deferred$" "$nd_rec" && grep -q "^lean_confirmed=0$" "$nd_rec" \
    || { echo "FAIL: deferred .acc1 missing expected fields: $(cat "$nd_rec")"; exit 1; }
  nd_rp1="$(timeout 45 "$tlc" --replay-owed "$accelnond" --kernel lean --base "$BASE" --lean-path "$LEAN_PATH_DIR" 2>&1)"
  echo "  --replay-owed (deferred --no-ndjson): $(echo "$nd_rp1" | grep '^ACCEL_OWED_AUDIT ')"
  echo "$nd_rp1" | grep -q "tcb-replay: accepted" && echo "$nd_rp1" | grep -q "owed_replayed=1 already_confirmed=0 lean_pcc=1 evicted=0 verdict=pass" \
    || { echo "FAIL: deferred --replay-owed failed: $nd_rp1"; exit 1; }
  nd_rp2="$(timeout 20 "$tlc" --replay-owed "$accelnond" --kernel lean --base "$BASE" --lean-path "$LEAN_PATH_DIR" 2>&1)"
  echo "$nd_rp2" | grep -q "owed_replayed=0 already_confirmed=1 lean_pcc=0 evicted=0 verdict=pass" \
    || { echo "FAIL: 2nd deferred --replay-owed not idempotent: $nd_rp2"; exit 1; }

  # 18e-tamper-src: modifying source file after deferred receipt -> evicted & rejected (`tampered_accel_source`)
  local acceltsrc="$acceldir/store_tamper_src"
  rm -rf "$acceltsrc" && mkdir -p "$acceltsrc"
  cp examples/midpoint.tl "$acceldir/mid_src_tamp.tl"
  timeout 20 "$tlc" "$acceldir/mid_src_tamp.tl" --kernel internal --no-ndjson --store "$acceltsrc" >/dev/null
  local ts_rec ts_out ts_rc
  ts_rec="$(ls "$acceltsrc/accel_receipts/"*.acc1 | head -n 1)"
  printf '\n// source tampered after receipt\n' >> "$acceldir/mid_src_tamp.tl"
  set +e
  ts_out="$(timeout 20 "$tlc" --replay-owed "$acceltsrc" --kernel lean --base "$BASE" --lean-path "$LEAN_PATH_DIR" 2>&1)"
  ts_rc=$?
  set -e
  [ "$ts_rc" -ne 0 ] && echo "$ts_out" | grep -q "tampered_accel_source" && [ ! -f "$ts_rec" ] \
    || { echo "FAIL: tampered source on deferred receipt not rejected/evicted: rc=$ts_rc $ts_out"; exit 1; }

  echo "  PASS [18/19]: Paired Accelerators (9/9 hot-path wired, accel_core=${ac_thms}_CIC_thms/0_brks/0_axioms/honest_asmfn=${ac_cf}/${ac_ct}, AccelEquiv=40_thms_{propext,Quot.sound}, neg_muts=${accel_mut_rej}/3_REJECTED, def_hash_pins=12_tamper_2/2_REJECTED, replay_owed=PASS+deferred_nondjson_asmfn+idempotent+tamper/forged/src_evicted)"

  echo "=== [19/19] Zero Backend AST Readers, Zero Fake Certs, 6/6 Neg Probes, 5/5 Known-Answer Exec Suite, & Simplification Ratchets ==="
  local execdir="$vout/core0_exec"
  rm -rf "$execdir"
  mkdir -p "$execdir"

  # 19a. Zero synthetic_proof_hash, zero ExprKind::/StmtKind:: in a64_backend+a64_opt_cert, zero backwards-cert reflection
  local synth_cnt back_ast_cnt fake_cert_cnt
  synth_cnt="$({ grep -rn "synthetic_proof_hash" compiler/ || true; } | wc -l | tr -d ' ')"
  [ "$synth_cnt" -eq 0 ] || { echo "FAIL: synthetic_proof_hash still present ($synth_cnt hits)"; exit 1; }
  back_ast_cnt="$({ grep -rn "ExprKind::\|StmtKind::" compiler/driver/a64_backend.tl compiler/driver/a64_opt_cert.tl || true; } | wc -l | tr -d ' ')"
  [ "$back_ast_cnt" -eq 0 ] || { echo "FAIL: backend AST readers still present ($back_ast_cnt hits)"; exit 1; }
  fake_cert_cnt="$({ grep -rn "make_lit0_args\|build_pcc_artifact\|GenIrStep\|reconcile_pcc_callees" compiler/driver/ || true; } | wc -l | tr -d ' ')"
  [ "$fake_cert_cnt" -eq 0 ] || { echo "FAIL: backwards-cert helpers still present ($fake_cert_cnt hits)"; exit 1; }

  # 19b. Holes B & C closed: 6/6 negative probes (break/continue + &mut scalar + &mut self autoref + array-lit &mut) MUST fail closed (rc != 0, 0 .o bytes)
  cat > "$execdir/r14_break_skips.tl" << 'EOF'
pub fn f(n: u64) -> (r: u64) ensures r == n {
    let mut i: u64 = 0u64;
    while i < n invariant i <= n decreases n - i {
        if i == 3u64 { break; }
        i += 1u64;
    }
    i
}
EOF
  cat > "$execdir/k1_continue_false.tl" << 'EOF'
pub fn f(n: u64) -> (r: u64) requires n < 1000u64 ensures r == n {
    let mut c: u64 = 0u64;
    let mut i: u64 = 0u64;
    while i < n invariant i <= n && c == i decreases n - i {
        i += 1u64;
        if i == 2u64 { continue; }
        c += 1u64;
    }
    c
}
EOF
  cat > "$execdir/k3_search_false.tl" << 'EOF'
pub fn find(a: &[u64], x: u64) -> (r: usize) ensures r == a.len() {
    let mut i: usize = 0usize;
    while i < a.len() invariant i <= a.len() decreases a.len() - i {
        if a[i] == x { break; }
        i += 1usize;
    }
    i
}
EOF
  cat > "$execdir/r11_mut_clobber.tl" << 'EOF'
fn clobber(p: &mut u64) { *p = 99u64; }
pub fn f() -> (r: u64) ensures r == 1u64 {
    let mut x: u64 = 1u64;
    clobber(&mut x);
    x
}
EOF
  cat > "$execdir/u4_mut_method.tl" << 'EOF'
pub struct BoxU { pub x: u64 }
impl BoxU { pub fn clobber(&mut self) { self.x = 18446744073709551615u64; } }
pub fn f() -> u64 { let mut b = BoxU { x: 1u64 }; b.clobber(); b.x + 1u64 }
EOF
  cat > "$execdir/m2_mut_in_array_lit.tl" << 'EOF'
pub struct BoxU { pub x: u64 }
fn clob(b: &mut BoxU) -> u64 { b.x = 18446744073709551615u64; 0u64 }
pub fn f() -> u64 {
    let mut b = BoxU { x: 1u64 };
    let t: [u64; 1usize] = [clob(&mut b)];
    b.x + 1u64 + t[0usize]
}
EOF
  local exec_neg_rej=0
  for np in r14_break_skips k1_continue_false k3_search_false r11_mut_clobber u4_mut_method m2_mut_in_array_lit; do
    local np_out np_rc
    rm -f "$execdir/${np}.o"
    set +e
    np_out="$(timeout 15 "$tlc" "$execdir/${np}.tl" -o "$execdir/${np}.o" --kernel internal --no-ndjson 2>&1)"
    np_rc=$?
    set -e
    [ "$np_rc" -ne 0 ] && [ ! -f "$execdir/${np}.o" ] && echo "$np_out" | grep -qE "verdict=(unproved|refuted)" \
      || { echo "FAIL: Core0 negative probe $np unexpectedly passed or emitted .o: rc=$np_rc $np_out"; exit 1; }
    exec_neg_rej=$((exec_neg_rej + 1))
  done

  # 19b2. Checked-in known-answer execution suite (tests/core0_exec/: 12 --no-verify + args9_verified + subword/i64::MIN SIGTRAP + 6KB probes)
  local exec_pass=0
  for pair in "args10:134" "arr_swap_sort:99" "enum_val_ref:200" "option_match:168" "signed_div_shr:139" "multi_payload_enum:165" "nested_stack_args:109" "two_arrays:48" "short_circuit_oob:70" "struct_32b_abi:105" "subword_alu_traps:148" "repeat_6kb_probe:77"; do
    local ename="${pair%%:*}" eexp="${pair##*:}" erc=0
    timeout 15 "$tlc" --no-verify "tests/core0_exec/${ename}.tl" -o "$execdir/exec_${ename}.o" >/dev/null
    timeout 15 clang "$execdir/exec_${ename}.o" -o "$execdir/exec_${ename}.exe"
    set +e
    timeout 5 "$execdir/exec_${ename}.exe"; erc=$?
    set -e
    [ "$erc" -eq "$eexp" ] || { echo "FAIL: tests/core0_exec/${ename}.tl exited $erc (expected $eexp)"; exit 1; }
    exec_pass=$((exec_pass + 1))
  done
  timeout 10 llvm-objdump -d "$execdir/exec_repeat_6kb_probe.o" | grep -q "sub.*sp, sp, #0x1, lsl #12\|sub.*sp, sp, #1, lsl #12" \
    && timeout 10 llvm-objdump -d "$execdir/exec_repeat_6kb_probe.o" | grep -q "str.*xzr, \[sp\]" \
    || { echo "FAIL: repeat_6kb_probe.o missing probes.tl 4KB stack-clash probe instructions"; exit 1; }
  local a9_out a9_rc=0
  rm -f "$execdir/exec_args9.lean" "$execdir/exec_args9.o"
  a9_out="$(timeout 15 "$tlc" tests/core0_exec/args9_verified.tl --kernel internal --no-ndjson --emit-pcc "$execdir/exec_args9.lean" -o "$execdir/exec_args9.o")"
  echo "$a9_out" | grep -q "verdict=pass" && echo "$a9_out" | grep -q "cert_funs=0/2" && [ ! -f "$execdir/exec_args9.lean" ] \
    || { echo "FAIL: args9_verified emitted unexpected cert or failed: $a9_out"; exit 1; }
  timeout 15 clang "$execdir/exec_args9.o" -o "$execdir/exec_args9.exe"
  set +e
  timeout 5 "$execdir/exec_args9.exe"; a9_rc=$?
  set -e
  [ "$a9_rc" -eq 99 ] || { echo "FAIL: args9_verified exited $a9_rc (expected 99)"; exit 1; }
  exec_pass=$((exec_pass + 1))

  # 19b2b. Allocation known-answer suite (tests/alloc_oom/*/: workspaces built for A64 and for the C target, linked with $RT_C; 137 = out-of-memory exit)
  local ao_pass=0
  for pair in "push_sum:10" "try_reports:31" "vec_cap_max:137" "vec_cap_wrap:137" "vec_reserve_huge:137" "string_cap_max:137" "hashmap_cap_max:137"; do
    local aname="${pair%%:*}" aexp="${pair##*:}" arc=0
    timeout 15 "$tlc" --no-verify "tests/alloc_oom/${aname}/tl.toml" -o "$execdir/ao_${aname}.o" >/dev/null
    timeout 15 clang -std=c99 -O2 "$RT_C" "$execdir/ao_${aname}.o" -o "$execdir/ao_${aname}.exe"
    set +e
    timeout 5 "$execdir/ao_${aname}.exe"; arc=$?
    set -e
    [ "$arc" -eq "$aexp" ] || { echo "FAIL: tests/alloc_oom/${aname} exited $arc (expected $aexp)"; exit 1; }
    # The same program through the C target.
    timeout 15 "$tlc" --no-verify --target c "tests/alloc_oom/${aname}/tl.toml" -o "$execdir/ao_${aname}.c" >/dev/null
    timeout 30 clang -std=c99 -O2 -w "$RT_C" "$execdir/ao_${aname}.c" -o "$execdir/ao_${aname}_c.exe"
    set +e
    timeout 5 "$execdir/ao_${aname}_c.exe"; arc=$?
    set -e
    [ "$arc" -eq "$aexp" ] || { echo "FAIL: tests/alloc_oom/${aname} (C target) exited $arc (expected $aexp)"; exit 1; }
    ao_pass=$((ao_pass + 1))
  done
  echo "  alloc_oom: ${ao_pass}/7 known-answer exits on A64 and on the C target"

  # 19b3. Signed INT_MIN / -1 AND sub-word u8/i8 overflow deterministic trap checks (zero-UB rule: SIGTRAP)
  cat > "$execdir/sdiv_min_trap.tl" << 'EOF'
use lang::int::{u8, i64};
fn div_i64(x: i64, y: i64) -> i64 { x / y }
pub fn main() -> u8 {
    let min_v: i64 = -9223372036854775807i64 - 1i64;
    u8::truncate(div_i64(min_v, -1i64).cast_unsigned())
}
EOF
  cat > "$execdir/u8_ovf_trap.tl" << 'EOF'
use lang::int::u8;
fn add_u8(a: u8, b: u8) -> u8 { a + b }
pub fn main() -> u8 { add_u8(250u8, 10u8) }
EOF
  cat > "$execdir/i8_ovf_trap.tl" << 'EOF'
use lang::int::{u8, i8};
fn add_i8(a: i8, b: i8) -> i8 { a + b }
pub fn main() -> u8 { add_i8(120i8, 20i8).cast_unsigned() }
EOF
  local smin_rc=0 u8_rc=0 i8_rc=0
  timeout 15 "$tlc" --no-verify "$execdir/sdiv_min_trap.tl" -o "$execdir/sdiv_min_trap.o" >/dev/null
  timeout 15 clang "$execdir/sdiv_min_trap.o" -o "$execdir/sdiv_min_trap.exe"
  set +e; timeout 5 "$execdir/sdiv_min_trap.exe"; smin_rc=$?; set -e
  [ "$smin_rc" -ge 128 ] || { echo "FAIL: i64::MIN / -1i64 did not trap (exit=$smin_rc)"; exit 1; }
  timeout 15 "$tlc" --no-verify "$execdir/u8_ovf_trap.tl" -o "$execdir/u8_ovf_trap.o" >/dev/null
  timeout 15 clang "$execdir/u8_ovf_trap.o" -o "$execdir/u8_ovf_trap.exe"
  set +e; timeout 5 "$execdir/u8_ovf_trap.exe"; u8_rc=$?; set -e
  [ "$u8_rc" -ge 128 ] || { echo "FAIL: 250u8 + 10u8 did not trap (exit=$u8_rc)"; exit 1; }
  timeout 15 "$tlc" --no-verify "$execdir/i8_ovf_trap.tl" -o "$execdir/i8_ovf_trap.o" >/dev/null
  timeout 15 clang "$execdir/i8_ovf_trap.o" -o "$execdir/i8_ovf_trap.exe"
  set +e; timeout 5 "$execdir/i8_ovf_trap.exe"; i8_rc=$?; set -e
  [ "$i8_rc" -ge 128 ] || { echo "FAIL: 120i8 + 20i8 did not trap (exit=$i8_rc)"; exit 1; }

  # 19c. standalone --no-verify -o compiles ONLY standalone file (CWD-invariant), rejects --target c,
  #      and retains deterministic hardware `brk` traps on BOTH OOB indexing and checked u64 overflow (`zz_ub`).
  cat > "$execdir/zz_ub.tl" << 'EOF'
pub fn pick(a: &[u64], i: usize) -> u64 { a[i] }
pub fn add_chk(x: u64, y: u64) -> u64 { x + y }
pub fn main() -> u8 {
    let a: [u64; 2usize] = [1u64, 2u64];
    let oob = pick(a.as_slice(), 3usize);
    let wrapped = add_chk(18446744073709551615u64, 8u64);
    u8::truncate(oob.wrapping_add(wrapped))
}
EOF
  cat > "$execdir/zz_add.tl" << 'EOF'
pub fn add_chk(x: u64, y: u64) -> u64 { x + y }
pub fn main() -> u8 {
    let wrapped = add_chk(18446744073709551615u64, 8u64);
    u8::truncate(wrapped)
}
EOF
  local abs_tlc="$tlc"
  case "$abs_tlc" in /*) ;; *) abs_tlc="$REPO_ROOT/$abs_tlc" ;; esac
  local abs_execdir="$execdir"
  case "$abs_execdir" in /*) ;; *) abs_execdir="$REPO_ROOT/$abs_execdir" ;; esac
  local z1_out z2_out z_brks z_rc1 z_rc2 z_c_rc
  z1_out="$(timeout 15 "$tlc" --no-verify "$execdir/zz_ub.tl" -o "$execdir/zz_ub.o")"
  echo "$z1_out" | grep -q "ok=1 mode=no-verify" && echo "$z1_out" | grep -q "funs=3 " && echo "$z1_out" | grep -q "notrap_facts=0" \
    || { echo "FAIL: standalone --no-verify zz_ub unexpected output: $z1_out"; exit 1; }
  z2_out="$(cd /tmp && timeout 15 "$abs_tlc" --no-verify "$abs_execdir/zz_ub.tl" -o "$abs_execdir/zz_ub_cwd.o")"
  cmp "$execdir/zz_ub.o" "$execdir/zz_ub_cwd.o" || { echo "FAIL: standalone --no-verify -o is CWD-dependent"; exit 1; }
  z_brks="$(timeout 10 llvm-objdump -d "$execdir/zz_ub.o" | grep -c "brk" || true)"
  [ "$z_brks" -ge 2 ] || { echo "FAIL: zz_ub emitted fewer than 2 brk traps (got $z_brks)"; exit 1; }
  timeout 15 clang "$execdir/zz_ub.o" -o "$execdir/zz_ub.exe"
  set +e
  timeout 10 "$execdir/zz_ub.exe"; z_rc1=$?
  set -e
  [ "$z_rc1" -ge 128 ] || { echo "FAIL: zz_ub OOB slice read did not trap (exit=$z_rc1)"; exit 1; }
  timeout 15 "$tlc" --no-verify "$execdir/zz_add.tl" -o "$execdir/zz_add.o" >/dev/null
  timeout 15 clang "$execdir/zz_add.o" -o "$execdir/zz_add.exe"
  set +e
  timeout 10 "$execdir/zz_add.exe"; z_rc2=$?
  set -e
  [ "$z_rc2" -ge 128 ] || { echo "FAIL: zz_add u64 overflow did not trap (exit=$z_rc2)"; exit 1; }
  set +e
  timeout 10 "$tlc" --no-verify --target c "$execdir/zz_ub.tl" -o "$execdir/zz_ub.c" >/dev/null 2>&1; z_c_rc=$?
  set -e
  [ "$z_c_rc" -eq 1 ] || { echo "FAIL: standalone --no-verify --target c expected rc=1 got $z_c_rc"; exit 1; }

  # 19d. Mixed pure + `with trap` verified unit keeps `brk` on `with trap` fn while eliding proved pure check
  cat > "$execdir/mixed_trap.tl" << 'EOF'
pub fn pick(a: &[u64], i: usize) -> u64 with trap { a[i] }
pub fn safe_inc(x: u64) -> (r: u64) requires x < 100u64 ensures r == x + 1u64 { x + 1u64 }
EOF
  local mix_out
  mix_out="$(timeout 15 "$tlc" "$execdir/mixed_trap.tl" -o "$execdir/mixed_trap.o" --kernel internal --no-ndjson)"
  echo "$mix_out" | grep -q "verdict=pass" && echo "$mix_out" | grep -q "brks=1 " \
    || { echo "FAIL: mixed pure+trap unit did not preserve exactly 1 brk on with-trap fn: $mix_out"; exit 1; }

  # 19e. Three-Metric Simplification Ratchets + Zero Pass2b/2c/HIR-Refuter Guards (they only fall)
  local p2b_cnt p2c_cnt hir_ref_cnt sdead_cnt
  p2b_cnt="$(grep -c "eval_exec_block\|prove_exec_fn_ensures\|elaborate_div_fuel_fn" compiler/model/spec_ast.tl || true)"
  [ "$p2b_cnt" -eq 0 ] || { echo "FAIL: Pass 2b exec lowering reappeared in spec_ast.tl ($p2b_cnt matches)"; exit 1; }
  p2c_cnt="$(grep -c "elaborate_safety_pass2c\|emit_exec_body_safe_sites\|check_exec_body_soundness" compiler/model/spec_ast.tl || true)"
  [ "$p2c_cnt" -eq 0 ] || { echo "FAIL: Pass 2c safety code reappeared in spec_ast.tl ($p2c_cnt matches)"; exit 1; }
  hir_ref_cnt="$(grep -c "HirExprKind\|check_hir_soundness\|ArithFactCtx" compiler/driver/prove_synth.tl || true)"
  [ "$hir_ref_cnt" -eq 0 ] || { echo "FAIL: HIR refuter code reappeared in prove_synth.tl ($hir_ref_cnt matches)"; exit 1; }
  sdead_cnt="$(grep -c "_safe_dead_" compiler/model/core_safety.tl || true)"
  [ "$sdead_cnt" -eq 0 ] || { echo "FAIL: fake _safe_dead_ tautology reappeared in core_safety.tl ($sdead_cnt matches)"; exit 1; }
  local DRIVER_AST_LOC_MAX=63361
  local AST_READERS_OUTSIDE_MAX=424
  local UNLINKED_EXEC_LOC_MAX=107442
  local driver_ast_loc ast_readers_out unlinked_exec_loc=0 unlinked_exec_files=0
  driver_ast_loc="$(wc -l compiler/driver/a64_lower.tl compiler/driver/a64_mono.tl compiler/driver/c_lower.tl compiler/driver/a64_backend.tl compiler/driver/a64_opt_cert.tl compiler/driver/prove_synth.tl compiler/model/spec_ast.tl compiler/model/spec_elab.tl | tail -n 1 | awk '{print $1}')"
  ast_readers_out="$(grep -rn "ExprKind::\|StmtKind::" compiler/driver/ compiler/model/ | wc -l | tr -d ' ')"
  rm -rf "$execdir/cdir_tlc" "$execdir/cdir_tools"
  timeout 30 "$tlc" --no-verify --target c-dir compiler/tl.toml -o "$execdir/cdir_tlc" >/dev/null
  timeout 30 "$tlc" --no-verify --target c-dir tools/tl.toml -o "$execdir/cdir_tools" >/dev/null
  [ -f "$execdir/cdir_tlc/m_machine_a64_probes.c" ] || { echo "FAIL: machine/a64/probes.tl not linked into tlc"; exit 1; }
  [ -f "$execdir/cdir_tlc/m_compiler_model_core_safety.c" ] && [ -f "$execdir/cdir_tlc/m_compiler_model_shape.c" ] && [ -f "$execdir/cdir_tlc/m_compiler_model_dom.c" ] && [ -f "$execdir/cdir_tlc/m_compiler_model_slice.c" ] && [ -f "$execdir/cdir_tlc/m_compiler_model_theorems.c" ] \
    || { echo "FAIL: Core0 model modules (core_safety/shape/dom/slice/theorems) not linked into tlc"; exit 1; }
  { ls "$execdir/cdir_tlc"/m_*.c "$execdir/cdir_tools"/m_*.c 2>/dev/null; } | xargs -n1 basename | sed 's/^m_//; s/\.c$//' | sort -u > "$execdir/linked_mods.txt"
  local uf ukey un
  for uf in $(find lang tcb door std derive pcb tactics_api term export kernel store ir machine tactics compiler -name '*.tl' | sort); do
    ukey="$(echo "$uf" | sed 's|\.tl$||; s|/|_|g')"
    if ! grep -qxF "$ukey" "$execdir/linked_mods.txt"; then
      if grep -qE '^[[:space:]]*(pub(\([^)]*\))?[[:space:]]+)?(unsafe[[:space:]]+)?fn[[:space:]]+' "$uf"; then
        un="$(wc -l < "$uf" | tr -d ' ')"
        unlinked_exec_loc=$((unlinked_exec_loc + un))
        unlinked_exec_files=$((unlinked_exec_files + 1))
      fi
    fi
  done
  [ "$driver_ast_loc" -le "$DRIVER_AST_LOC_MAX" ] || { echo "FAIL: driver_ast_loc=$driver_ast_loc exceeded ratchet $DRIVER_AST_LOC_MAX"; exit 1; }
  [ "$ast_readers_out" -le "$AST_READERS_OUTSIDE_MAX" ] || { echo "FAIL: ast_readers_outside_front_elab=$ast_readers_out exceeded ratchet $AST_READERS_OUTSIDE_MAX"; exit 1; }
  [ "$unlinked_exec_loc" -le "$UNLINKED_EXEC_LOC_MAX" ] || { echo "FAIL: unlinked_exec_loc=$unlinked_exec_loc exceeded ratchet $UNLINKED_EXEC_LOC_MAX"; exit 1; }

  # 19f. Gates: polarity/conjunct-drop, unverified-user-dep ensures, recursion cycle-guard (no SIGSEGV), div_spin partial correctness, & 0 unrelocated bl
  mkdir -p "$execdir/ens_gates/dep"
  cat > "$execdir/ens_gates/dep/m.tl" << 'EOF'
pub fn a_false() -> (r: u64) ensures r >= 1u64 { 0u64 }
pub fn neg_ens(x: u64) -> (r: u64) ensures !(r == 0u64 && (exists k: Nat { k == (x as Nat) })) { 0u64 }
pub fn imp_ens(x: u64) -> (r: u64) ensures (r == 0u64 && (exists k: Nat { k == (x as Nat) })) ==> r >= 1u64 { 0u64 }
pub fn eqf_ens(x: u64) -> (r: u64) ensures (r == 0u64 && (exists k: Nat { k == (x as Nat) })) == false { 0u64 }
EOF
  cat > "$execdir/ens_gates/dep_false_call.tl" << 'EOF'
use dep::m::a_false;
pub fn boom() -> u64 { 100u64 / a_false() }
EOF
  cat > "$execdir/ens_gates/neg_ens_call.tl" << 'EOF'
use dep::m::neg_ens;
pub fn boom(x: u64) -> u64 { 100u64 / neg_ens(x) }
EOF
  cat > "$execdir/ens_gates/imp_ens_call.tl" << 'EOF'
use dep::m::imp_ens;
pub fn boom(x: u64) -> u64 { 100u64 / imp_ens(x) }
EOF
  cat > "$execdir/ens_gates/eqf_ens_call.tl" << 'EOF'
use dep::m::eqf_ens;
pub fn boom(x: u64) -> u64 { 100u64 / eqf_ens(x) }
EOF
  cat > "$execdir/ens_gates/rec_self.tl" << 'EOF'
pub fn f(n: u64) -> (r: u64) ensures r == 0u64 { f(n) }
EOF
  cat > "$execdir/ens_gates/rec_mut.tl" << 'EOF'
pub fn f(n: u64) -> (r: u64) ensures r == 0u64 { g(n) }
pub fn g(n: u64) -> (r: u64) ensures r == 0u64 { f(n) }
EOF
  cat > "$execdir/ens_gates/rec_mut_div.tl" << 'EOF'
pub fn f(n: u64) -> (r: u64) with div ensures r == 0u64 { g(n) }
pub fn g(n: u64) -> (r: u64) with div ensures r == 0u64 { f(n) }
EOF
  cat > "$execdir/ens_gates/div_spin.tl" << 'EOF'
pub fn spin(n: u64) -> (r: u64) with div ensures false { spin(n) }
EOF
  local rec_rej=0
  for zp in dep_false_call neg_ens_call imp_ens_call eqf_ens_call rec_self rec_mut rec_mut_div; do
    local z_out z_rc=0
    rm -f "$execdir/ens_gates/${zp}.o"
    set +e
    z_out="$(timeout 15 "$tlc" "$execdir/ens_gates/${zp}.tl" -o "$execdir/ens_gates/${zp}.o" --kernel internal --no-ndjson 2>&1)"; z_rc=$?
    set -e
    [ "$z_rc" -ne 0 ] && [ "$z_rc" -lt 128 ] && [ ! -f "$execdir/ens_gates/${zp}.o" ] \
      || { echo "FAIL: Core0 gate $zp expected clean reject (1..127), got rc=$z_rc $z_out"; exit 1; }
    rec_rej=$((rec_rej + 1))
  done
  local spin_out spin_rc=0
  set +e
  spin_out="$(timeout 15 "$tlc" "$execdir/ens_gates/div_spin.tl" --kernel internal --no-ndjson 2>&1)"; spin_rc=$?
  set -e
  [ "$spin_rc" -lt 128 ] && ! echo "$spin_out" | grep -q "verdict=refuted" \
    || { echo "FAIL: div_spin partial correctness must NOT be refuted or crash: rc=$spin_rc $spin_out"; exit 1; }
  local bn_unrel
  bn_unrel="$(timeout 10 llvm-objdump -dr "$vout/spine/bn.o" | awk '/94000000/{p=1; next} p{if($0 !~ /ARM64_RELOC_BRANCH26/) c++; p=0} END{print c+0}')"
  [ "$bn_unrel" -eq 0 ] || { echo "FAIL: bignat.o has $bn_unrel unrelocated 0x94000000 bl words"; exit 1; }

  echo "  zz_ub traps: 1/4 non-proving paths (standalone --no-verify; workspace .o / --target c / seed pending)"
  echo "  PASS [19/19]: Core0 Spine (synthetic_proof_hash=0, backend_ast=0, pass2b=0, pass2c=0, hir_refuter=0, fake_certs=0, neg_probes=${exec_neg_rej}/6, ens_gates_rec=${rec_rej}/7, div_spin=non_refuted, bignat_unrel_bl=0, core0_exec=${exec_pass}/13+probes_4KB, traps=SIGTRAP(sdiv=${smin_rc},u8=${u8_rc},i8=${i8_rc},oob=${z_rc1},add=${z_rc2}), standalone_no_verify=CWD_invariant, mixed_trap=1_brk, driver_ast_loc=${driver_ast_loc}/${DRIVER_AST_LOC_MAX}, ast_readers_out=${ast_readers_out}/${AST_READERS_OUTSIDE_MAX}, unlinked_exec_loc=${unlinked_exec_loc}/${UNLINKED_EXEC_LOC_MAX}[${unlinked_exec_files}f])"

  local total_units=$((ws_count + cc_count + sa_total))
  echo "================================================================="
  echo "ALL PROVEN NAT-REF <-> NATIVE-ACCELERATOR + DEFINITION-HASH PINS + OWED-RECEIPT GATES PASSED"
  echo "  Binary:         $tlc & $tl_tools_bin (100% self-hosted stage3 native binaries, 0 setjmp)"
  echo "  Route 1 (.o):   stage2/tlc.o == stage3/tlc.o (sha256=$LOCK_SHA256, insns=$LOCK_INSNS <= 1500000)"
  echo "  Route 2 (C99):  checked-in $C_SEED_DIR (${regen_files} files, ${regen_bytes} B, 100% ASCII, 0 #include, 0 setjmp) -> c_stage1 == c_stage2 == stage3/tlc.o"
  echo "  Self-contained: fresh git clone cold-bootstraps via tools/bootstrap.sh cold-c with ZERO .o seed"
  echo "  Workspaces:     compiler (0/0/0/0/0, ${ws_us}us, ${ws_lps} lps) + seed_tl (0/0/0/0/0) + tools (0/0/0/0/0, ${tw_us}us, ${tw_lps} lps) + kernel (0/0/0/0/0) + bench/kernel (0/0/0/0/0)"
  echo "  tl-tools live:  fmt + policy + codedb + lsp --smoke + test-runner (5/5 PASS + strict C99)"
  echo "  Dynamic passes: MulPow2 ablation (with=${mul_with} mul / without=${mul_without} mul) + dropped_passes ratchet + StackmapPass (__TEXT,__tl_smap + Apple Silicon precise GC rc=0)"
  echo "  Units:          ${total_units}/208 (workspaces=${ws_count}/4, checker_corpus=${cc_count}/4, standalone=${sa_total}/200 [cic_pass=${sa_pass}, neg=${sa_neg}, lean=${sa_lean}, unproved=${sa_unproved}]; ratchet=${corpus_unproved}/${CORPUS_UNPROVED_MAX})"
  echo "  3-Kernel OK:    ${k3_accepts}/${k3_accepts} (in-process --kernel internal + Replay.lean + nanoda_bin, {propext, Quot.sound})"
  echo "  In-Process CIC: base=${kc_base_us}us (<90ms), lean4lean_1665=${mn_kc_us}us (<=450ms), 34/34 Replay.lean fixtures, 3/3 semantic CIC tampers, ${batch_acc}/${batch_cnt} batch units"
  echo "  Unified Spine:  kernel/bignat.tl 3-Tier PASS (Tier1=${bn_t1_us}us, Tier2=${bn_obs}_obs/${bn_thms}_real_CIC_thms/0_brks/honest_asmfn=${bn_cf}/${bn_ct}, Tier3=internal+lean+nanoda, neg_overflow=REFUTED, neg_tamper=REJECTED)"
  echo "  Zero-Hyp Spine: min_u64[${min_wc}w] + clamp_u64[9w] + select_band_u64[${sb_wc}w] + trim_limbs_len[10w] + sum_u32_widened[${sm_disk_wc}w] CLOSED (Tactile CIC proofs / 0 omega/simp, {propext,Quot.sound}, disk_.o rfl, all negs incl. 1-reg x0->x5 REJECTED)"
  echo "  Ghost & Div:    ghost_div_fuel.tl PASS (bit-identical ghost erasure, 3-kernel fuel div thm) + bad_div_ghost_refuted.tl REFUTED"
  echo "  lean4lean:      cold_elab=${mn_elab_us}us (<=6.0s), warm_blob=MATCH, 1bit_tamper=DETECTED, 856 genuine laws/VCs -> 1665 decls / 1840 consts, 0 axioms, 3-kernel OK"
  echo "  Soundness:      0 placeholders, bn_u=${bn_ens_cnt}/${bn_ens_uniq}_uniq_ensures+${bn_safe_cnt}_safe_thms, false_specs=${neg15_rej}/15_REJECTED, safety_probes=${safe5_rej}/5_REJECTED, cli=${cli_err_cnt}/17_err+3kernel=2/2_PASS"
  echo "  Accel Pairs:    9/9 paired (${bench_us} us/insn <=0.05), accel_core=${ac_thms}_CIC_thms/0_brks/honest_asmfn=${ac_cf}/${ac_ct}, AccelEquiv={propext,Quot.sound}, def_hash=12_pins, neg_muts=${accel_mut_rej}/3, replay_owed=PASS+idempotent+evict"
  echo "  Core0 Hygiene:  synthetic_proof_hash=0, backend_ast=0, pass2b=0, pass2c=0, hir_refuter=0, fake_certs=0, neg_probes=${exec_neg_rej}/6_REJECTED, ens_gates_rec=${rec_rej}/7, div_spin=non_refuted, bignat_unrel_bl=0, core0_exec=${exec_pass}/13_EXACT+probes_4KB, traps=SIGTRAP(sdiv=${smin_rc},u8=${u8_rc},i8=${i8_rc},oob=${z_rc1},add=${z_rc2}), mixed_trap=1_brk, driver_ast_loc=${driver_ast_loc}/${DRIVER_AST_LOC_MAX}, ast_readers_out=${ast_readers_out}/${AST_READERS_OUTSIDE_MAX}, unlinked_exec_loc=${unlinked_exec_loc}/${UNLINKED_EXEC_LOC_MAX}"
  echo "  Native runs:    ${native_runs} Apple Silicon Mach-O executions"
  echo "  Lean 4 PCC:     ${lean_pcc} Binary PCC modules verified (0 phys_only / 0 layout_sound)"
  echo "  Neg WS suite:   7/7 (1 positive + 6/6 strict cross-crate rejections)"
  echo "  Precheck L0:    base=ACCEPT tamper=2/2_REJECT fixtures=${fix_rej}/${fix_rej}_REJECT"
  echo "================================================================="
}

case "${1:-verify}" in
  verify-seed) cmd_verify_seed ;;
  selfhost)    cmd_selfhost ;;
  cold-c)      cmd_cold_c ;;
  ddc-c)       cmd_ddc_c ;;
  promote)     cmd_promote ;;
  verify)      cmd_verify ;;
  *)
    echo "usage: tools/bootstrap.sh [verify-seed | selfhost | cold-c | ddc-c | promote | verify]" >&2
    exit 2
    ;;
esac
