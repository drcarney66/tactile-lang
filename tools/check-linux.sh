#!/usr/bin/env bash
# x86_64 Linux check gate for Tactile: the parts of `tools/bootstrap.sh verify` that
# can run without arm64, run in parallel and fail-closed.
#
#   tools/check-linux.sh [--known] [--jobs N] [--only REGEX]
#
# Every test ends as PASS, FAIL, XFAIL or SKIP; exit 0 iff there is no FAIL.
#   tools/check-linux.expected.tsv  tolerated results (id, xfail|skip, exact diagnostic, reason).
#                                   A listed test that passes, or fails differently, is a FAIL.
#   tools/check-linux.known.tsv     failures of the baseline, read only with --known, so that
#                                   the remaining FAILs are the ones a change introduced.
#   --only REGEX                    run matching test ids only (debugging; not a gate).
#   --tlc PATH                      with --only: test this compiler instead of building the
#                                   stages, and keep tl_replay and the Lean libraries between
#                                   runs (tools/quickbuild.sh makes one). Not a gate.
# Results: build/check-linux/results.tsv, one log per test in build/check-linux/t/<id>/log.
#
# Not a gate on x86: the arm64 Mach-O back end. Native code is exercised through
# `--target c`; the arm64 Lean certificates are still emitted and checked.
set -uo pipefail

REPO_ROOT="$(CDPATH= cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT" || exit 1

OUT="build/check-linux"
BASE="tcb/checker/base/init_closure.ndjson"
EXPECTED="tools/check-linux.expected.tsv"
KNOWN="tools/check-linux.known.tsv"
RT_C="std/os/rt/tl_rt_posix.c"
SEED_FLAGS="-std=c99 -O2 -pedantic-errors -Wall -Wextra -Werror"

JOBS="$(nproc)"
ONLY=""
QUICK_TLC=""
USE_KNOWN=0
while [ $# -gt 0 ]; do
  case "$1" in
    --jobs) JOBS="$2"; shift 2 ;;
    --only) ONLY="$2"; shift 2 ;;
    --tlc) QUICK_TLC="$2"; shift 2 ;;
    --known) USE_KNOWN=1; shift ;;
    *) echo "usage: tools/check-linux.sh [--known] [--jobs N] [--only REGEX [--tlc PATH]]" >&2; exit 2 ;;
  esac
done
if [ -n "$QUICK_TLC" ]; then
  [ -n "$ONLY" ] || { echo "check-linux: --tlc needs --only" >&2; exit 2; }
  OUT="build/quick-check"
  QUICK_TLC="$(realpath "$QUICK_TLC")" || exit 2
fi

# ---- Preflight ----------------------------------------------------------------------------------

preflight_fail() { echo "check-linux: FAIL (preflight): $*" >&2; exit 1; }

[ "$(uname -s) $(uname -m)" = "Linux x86_64" ] || preflight_fail "needs x86_64 Linux, got $(uname -s) $(uname -m)"
missing=""
for tool in clang lean leanc nanoda_bin llvm-objdump python3 sha256sum diff awk sed find xargs timeout; do
  command -v "$tool" >/dev/null 2>&1 || missing="$missing $tool"
done
[ -n "${TL_LEAN4LEAN:-}" ] || missing="$missing TL_LEAN4LEAN" # flake.nix
if [ -n "$missing" ]; then
  [ -z "${TL_CHECK_IN_NIX:-}" ] && command -v nix >/dev/null 2>&1 || preflight_fail "missing tools:$missing"
  export TL_CHECK_IN_NIX=1
  again=(--jobs "$JOBS")
  [ -z "$ONLY" ] || again+=(--only "$ONLY")
  [ "$USE_KNOWN" = 0 ] || again+=(--known)
  [ -z "$QUICK_TLC" ] || again+=(--tlc "$QUICK_TLC")
  exec nix develop "$REPO_ROOT" --command bash tools/check-linux.sh "${again[@]}"
fi
lean_want="$(sed 's/.*:v//' lean-toolchain)"
lean --version | grep -qF "version $lean_want," || preflight_fail "lean $lean_want required (lean-toolchain)"
ulimit -s unlimited || preflight_fail "cannot set ulimit -s unlimited (tlc needs it)"

# Nothing from an earlier run or from the caller's environment may be reused.
unset TL_REPLAY TL_REPLAY_BIN TL_NANODA TL_LEAN TL_LEANC TL_LEANGEN TL_LEAN_PATH TL_PROOF_STORE LEAN_PATH
if [ -n "$QUICK_TLC" ]; then rm -rf "$OUT/t" "$OUT/tmp" "$OUT/pass.lock" build/pass_cache
else rm -rf "$OUT" build/pass_cache
fi
mkdir -p "$OUT/t" "$OUT/bin" "$OUT/tmp"
export TMPDIR="$REPO_ROOT/$OUT/tmp"
export TL_REPLAY_BIN="$REPO_ROOT/$OUT/bin/tl_replay"
TL_NANODA="$(command -v nanoda_bin)"
export TL_NANODA
LEAN_DIR="$OUT/lean"
# tlc checks certificates with Lean against these libraries (t_oleans), never build/lean_out.
export TL_LEAN_PATH="$REPO_ROOT/$LEAN_DIR"
TLC_SEED="$OUT/seed/tlc_seed"
TLC="$OUT/stage2/tlc"
[ -z "$QUICK_TLC" ] || TLC="$QUICK_TLC"
RUNSIG="$OUT/bin/runsig"
FUZZ_JOBS=$((JOBS < 4 ? JOBS : 4))
START=$SECONDS

# ---- Helpers used inside tests ------------------------------------------------------------------
# A test is a function run in its own `set -e` subshell with $T as scratch directory.
# `fail` records the observed behaviour as the test's diagnostic.

tmo() { timeout -k 5 "$@"; }
fail() { local m="$*"; printf 'FAIL-DIAG: %s\n' "${m//[$'\t\n']/ }" >&2; exit 1; }
# cap LOG CMD...: run CMD with all output in LOG and its exit status in RC.
cap() { local log="$1"; shift; RC=0; "$@" >"$log" 2>&1 || RC=$?; }

# summary LOG RC: one stable line saying what a tlc run did.
summary() {
  [ -f "$1" ] || { echo "rc=$2 no output"; return 0; }
  awk -v rc="$2" '
    /^HIST / { s = $0; sub(/^HIST /, "", s); hist = hist " [" s "]" }
    /verdict=/ { v = $0 }
    /^error/ && err == "" { err = $0 }
    /^DIAG-ERR|TL_ERR|assertion|panicked/ && err == "" { err = $0 }
    END {
      if (v != "") {
        out = v; sub(/.*verdict=/, "verdict=", out); sub(/ .*/, "", out)
        if (v ~ /detail=/) { d = v; sub(/.*detail=/, "detail=", d); sub(/ (kernels|ndjson|us|records)=.*/, "", d); out = out " " d }
        out = out hist
      } else if (err != "") out = substr(err, 1, 300)
      else out = "no verdict"
      print "rc=" rc " " out
    }' "$1" | sed -e "s|$REPO_ROOT/||g" -e "s|$T/|@T/|g"
}
died() { fail "$(summary "$1" "$2")"; }

WS_ZERO='lex_errs=0 parse_errs=0 use_unres=0 pipe_miss=0 tac_miss=0 res_errs=0 ty_errs=0 loan_errs=0 brw_errs=0 c8_errs=0'
# ws_clean TARGET: `--no-verify` accepts TARGET with every front-end counter at zero.
# It proves nothing, so the verdict is `unverified`, never `pass`.
ws_clean() {
  cap "$T/check" tmo 300 "$TLC" --no-verify "$1"
  local line
  line="$(grep -m1 '^WS_CHECK ' "$T/check" || true)"
  [[ "$RC" == 0 && "$line" == *" verdict=unverified "* && "$line" == *"$WS_ZERO"* ]] || died "$T/check" "$RC"
}

# Calls between `--file` files are verified against the contracts the same run verifies, and only
# those: a false, unchosen or merely same-named contract is never assumed.
t_kernel_file_links() {
  local u='use lang::int::u32;'
  printf '[package]\nname = "file_links"\nversion = "0.1.0"\nkind = "lib"\nentry = "lib.tl"\n\n[dependencies]\nlang = { path = "%s/lang" }\nstd = { path = "%s/std" }\n' "$REPO_ROOT" "$REPO_ROOT" > "$T/tl.toml"
  printf 'mod %s;\n' callee calls overpre stale crossed fields liar believer mine stdmin stdspec ping pong writes poked > "$T/lib.tl"
  cat > "$T/callee.tl" <<'TL'
use lang::int::u32;

pub struct A { pub n: u32 }
pub struct B { pub n: u32 }

impl A {
    pub fn get(&self) -> (r: u32)
        ensures r == 1u32
    { 1u32 }
    pub fn read(&self) -> (r: u32)
        ensures r == self.n
    { self.n }
    pub fn bump(&mut self)
        requires self.n < 9u32
        ensures self.n == old(self).n + 1u32
    { self.n += 1u32; }
}

impl B {
    pub fn get(&self) -> (r: u32)
        ensures r == 2u32
    { 2u32 }
}

pub fn inc(x: u32) -> (r: u32)
    requires x < 100u32
    ensures r == x + 1u32
{ x + 1u32 }

pub fn keep(x: u32, ghost k: u32) -> (r: u32)
    requires x == k
    ensures r == k
{ x }
TL
  cat > "$T/calls.tl" <<'TL'
use lang::int::u32;
use crate::callee::{A, B, inc, keep};

pub fn reads(a: &A) -> (r: u32)
    ensures r == a.n
{ a.read() }

pub fn both(a: &A, b: &B) -> (r: u32)
    ensures r == 3u32
{ a.get() + b.get() }

pub fn bumps(c: &mut A)
    requires c.n == 0u32
    ensures c.n == 2u32
{ c.bump(); A::bump(c); }

pub fn chain() -> (r: u32)
    ensures r == 5u32
{ inc(keep(4u32, ghost 4u32)) }
TL
  printf '%s\nuse crate::callee::inc;\n\npub fn over() -> u32 { inc(200u32) }\n' "$u" > "$T/overpre.tl"
  printf '%s\nuse crate::callee::A;\n\npub fn stale(c: &mut A)\n    requires c.n == 5u32\n    ensures c.n == 5u32\n{ c.bump(); }\n' "$u" > "$T/stale.tl"
  printf '%s\nuse crate::callee::B;\n\npub fn crossed(b: &B) -> (r: u32)\n    ensures r == 1u32\n{ b.get() }\n' "$u" > "$T/crossed.tl"
  printf '%s\nuse crate::callee::A;\n\npub fn fields(a: &A)\n    ensures a.n == a.n + 1u32\n{ let _ = a.read(); }\n' "$u" > "$T/fields.tl"
  printf '%s\n\npub fn seven() -> (r: u32)\n    ensures r == 8u32\n{ 7u32 }\n' "$u" > "$T/liar.tl"
  printf '%s\nuse crate::liar::seven;\n\npub fn believer() -> (r: u32)\n    ensures r == 8u32\n{ seven() }\n' "$u" > "$T/believer.tl"
  printf '%s\n\npub fn min(a: u32, b: u32) -> (r: u32)\n    ensures r == 0u32\n{ 0u32 }\n' "$u" > "$T/mine.tl"
  printf '%s\nuse std::cmp::min;\n\npub fn low() -> (r: u32)\n    ensures r == 0u32\n{ min(3u32, 5u32) }\n' "$u" > "$T/stdmin.tl"
  printf '%s\nuse std::cmp::min;\n\npub fn claim() -> (r: u32)\n    ensures r == min(3u32, 5u32)\n{ 0u32 }\n' "$u" > "$T/stdspec.tl"
  # Measured, so the crate has no `div`: the walk of one file does not check the other's measure.
  printf '%s\nuse crate::pong::pong;\n\npub fn ping(x: u32) -> u32 decreases x { pong(x) }\n' "$u" > "$T/ping.tl"
  printf '%s\nuse crate::ping::ping;\n\npub fn pong(x: u32) -> u32 decreases x { ping(x) }\n' "$u" > "$T/pong.tl"
  # A field of a struct from another file, written through `&mut` by an unchosen callee.
  printf '%s\n\npub struct Q { pub x: u32 }\n\npub fn poke(q: &mut Q) { q.x = 7u32; }\n' "$u" > "$T/writes.tl"
  printf '%s\nuse crate::writes::{Q, poke};\n\npub fn poked(r: &mut Q) {\n    let u = r.x;\n    poke(r);\n    assert(r.x == u);\n}\n' "$u" > "$T/poked.tl"
  local run=("$T/tl.toml" --kernel internal --no-ndjson)
  tlc_want 0 'verdict=pass' "${run[@]}" --file callee.tl --file calls.tl
  tlc_want 3 'the `requires` of a function outside this unit is not checked' "${run[@]}" --file calls.tl
  tlc_want 1 'proof failed for law `over_safe_pre_0`' "${run[@]}" --file callee.tl --file overpre.tl
  tlc_want 1 'proof failed for law `stale_safe_' "${run[@]}" --file callee.tl --file stale.tl
  tlc_want 1 'proof failed for law `crossed`' "${run[@]}" --file callee.tl --file crossed.tl
  tlc_want 1 'proof failed for law `fields' "${run[@]}" --file callee.tl --file fields.tl
  tlc_want 3 'verdict=refuted detail=seven.ensures' "${run[@]}" --file liar.tl --file believer.tl
  tlc_want 1 'unsupported extern call in low: min' "${run[@]}" --file mine.tl --file stdmin.tl
  tlc_want 1 'unexpressible ensures in claim' "${run[@]}" --file mine.tl --file stdspec.tl
  tlc_want 3 'a recursion through calls between files is not checked to end' "${run[@]}" --file ping.tl --file pong.tl
  tlc_want 1 'proof failed for law `poked_safe_assert_0`' "${run[@]}" --file poked.tl
}
# tlc_want RC SUBSTRING ARGS...: tlc ARGS exits RC and its summary contains SUBSTRING.
tlc_want() {
  local want_rc="$1" want="$2"; shift 2
  cap "$T/tlc.log" tmo 300 "$TLC" "$@"
  local s
  s="$(summary "$T/tlc.log" "$RC")"
  [[ "$RC" == "$want_rc" && "$s" == *"$want"* ]] || { echo "want: rc=$want_rc ... $want"; fail "$s"; }
}

# prove3 NAME TARGET EXTRA...: proven and accepted by all three kernels; u/m NDJSON in $T.
prove3() {
  local name="$1" target="$2"; shift 2
  cap "$T/$name.prove" tmo 600 "$TLC" "$target" "$@" --kernel internal,lean,nanoda --base "$BASE" \
    --ndjson-out "$T/$name.u.ndjson" --merged-out "$T/$name.m.ndjson"
  [[ "$RC" == 0 ]] && passed "$T/$name.prove" && grep -q 'tcb-replay: accepted' "$T/$name.prove" \
    || died "$T/$name.prove" "$RC"
}
passed() { grep -qE ' verdict=pass( |$)' "$1"; } # passed LOG
field() { { grep -oE "(^| )$2=[0-9]+" "$1" || true; } | head -n 1 | sed 's/.*=//'; }
no_axioms() { [ "$(grep -c '"axiom":' "$1" || true)" = 0 ] || fail "axiom declaration in ${1##*/}"; }
has_symbols() { # has_symbols NDJSON NAME...
  local f="$1" s; shift
  for s in "$@"; do grep -qF "\"str\":\"$s\"" "$f" || fail "symbol $s missing from ${f##*/}"; done
}
# nanoda_cfg FILE OUT: the configuration tlc itself passes to nanoda.
nanoda_cfg() {
  printf '{"export_file_path":"%s","permitted_axioms":["propext","Quot.sound"],"unpermitted_axiom_hard_error":true,"unfold_dist":0,"nat_extension":true,"string_extension":true,"num_threads":1,"print_success_message":true}\n' \
    "$(realpath "$1")" > "$2"
}
nanoda_accepts() { # nanoda_accepts FILE: nanoda checks a non-empty closed stream
  nanoda_cfg "$1" "$T/nanoda.json"
  cap "$T/nanoda.log" tmo 300 "$TL_NANODA" "$T/nanoda.json"
  [[ "$RC" == 0 ]] && grep -qE '^Checked [1-9][0-9]* declarations with no typechecker errors' "$T/nanoda.log" \
    || fail "nanoda rc=$RC $(grep -m1 . "$T/nanoda.log")"
}

# c_link BIN FLAGS SRC...: compile C translation units in parallel and link them.
c_link() {
  local bin="$1" flags="$2"; shift 2
  rm -rf "$bin.objs"; mkdir -p "$bin.objs"
  printf '%s\0' "$@" | CFL="$flags" OBJ="$bin.objs" xargs -0 -n 1 -P "$JOBS" \
    sh -c 'exec clang $CFL -c "$0" -o "$OBJ/$(basename "$0" .c).o"'
  # shellcheck disable=SC2086
  tmo 600 clang $flags "$bin.objs"/*.o -o "$bin"
}
# emit_cdir TLC_BIN MANIFEST OUTDIR: modular C through the given compiler. The C seed has its
# own command line and spells "do not verify" as --no-certify.
emit_cdir() {
  local flag=--no-verify verdict=unverified
  # The C seed still reports `pass`.
  [ "$1" != "$TLC_SEED" ] || { flag=--no-certify; verdict=pass; }
  mkdir -p "$(dirname "$3")"
  cap "$3.emit" tmo 900 "$1" "$flag" --target c-dir "$2" -o "$3"
  [[ "$RC" == 0 ]] && grep -q "^C_DIR_EMIT .*verdict=$verdict" "$3.emit" || died "$3.emit" "$RC"
}

# run_exit BIN WANT: BIN exits normally with status WANT.
run_exit() {
  cap "$T/run" tmo 60 "$RUNSIG" "$1"
  local last
  last="$(tail -n 1 "$T/run")"
  [[ "$last" == "exit $2" ]] || { echo "want: exit $2"; fail "$last"; }
}

# ---- Wrapper crates (the x86 route from a single .tl file to a native binary) --------------------

CRATES="compiler derive door export ir kernel lang machine pcb std store tactics tactics_api tcb term tools"
imports_of() {
  find "$@" -name '*.tl' -exec grep -hoE '^[[:space:]]*(pub(\([a-z]+\))?[[:space:]]+)?use[[:space:]]+[a-z_0-9]+::' {} + \
    | sed -E 's/.*use[[:space:]]+([a-z_0-9]+)::/\1/' | sort -u
}
crate_closure() {
  local -A seen=()
  local -a queue=(lang std)
  local c
  mapfile -t -O "${#queue[@]}" queue < <(imports_of "$1")
  while [ "${#queue[@]}" -gt 0 ]; do
    c="${queue[0]}"; queue=("${queue[@]:1}")
    [[ " $CRATES " == *" $c "* && -z "${seen[$c]:-}" ]] || continue
    seen[$c]=1
    mapfile -t -O "${#queue[@]}" queue < <(imports_of "$c")
  done
  printf '%s\n' "${!seen[@]}" | sort
}
# Laws are proof-only items with no runtime effect. The execution tests strip them because a
# wrapper crate, unlike a standalone file, may not unfold another crate's function bodies.
# A law ends at its `by` proof, or at the block body that opens a line.
STRIP_LAWS='
function scan(s,   t, o, c) {
  t = s
  gsub(/"(\\.|[^"\\])*"/, "\"\"", t); sub(/\/\/.*/, "", t)
  if (t ~ /(^|[^A-Za-z0-9_])by([^A-Za-z0-9_]|$)/) seen_by = 1
  if (depth <= 0 && t ~ /^[[:space:]]*\{/) seen_body = 1
  o = gsub(/[([{]/, "&", t); c = gsub(/[])}]/, "&", t)
  depth += o - c
  sub(/[[:space:]]+$/, "", t)
  done_ = (depth <= 0 && (seen_by || seen_body) && t ~ /[;}]$/)
}
skip { scan($0); if (done_) skip = 0; next }
/^(\/\/\/|#\[)/ { pend = pend $0 "\n"; next }
/^(pub[[:space:]]+)?(open(\([a-z]+\))?[[:space:]]+)?law[[:space:]]/ {
  name = $0; sub(/^.*law[[:space:]]+/, "", name); sub(/[^A-Za-z0-9_].*/, "", name)
  if (name ~ (pat == "" ? "." : pat)) { pend = ""; depth = 0; seen_by = 0; seen_body = 0; scan($0); skip = !done_; next }
}
{ printf "%s", pend; pend = ""; print }
END { printf "%s", pend; if (skip) { print "unterminated law item" > "/dev/stderr"; exit 1 } }'
strip_laws() { awk -v pat="${2:-}" "$STRIP_LAWS" "$1"; } # strip_laws FILE [NAME_REGEX]

has_main() { grep -qE '^(pub[[:space:]]+)?(open\(pub\)[[:space:]]+)?fn[[:space:]]+main\b' "$1"; }
# wrap_build FILE DIR: build FILE through the C target into DIR/exe.
wrap_build() {
  local src="$1" d="$2" c
  mkdir -p "$d"
  strip_laws "$src" > "$d/main.tl"
  {
    printf '[package]\nname = "w"\nversion = "0.1.0"\nkind = "bin"\nentry = "main.tl"\n\n[dependencies]\n'
    for c in $(crate_closure "$src"); do printf '%s = { path = "%s/%s" }\n' "$c" "$REPO_ROOT" "$c"; done
  } > "$d/tl.toml"
  c_build "$d/tl.toml" "$d/exe"
}
# c_build MANIFEST BIN: emit one C file, compile it with the runtime shim.
c_build() {
  cap "$2.emit" tmo 600 "$TLC" --no-verify --target c "$1" -o "$2.c"
  [[ "$RC" == 0 && -s "$2.c" ]] || { echo "want: C emitted"; fail "emit $(summary "$2.emit" "$RC")"; }
  cap "$2.cc" tmo 600 clang -std=c99 -O2 -w "$RT_C" "$2.c" -o "$2"
  [[ "$RC" == 0 ]] || {
    local why
    why="$(grep -m1 -oE 'undefined reference to .*' "$2.cc" || grep -m1 -E 'error' "$2.cc" || true)"
    fail "cc $(echo "$why" | sed -e "s|$REPO_ROOT/||g" -e "s|$T/|@T/|g")"
  }
}

# ---- Seed, fixed point, checkers ----------------------------------------------------------------

lock_val() { # lock_val KEY: from [bootstrap_route_2_c] in seeds/lock.toml
  awk -v k="$1" '
    /^\[/ { in_sec = ($0 ~ /^\[bootstrap_route_2_c\]/) }
    in_sec && $0 ~ "^" k "[[:space:]]*=" { sub(/^[^=]*=[[:space:]]*/, ""); sub(/[[:space:]]*#.*$/, ""); gsub(/"/, ""); print; exit }
  ' seeds/lock.toml
}
t_seed_lock() {
  local dir=seeds/c got
  [ -z "$(find "$dir" -maxdepth 2 -type f ! -name '*.c' | head -n 1)" ] || fail "non-.c file under $dir"
  if LC_ALL=C grep -rn '[^ -~	]' "$dir" >/dev/null; then fail "non-ASCII byte under $dir"; fi
  if grep -rn '#include' "$dir" >/dev/null; then fail "#include under $dir"; fi
  if grep -n '^[[:space:]]*#' "$dir"/m_*.c "$dir"/tl_core.c >/dev/null; then fail "preprocessor directive under $dir"; fi
  if grep -rniE 'setjmp|longjmp|jmp_buf' "$dir" std/os/rt >/dev/null; then fail "setjmp/longjmp under $dir or std/os/rt"; fi
  got="$(cd "$dir" && LC_ALL=C ls -1 -- *.c | LC_ALL=C sort | xargs sha256sum | sha256sum | awk '{print $1}')"
  [ "$got" = "$(lock_val c_seed_tree_sha256)" ] || fail "tree sha256 $got differs from seeds/lock.toml"
  got="$(ls "$dir"/*.c | wc -l) $(cat "$dir"/*.c | wc -c) $(cat "$dir"/*.c | wc -l)"
  [ "$got" = "$(lock_val c_seed_files) $(lock_val c_seed_bytes) $(lock_val c_seed_lines)" ] \
    || fail "files/bytes/lines $got differ from seeds/lock.toml"
  [ "$(cat "$dir"/*.c | wc -c)" -le 6500000 ] || fail "$dir exceeds 6500000 bytes"
  [ "$(cat std/os/rt/tl_rt_posix.h "$RT_C" | wc -l)" -lt 300 ] || fail "runtime shim is 300 lines or more"
  clang -std=c99 -Wall -Wextra -Werror -pedantic-errors -c "$RT_C" -o "$T/rt.o"
}
t_seed_build() {
  mkdir -p "$OUT/seed"
  c_link "$TLC_SEED" "$SEED_FLAGS" seeds/c/*.c
}
t_stage1() {
  emit_cdir "$TLC_SEED" compiler/tl.toml "$OUT/stage1/c"
  c_link "$OUT/stage1/tlc" "-std=c99 -O2 -w" "$OUT"/stage1/c/*.c
}
t_stage2() {
  emit_cdir "$OUT/stage1/tlc" compiler/tl.toml "$OUT/stage2/c"
  c_link "$TLC" "-std=c99 -O2 -w" "$OUT"/stage2/c/*.c
  build_runsig
}
build_runsig() {
  mkdir -p "$(dirname "$RUNSIG")"
  printf '%s\n' '#include <stdio.h>' '#include <sys/wait.h>' '#include <unistd.h>' \
    'int main(int c, char **v) { int s; pid_t p; if (c < 2) return 2; p = fork();' \
    '  if (p == 0) { execv(v[1], v + 1); _exit(126); }' \
    '  if (p < 0 || waitpid(p, &s, 0) != p) return 2;' \
    '  fflush(stdout); if (WIFSIGNALED(s)) printf("\nsignal %d\n", WTERMSIG(s)); else printf("\nexit %d\n", WEXITSTATUS(s));' \
    '  return 0; }' > "$RUNSIG.c"
  clang -O1 "$RUNSIG.c" -o "$RUNSIG"
}
t_stage3() {
  emit_cdir "$TLC" compiler/tl.toml "$T/c"
  diff -r "$OUT/stage2/c" "$T/c" > "$T/diff" || fail "stage2 and stage3 C differ: $(grep -m1 '^diff\|^Only' "$T/diff")"
}
t_seed_regen() {
  emit_cdir "$TLC" compiler/seed_tl.toml "$T/c"
  diff -ru seeds/c "$T/c" > "$T/diff" || fail "regenerated C differs from seeds/c"
  [ "$(field "$T/c.emit" funs)" -le 4300 ] || fail "reachable funs=$(field "$T/c.emit" funs) > 4300"
  [ "$(field "$T/c.emit" bytes)" -le 6500000 ] || fail "seed bytes=$(field "$T/c.emit" bytes) > 6500000"
}
t_replay_build() {
  local want
  want="$(cat tcb/replay/*.lean | sha256sum)"
  if [ -n "$QUICK_TLC" ] && [ -x "$TL_REPLAY_BIN" ] && [ "$(cat "$OUT/bin/replay.stamp" 2>/dev/null)" = "$want" ]; then return 0; fi
  rm -f "$OUT/bin/replay.stamp"
  tmo 600 lean -M 3072 -R tcb/replay -c "$OUT/bin/tl_replay.c" tcb/replay/Replay.lean
  tmo 600 leanc -O2 -rdynamic "$OUT/bin/tl_replay.c" -o "$TL_REPLAY_BIN"
  echo "$want" > "$OUT/bin/replay.stamp"
}
LEAN_MODULES="
  pcb/lean/Radix pcb/lean/Blk pcb/lean/Run pcb/lean/Wf
  pcb/lean/Rel pcb/lean/Safe pcb/lean/Refine pcb/lean/Trans
  pcb/lean/Sim pcb/lean/Model pcb/lean/NoTrap pcb/lean/Inst
  pcb/lean/Layout pcb/lean/Link pcb/lean/Data pcb/lean/Top
  machine/lean/Rules machine/lean/CoreMir machine/lean/MirA64
  machine/lean/Ra machine/lean/Probe machine/lean/MachineA64 machine/lean/AccelEquiv
"
t_oleans() {
  local rel spec want
  want="$(find pcb/lean machine/lean examples tests/certs -name '*.lean' | LC_ALL=C sort | xargs cat | sha256sum)"
  if [ -n "$QUICK_TLC" ] && [ "$(cat "$LEAN_DIR.stamp" 2>/dev/null)" = "$want" ]; then return 0; fi
  rm -rf "$LEAN_DIR" "$LEAN_DIR.stamp"
  mkdir -p "$LEAN_DIR/pcb/lean" "$LEAN_DIR/machine/lean"
  for rel in $LEAN_MODULES; do
    LEAN_PATH="$LEAN_DIR" tmo 600 lean -R . -o "$LEAN_DIR/$rel.olean" "$rel.lean"
  done
  for spec in bound_tactic/Spec trim_loop/Spec:TrimSpec sum_loop/Spec:SumSpec; do
    rel="${spec%%:*}"
    spec="${spec#*:}"; spec="${spec##*/}"
    LEAN_PATH="$LEAN_DIR" tmo 600 lean -o "$LEAN_DIR/$spec.olean" "examples/$rel.lean"
  done
  LEAN_PATH="$LEAN_DIR" tmo 600 lean -o "$LEAN_DIR/CertTestSpec.olean" tests/certs/CertTestSpec.lean
  echo "$want" > "$LEAN_DIR.stamp"
}
lean_check() { LEAN_PATH="$LEAN_DIR" cap "$2" tmo 600 lean "$1"; } # lean_check FILE LOG

# ---- Source gates (from bootstrap [16/19], [17/19], [19/19]) -------------------------------------

forbid() { # forbid REGEX PATH...: PATH exists and has no match
  local re="$1" hit p; shift
  for p in "$@"; do [ -e "$p" ] || fail "source gate path $p is gone"; done
  hit="$(grep -rnE -- "$re" "$@" | head -n 1 || true)"
  [ -z "$hit" ] || fail "forbidden: ${hit:0:200}"
}
t_static_placeholders() {
  forbid 'synthesize_ob_term_pair|synthesize_law_term_pair|synthesize_div_fuel_term_pair|synthesize_hir_safe_sites_cic|build_safe_add_pre_cic|build_safe_index_sub1_cic|build_safe_sub_guard_cic' compiler
  forbid 'parse_struct_lit_field_names|\.getOpt|is_framed_general|phys_only|layout_sound|extract_general_pcc_artifact|blocks\.len\(\) != 5|make_lit0_args|build_pcc_artifact|GenIrStep|reconcile_pcc_callees' compiler/driver
  forbid 'synthetic_proof_hash' compiler
  forbid 'ExprKind::|StmtKind::' compiler/driver/a64_backend.tl compiler/driver/a64_opt_cert.tl
  forbid 'eval_exec_block|prove_exec_fn_ensures|elaborate_div_fuel_fn|elaborate_safety_pass2c|emit_exec_body_safe_sites|check_exec_body_soundness' compiler/model/spec_ast.tl
  forbid 'HirExprKind|check_hir_soundness|ArithFactCtx' compiler/driver/prove_synth.tl
  forbid '_safe_dead_' compiler/model/core_safety.tl
  grep -q 'pub const A64_TAG_BRK: u32 = 37u32;' compiler/driver/accel_core.tl || fail "A64_TAG_BRK != 37"
  local s
  for s in a64_decode_tag_native a64_decode_brk_imm_native accel_inst_check_core accel_sim_core_mir_core accel_sim_mir_a64_core accel_layout_check_words cc_verify_steps_native lia_farkas_check_native bv_eval_op_native bv_check_implication_rows_native ring_poly_is_zero_native; do
    grep -q "$s(" compiler/driver/pcb_accel.tl || fail "pcb_accel.tl does not call $s"
  done
  [ -f machine/lean/AccelEquiv.lean ] || fail "source gate path machine/lean/AccelEquiv.lean is gone"
  if awk '/\/-/{blk=1} !blk && !/^[[:space:]]*--/{print} /-\//{blk=0}' machine/lean/AccelEquiv.lean | grep -qE '\bsorry\b|^[[:space:]]*axiom\b'; then
    fail "AccelEquiv.lean contains sorry or axiom"
  fi
}
t_static_ratchets() { # needs the linked-module lists of tlc and tl-tools
  local loc readers unlinked=0 uf key mods="$T/linked"
  loc="$(cat compiler/driver/{a64_lower,a64_mono,c_lower,a64_backend,a64_opt_cert,prove_synth}.tl compiler/model/{spec_ast,spec_elab}.tl | wc -l)"
  readers="$({ grep -rn 'ExprKind::\|StmtKind::' compiler/driver compiler/model || true; } | wc -l)"
  for key in machine_a64_probes compiler_model_{core_safety,shape,dom,slice,theorems}; do
    [ -f "$OUT/stage2/c/m_$key.c" ] || fail "module $key is not linked into tlc"
  done
  ls "$OUT"/stage2/c/m_*.c "$OUT"/tools/c/m_*.c | sed 's|.*/m_||; s|\.c$||' | sort -u > "$mods"
  for uf in $(find lang tcb door std derive pcb tactics_api term export kernel store ir machine tactics compiler -name '*.tl' | sort); do
    key="${uf%.tl}"; key="${key//\//_}"
    grep -qxF "$key" "$mods" && continue
    if grep -qE '^[[:space:]]*(pub(\([^)]*\))?[[:space:]]+)?(unsafe[[:space:]]+)?fn[[:space:]]+' "$uf"; then
      unlinked=$((unlinked + $(wc -l < "$uf")))
    fi
  done
  echo "driver_ast_loc=$loc ast_readers_outside=$readers unlinked_exec_loc=$unlinked"
  [ "$loc" -le 67044 ] || fail "driver_ast_loc=$loc > 67044"
  [ "$readers" -le 478 ] || fail "ast_readers_outside_front_elab=$readers > 478"
  [ "$unlinked" -le 107442 ] || fail "unlinked_exec_loc=$unlinked > 107442"
}

# ---- Workspaces and tools --------------------------------------------------------------------------

t_ws_run() { # t_ws_run MANIFEST WANT_EXIT [WANT_STDOUT]
  c_build "$1" "$T/exe"
  run_exit "$T/exe" "$2"
  [ $# -lt 3 ] || { [ "$(head -n 1 "$T/run")" = "$3" ] || fail "stdout '$(head -n 1 "$T/run")' want '$3'"; }
}
t_ws_prove() { # t_ws_prove MANIFEST: three kernels, then a warm store must match the fresh proofs
  prove3 w "$1" --store "$T/store" --emit-pcc "$T/cert.lean"
  [ -s "$T/cert.lean" ] || grep -q ' pcc_certs=0 ' "$T/w.prove" || fail "pcc_certs>0 but no certificate"
  cap "$T/warm" tmo 600 "$TLC" "$1" --kernel internal --base "$BASE" --store "$T/store" \
    --ndjson-out "$T/warm.u.ndjson" --merged-out "$T/warm.m.ndjson"
  [[ "$RC" == 0 ]] && grep -q 'store_misses=0' "$T/warm" || { echo "want: store_misses=0"; died "$T/warm" "$RC"; }
}
t_tools_build() {
  emit_cdir "$TLC" tools/tl.toml "$OUT/tools/c"
  c_link "$OUT/tools/tl-tools" "-std=c99 -O2 -w" "$OUT"/tools/c/*.c
}
t_tools_c_strict() {
  cap "$T/emit" tmo 600 "$TLC" --no-verify --target c tools/tl.toml -o "$T/tools.c"
  [[ "$RC" == 0 ]] && grep -q 'verdict=unverified' "$T/emit" || died "$T/emit" "$RC"
  cap "$T/cc" tmo 600 clang -std=c99 -pedantic-errors -fsyntax-only "$T/tools.c"
  [[ "$RC" == 0 ]] || fail "cc $(grep -m1 error "$T/cc" | sed "s|$T/|@T/|g")"
}
t_tools_cmd() { # t_tools_cmd SUBCOMMAND...
  local limit=600
  [[ "$1" == test-runner ]] && limit=1800 # grows with the number of tests; 605s at 1800 of them
  cap "$T/out" tmo "$limit" "$OUT/tools/tl-tools" "$@"
  [[ "$RC" == 0 ]] && grep -q 'verdict=pass' "$T/out" || died "$T/out" "$RC"
}

# External `[pipeline]` passes share build/pass_cache, so they take a lock.
pass_lock() { until mkdir "$OUT/pass.lock" 2>/dev/null; do sleep 0.2; done; trap 'rmdir "$OUT/pass.lock"' EXIT; }
t_pass_prove() { pass_lock; t_ws_prove examples/mul_pow2_pass/tl.toml; }
pass_crate() { # pass_crate DIR: a copy of mul_pow2_pass with absolute dependency paths
  mkdir -p "$1"
  cp examples/mul_pow2_pass/{main.tl,mul_pow2.tl} "$1/"
  sed "s|\.\./\.\./|$REPO_ROOT/|g" examples/mul_pow2_pass/tl.toml > "$1/tl.toml"
}
t_pass_ablation() {
  pass_lock
  pass_crate "$T/c"
  sed -i 's|"mul_pow2_pass::mul_pow2::MulPow2",||' "$T/c/tl.toml"
  if grep -q 'MulPow2"' "$T/c/tl.toml"; then fail "ablation made no edit"; fi
  tlc_want 0 "verdict=pass" "$T/c/tl.toml" --kernel internal --no-ndjson
}
t_pass_refuse() {
  pass_lock
  pass_crate "$T/c"
  cat > "$T/c/mul_pow2.tl" <<'EOF'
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
  cap "$T/refuse0" tmo 600 "$TLC" "$T/c/tl.toml" --kernel internal --no-ndjson
  [[ "$RC" != 0 ]] && grep -q 'dropped-pass-ratchet' "$T/refuse0" || { echo "want: dropped-pass-ratchet"; died "$T/refuse0" "$RC"; }
  sed -i 's|dropped_passes = 0|dropped_passes = 1|' "$T/c/tl.toml"
  tlc_want 0 "verdict=pass" "$T/c/tl.toml" --kernel internal --no-ndjson
}

# ---- Standalone units --------------------------------------------------------------------------------

oracle_of() {
  local l
  l="$(grep -m1 '^#!\[oracle(' "$1" || true)"
  case "$l" in
    ''|'#![oracle(pass)]') echo pass ;;
    '#![oracle(certified)]') echo certified ;;
    '#![oracle(faithful)]') echo faithful ;;
    '#![oracle(rejected)]') echo rejected ;;
    '#![oracle(forged_store)]') echo forged_store ;;
    '#![oracle(parse_err)]') echo parse_err ;;
    '#![oracle(refuted)]') echo refuted ;;
    '#![oracle(refuted("'*'"))]') l="${l#'#![oracle(refuted("'}"; echo "refuted ${l%'"))]'}" ;;
    '#![oracle(check_err("'*'"))]') l="${l#'#![oracle(check_err("'}"; echo "check_err ${l%'"))]'}" ;;
    '#![oracle(precheck_err("'*'"))]') l="${l#'#![oracle(precheck_err("'}"; echo "precheck_err ${l%'"))]'}" ;;
    '#![oracle(unproved("'*'"))]') l="${l#'#![oracle(unproved("'}"; echo "unproved ${l%'"))]'}" ;;
    *) echo "unknown $l" ;;
  esac
}
# A bare `oracle(refuted)` still has one expected counterexample; name it here.
refuted_anchor() {
  case "$1" in
    tests/core0_ghost/bad_div_ghost_refuted.tl) echo 'bad_countdown_div.ensures' ;;
    *) fail "no expected counterexample recorded for $1" ;;
  esac
}
t_unit_check() { # `--no-verify` must agree with the oracle
  local o
  o="$(oracle_of "$1")"
  case "$o" in
    "check_err t12-"*) ws_clean "$1" ;; # raised while lowering to Core0, which --no-verify skips
    "check_err name is not a Lean identifier") ws_clean "$1" ;; # the #[kernel] name check is on the proving path
    "check_err trait-ensures"|"check_err trait-requires") ws_clean "$1" ;; # what an `impl` must restate is asked of a proof only
    "check_err "*) tlc_want 2 "code=${o#check_err } " --no-verify "$1" ;;
    parse_err) tlc_want 1 "verdict=parse_err [phase=parse code=expected-expr count=3] [phase=lex code=macro-call count=2]" --no-verify "$1" ;;
    pass|certified|faithful|forged_store|refuted*|"precheck_err "*|"unproved "*) ws_clean "$1" ;;
    rejected) # any layer may refuse it (unit.prove decides); the front end must finish with a verdict
      cap "$T/check" tmo 300 "$TLC" --no-verify "$1"
      [[ "$RC" -lt 128 ]] && grep -qE '^WS_CHECK .* verdict=(unverified|check_err|parse_err) ' "$T/check" || died "$T/check" "$RC" ;;
    *) fail "$o" ;;
  esac
}
# The `.tls1` key `tlc` derives for a standalone unit without imports (pcc_compute_spec_store_key).
unit_store_key() { # unit_store_key SRC
  local src="$1" ns sha recs i
  ns="TactileUnit_$(basename "$src" .tl | tr -d '\n' | tr -c 'A-Za-z0-9_' '_')"
  sha="$(sha256sum "$BASE" | awk '{print $1}')"
  recs="$(wc -l < "$BASE" | tr -d ' ')"
  le64() { local v=$1 k; for k in 0 1 2 3 4 5 6 7; do printf "\\x$(printf '%02x' $(( (v >> (8 * k)) & 255 )))"; done; }
  unhex() { local h=$1 k; for ((k = 0; k < ${#h}; k += 2)); do printf "\\x${h:$k:2}"; done; }
  { for i in 0 1 2 3; do le64 $((16#${sha:$((i * 16)):16})); done; le64 "$recs"; } > "$T/base_digest_in"
  { printf 'tactile.spec_store.v2\0unit\0%s\0' "$ns"; unhex "$(tmo 60 "$TLC" --blake3 "$T/base_digest_in")"
    le64 1; le64 "$(wc -c < "$src" | tr -d ' ')"; cat "$src"; } > "$T/key_in"
  tmo 60 "$TLC" --blake3 "$T/key_in"
}
# A store blob planted under a unit's key must not be trusted. The donor is the unit with its
# `//+ ` lines restored; it proves, and its blob is then filed under the unit's key.
t_forged_store() { # t_forged_store FILE
  local donor="$T/donor/$(basename "$1")" blob
  mkdir -p "$T/donor"
  sed 's|//+ ||' "$1" > "$donor"
  cap "$T/donor.log" tmo 300 "$TLC" "$donor" --kernel internal --base "$BASE" --no-ndjson --store "$T/store"
  [[ "$RC" == 0 ]] && passed "$T/donor.log" || died "$T/donor.log" "$RC"
  blob="$(ls "$T"/store/unit/*.tls1)"
  # Without this the plant could miss the key and the test would pass without testing anything.
  [ "$blob" = "$T/store/unit/$(unit_store_key "$donor").tls1" ] || fail "the donor's blob is not filed under its key"
  mv "$blob" "$T/store/unit/$(unit_store_key "$1").tls1"
  cap "$T/tlc.log" tmo 300 "$TLC" "$1" --kernel internal --base "$BASE" --no-ndjson --store "$T/store" -o "$T/out.o"
  [[ "$RC" == 3 ]] && grep -qE ' verdict=unproved ' "$T/tlc.log" || { echo "want: rc=3 verdict=unproved"; died "$T/tlc.log" "$RC"; }
  [ ! -e "$T/out.o" ] || fail "planted store blob was trusted: object written"
}
t_unit_prove() { # t_unit_prove ORACLE_FILE [TARGET]: TARGET is the file itself unless it is in a workspace
  local o want target="${2:-$1}"
  o="$(oracle_of "$1")"
  case "$o" in
    certified) # proven by all three kernels, with a certificate Lean accepted, and an object
      prove3 p "$target" --emit-pcc "$T/cert.lean" -o "$T/out.o"
      grep -q ' cert_status=lean_ok ' "$T/p.prove" && [ -s "$T/cert.lean" ] && [ -s "$T/out.o" ] \
        || fail "no certified object: $(summary "$T/p.prove" 0)" ;;
    pass)
      prove3 p "$target" --emit-pcc "$T/cert.lean"
      [ -s "$T/cert.lean" ] || grep -q ' pcc_certs=0 ' "$T/p.prove" || fail "pcc_certs>0 but no certificate" ;;
    faithful) # the back end may refuse the unit, but never emits an object for a refused one
      cap "$T/tlc.log" tmo 600 "$TLC" "$target" --kernel internal,lean,nanoda --base "$BASE" \
        --ndjson-out "$T/u.ndjson" --merged-out "$T/m.ndjson" -o "$T/out.o"
      if [[ "$RC" == 0 ]]; then
        passed "$T/tlc.log" && grep -q 'tcb-replay: accepted' "$T/tlc.log" && [ -s "$T/out.o" ] || died "$T/tlc.log" "$RC"
      else
        [[ "$RC" -lt 128 ]] && grep -qE ' verdict=(check_err|unproved|codegen_err) ' "$T/tlc.log" || died "$T/tlc.log" "$RC"
        [ ! -e "$T/out.o" ] || fail "object written for a refused program"
      fi ;;
    rejected) # no layer may let the unit pass, and whichever rejects it leaves no object
      cap "$T/tlc.log" tmo 600 "$TLC" "$target" --kernel internal --base "$BASE" --no-ndjson -o "$T/out.o"
      [[ "$RC" != 0 && "$RC" -lt 128 ]] && grep -qE ' verdict=(parse_err|check_err|unproved|refuted|codegen_err) ' "$T/tlc.log" \
        || { echo "want: a rejection"; died "$T/tlc.log" "$RC"; }
      [ ! -e "$T/out.o" ] || fail "object written for a refused program" ;;
    forged_store) t_forged_store "$target" ;;
    refuted*)
      want="${o#refuted}"; want="${want# }"
      [ -n "$want" ] || want="$(refuted_anchor "$1")"
      tlc_want 3 "verdict=refuted detail=$want" "$target" --kernel internal --no-ndjson ;;
    "check_err "*" "*) # a message rather than a diagnostic code: the detail contains it
      want="${o#check_err }"
      cap "$T/tlc.log" tmo 300 "$TLC" "$target" --kernel internal --no-ndjson
      [[ "$RC" == 2 && "$(summary "$T/tlc.log" "$RC")" == *"verdict=check_err detail="*"$want"* ]] \
        || { echo "want: rc=2 verdict=check_err ... $want"; died "$T/tlc.log" "$RC"; } ;;
    "check_err "*) tlc_want 2 "verdict=check_err detail=${o#check_err }" "$target" --kernel internal --no-ndjson ;;
    parse_err) tlc_want 1 "verdict=parse_err detail=syntax/lex error" "$target" --kernel internal --no-ndjson ;;
    "unproved "*) # no proof, for the named reason, and no object
      want="${o#unproved }"
      cap "$T/tlc.log" tmo 300 "$TLC" "$target" --kernel internal --no-ndjson -o "$T/out.o"
      [[ "$RC" == 3 ]] && grep -E ' verdict=unproved ' "$T/tlc.log" | grep -qF -- "$want" \
        || { echo "want: rc=3 verdict=unproved ... $want"; died "$T/tlc.log" "$RC"; }
      [ ! -e "$T/out.o" ] || fail "object written for a refused program" ;;
    "precheck_err "*) # the internal kernel refuses the unit, for the named reason
      want="${o#precheck_err }"
      cap "$T/tlc.log" tmo 300 "$TLC" "$target" --kernel internal --no-ndjson
      [[ "$RC" == 4 ]] && grep -E ' verdict=precheck_err ' "$T/tlc.log" | grep -qF -- "$want" \
        || { echo "want: rc=4 verdict=precheck_err ... $want"; died "$T/tlc.log" "$RC"; } ;;
    *) fail "$o" ;;
  esac
}
# A Lean unit (tests/certs/*.lean): every theorem checks, and each has a `#print axioms` report
# within {propext, Quot.sound}.
t_lean_unit() {
  grep -qx -- '-- #!\[oracle(lean_ok)]' "$1" || fail "no lean_ok oracle in $1"
  local n
  n="$(grep -c '^theorem ' "$1" || true)"
  [ "$n" -gt 0 ] || fail "no theorem in $1"
  lean_check "$1" "$T/out"
  [[ "$RC" == 0 ]] || fail "lean rc=$RC $(grep -m1 error "$T/out")"
  axiom_budget "$T/out" "$n"
}
t_unit_run() { # t_unit_run FILE WANT_EXIT: compile through the C target and execute
  wrap_build "$1" "$T/w"
  if [ "$2" = 133 ]; then run_abort "$T/w/exe"; else run_exit "$T/w/exe" "$2"; fi
}
# A keyword used as a name stops `--no-verify` and code generation, naming the word and its line.
t_keyword_name() {
  local f=tests/keyword_names/law_binding.tl
  tlc_want 1 "verdict=parse_err" --no-verify "$f"
  grep -qF "$f:8 code=keyword-as-name msg=\`law\` is a keyword" "$T/tlc.log" || died "$T/tlc.log" "$RC"
  cap "$T/emit" tmo 300 "$TLC" --no-verify --target c "$f" -o "$T/out.c"
  [[ "$RC" == 1 && ! -e "$T/out.c" ]] || died "$T/emit" "$RC"
}
# `--leaves` proves nothing, so it must not report a pass, here or on a false contract.
t_leaves_unverified() {
  tlc_want 0 "verdict=unverified" --leaves tests/L3_proof/leaves_false_ensures.tl
}
# `run(133)` is the trap status of the native back end (SIGTRAP). The C target traps through
# abort() or __builtin_trap, so here any death by a trap signal counts; returning never does.
run_abort() {
  cap "$T/run" tmo 60 "$RUNSIG" "$1"
  local last
  last="$(tail -n 1 "$T/run")"
  case "$last" in
    "signal 4"|"signal 5"|"signal 6"|"signal 8") ;;
    exit\ *) echo "want: death by a trap signal, got $last"; fail "no trap: ran to completion" ;;
    *) echo "want: death by a trap signal"; fail "no trap: $last" ;;
  esac
}
t_args9() {
  cap "$T/p" tmo 600 "$TLC" tests/core0_exec/args9_verified.tl --kernel internal --no-ndjson --emit-pcc "$T/cert.lean"
  [[ "$RC" == 0 ]] && passed "$T/p" && grep -q ' cert_funs=0/2 ' "$T/p" && [ ! -f "$T/cert.lean" ] \
    || died "$T/p" "$RC"
}
t_ghost_div_fuel() {
  prove3 g tests/core0_ghost/ghost_div_fuel.tl
  grep -q ' brks=0 ' "$T/g.prove" && grep -q ' cert_funs=0/' "$T/g.prove" || fail "brks or cert_funs: $(summary "$T/g.prove" 0)"
  grep -q countdown_div_div_fuel_post "$T/g.u.ndjson" || fail "fuel-indexed div theorem missing"
  no_axioms "$T/g.u.ndjson"
}

# ---- Kernel checkers: base, adversarial fixtures, semantic tampers, precheck ------------------------

FIXDIR="tcb/replay/fixtures"
t_replay_base() {
  tlc_want 0 "verdict=accept" --replay --base-mode "$BASE" --kernel internal,lean
  grep -q 'decls=481 consts=589' "$T/tlc.log" || fail "base replay counts differ from decls=481 consts=589"
  grep -q 'tcb-replay: accepted 481 declaration records' "$T/tlc.log" || fail "--kernel lean did not check the base"
  tlc_want 1 "detail=external lean kernel" --replay --base-mode "$FIXDIR/unsafe_in_base.ndjson" --kernel lean
  cap "$T/lean" tmo 600 "$TL_REPLAY_BIN" --base "$BASE"
  [[ "$RC" == 0 ]] || fail "tl_replay rc=$RC $(tail -n 1 "$T/lean")"
  nanoda_accepts "$BASE"
}
# fixture_tlc FILE MODE EXPECT [ERROR_CONTAINS]: tlc's internal kernel on one manifest entry.
t_fixture_tlc() {
  local file="$FIXDIR/$1" args
  case "$2" in
    unit) args=(--replay --base "$BASE" "$file") ;;
    base) args=(--replay --base-mode "$file") ;;
    *) args=(--replay "$file") ;;
  esac
  cap "$T/tlc.log" tmo 300 "$TLC" "${args[@]}" --kernel internal
  if [ "$3" = accept ]; then
    [[ "$RC" == 0 ]] && grep -q 'verdict=accept' "$T/tlc.log" || died "$T/tlc.log" "$RC"
  else
    [ -n "$4" ] || fail "refuse fixture without error_contains"
    [[ "$RC" != 0 && "$RC" -lt 128 ]] && grep -q 'verdict=reject' "$T/tlc.log" && grep -qF -- "$4" "$T/tlc.log" \
      || { echo "want: verdict=reject ... $4"; died "$T/tlc.log" "$RC"; }
  fi
}
t_fixture_lean() {
  cap "$T/lean" tmo 900 "$TL_REPLAY_BIN" --check-manifest "$FIXDIR/manifest.toml"
  [[ "$RC" == 0 ]] && grep -q '34/34 fixtures verified' "$T/lean" || fail "rc=$RC $(tail -n 1 "$T/lean")"
}
# What `tlc --precheck` must say about each fixture (it rejects all of them on its own grounds).
precheck_want() {
  case "$1" in
    accept_control) echo 'omitted-or-short-base found=181' ;;
    accept_rec_rule_control) echo 'omitted-or-short-base found=734' ;;
    accept_elim_sometimes_prop) echo 'omitted-or-short-base found=169' ;;
    accept_nested_inductive) echo 'omitted-or-short-base found=481' ;;
    base_free_empty_inductive_string|base_free_strlit_false) echo 'well-known-hash-mismatch key_len=9' ;;
    bvar_u32_max) echo 'bvar-index-overflow line=4' ;;
    crash_sigabrt_drop_prefix) echo 'omitted-or-short-base found=3019' ;;
    crash_sigabrt_inst_at) echo 'omitted-or-short-base found=1519' ;;
    crash_sigabrt_level_max) echo 'omitted-or-short-base found=1512' ;;
    crash_sigabrt_strlit) echo 'omitted-or-short-base found=18' ;;
    dangling_ids) echo 'dangling-id line=5 ref=999999' ;;
    declared_axiom) echo 'unpermitted-base-axiom line=6' ;;
    evil_ax_self_collision|spoof_quot_sound) echo 'unpermitted-base-axiom line=7' ;;
    flipped_ind_flags) echo 'omitted-or-short-base found=82' ;;
    forged_quot) echo 'well-known-hash-mismatch key_len=7' ;;
    forged_recursor) echo 'omitted-or-short-base found=67' ;;
    forward_ids) echo 'dangling-id line=4 ref=2' ;;
    missing_aux_recursor) echo 'omitted-or-short-base found=246' ;;
    missing_header) echo 'missing-meta-header' ;;
    redeclared_base_name) echo 'omitted-or-short-base found=31' ;;
    redef_nat_shiftright_delta|redef_nat_shiftright_standalone) echo 'well-known-hash-mismatch key_len=17' ;;
    safe_to_unsafe_ref) echo 'unsafe-or-partial-decl line=7' ;;
    shift_right_gt_65536) echo 'omitted-or-short-base found=30' ;;
    truncated_stream) echo 'truncated-after-table-records line=9' ;;
    unsafe_in_base) echo 'unsafe-or-partial-decl line=36' ;;
    unsafe_in_unit) echo 'unsafe-or-partial-decl line=12' ;;
    wrong_literals) echo 'omitted-or-short-base found=25' ;;
    wrong_nat_shape) echo 'well-known-hash-mismatch key_len=10' ;;
    rec_rule_ill_typed_false) echo 'omitted-or-short-base found=583' ;;
    rec_rule_ill_typed_false_nested) echo 'omitted-or-short-base found=696' ;;
    elim_sometimes_prop_false) echo 'omitted-or-short-base found=447' ;;
    *) fail "no precheck expectation for fixture $1" ;;
  esac
}
t_fixture_precheck() {
  local want s
  want="$(precheck_want "$1")"
  cap "$T/pre" tmo 300 "$TLC" --precheck "$FIXDIR/$1.ndjson"
  s="$(summary "$T/pre" "$RC")"
  [[ "$RC" == 1 && "$s " == *"verdict=reject detail=$want "* ]] || { echo "want: rc=1 verdict=reject detail=$want"; fail "$s"; }
}
# nanoda only reaches the flaw in these fixtures; the others are listed as skips. `accept` is a
# closed stream nanoda must accept: the control of the recursor-rule fixtures.
nanoda_want() {
  case "$1" in
    declared_axiom) echo 'unpermitted axiom "FixtureBad.law_emitted_as_axiom"' ;;
    evil_ax_self_collision) echo 'unpermitted axiom "evil.ax"' ;;
    safe_to_unsafe_ref) echo 'DefinitionSafety::Unsafe' ;;
    crash_sigabrt_level_max) echo 'must be `Prop`' ;;
    dangling_ids|forward_ids) echo '(idx as usize) < self.dag.exprs.len()' ;;
    bvar_u32_max) echo 'integer `4294967295`, expected u16' ;;
    # An unpatched nanoda accepts both (tools/nanoda-patches/check-rec-rules.patch).
    rec_rule_ill_typed_false|rec_rule_ill_typed_false_nested) echo 'self.def_eq(u, v)' ;;
    accept_rec_rule_control) echo accept ;;
    elim_sometimes_prop_false) echo 'left == right' ;;
    accept_elim_sometimes_prop) echo accept ;;
  esac
}
t_fixture_nanoda() {
  local want
  want="$(nanoda_want "$1")"
  if [ "$want" = accept ]; then nanoda_accepts "$FIXDIR/$1.ndjson"; return; fi
  nanoda_cfg "$FIXDIR/$1.ndjson" "$T/nanoda.json"
  cap "$T/nanoda.log" tmo 300 "$TL_NANODA" "$T/nanoda.json"
  [[ "$RC" != 0 && "$RC" -lt 128 ]] && grep -qF -- "$want" "$T/nanoda.log" \
    || { echo "want: nonzero exit ... $want"; fail "nanoda rc=$RC $(grep -m1 . "$T/nanoda.log" | head -c 200)"; }
}

# Append `def TamperDef : Nat := v` and `theorem TamperRfl : Eq TamperDef 0 := Eq.refl w` to the
# base, reusing its expression table (nanoda rejects duplicate entries). ok: v=0 w=0; app: w is the
# type `Nat`; rfl: v=1.
TAMPER_AWK='
function field(s, k,   t) { t = s; if (!sub(".*\"" k "\":", "", t)) return ""; sub(/[^0-9].*/, "", t); return t }
function intern(key, body) { if (key in e) return e[key]; maxie++; e[key] = maxie; out = out "{\"ie\":" maxie "," body "}\n"; return maxie }
function k_app(f, a) { return intern("app " f " " a, "\"app\":{\"fn\":" f ",\"arg\":" a "}") }
function k_const(n, us) { return intern("const " n " " us, "\"const\":{\"name\":" n ",\"us\":[" us "]}") }
{ print }
/"in":/ { id = field($0, "in") + 0; if (id > maxin) maxin = id
  if ($0 ~ /"pre":0,"str":"Nat"}/) nat = id
  if ($0 ~ /"pre":0,"str":"Eq"}/) eq = id }
/"str":\{/ && /"str":"refl"/ { rid = field($0, "in") + 0; if (field($0, "pre") + 0 == eq && eq) refl = rid }
/"il":/ { if ($0 ~ /"succ":0}/) l1 = field($0, "il") }
/"ie":/ { id = field($0, "ie") + 0; if (id > maxie) maxie = id
  if ($0 ~ /"app":\{/) e["app " field($0, "fn") " " field($0, "arg")] = id
  if ($0 ~ /"const":\{/) { us = $0; sub(/.*"us":\[/, "", us); sub(/\].*/, "", us); e["const " field($0, "name") " " us] = id }
  if ($0 ~ /"natVal":/) { v = $0; sub(/.*"natVal":"/, "", v); sub(/".*/, "", v); e["natVal " v] = id } }
END {
  if (!nat || !eq || !refl || l1 == "") { print "base lacks Nat/Eq/Eq.refl/succ 0" > "/dev/stderr"; exit 1 }
  nd = maxin + 1; nt = maxin + 2
  printf "{\"in\":%d,\"str\":{\"pre\":0,\"str\":\"TamperDef\"}}\n", nd
  printf "{\"in\":%d,\"str\":{\"pre\":0,\"str\":\"TamperRfl\"}}\n", nt
  cnat = k_const(nat, ""); one = intern("natVal 1", "\"natVal\":\"1\""); zero = intern("natVal 0", "\"natVal\":\"0\"")
  dv = (mode == "rfl") ? one : zero; cdef = k_const(nd, "")
  eqc = k_const(eq, l1); eq1 = k_app(eqc, cnat); eq2 = k_app(eq1, cdef); eq3 = k_app(eq2, zero)
  rfc = k_const(refl, l1); rf1 = k_app(rfc, cnat); rf2 = k_app(rf1, (mode == "app") ? cnat : zero)
  printf "%s", out
  printf "{\"def\":{\"name\":%d,\"levelParams\":[],\"type\":%d,\"value\":%d,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[%d]}}\n", nd, cnat, dv, nd
  printf "{\"thm\":{\"name\":%d,\"levelParams\":[],\"type\":%d,\"value\":%d,\"all\":[%d]}}\n", nt, eq3, rf2, nt }'

# all_refuse FILE KIND: precheck passes it (the flaw is semantic) and all three kernels refuse it.
all_refuse() {
  tlc_want 0 "verdict=accept" --precheck "$1"
  tlc_want 1 "verdict=reject detail=closed-stream: kernel rejected" --replay "$1" --kernel internal
  grep -qF ": $2" "$T/tlc.log" || fail "tlc rejected for another reason than $2: $(summary "$T/tlc.log" "$RC")"
  cap "$T/lean" tmo 600 "$TL_REPLAY_BIN" --closed-stream "$1"
  [[ "$RC" != 0 && "$RC" -lt 128 ]] && grep -qF "$2" "$T/lean" || fail "tl_replay rc=$RC $(tail -n 1 "$T/lean" | head -c 200)"
  nanoda_cfg "$1" "$T/nanoda.json"
  cap "$T/nanoda.log" tmo 300 "$TL_NANODA" "$T/nanoda.json"
  [[ "$RC" == 101 ]] && grep -qF 'self.def_eq(u, v)' "$T/nanoda.log" || fail "nanoda rc=$RC $(grep -m1 . "$T/nanoda.log" | head -c 200)"
}
t_tamper_ok() {
  awk -v mode=ok "$TAMPER_AWK" "$BASE" > "$T/ok.ndjson"
  tlc_want 0 "verdict=accept" --precheck "$T/ok.ndjson"
  tlc_want 0 "verdict=accept" --replay "$T/ok.ndjson" --kernel internal
  cap "$T/lean" tmo 600 "$TL_REPLAY_BIN" --closed-stream "$T/ok.ndjson"
  [[ "$RC" == 0 ]] || fail "tl_replay rc=$RC $(tail -n 1 "$T/lean")"
  nanoda_accepts "$T/ok.ndjson"
}
t_tamper() { # t_tamper app|rfl
  local err=appTypeMismatch
  [ "$1" = app ] || err=declTypeMismatch
  awk -v mode="$1" "$TAMPER_AWK" "$BASE" > "$T/bad.ndjson"
  all_refuse "$T/bad.ndjson" "$err"
}
# Swap the value of the second unit theorem for the first one's in a real emitted stream.
t_tamper_swap() {
  prove3 mid examples/midpoint.tl
  awk -v bn="$(wc -l < "$BASE")" '
    NR > bn && /"thm":\{/ { n++
      if (n == 1) { s = $0; sub(/.*"value":/, "", s); sub(/[^0-9].*/, "", s); first = s }
      else if (n == 2 && first != "") sub(/"value":[0-9]+/, "\"value\":" first) }
    { print }' "$T/mid.m.ndjson" > "$T/bad.ndjson"
  if cmp -s "$T/mid.m.ndjson" "$T/bad.ndjson"; then fail "tamper made no edit"; fi
  all_refuse "$T/bad.ndjson" declTypeMismatch
}
t_precheck_base() { tlc_want 0 "verdict=accept" --precheck "$BASE"; }
t_precheck_space() {
  awk 'NR==1 { print $0 " "; next } { print }' "$BASE" > "$T/space.ndjson"
  tlc_want 1 "verdict=reject detail=base-hash-mismatch" --precheck "$T/space.ndjson"
}
t_precheck_axiom() {
  cp "$BASE" "$T/axiom.ndjson"
  printf '{"in":3105,"str":{"pre":0,"str":"evil"}}\n{"axiom":{"name":3105,"levelParams":[],"type":0,"isUnsafe":false}}\n' >> "$T/axiom.ndjson"
  tlc_want 1 "verdict=reject detail=unit-declared-axiom" --precheck "$T/axiom.ndjson"
}
t_replay_nested() {
  cap "$T/lean" tmo 300 "$TL_REPLAY_BIN" --base "$BASE" "$FIXDIR/accept_nested_inductive.ndjson"
  [[ "$RC" == 0 ]] || fail "tl_replay rc=$RC $(tail -n 1 "$T/lean")"
}
# Pinned names over changed dependencies: `Nat.add` with another helper, where unfolding and literal
# arithmetic disagree, and `propext` over a weaker `Iff`. Each proves `False`.
t_pinned_closure() {
  local f name
  for f in nat_add_helper:Nat.add propext_weak_iff:propext; do
    name="${f#*:}" f="tests/kernel_replay/closed/${f%:*}.ndjson"
    tlc_want 1 "verdict=reject detail=closed-stream: pinned dependency closure mismatch for \`$name\`" --replay "$f" --kernel internal
    cap "$T/lean" tmo 600 "$TL_REPLAY_BIN" --closed-stream "$f"
    [[ "$RC" == 1 ]] && grep -qF "pinned dependency closure mismatch for \`$name\`" "$T/lean" || fail "tl_replay $name rc=$RC $(tail -n 1 "$T/lean" | head -c 200)"
  done
}
# Kernel replay fixtures (bootstrap [5/19]): export streams the compiler cannot emit. Line 1
# carries the oracle in the exporter name; the internal kernel and the Lean replayer must both
# match it.
t_kreplay() { # t_kreplay STREAM
  local hdr why="" line rc
  hdr="$(head -n 1 "$1")"
  case "$hdr" in
    *'#![oracle(replay_accept)]'*) ;;
    *'#![oracle(replay_reject('*'))]'*) why="${hdr#*'#![oracle(replay_reject('}"; why="${why%%'))]'*}" ;;
    *) fail "no replay oracle on $1" ;;
  esac
  cap "$T/tlc.log" tmo 300 "$TLC" --replay "$1" --base "$BASE" --kernel internal
  rc=$RC
  line="$(grep -m1 '^KERNEL_CHECK ' "$T/tlc.log" || true)"
  cap "$T/lean" tmo 600 "$TL_REPLAY_BIN" --base "$BASE" "$1"
  if [ -z "$why" ]; then
    [[ "$rc" == 0 && "$line" == *" verdict=accept"* ]] || { echo "want: internal accept"; died "$T/tlc.log" "$rc"; }
    [[ "$RC" == 0 ]] && grep -q 'tcb-replay: accepted' "$T/lean" || fail "Lean must accept: rc=$RC $(tail -n 1 "$T/lean" | head -c 200)"
  else
    [[ "$rc" != 0 && "$rc" -lt 128 && "$line" == *" verdict=reject detail="*"$why"* ]] \
      || { echo "want: internal reject ($why)"; died "$T/tlc.log" "$rc"; }
    [[ "$RC" == 1 ]] && grep -qE 'tcb-replay: REFUSED: .*(kernel rejected|disagrees with kernel-derived)' "$T/lean" \
      || fail "Lean must reject: rc=$RC $(tail -n 1 "$T/lean" | head -c 200)"
  fi
}

# ---- Kernel-proof gate (lean4lean metatheory) and proof store --------------------------------------

KERNEL_ARGS=(kernel/tl.toml
  --file spec/level.tl --file spec/expr.tl --file spec/env.tl --file spec/typing.tl
  --file bignat.tl --file proofs/bignat_sound.tl --file level.tl --file proofs/level_sound.tl
  --file expr.tl --file proofs/expr_sound.tl --file proofs/whnf_sound.tl --base "$BASE" --allow-traps)
KERNEL_THEOREMS="level_equiv_antisymm lift_n_compose is_def_eq_env_mono allowed_axiom_rejects_flat_spoof
  level_arena_new_wf level_arena_push_param_wf level_arena_push_succ_wf level_arena_push_max_wf level_arena_push_imax_wf
  merge_atoms atoms_eq atoms_leq_fast is_leq_fast is_eq_fast
  bignat_add_sound bignat_shr_gt_65536_sound cmp_bn shr exec_bignat_cmp_sound exec_bignat_shr_word_guard_sound
  denote_name_distinguishes_quot_sound_from_choice
  loose_bvar_range_sound loose_bvar_range_zero_closed lift_expr_sound instantiate1_sound instantiate_rev_sound inst_level_params_sound
  whnf_beta_sound whnf_delta_sound whnf_iota_sound whnf_quot_lift_beta_sound whnf_nat_add_sound whnf_steps_sound whnf_preserves_has_type
  whnf_nat_sub_zero_sound whnf_nat_shl_zero_far_sound"
t_kernel_gate() {
  cap "$T/cold" tmo 900 "$TLC" "${KERNEL_ARGS[@]}" --kernel internal,lean,nanoda --store "$T/store" \
    --ndjson-out "$T/u.ndjson" --merged-out "$T/m.ndjson"
  [[ "$RC" == 0 ]] && passed "$T/cold" || died "$T/cold" "$RC"
  # 953 laws, 2112 records (7 of the laws are the restated `Clone` guarantees): the safety walk proves and records the contracts, invariants, measures
  # and call preconditions of the kernel's functions (H6, H7, H9). `LevelArena::mk_zero` (`&mut self`)
  # has a model, so its theorem `mk_zero.ensures` replaces the walk's record and the model adds one
  # definition. Other paths through `&mut` keep the walk alone, among them those that shift by over 16
  # bits (`BigNat::to_u64_opt` under `BigNat::shl`, `intern_key` under `push_node`): a kernel that
  # unfolds such a shift walks its power of two. The node contracts of the
  # `LevelArena` constructors (length, contents, last node) are among the records. `.len()` of a tuple-bound `Vec`
  # pattern has no model, which drops two records of the form `x <= x`. A `&self` call into another
  # file no longer havocs its receiver, which drops one `x <= x` join record of `mk_const`. The walk
  # covers every function of the chosen files, not only those with contracts, and proves their
  # shifts, truncations and subslices; the rest of their runtime checks stay (--allow-traps). 11
  # records (and defs) are the ranges of the machine values in compound bound values
  # (`_value_range_k`), such as the `u32`s of a `Seq<LevelNode>` a contract quantifies over. The 10
  # `Copy::copy` methods of the ghost types are checked, each a definition and its `ensures`.
  grep -q 'inducts=63 defs=427 laws=953' "$T/cold" || fail "counts: $(grep -oE 'inducts=[0-9]+ defs=[0-9]+ laws=[0-9]+' "$T/cold" | head -n 1)"
  grep -q 'accepted 2112 declaration records' "$T/cold" || fail "lean replay: $(grep -m1 'tcb-replay' "$T/cold")"
  no_axioms "$T/u.ndjson"
  # shellcheck disable=SC2086
  has_symbols "$T/u.ndjson" $KERNEL_THEOREMS
  # The same streams through each checker on its own.
  cap "$T/lean-unit" tmo 900 "$TL_REPLAY_BIN" --base "$BASE" "$T/u.ndjson"
  [[ "$RC" == 0 ]] || fail "tl_replay unit rc=$RC $(tail -n 1 "$T/lean-unit")"
  cap "$T/lean-closed" tmo 900 "$TL_REPLAY_BIN" --closed-stream "$T/m.ndjson"
  [[ "$RC" == 0 ]] || fail "tl_replay closed rc=$RC $(tail -n 1 "$T/lean-closed")"
  nanoda_accepts "$T/m.ndjson"
  tlc_want 0 "verdict=accept" --replay "$T/m.ndjson" --kernel internal
}
# A --file bundle whose model holds a placeholder (unary `-` on a u64) is refused (bootstrap 11d).
t_kernel_file_bundle() {
  printf 'pub fn negate(x: u64) -> (r: u64)\n    ensures r == x\n{ -x }\n' > "$T/neg.tl"
  printf 'mod neg;\npub fn main() -> u8 { 0u8 }\n' > "$T/main.tl"
  printf '[package]\nname = "bad_file"\nversion = "0.1.0"\nkind = "bin"\nentry = "main.tl"\n\n[dependencies]\nlang = { path = "%s/lang" }\n' "$REPO_ROOT" > "$T/tl.toml"
  tlc_want 2 "verdict=check_err detail=t12-invalid-unop-type" "$T/tl.toml" --file neg.tl --kernel internal --no-ndjson
}
# A --file run walks the named files one at a time, so a call into another file that has a
# `requires` is refused: `need_big(0)` breaks `requires x > 5`.
t_kernel_file_requires() {
  printf 'use lang::int::u64;\n\npub fn need_big(x: u64) -> u64\n    requires x > 5u64\n{ x }\n' > "$T/other.tl"
  printf 'mod other;\nuse lang::int::{u8, u64};\nuse crate::other::need_big;\n\npub fn boom() -> u64 { need_big(0u64) }\n\npub fn main() -> u8 { 0u8 }\n' > "$T/main.tl"
  printf '[package]\nname = "file_requires"\nversion = "0.1.0"\nkind = "bin"\nentry = "main.tl"\n\n[dependencies]\nlang = { path = "%s/lang" }\n' "$REPO_ROOT" > "$T/tl.toml"
  tlc_want 3 'verdict=unproved detail=the `requires` of a function outside this unit is not checked: `need_big`' \
    "$T/tl.toml" --file main.tl --kernel internal --no-ndjson
}
# What a callee in a file that is not chosen may write through `&mut` is forgotten: a bare `&mut`
# variable handed on, by name or by path, and a `&mut self` method whose name readers share.
t_kernel_file_writes() {
  local u='use lang::int::u32;'
  printf '[package]\nname = "file_writes"\nversion = "0.1.0"\nkind = "lib"\nentry = "lib.tl"\n\n[dependencies]\nlang = { path = "%s/lang" }\n' "$REPO_ROOT" > "$T/tl.toml"
  printf 'mod %s;\n' writes handed pathed lenned > "$T/lib.tl"
  printf '%s\n\npub trait Bump { fn len(&mut self); }\n\nimpl Bump for u32 { fn len(&mut self) { *self = 7u32; } }\n\npub fn zero(a: &mut u32) { *a = 0u32; }\n' "$u" > "$T/writes.tl"
  printf '%s\nuse crate::writes::zero;\n\npub fn handed(a: &mut u32) {\n    let u = *a;\n    zero(a);\n    assert(*a == u);\n}\n' "$u" > "$T/handed.tl"
  printf '%s\n\npub fn pathed(a: &mut u32) {\n    let u = *a;\n    crate::writes::zero(a);\n    assert(*a == u);\n}\n' "$u" > "$T/pathed.tl"
  printf '%s\nuse crate::writes::Bump;\n\npub fn lenned() {\n    let mut a: u32 = 1u32;\n    a.len();\n    assert(a == 1u32);\n}\n' "$u" > "$T/lenned.tl"
  local law
  for law in handed pathed lenned; do
    tlc_want 1 "proof failed for law \`${law}_safe_assert_0\`" "$T/tl.toml" --file "$law.tl" --kernel internal --no-ndjson
  done
}
# A law resolves a name by its last segment, so a `use` or a path into a file that is not chosen is
# refused when the run declares the same name: it would be read as the run's item.
t_kernel_file_outside() {
  local u='use lang::int::u32;'
  printf '[package]\nname = "file_outside"\nversion = "0.1.0"\nkind = "lib"\nentry = "lib.tl"\n\n[dependencies]\nlang = { path = "%s/lang" }\n' "$REPO_ROOT" > "$T/tl.toml"
  printf 'mod %s;\n' theirs ours imported pathed > "$T/lib.tl"
  printf '%s\n\npub ghost fn helper() -> u32 { 5u32 }\n' "$u" > "$T/theirs.tl"
  printf '%s\n\npub ghost fn helper() -> u32 { 0u32 }\n' "$u" > "$T/ours.tl"
  printf '%s\nuse crate::theirs::helper;\n\npub law claim()\n    ensures helper() == 0u32\n    by bv;\n' "$u" > "$T/imported.tl"
  printf '%s\n\npub law claim2()\n    ensures crate::theirs::helper() == 0u32\n    by bv;\n' "$u" > "$T/pathed.tl"
  local run=("$T/tl.toml" --kernel internal --no-ndjson) f
  for f in imported pathed; do
    tlc_want 3 '`helper` of module `theirs`, which no file of the run declares' "${run[@]}" --file ours.tl --file "$f.tl"
  done
  tlc_want 1 'proof failed for law `claim`' "${run[@]}" --file theirs.tl --file imported.tl
}
# A --file run makes every check of the whole-crate path. Each of these passed when it made only its
# own, or could: recursion through a generic or a trait method in another file, a false ghost
# `assert`, the contract of another `Type::name`, an index run twice in the proof, a `Vec` of the
# program's own modelled as `std`'s, and a measured cycle that no one file walks.
t_kernel_file_checks() {
  local u='use lang::int::{u8, u32};' run=(--kernel internal --no-ndjson)
  crate() { # crate NAME: a bin crate $T/NAME whose entry is main.tl
    mkdir -p "$T/$1"
    printf '[package]\nname = "%s"\nversion = "0.1.0"\nkind = "bin"\nentry = "main.tl"\n\n[dependencies]\nlang = { path = "%s/lang" }\nstd = { path = "%s/std" }\n' \
      "$1" "$REPO_ROOT" "$REPO_ROOT" > "$T/$1/tl.toml"
  }
  local all=(--file main.tl --file a.tl --file b.tl) m
  for m in generic measured; do
    crate "$m"
    printf 'mod a;\nmod b;\n%s\nuse crate::a::ping;\n\npub fn main() -> u8 { let _r = ping(0u32); 0u8 }\n' "$u" > "$T/$m/main.tl"
    local d=''
    [ "$m" != measured ] || d=' decreases x'
    printf '%s\nuse crate::b::pong;\n\npub fn ping(x: u32) -> u32%s { let t = 0u8; pong(x, &t) }\n' "$u" "$d" > "$T/$m/a.tl"
    printf '%s\nuse crate::a::ping;\n\npub fn pong<T>(x: u32, _t: &T) -> u32%s { ping(x) }\n' "$u" "$d" > "$T/$m/b.tl"
  done
  tlc_want 2 'verdict=check_err detail=undeclared-div' "$T/generic/tl.toml" "${all[@]}" "${run[@]}"
  tlc_want 3 'a recursion through calls between files is not checked to end' "$T/measured/tl.toml" "${all[@]}" "${run[@]}"
  crate traits
  printf '%s\nuse crate::a::ping;\nuse crate::b::S;\n\npub fn main() -> u8 { let s = S {}; let _r = ping(&s, 0u32); 0u8 }\n' "$u" > "$T/traits/main.tl"
  printf '%s\nuse crate::b::{S, Tr};\n\npub fn ping(s: &S, x: u32) -> u32 { s.pong(x) }\n' "$u" > "$T/traits/a.tl"
  printf '%s\nuse crate::a::ping;\n\npub struct S {}\npub trait Tr { fn pong(&self, x: u32) -> u32; }\nimpl Tr for S { fn pong(&self, x: u32) -> u32 { ping(self, x) } }\n' "$u" > "$T/traits/b.tl"
  tlc_want 3 'a file outside the root crate' "$T/traits/tl.toml" "${all[@]}" "${run[@]}"
  sed -i '1i mod a;\nmod b;' "$T/traits/main.tl"
  tlc_want 2 'workspace typecheck/borrowcheck failed' "$T/traits/tl.toml" "${all[@]}" "${run[@]}"
  crate vec
  printf 'mod a;\nmod b;\n%s\nuse crate::b::f;\n\npub fn main() -> u8 { if f() == 3usize { 42u8 } else { 7u8 } }\n' \
    'use lang::int::{u8, usize};' > "$T/vec/main.tl"
  printf 'use lang::int::usize;\n\npub struct Vec { pub n: usize }\n\nimpl Vec {\n    pub fn new() -> Vec { Vec { n: 3usize } }\n    pub fn len(&self) -> usize { self.n }\n}\n' > "$T/vec/a.tl"
  printf 'use lang::int::usize;\nuse crate::a::Vec;\n\npub fn f() -> (r: usize)\n    ensures r == 0usize\n{ let v = Vec::new(); v.len() }\n' > "$T/vec/b.tl"
  tlc_want 1 'proof failed for law `f`' "$T/vec/tl.toml" "${all[@]}" "${run[@]}"
  crate ghost
  printf '%s\n\npub ghost fn bad() {\n    assert(1u32 == 2u32);\n}\n\npub fn main() -> u8 { 0u8 }\n' "$u" > "$T/ghost/main.tl"
  tlc_want 3 'an `assert`, `calc` or `induction` in a ghost `fn` is not checked' "$T/ghost/tl.toml" --file main.tl "${run[@]}"
  crate method
  cat > "$T/method/main.tl" <<'TL'
use lang::int::{u8, u32, u64};

pub struct W<T> { pub t: T }

impl W<u32> {
    pub fn v(&self) -> (r: u32) ensures r == 1u32 { 1u32 }
}

impl W<u64> {
    pub fn v(&self) -> (r: u32) ensures r == 2u32 { 2u32 }
}

pub fn f(w: &W<u64>) -> (r: u32)
    ensures r == 1u32
{ w.v() }

pub fn main() -> u8 { let w = W::<u64> { t: 0u64 }; if f(&w) == 2u32 { 42u8 } else { 7u8 } }
TL
  tlc_want 4 'a method that shares its `Type::name` with another' "$T/method/tl.toml" --file main.tl "${run[@]}"
  # The same over two files, only one of them chosen.
  crate split
  printf 'mod a;\nmod b;\nmod c;\n%s\n\npub fn main() -> u8 { 0u8 }\n' "$u" > "$T/split/main.tl"
  printf 'use lang::int::u32;\n\npub struct W<T> { pub t: T }\n\nimpl W<u32> {\n    pub fn v(&self) -> (r: u32) ensures r == 1u32 { 1u32 }\n}\n' > "$T/split/a.tl"
  printf 'use lang::int::{u32, u64};\nuse crate::a::W;\n\nimpl W<u64> {\n    pub fn v(&self) -> (r: u32) ensures r == 2u32 { 2u32 }\n}\n' > "$T/split/b.tl"
  printf 'use lang::int::u32;\nuse crate::a::W;\n\npub fn f(w: &W<u32>) -> (r: u32)\n    ensures r == 1u32\n{ w.v() }\n' > "$T/split/c.tl"
  tlc_want 4 'a method that shares its `Type::name` with another' "$T/split/tl.toml" --file a.tl --file c.tl "${run[@]}"
  # A destructor in a file that is not chosen is refused where a chosen function may run it.
  crate dtor
  printf 'mod a;\nmod b;\n%s\n\npub fn main() -> u8 { 0u8 }\n' "$u" > "$T/dtor/main.tl"
  printf 'use lang::drop::Drop;\nuse lang::int::u32;\n\npub struct Bomb { pub x: u32 }\n\nimpl Drop for Bomb {\n    effect E = ();\n    fn drop(self) { let Bomb { x } = self; let _y = 10u32 / x; }\n}\n\npub fn make() -> Bomb { Bomb { x: 0u32 } }\n' > "$T/dtor/a.tl"
  printf 'use crate::a::make;\n\npub fn f() { let _b = make(); }\n' > "$T/dtor/b.tl"
  tlc_want 4 'a destructor does more than release memory' "$T/dtor/tl.toml" --file b.tl "${run[@]}"
  tlc_want 0 'verdict=pass' "$T/dtor/tl.toml" --file main.tl "${run[@]}"
  # A trait contract of a file that is not chosen binds a chosen impl, and nothing proves it.
  crate trait_contract
  printf 'mod a;\nmod b;\n%s\n\npub fn main() -> u8 { 0u8 }\n' "$u" > "$T/trait_contract/main.tl"
  printf 'use lang::int::u32;\n\npub trait Get { fn get(&self) -> (r: u32) ensures r == 1u32; }\n' > "$T/trait_contract/a.tl"
  printf 'use lang::int::u32;\nuse crate::a::Get;\n\npub struct S {}\nimpl Get for S { fn get(&self) -> (r: u32) { 2u32 } }\n' > "$T/trait_contract/b.tl"
  tlc_want 3 'a chosen file implements a trait, and a trait of the crate states a contract' "$T/trait_contract/tl.toml" --file b.tl "${run[@]}"
  crate index
  cat > "$T/index/main.tl" <<'TL'
use lang::int::{u8, u32, usize};

pub fn set(x: &mut u32)
    ensures *x == 1u32
{ *x = 1u32; }

pub fn f() -> (r: usize)
    ensures r == 2usize
{
    let mut a: [u32; 4] = [0u32, 0u32, 0u32, 0u32];
    let mut i = 0usize;
    set(&mut a[{ i += 1usize; i }]);
    i
}

pub fn main() -> u8 { if f() == 1usize { 42u8 } else { 7u8 } }
TL
  # Refused before the proof is built, which would run the index twice.
  tlc_want 3 'an index with side effects in a place that is written back' \
    "$T/index/tl.toml" --file main.tl "${run[@]}"
  # Runtime checks are proven unless --allow-traps keeps them; contracts are proven either way.
  crate traps
  printf '%s\n\npub fn inc(x: u32) -> u32 { x + 1u32 }\n\npub fn main() -> u8 { 0u8 }\n' "$u" > "$T/traps/main.tl"
  tlc_want 3 'verdict=refuted detail=inc.overflow' "$T/traps/tl.toml" --file main.tl "${run[@]}"
  tlc_want 0 'verdict=pass' "$T/traps/tl.toml" --file main.tl --allow-traps "${run[@]}"
  grep -q ' traps=allowed verdict=pass' "$T/tlc.log" || fail "--allow-traps run does not say so"
  sed -i 's/^pub fn inc(x: u32) -> u32 /pub fn inc(x: u32) -> (r: u32) ensures r == x /' "$T/traps/main.tl"
  tlc_want 3 'verdict=refuted detail=inc.ensures' "$T/traps/tl.toml" --file main.tl --allow-traps "${run[@]}"
  tlc_want 2 'no file of the root crate matches `--file nope.tl`' "$T/traps/tl.toml" --file nope.tl "${run[@]}"
}
# A chosen type's method in a file not chosen is still the type's: a law read such a `clone` as the
# identity. The whole-crate check now refuses a `clone` given to another file's type.
t_kernel_file_identity() {
  local u='use lang::int::u32;'
  printf '[package]\nname = "file_identity"\nversion = "0.1.0"\nkind = "lib"\n\n[dependencies]\nlang = { path = "%s/lang" }\n' "$REPO_ROOT" > "$T/tl.toml"
  printf '%s\n\npub struct S { pub v: u32 }\n\npub law same(s: S)\n    ensures s.clone().v == s.v\n{}\n' "$u" > "$T/ty.tl"
  printf 'mod ty;\nmod own;\n' > "$T/lib.tl"
  printf '%s\nuse crate::ty::S;\n\nimpl S { pub fn clone(&self) -> S { S { v: 0u32 } } }\n' "$u" > "$T/own.tl"
  tlc_want 2 'code=impl-shadowed' "$T/tl.toml" --file ty.tl --kernel internal --no-ndjson
}
t_kernel_store() { # a warm store matches the fresh proofs byte for byte; a one-byte tamper is detected
  local run
  run() {
    cap "$T/$1" tmo 900 "$TLC" "${KERNEL_ARGS[@]}" --kernel internal --store "$T/store" \
      --ndjson-out "$T/$1.u.ndjson" --merged-out "$T/$1.m.ndjson"
    [[ "$RC" == 0 ]] && passed "$T/$1" || died "$T/$1" "$RC"
  }
  stored() { grep -q " $2 verdict=pass" "$T/$1" || fail "$1 run: want $2, got $(grep -o 'store_hits=.*' "$T/$1" | head -n 1)"; }
  run cold
  run warm
  stored warm 'store_hits=1 store_misses=0 store_tampered=0'
  cmp -s "$T/cold.u.ndjson" "$T/warm.u.ndjson" || fail "warm unit NDJSON differs from cold"
  local blob
  blob="$(ls "$T"/store/spec/*.tls1 | head -n 1)"
  printf '\xFF' | dd of="$blob" bs=1 seek=32 count=1 conv=notrunc status=none
  run tampered
  stored tampered 'store_hits=0 store_misses=1 store_tampered=1'
  cmp -s "$T/cold.u.ndjson" "$T/tampered.u.ndjson" || fail "unit NDJSON after eviction differs from cold"
}
# The declaration-stream spec admits no proof of False: each probe proves everything its exploit
# needs, then claims the bogus declaration valid, and that claim must fail. The law named is the
# claim, so a probe that broke earlier for another reason is not a pass.
t_spec_false() { # t_spec_false PROBE CLAIM_LAW
  cp -R kernel "$T/kernel"
  sed -i "s|\"\.\./|\"$REPO_ROOT/|g" "$T/kernel/tl.toml"
  cp "tools/fuzz-kernel/spec_false_$1.tl.in" "$T/kernel/spec/probe_false.tl"
  echo 'mod probe_false;' >> "$T/kernel/spec.tl"
  tlc_want 1 "verdict=reject detail=proof failed for law \`$2\`" "$T/kernel/tl.toml" \
    --file spec/level.tl --file spec/expr.tl --file spec/env.tl --file spec/typing.tl \
    --file spec/probe_false.tl --base "$BASE" --kernel internal --no-ndjson
}

# The definitions of kernel/spec are lean4lean's (tools/mirror), proved equal in Lean on the whole
# kernel unit, where the kernel's soundness laws become theorems over lean4lean's definitions.
t_mirror() {
  cap "$T/log" tmo 900 tools/mirror/check.sh --extract "$TLC" kernel "$T/mirror"
  [[ "$RC" == 0 ]] && grep -q '^mirror: [0-9]* of [0-9]* inductives and definitions mirrored' "$T/log" &&
    grep -q '^extract: [0-9]* kernel soundness theorems over lean4lean' "$T/log" ||
    fail "rc=$RC $(grep -m3 -E 'error|verdict=reject' "$T/log" | head -c 400)"
}
# A changed definition fails that check: here `instVar` no longer lowers a variable above the cut.
# tlc still accepts the spec; only the proof that it is lean4lean's `instVar` fails.
t_mirror_drift() {
  cp -R kernel "$T/kernel"
  sed -i "s|\"\.\./|\"$REPO_ROOT/|g" "$T/kernel/tl.toml"
  sed -i 's/else { VExpr::bvar(i.saturating_sub(1)) }/else { VExpr::bvar(i) }/' "$T/kernel/spec/expr.tl"
  ! cmp -s kernel/spec/expr.tl "$T/kernel/spec/expr.tl" || fail "the change did not apply"
  cap "$T/log" tmo 900 tools/mirror/check.sh "$TLC" "$T/kernel" "$T/mirror"
  [[ "$RC" != 0 ]] && grep -q '^PROVE_SPEC .* verdict=pass' "$T/log" && grep -q 'instVar_mirror' "$T/log" ||
    fail "rc=$RC $(grep -m3 -E 'error|verdict=|mirror' "$T/log" | head -c 400)"
}
# So does a rule of the judgment with a premise missing: `structEta` without `info.nindices == 0`
# (unsound for an indexed family) still proves every law of the spec in tlc.
t_mirror_drift_rule() {
  cp -R kernel "$T/kernel"
  sed -i "s|\"\.\./|\"$REPO_ROOT/|g" "$T/kernel/tl.toml"
  sed -i '/^        requires info\.nindices == 0$/d' "$T/kernel/spec/typing.tl"
  ! cmp -s kernel/spec/typing.tl "$T/kernel/spec/typing.tl" || fail "the change did not apply"
  cap "$T/log" tmo 900 tools/mirror/check.sh "$TLC" "$T/kernel" "$T/mirror"
  [[ "$RC" != 0 ]] && grep -q '^PROVE_SPEC .* verdict=pass' "$T/log" &&
    grep -q '^tools/mirror/Mirror.lean:[0-9]*:[0-9]*: error' "$T/log" && grep -q 'structEta' "$T/log" ||
    fail "rc=$RC $(grep -m3 -E 'error|verdict=|mirror' "$T/log" | head -c 400)"
}
# The pending judgments are checked too: with `VEnvWFDecls.empty` unreachable (`requires false`, so
# `VEnv.WF` holds of nothing) tlc still proves the spec, and only the two-way rule for histories fails.
t_mirror_drift_wf() {
  cp -R kernel "$T/kernel"
  sed -i "s|\"\.\./|\"$REPO_ROOT/|g" "$T/kernel/tl.toml"
  sed -i '/^    empty()$/{n;s/^        ensures VEnvWFDecls(/        requires false\n&/}' "$T/kernel/spec/typing.tl"
  ! cmp -s kernel/spec/typing.tl "$T/kernel/spec/typing.tl" || fail "the change did not apply"
  cap "$T/log" tmo 900 tools/mirror/check.sh "$TLC" "$T/kernel" "$T/mirror"
  [[ "$RC" != 0 ]] && grep -q '^PROVE_SPEC .* verdict=pass' "$T/log" &&
    grep -q '^tools/mirror/Mirror.lean:[0-9]*:[0-9]*: error' "$T/log" && grep -q 'VEnvWFDecls\.empty' "$T/log" ||
    fail "rc=$RC $(grep -m3 -E 'error|verdict=|mirror' "$T/log" | head -c 400)"
}
# Every declaration of Mirror.lean is audited, not only the `_mirror` theorems: the `def` rule without
# `ci.WF(env)`, with the proof of its check replaced by `sorry` in a copy of the file, still fails.
t_mirror_sorry() {
  mkdir -p "$T/tree/tools"
  local c
  for c in compiler door export lang pcb std tactics_api tcb term; do ln -s "$REPO_ROOT/$c" "$T/tree/$c"; done
  cp -R kernel "$T/tree/kernel"
  cp -R tools/mirror "$T/tree/tools/mirror"
  sed -i '/^    def(env: VEnv, ci: VDefVal, env2: VEnv)$/{n;/^        requires ci\.WF(env)$/d}' "$T/tree/kernel/spec/typing.tl"
  ! cmp -s kernel/spec/typing.tl "$T/tree/kernel/spec/typing.tl" || fail "the change did not apply"
  awk '/^theorem VDeclWF_def_rule /{s=1} s==2 && /^[^ ]/{s=0} s==2{next} {print}
    s==1 && /:= by$/{print "  sorry\n"; s=2}' tools/mirror/Mirror.lean >"$T/tree/tools/mirror/Mirror.lean"
  cap "$T/log" tmo 900 "$T/tree/tools/mirror/check.sh" "$(realpath "$TLC")" kernel "$REPO_ROOT/$T/mirror"
  [[ "$RC" != 0 ]] && grep -q '^PROVE_SPEC .* verdict=pass' "$T/log" &&
    grep -qF '`TlMirror.VDeclWF_def_rule` uses [sorryAx]' "$T/log" ||
    fail "rc=$RC $(grep -m3 -E 'error|verdict=|mirror' "$T/log" | head -c 400)"
}

# ---- Proof-kernel fuzzing (tools/fuzz-kernel) --------------------------------------------------------

# The three kernels on generated and mutated declaration streams (they agree up to the differences
# tools/fuzz-kernel/FINDINGS.md explains), and kernel/level.tl and kernel/bignat.tl against Lean on
# random and boundary inputs. Seeded: the same cases every run.
t_fuzz_kernel() {
  cap "$T/fuzz.log" tmo 1200 env TLC="$TLC" python3 tools/fuzz-kernel/run.py --jobs "$FUZZ_JOBS" --work "$T/w"
  [[ "$RC" == 0 ]] && grep -qF 'fuzz-kernel: PASS (bignat,level,kernels)' "$T/fuzz.log" \
    || fail "rc=$RC $(grep -m3 -E '^FINDING|rror' "$T/fuzz.log" | head -c 400)"
}
# tools/fuzz arrays: array-and-loop programs (value semantics: in-place updates, shared frame slots,
# moves between blocks). The x86_64 and C binaries must give the reference's result on every seed.
t_fuzz_x64_arrays() {
  cap "$T/fuzz.log" tmo 1200 python3 -I tools/fuzz/e2e.py arrays --tlc "$TLC" --root "$REPO_ROOT" \
    --seeds 0:200 --jobs "$FUZZ_JOBS" --out "$T/w"
  [[ "$RC" == 0 ]] && grep -qF 'x86:run: 200' "$T/fuzz.log" && grep -qF 'c:run: 200' "$T/fuzz.log" \
    && grep -qF 'failures: 0 in 0 groups' "$T/fuzz.log" \
    || fail "rc=$RC $(grep -m4 -E '^failures|^  \[|rror' "$T/fuzz.log" | head -c 400)"
}
# tools/fuzz verdict over `&mut`: a function that changes its arguments, a caller that reads them
# back, and their mutants. `pass` means no input breaks a contract, and no proof term may be refused
# by the kernel. The pass lines keep it from passing with nothing proved.
t_fuzz_verdict_mut() {
  cap "$T/fuzz.log" tmo 1200 python3 -I tools/fuzz/e2e.py verdict --shapes mut --tlc "$TLC" \
    --root "$REPO_ROOT" --seeds 0:40 --jobs "$FUZZ_JOBS" --out "$T/w"
  [[ "$RC" == 0 ]] && grep -qF 'programs: 40' "$T/fuzz.log" && grep -qF 'failures: 0 in 0 groups' "$T/fuzz.log" \
    && ! grep -qE ':(precheck_err|crash):' "$T/fuzz.log" \
    && [ "$(grep -cE 'shape:mut-[a-z]+:pass:' "$T/fuzz.log")" -ge 3 ] \
    || fail "rc=$RC $(grep -m4 -E '^failures|^  \[|precheck_err|crash|rror' "$T/fuzz.log" | head -c 400)"
}
# A wrong kernel/FILE, on which the proof gate still says pass, fails the fuzzer's PART.
t_fuzz_wrong() { # t_fuzz_wrong PART FILE OLD NEW
  mkdir -p "$T/tree/tools"
  local c
  for c in compiler door export lang pcb std tactics_api tcb term; do ln -s "$REPO_ROOT/$c" "$T/tree/$c"; done
  cp -R kernel "$T/tree/kernel"
  cp -R tools/fuzz-kernel "$T/tree/tools/fuzz-kernel"
  python3 - "$T/tree/kernel/$2" "$3" "$4" <<'EOF' || fail "the mutation made no edit"
import sys
path, old, new = sys.argv[1:]
src = open(path).read()
if src.count(old) != 1:
    sys.exit(f"{old!r} occurs {src.count(old)} times in {path}")
open(path, "w").write(src.replace(old, new))
EOF
  cap "$T/fuzz.log" tmo 900 env TLC="$TLC" python3 "$T/tree/tools/fuzz-kernel/run.py" --only "$1" \
    --jobs "$FUZZ_JOBS" --work "$T/w"
  [[ "$RC" == 1 ]] && grep -qF "fuzz-kernel: FAIL: $1 ($1)" "$T/fuzz.log" && grep -q '^FINDING' "$T/fuzz.log" \
    || fail "rc=$RC $(tail -n 1 "$T/fuzz.log" | head -c 200)"
}

# ---- kernel/bignat.tl and compiler/driver/accel_core.tl -----------------------------------------------

t_bignat_tier1() {
  cap "$T/c" tmo 300 "$TLC" --no-verify kernel/bignat.tl
  [[ "$RC" == 0 ]] && grep -q 'verdict=unverified' "$T/c" || died "$T/c" "$RC"
}
t_bignat_tier2() { tlc_want 0 "verdict=pass" kernel/bignat.tl --kernel internal --no-ndjson; grep -q 'ndjson=none' "$T/tlc.log" || fail "NDJSON emitted"; }
t_bignat_tier3() {
  prove3 bn kernel/bignat.tl -o "$T/bn.o" --emit-pcc "$T/cert.lean"
  grep -q ' brks=0 ' "$T/bn.prove" && grep -q ' cert_funs=0/' "$T/bn.prove" || fail "brks/cert_funs changed"
  [ ! -f "$T/cert.lean" ] || fail "unexpected certificate (bignat has no AsmFn functions)"
  [ -s "$T/bn.o" ] || fail "empty object"
  no_axioms "$T/bn.u.ndjson"
  [ "$(field "$T/bn.prove" thms)" -ge 380 ] || fail "thms=$(field "$T/bn.prove" thms) < 380"
  has_symbols "$T/bn.u.ndjson" BigNat bignat_limbs bignat_denote trim_limbs_len Ordering
  local ens uniq safe
  read -r ens uniq safe <<<"$(awk '
    /"in":/ { id=$0; sub(/.*"in":/,"",id); sub(/[^0-9].*/,"",id); s=$0; sub(/.*"str":"/,"",s); sub(/".*/,"",s); nm[id]=s }
    /"thm":\{/ { n=$0; sub(/.*"name":/,"",n); sub(/[^0-9].*/,"",n); t=$0; sub(/.*"type":/,"",t); sub(/[^0-9].*/,"",t)
      if (nm[n] == "ensures") { c++; if (!(t in ty)) { ty[t]=1; u++ } }
      if (nm[n] ~ /_safe_/) s2++ }
    END { print c+0, u+0, s2+0 }' "$T/bn.u.ndjson")"
  [ "$ens" -ge 15 ] && [ "$uniq" -ge 15 ] && [ "$safe" -ge 100 ] || fail "ensures=$ens distinct=$uniq safe_site=$safe"
}
# A false-spec mutant of kernel/bignat.tl, in a crate directory so that only the mutation differs.
# The directory is $T itself: standalone proving looks for the std and lang contracts in at most
# five directories from the file upwards, so a deeper copy fails for the wrong reason.
bignat_mutant() { # bignat_mutant SED_EXPR...
  local d="$T"
  mkdir -p "$d/proofs"
  cp kernel/tl.toml "$d/"
  cp kernel/proofs/bignat_sound.tl "$d/proofs/"
  local args=() e
  for e in "$@"; do args+=(-e "$e"); done
  sed "${args[@]}" -e '' kernel/bignat.tl > "$d/bignat.tl"
  if [ $# -gt 0 ] && cmp -s kernel/bignat.tl "$d/bignat.tl"; then fail "mutation made no edit"; fi
}
t_bignat_control() { bignat_mutant; tlc_want 0 "verdict=pass" "$T/bignat.tl" --kernel internal --no-ndjson; }
t_bignat_overflow() {
  bignat_mutant 's/requires word_shift <= 33_554_432usize && src.len() <= 33_554_432usize && bit_shift < 32u32//'
  tlc_want 3 "verdict=refuted detail=shl_limbs.overflow(r1 + 1)" "$T/bignat.tl" --kernel internal --no-ndjson
}
# An indexed write past the end is never `pass`: in an in-place helper, and in `div_rem`, where the
# length has to survive the writes in both arms of an `if`.
t_bignat_oob() {
  bignat_mutant 's/limbs\[i\] = lo;/limbs[i + 1usize] = lo;/'
  tlc_want 3 'verdict=unproved detail=proof failed for law `mul_add_u32_in_place_safe_bounds_' "$T/bignat.tl" --kernel internal --no-ndjson
  bignat_mutant 's/q\[j\] = qj;/q[j + 1usize] = qj;/'
  tlc_want 3 'verdict=unproved detail=proof failed for law `div_rem_safe_bounds_' "$T/bignat.tl" --kernel internal --no-ndjson
}
# false_spec NAME MODE: five false specs under three kernel modes (bootstrap [17/19] 17c).
t_false_spec() {
  local file rc=3 want
  case "$1" in
    bogus_law) probe_src bogus_law > "$T/$1.tl"; file="$T/$1.tl"; want='verdict=unproved detail=proof failed for law `bogus_imax_zero`' ;;
    bogus_exec) probe_src bogus_exec > "$T/$1.tl"; file="$T/$1.tl"; want='verdict=unproved detail=proof failed for law `bogus_all_eq`' ;;
    m1) bignat_mutant 's/bignat_limbs(r) == Seq::empty()/bignat_limbs(r) == Seq::singleton(1u32)/' 's/bignat_denote(r) == 0/bignat_denote(r) == 7/'
        file="$T/bignat.tl"; want='verdict=unproved detail=proof failed for law `BigNat::zero`' ;;
    m2) bignat_mutant 's/ensures (n as Nat) <= limbs.view().len()/ensures (n as Nat) > limbs.view().len()/'
        file="$T/bignat.tl"; want='verdict=refuted detail=trim_limbs_len.ensures' ;;
    m3) bignat_mutant 's/bignat_limbs(\*self)\.len() == 0/bignat_limbs(*self).len() != 0/'
        file="$T/bignat.tl"; want='verdict=unproved detail=proof failed for law `BigNat::is_zero`' ;;
  esac
  case "$2" in
    mem) tlc_want "$rc" "$want" "$file" --kernel internal --no-ndjson --base "$BASE" ;;
    int) tlc_want "$rc" "$want" "$file" --kernel internal --base "$BASE" --ndjson-out "$T/u.ndjson" ;;
    all) tlc_want "$rc" "$want" "$file" --kernel internal,lean,nanoda --base "$BASE" --ndjson-out "$T/u.ndjson" ;;
  esac
}
t_accel_core() {
  prove3 ac compiler/driver/accel_core.tl -o "$T/ac.o" --emit-pcc "$T/cert.lean"
  grep -q ' brks=0 ' "$T/ac.prove" && grep -q ' cert_funs=0/' "$T/ac.prove" || fail "brks/cert_funs changed"
  [ ! -f "$T/cert.lean" ] && [ -s "$T/ac.o" ] || fail "unexpected certificate or missing object"
  [ "$(field "$T/ac.prove" thms)" -ge 567 ] || fail "thms=$(field "$T/ac.prove" thms) < 567"
  no_axioms "$T/ac.u.ndjson"
  has_symbols "$T/ac.u.ndjson" lia_check_equiv bv_check_equiv ring_check_equiv cc_check_equiv inst_check_equiv \
    sim_core_mir_equiv sim_mir_a64_equiv a64_layout_decode_equiv pcb_wf_equiv link_check_equiv data_check_equiv
}
# The accelerator natives, compiled and run on edge operands, against the values x86-64 gives.
# Each native equals its reference definition by a kernel-checked law (accel.core).
t_accel_edges() {
  {
    cat compiler/driver/accel_core.tl
    cat <<'TL'

pub fn main() -> u8 {
    let max: u64 = 0xffff_ffff_ffff_ffffu64;
    let top: u64 = 0x8000_0000_0000_0000u64;
    let lim: u64 = 0x7fff_ffff_ffff_ffffu64;
    if bv_sub_mod64_native(0u64, 0u64) != 0u64 { return 1u8; }
    if bv_sub_mod64_native(0u64, 1u64) != max { return 2u8; }
    if bv_sub_mod64_native(1u64, 0u64) != 1u64 { return 3u8; }
    if bv_sub_mod64_native(0u64, max) != 1u64 { return 4u8; }
    if bv_sub_mod64_native(max, max) != 0u64 { return 5u8; }
    if bv_sub_mod64_native(lim, top) != max { return 6u8; }
    if bv_sub_mod64_native(top, 1u64) != lim { return 7u8; }
    if !wf_sites_coverage_native(0u64, 0u64) { return 10u8; }
    if wf_sites_coverage_native(1u64, 0u64) { return 11u8; }
    if !wf_sites_coverage_native(1u64, 1u64) { return 12u8; }
    if !wf_sites_coverage_native(0u64, max) { return 13u8; }
    if !wf_sites_coverage_native(max, max) { return 14u8; }
    if wf_sites_coverage_native(max, max - 1u64) { return 15u8; }
    if wf_sites_coverage_native(top, lim) { return 16u8; }
    if !wf_sites_coverage_native(top, top) { return 17u8; }
    // rel32: the CPU's target is site + 4 + sext(field) mod 2^64; wrapping below 0 is refused.
    if !link_reloc_x64_abs_native(3u32, 0x10u32, 0x1000u64, 0x1014u64, 0u64, false, 0u32) { return 20u8; }
    if link_reloc_x64_abs_native(3u32, 0x10u32, 0x1000u64, 0x1010u64, 0u64, false, 0u32) { return 21u8; }
    if !link_reloc_x64_abs_native(3u32, 0xffff_fffcu32, 0x1000u64, 0x1000u64, 0u64, false, 0u32) { return 22u8; }
    if link_reloc_x64_abs_native(3u32, 0xffff_fff0u32, 0u64, max - 11u64, 0u64, false, 0u32) { return 23u8; }
    if !link_reloc_x64_abs_native(3u32, 0x8000_0000u32, 0x7fff_fffcu64, 0u64, 0u64, false, 0u32) { return 24u8; }
    if link_reloc_x64_abs_native(3u32, 0x8000_0000u32, 0x7fff_fffbu64, max, 0u64, false, 0u32) { return 25u8; }
    if !link_reloc_x64_abs_native(3u32, 0x7fff_ffffu32, lim, 0x8000_0000_8000_0002u64, 0u64, false, 0u32) { return 26u8; }
    if link_reloc_x64_abs_native(3u32, 0u32, top, top + 4u64, 0u64, false, 0u32) { return 27u8; }
    if !link_reloc_x64_abs_native(4u32, 0u32, 0u64, 7u64, 7u64, false, 0u32) { return 28u8; }
    if link_reloc_x64_abs_native(4u32, 0u32, 0u64, 7u64, 6u64, false, 1u32) { return 29u8; }
    if !link_reloc_x64_abs_native(4u32, 0u32, 0u64, 7u64, 6u64, true, 2u32) { return 30u8; }
    0u8
}
TL
  } > "$T/accel_edges.tl"
  mkdir -p "$T/w"
  cp "$T/accel_edges.tl" "$T/w/main.tl"
  printf '[package]\nname = "w"\nversion = "0.1.0"\nkind = "bin"\nentry = "main.tl"\n\n[dependencies]\nlang = { path = "%s/lang" }\n' "$REPO_ROOT" > "$T/w/tl.toml"
  c_build "$T/w/tl.toml" "$T/w/exe"
  run_exit "$T/w/exe" 0
}
t_accel_mutant() { # t_accel_mutant control|mask|lia|sim
  local src="$T/$1.tl" e='' want=''
  case "$1" in
    mask) e='s/let b28_21 = (w >> 21u32) & 0xffu32;/let b28_21 = (w >> 21u32) \& 0x7fu32;/'; want='law `a64_decode_g1_native`' ;;
    lia) e='s/let mb_ok = lia_mults_valid_native(mults, mult_is_neg)/let mb_ok = true/'; want='law `lia_farkas_check_native`' ;;
    sim) e='s/let edges_ok = sim_cm_edges_check_native(edge_target, edge_arg_cnt, blk_param_cnt);/let edges_ok = true;/'; want='law `accel_sim_core_mir_core`' ;;
  esac
  sed -e "$e" compiler/driver/accel_core.tl > "$src"
  if [ "$1" = control ]; then
    tlc_want 0 "verdict=pass" "$src" --kernel internal --no-ndjson --base "$BASE"
  else
    if cmp -s compiler/driver/accel_core.tl "$src"; then fail "mutation made no edit"; fi
    tlc_want 3 "verdict=unproved detail=proof failed for $want" "$src" --kernel internal --no-ndjson --base "$BASE"
  fi
}
t_accel_bench() {
  cap "$T/b" tmo 300 "$TLC" --bench-accel-1000
  [[ "$RC" == 0 ]] && grep -q 'ok=true' "$T/b" && grep -q 'paired9_ok=true' "$T/b" && grep -q 'ref_pins=12' "$T/b" \
    && grep -q 'verdict=pass' "$T/b" || died "$T/b" "$RC"
}
t_accel_parity() { tlc_want 0 "verdict=pass" --parity-14; grep -q 'clean_accept=14/14 tampered_reject=14/14 ref_pins=12' "$T/tlc.log" || fail "$(tail -n 1 "$T/tlc.log")"; }
t_accel_pins() { # t_accel_pins bench|compile
  sed 's/3c110c5b/3c110c5e/' pcb/accel_pins.toml > "$T/pins.toml"
  if cmp -s pcb/accel_pins.toml "$T/pins.toml"; then fail "pin tamper made no edit"; fi
  if [ "$1" = bench ]; then
    tlc_want 4 "accel_ref_pin_mismatch" --bench-accel-1000 --accel-pins "$T/pins.toml"
  else
    tlc_want 4 "accel_ref_pin_mismatch" examples/midpoint.tl --kernel internal --accel-pins "$T/pins.toml" --ndjson-out "$T/u.ndjson"
  fi
}
t_accel_equiv_audit() {
  {
    echo 'import machine.lean.AccelEquiv'
    local t
    for t in a64DecodeTagFast_eq_ref a64DecodeBrkImm_equiv all_14_attack_classes_verified checkStoreLiveSafeRef_iff_machine \
      checkStoreLiveSafeRef_mir_sound simMaAbiOkRef_implies_ra_and_probe ra_check_fun_implies_simMaAbiOkRef \
      linkRelocCall26Ref_iff_decodeA64Branch26Disp linkRelocCall26Ref_slide_sound wfExternFreshnessRef_eq_wfExterns \
      wfLinearTokensRef_eq_wfTerm_return wfTypes_linear_eq_contains_token; do
      echo "#print axioms Machine.AccelEquiv.$t"
    done
  } > "$T/audit.lean"
  lean_check "$T/audit.lean" "$T/out"
  [[ "$RC" == 0 ]] || fail "lean rc=$RC $(grep -m1 error "$T/out")"
  axiom_budget "$T/out" 12
}
# axiom_budget LOG N: N `#print axioms` answers, none outside {propext, Quot.sound}.
axiom_budget() {
  local n bad
  n="$(grep -cE "^'[^']+' (depends on axioms: \[(propext|Quot.sound)(, (propext|Quot.sound))*\]|does not depend on any axioms)\$" "$1" || true)"
  bad="$(grep -E 'sorryAx|Classical\.choice|ofReduceBool|trustCompiler' "$1" | head -n 1 || true)"
  [[ "$n" == "$2" && -z "$bad" ]] || fail "axiom budget: $n of $2 theorems within {propext, Quot.sound} $bad"
}

# ---- Soundness probes (bootstrap [10/19], [17/19], [19/19]) ------------------------------------------

probe_src() {
  case "$1" in
    bogus_law) cat <<'EOF'
use lang::ghost_num::Nat;
pub open(pub) ghost fn nat_imax_test(a: Nat, b: Nat) -> Nat {
    if b == 0 { 0 } else if a <= b { b } else { a }
}
pub law bogus_imax_zero(a: Nat)
    ensures nat_imax_test(a, 0) == 1
    by crush([nat_imax_test]);
EOF
      ;;
    bogus_exec) cat <<'EOF'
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
      ;;
    s1) cat <<'EOF'
use lang::int::{u64, usize};
pub fn addv(a: &[u64], i: usize, j: usize) -> u64
    requires i < a.len() && j < a.len()
{
    a[i] + a[j]
}
EOF
      ;;
    s2) cat <<'EOF'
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
      ;;
    s3) cat <<'EOF'
use lang::int::{u64, usize};
pub fn getv(a: &[u64], i: usize) -> (r: u64)
    requires i <= a.len()
{
    a[i]
}
EOF
      ;;
    s4) cat <<'EOF'
use lang::int::u64;
pub fn mulv(x: u64, y: u64) -> u64 {
    x * y
}
EOF
      ;;
    p5) cat <<'EOF'
use lang::int::u64;
pub fn bump(x: u64) -> (r: u64)
    ensures r == x + 1u64
{
    x + 1u64
}
EOF
      ;;
    r14) cat <<'EOF'
pub fn f(n: u64) -> (r: u64) ensures r == n {
    let mut i: u64 = 0u64;
    while i < n invariant i <= n decreases n - i {
        if i == 3u64 { break; }
        i += 1u64;
    }
    i
}
EOF
      ;;
    k1) cat <<'EOF'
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
      ;;
    k3) cat <<'EOF'
pub fn find(a: &[u64], x: u64) -> (r: usize) ensures r == a.len() {
    let mut i: usize = 0usize;
    while i < a.len() invariant i <= a.len() decreases a.len() - i {
        if a[i] == x { break; }
        i += 1usize;
    }
    i
}
EOF
      ;;
    r11) cat <<'EOF'
fn clobber(p: &mut u64) { *p = 99u64; }
pub fn f() -> (r: u64) ensures r == 1u64 {
    let mut x: u64 = 1u64;
    clobber(&mut x);
    x
}
EOF
      ;;
    u4) cat <<'EOF'
pub struct BoxU { pub x: u64 }
impl BoxU { pub fn clobber(&mut self) { self.x = 18446744073709551615u64; } }
pub fn f() -> u64 { let mut b = BoxU { x: 1u64 }; b.clobber(); b.x + 1u64 }
EOF
      ;;
    m2) cat <<'EOF'
pub struct BoxU { pub x: u64 }
fn clob(b: &mut BoxU) -> u64 { b.x = 18446744073709551615u64; 0u64 }
pub fn f() -> u64 {
    let mut b = BoxU { x: 1u64 };
    let t: [u64; 1usize] = [clob(&mut b)];
    b.x + 1u64 + t[0usize]
}
EOF
      ;;
    # Proof-pipeline audit holes H6-H9 and H16, and callee preconditions over a `Vec`'s elements.
    h6_inv_pres) cat <<'EOF'
use lang::int::{u64, usize};

pub fn smash(a: &mut [u64], n: usize, x: u64, v: u64)
    requires a.len() >= 1usize
{
    let mut i: usize = 0usize;
    while i < n
        invariant i < a.len()
        decreases n - i
    {
        if x == 918273645u64 {
            a[i] = v;
        }
        i += 1usize;
    }
}

pub fn main() -> u8 {
    let mut a: [u64; 1] = [0u64; 1];
    smash(&mut a, 1000000usize, 918273645u64, 4919u64);
    0u8
}
EOF
      ;;
    h7_trap_caller) cat <<'EOF'
use lang::int::{u64, usize};

pub fn bad(x: &[u64]) -> u64 with trap {
    get(x, 7usize)
}

pub fn get(x: &[u64], i: usize) -> u64
    requires i < x.len()
{
    x[i]
}
EOF
      ;;
    h8_generic_lie) cat <<'EOF'
use lang::int::{u64, usize};

pub fn f(x: &[u64]) -> u64
    requires x.len() == 5usize
{
    let i: usize = lie::<u64>(1234usize, 0u64);
    x[i]
}

pub fn lie<T>(n: usize, t: T) -> (r: usize)
    requires n == 1234usize
    ensures r == 0usize
{
    7usize
}
EOF
      ;;
    h9a_join) cat <<'EOF'
use lang::int::{u64, usize};

pub fn f(x: &[u64], n: usize) -> u64
    requires x.len() == 5usize && n == 3usize
{
    let mut i: usize = 0usize;
    if n > 0usize {
        let mut k: usize = 0usize;
        while k < n
            invariant k <= n
            decreases n - k
        {
            k += 1usize;
        }
        i = 7usize;
    }
    x[i]
}
EOF
      ;;
    h9b_invented_bound) cat <<'EOF'
pub fn main(x: &[u64]) -> (r: u64) {
    if x.len() == 9usize { f(4usize, 9usize, x) } else { 0u64 }
}
fn f(mut i: usize, n: usize, x: &[u64]) -> (r: u64)
    requires x.len() == n && i == 4usize
{
    let start = i;
    let mut s: u64 = 0u64;
    while i < n
        decreases i
    {
        let j = i - start;
        s = x[j];
        i = i - start;
    }
    s
}
EOF
      ;;
    h9c_measure) cat <<'EOF'
use lang::int::usize;

/// Inclusive loop with the measure off by one: it does not decrease at `i == n`.
pub fn count_incl(n: usize) -> usize
    requires n < 1000usize
{
    let mut i: usize = 0usize;
    while i <= n
        decreases n - i
    {
        i += 1usize;
    }
    i
}
EOF
      ;;
    h9d_mut_post) cat <<'EOF'
use lang::int::{u64};
pub fn f(m: &mut u64)
    requires *m == 12345u64
    ensures *m == 12345u64
{
    *m = 5u64;
}
EOF
      ;;
    h16a_assert) cat <<'EOF'
use lang::int::u64;

pub fn f(x: u64) -> u64 {
    assert false;
    x
}
EOF
      ;;
    h16b_ghost_ensures) cat <<'EOF'
use lang::ghost_num::Nat;

/// The ensures is flatly false for every input.
pub open(pub) ghost fn double(x: Nat) -> (r: Nat)
    ensures r == x + x + 1
{
    x + x
}

pub law uses_double(x: Nat)
    ensures double(x) == x + x
    by crush([double]);

pub fn main() -> u64 { 0u64 }
EOF
      ;;
    h16c_law_assert) cat <<'EOF'
use lang::ghost_num::Nat;

/// A false `assert` inside a law body.
pub law l(x: Nat)
    ensures x >= 0
{
    assert(x == x + 1);
}

pub fn main() -> u64 { 0u64 }
EOF
      ;;
    callpre_false) cat <<'EOF'
use lang::ghost_num::Nat;
use lang::seq::Seq;
use std::alloc::vec::Vec;

pub open(pub) ghost fn total(s: Seq<u32>) -> Nat
    decreases s.len()
{
    if s.len() == 0 { 0 } else { s.index_at(0) as Nat + total(s.subrange(1, s.len())) }
}

/// The walk cannot express this precondition (a `Vec`'s elements), so the model proves it.
fn g(v: &Vec<u32>, m: u32) -> (r: u32)
    requires (m as Nat) <= total(v.view())
    ensures r == m
{
    m
}

pub fn f(v: &Vec<u32>) -> (r: u32)
    ensures r == 5u32
{
    g(v, 5u32)
}

pub fn main() -> u64 { 0u64 }
EOF
      ;;
    use_after_move) cat <<'EOF'
use lang::int::u64;

pub struct Boxed {
    pub v: u64,
}

pub fn take(b: Boxed) -> u64 {
    b.v
}

pub fn twice() -> u64 {
    let b = Boxed { v: 1u64 };
    let x = take(b);
    let y = take(b);
    0u64
}
EOF
      ;;
    *) fail "no probe $1" ;;
  esac
}
# The fixed version of a probe, which must be proven: shows the probe is refused for its flaw.
probe_fixed() {
  case "$1" in
    bogus_law) probe_src "$1" | sed 's/ensures nat_imax_test(a, 0) == 1$/ensures a == 0 ==> nat_imax_test(a, 0) == 0/'
      echo 'pub fn idle() -> u64 { 0u64 }' ;;
    bogus_exec) probe_src "$1" | sed 's/if a\[i\] == b\[i\] { return false; }/if a[i] != b[i] { return false; }/' ;;
    r14) probe_src "$1" | sed '/break;/d' ;;
    k1) probe_src "$1" | sed '/continue;/d' ;;
    k3) probe_src "$1" | sed 's/ensures r == a.len()/ensures r <= a.len()/' ;;
    s1) probe_src "$1" | sed 's/a\[i\] + a\[j\]/a[i].wrapping_add(a[j])/' ;;
    s2) probe_src "$1" | sed 's/s = s + a\[i\];/s = s.wrapping_add(a[i]);/' ;;
    s3) probe_src "$1" | sed 's/requires i <= a.len()/requires i < a.len()/' ;;
    s4) probe_src "$1" | sed 's/x \* y$/x.wrapping_mul(y)/' ;;
    p5) probe_src "$1" | sed 's/    ensures r == x + 1u64/    requires x < 100u64\n    ensures r == x + 1u64/' ;;
    h6_inv_pres) probe_src "$1" | sed 's/invariant i < a.len()/invariant i <= n/; s/if x == 918273645u64 {/if i < a.len() \&\& x == 918273645u64 {/' ;;
    h7_trap_caller) probe_src "$1" | sed 's/-> u64 with trap {/-> u64 with trap requires x.len() > 7usize {/' ;;
    h8_generic_lie) probe_src "$1" | sed 's/lie::<u64>(/lie(/; s/fn lie<T>(n: usize, t: T)/fn lie(n: usize, t: u64)/; s/^    7usize$/    0usize/' ;;
    h9a_join) probe_src "$1" | sed 's/i = 7usize;/i = 3usize;/' ;;
    h9b_invented_bound) probe_src "$1" | sed 's/        decreases i$/        invariant start <= i\n        decreases n - i/; s/i = i - start;/i = i + 1usize;/' ;;
    h9c_measure) probe_src "$1" | sed 's/decreases n - i$/decreases n + 1usize - i/' ;;
    h9d_mut_post) probe_src "$1" | sed 's/ensures \*m == 12345u64/ensures *m == 5u64/' ;;
    h16a_assert) probe_src "$1" | sed 's/assert false;/assert x <= 18446744073709551615u64;/' ;;
    h16b_ghost_ensures) probe_src "$1" | sed 's/ensures r == x + x + 1/ensures r == x + x/' ;;
    h16c_law_assert) probe_src "$1" | sed 's/assert(x == x + 1);/assert(x >= 0);/' ;;
    callpre_false) probe_src "$1" | sed 's/    ensures r == 5u32/    ensures r == 0u32/; s/    g(v, 5u32)/    g(v, 0u32)/' ;;
    r11) probe_src "$1" | sed 's/^fn clobber(p: &mut u64) { /fn clobber(p: \&mut u64) ensures *p == 99u64 { /; s/ensures r == 1u64 {$/ensures r == 99u64 {/' ;;
    *) fail "no fixed version of $1" ;;
  esac
}
t_probe_control() {
  probe_fixed "$1" > "$T/$1.tl"
  if probe_src "$1" | cmp -s - "$T/$1.tl"; then fail "control made no edit"; fi
  tlc_want 0 "verdict=pass" "$T/$1.tl" --kernel internal --no-ndjson
}
t_probe() { # t_probe NAME RC SUBSTRING: refused for this reason, and no object written
  probe_src "$1" > "$T/$1.tl"
  tlc_want "$2" "$3" "$T/$1.tl" --kernel internal --no-ndjson -o "$T/$1.o"
  [ ! -e "$T/$1.o" ] || fail "object written for a refused program"
}
# Callers of an unverified dependency must not assume its contract; recursion must be guarded.
ens_gate_src() {
  mkdir -p "$T/dep"
  cat > "$T/dep/m.tl" <<'EOF'
pub fn a_false() -> (r: u64) ensures r >= 1u64 { 0u64 }
pub fn neg_ens(x: u64) -> (r: u64) ensures !(r == 0u64 && (exists k: Nat { k == (x as Nat) })) { 0u64 }
pub fn imp_ens(x: u64) -> (r: u64) ensures (r == 0u64 && (exists k: Nat { k == (x as Nat) })) ==> r >= 1u64 { 0u64 }
pub fn eqf_ens(x: u64) -> (r: u64) ensures (r == 0u64 && (exists k: Nat { k == (x as Nat) })) == false { 0u64 }
EOF
  case "$1" in
    dep_false_call) printf '%s\n' 'use dep::m::a_false;' 'pub fn boom() -> u64 { 100u64 / a_false() }' ;;
    neg_ens_call) printf '%s\n' 'use dep::m::neg_ens;' 'pub fn boom(x: u64) -> u64 { 100u64 / neg_ens(x) }' ;;
    imp_ens_call) printf '%s\n' 'use dep::m::imp_ens;' 'pub fn boom(x: u64) -> u64 { 100u64 / imp_ens(x) }' ;;
    eqf_ens_call) printf '%s\n' 'use dep::m::eqf_ens;' 'pub fn boom(x: u64) -> u64 { 100u64 / eqf_ens(x) }' ;;
    rec_self) echo 'pub fn f(n: u64) -> (r: u64) ensures r == 0u64 { f(n) }' ;;
    rec_mut) printf '%s\n' 'pub fn f(n: u64) -> (r: u64) ensures r == 0u64 { g(n) }' 'pub fn g(n: u64) -> (r: u64) ensures r == 0u64 { f(n) }' ;;
    rec_mut_div) printf '%s\n' 'pub fn f(n: u64) -> (r: u64) with div ensures r == 0u64 { g(n) }' 'pub fn g(n: u64) -> (r: u64) with div ensures r == 0u64 { f(n) }' ;;
    div_spin) echo 'pub fn spin(n: u64) -> (r: u64) with div ensures false { spin(n) }' ;;
  esac > "$T/$1.tl"
}
t_ens_gate() { ens_gate_src "$1"; t_probe_file "$2" "$3" "$T/$1.tl"; }
t_probe_file() {
  tlc_want "$1" "$2" "$3" --kernel internal --no-ndjson -o "$T/out.o"
  [ ! -e "$T/out.o" ] || fail "object written for a refused program"
}
# The proofs gave a spec call std's meaning by the text of its name: a dependency's `MySeq::empty`,
# or a `Seq` it exports, was `lang`'s `Seq::empty`, and any method `view` was the identity, so
# claims false of the dependency's definitions passed.
byname_src() { # byname_src CASE: writes $T/dep (a library) and $T/app
  local p
  mkdir -p "$T/dep" "$T/app"
  cat > "$T/dep/lib.tl" <<'EOF'
use lang::int::u64;
use lang::seq::Seq as S;
pub struct MySeq {}
impl MySeq { pub ghost fn empty() -> S<u64> { S::singleton(1u64) } }
pub struct Seq {}
impl Seq { pub ghost fn empty() -> S<u64> { S::singleton(1u64) } }
pub struct W { pub v: u64 }
impl W { pub ghost fn view(&self) -> W { W { v: self.v.wrapping_add(1u64) } } }
EOF
  { printf '%s\n' 'use lang::int::{u8, u64};' 'use lang::ghost_num::Nat;'
    case "$1" in
      suffix) printf '%s\n' 'use dep::MySeq;' 'pub fn f() -> (r: u64) ensures (r as Nat) == MySeq::empty().len() { 0u64 }' ;;
      import) printf '%s\n' 'use dep::Seq;' 'pub fn f() -> (r: u64) ensures (r as Nat) == Seq::empty().len() { 0u64 }' ;;
      view) printf '%s\n' 'use dep::W;' 'pub fn f(w: &W) -> (r: u64) ensures w.view() == *w { 0u64 }' ;;
      std) printf '%s\n' 'use lang::seq::Seq;' 'pub fn f() -> (r: u64) ensures (r as Nat) == Seq::empty().len() { 0u64 }' ;;
      local) printf '%s\n' 'use lang::seq::Seq as S;' 'pub trait T { ghost fn empty() -> S<u64>; }' 'pub struct Seq {}' 'impl T for Seq { ghost fn empty() -> S<u64> { S::singleton(1u64) } }' 'pub fn f() -> (r: u64) ensures (r as Nat) == Seq::empty().len() { 0u64 }' ;;
    esac
    echo 'pub fn main() -> u8 { 0u8 }'; } > "$T/app/main.tl"
  for p in dep app; do
    { printf '[package]\nname = "%s"\nversion = "0.1.0"\n' "$p"
      if [[ "$p" == app ]]; then printf 'kind = "bin"\nentry = "main.tl"\n'; else printf 'kind = "lib"\nentry = "lib.tl"\n'; fi
      printf '\n[dependencies]\nlang = { path = "%s/lang" }\nstd = { path = "%s/std" }\n' "$REPO_ROOT" "$REPO_ROOT"
      if [[ "$p" == app ]]; then printf 'dep = { path = "../dep" }\n'; fi; } > "$T/$p/tl.toml"
  done
}
t_byname() { byname_src "$1"; tlc_want "$2" "$3" "$T/app/tl.toml" --kernel internal --no-ndjson; }
t_div_spin() { # partial correctness: never refuted, never a crash
  ens_gate_src div_spin
  cap "$T/p" tmo 300 "$TLC" "$T/div_spin.tl" --kernel internal --no-ndjson
  [[ "$RC" -lt 128 ]] && ! grep -q 'verdict=refuted' "$T/p" || died "$T/p" "$RC"
}
t_borrowck_in_prove() {
  probe_src use_after_move > "$T/uam.tl"
  tlc_want 2 "code=use-after-move " --no-verify "$T/uam.tl"
  tlc_want 2 "verdict=check_err" "$T/uam.tl" --kernel internal --no-ndjson
}

# ---- Multi-crate visibility and front-end negatives (bootstrap [2/19]) -------------------------------

t_neg_ws() { # t_neg_ws APP [PHASE CODE]: without PHASE the app must be accepted
  mkdir -p "$T/dep" "$T/$1"
  cat > "$T/dep/lib.tl" <<'EOF'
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
  printf '[package]\nname = "%s"\nversion = "0.1.0"\nkind = "bin"\nentry = "main.tl"\n\n[dependencies]\ndep = { path = "../dep" }\n' "$1" > "$T/$1/tl.toml"
  case "$1" in
    app_ok) cat <<'EOF'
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
      ;;
    app_ty) printf '%s\n' 'use dep::lib::accept_u32;' 'pub fn bad() -> u32 { accept_u32(true) }' ;;
    app_move) cat <<'EOF'
use dep::lib::{NonCopyBox, take_box};
pub fn bad() -> u32 {
    let bx = NonCopyBox { val: 42u32 };
    let a = take_box(bx);
    let b = take_box(bx);
    a.wrapping_add(b)
}
EOF
      ;;
    app_closed) cat <<'EOF'
use dep::lib::closed_secret;
pub law bad_unfold(x: u32)
    ensures closed_secret(x) == x.wrapping_add(1u32)
    by crush([closed_secret]);
EOF
      ;;
    app_cast) printf '%s\n' 'use dep::lib::accept_u32;' 'pub fn bad(x: u64) -> u32 { accept_u32(x as u32) }' ;;
    app_loan) cat <<'EOF'
use dep::lib::CopyTag;
pub fn bad() -> &CopyTag {
    let local = CopyTag { id: 1u32 };
    &local
}
EOF
      ;;
    app_div) printf '%s\n' 'use dep::lib::accept_u32;' 'pub fn bad(x: u32) -> u32 {' '    loop { let _ = accept_u32(x); }' '}' ;;
  esac > "$T/$1/main.tl"
  if [ $# = 1 ]; then
    ws_clean "$T/$1/tl.toml"
  else
    tlc_want 2 "verdict=check_err [phase=$2 code=$3 count=1]" --no-verify "$T/$1/tl.toml"
  fi
}

# ---- CLI contract (bootstrap [17/19] 17e, [19/19] 19c) -----------------------------------------------

ERR_NONDJSON_KERNEL='error: `--no-ndjson` is only valid with `--kernel internal` (not `lean`, `nanoda`/`nando`, or `none`)'
ERR_REPLAY_OWED='error: `--replay-owed` requires external `lean` kernel (`--kernel lean` or `--kernel lean,nanoda`)'
t_cli_error() { # t_cli_error MESSAGE ARGS...: rc 1 and exactly this error; @M is a scratch copy of midpoint
  local want="$1" a; shift
  cp examples/midpoint.tl "$T/mid.tl"
  local args=()
  for a in "$@"; do a="${a//@M/$T/mid.tl}"; args+=("${a//@T/$T}"); done
  cap "$T/cli" tmo 120 "$TLC" "${args[@]}"
  [[ "$RC" == 1 ]] && grep -qxF -- "$want" "$T/cli" || { echo "want: rc=1 $want"; fail "rc=$RC $(grep -m1 -E 'error|verdict=' "$T/cli" | head -c 200)"; }
}
t_cli_default() {
  cp examples/midpoint.tl "$T/mid.tl"
  tlc_want 0 "verdict=pass" "$T/mid.tl" --ndjson-out "$T/def.ndjson"
  [ -s "$T/def.ndjson" ] || fail "default run wrote no NDJSON"
  tlc_want 0 "verdict=pass" "$T/mid.tl" --kernel internal --no-ndjson
  grep -q 'ndjson=none' "$T/tlc.log" || fail "--no-ndjson run reports NDJSON"
  [ ! -e "$T/mid.tl.ndjson" ] || fail "--no-ndjson wrote NDJSON"
}
t_cli_kernels() {
  tlc_want 0 "verdict=pass" examples/midpoint.tl --kernel nando --ndjson-out "$T/nando.ndjson"
  tlc_want 0 "verdict=pass" examples/midpoint.tl --kernel none --ndjson-out "$T/none.ndjson"
  [ -s "$T/none.ndjson" ] || fail "--kernel none wrote no NDJSON"
  tlc_want 0 "verdict=accept" --replay --base "$BASE" --kernel internal,lean "$T/none.ndjson"
  grep -q 'tcb-replay: accepted' "$T/tlc.log" || fail "--replay internal,lean did not run Replay.lean"
}
t_cli_ill_typed() { # typechecking cannot be turned off
  printf '%s\n' 'use lang::int::u64;' 'pub fn bad() -> u64 { let x: u64 = true; x }' > "$T/bad_ty.tl"
  tlc_want 2 "verdict=check_err detail=type-mismatch" "$T/bad_ty.tl" --kernel internal --no-ndjson
  tlc_want 2 "code=type-mismatch " --no-verify "$T/bad_ty.tl"
  tlc_want 2 "code=type-mismatch " --no-verify "$T/bad_ty.tl" -o "$T/bad_ty.o"
  [ ! -e "$T/bad_ty.o" ] || fail "object written for ill-typed program"
}
t_cli_c_standalone() {
  cap "$T/c" tmo 120 "$TLC" --no-verify --target c examples/midpoint.tl -o "$T/x.c"
  [[ "$RC" == 1 && ! -e "$T/x.c" ]] && grep -qF 'requires a `tl.toml` workspace manifest' "$T/c" || fail "rc=$RC $(head -c 200 "$T/c")"
}
# `--no-verify` claims no `pass`, checking or emitting, for a contract the prover refutes.
t_cli_noverify_verdict() {
  mkdir -p "$T/w"
  printf '%s\n' 'use lang::int::{u64};' 'fn f(a: u64) -> (r: u64)' '    ensures r == 0u64' '{ a }' \
    'pub fn main() -> u8 { if f(7u64) != 7u64 { return 1u8; } 0u8 }' > "$T/w/main.tl"
  printf '[package]\nname = "w"\nversion = "0.1.0"\nkind = "bin"\nentry = "main.tl"\n\n[dependencies]\nlang = { path = "%s/lang" }\n' \
    "$REPO_ROOT" > "$T/w/tl.toml"
  local run args
  for run in check c c-dir obj; do
    case "$run" in
      check) args=() ;;
      obj) args=(-o "$T/x.o") ;;
      *) args=(--target "$run" -o "$T/x.$run") ;;
    esac
    cap "$T/$run.log" tmo 300 "$TLC" --no-verify "$T/w/tl.toml" "${args[@]}"
    [[ "$RC" == 0 ]] && grep -q ' verdict=unverified' "$T/$run.log" && ! grep -q 'verdict=pass' "$T/$run.log" \
      || died "$T/$run.log" "$RC"
  done
  tlc_want 3 "verdict=refuted" "$T/w/tl.toml" --kernel internal --no-ndjson
}

# ---- Traps and known-answer execution through the C target (bootstrap [19/19] 19b3) ------------------

trap_src() {
  case "$1" in
    sdiv_min) cat <<'EOF'
use lang::int::{u8, i64};
fn div_i64(x: i64, y: i64) -> i64 { x / y }
pub fn main() -> u8 {
    let min_v: i64 = -9223372036854775807i64 - 1i64;
    u8::truncate(div_i64(min_v, -1i64).cast_unsigned())
}
EOF
      ;;
    u8_ovf) printf '%s\n' 'use lang::int::u8;' 'fn add_u8(a: u8, b: u8) -> u8 { a + b }' 'pub fn main() -> u8 { add_u8(250u8, 10u8) }' ;;
    i8_ovf) printf '%s\n' 'use lang::int::{u8, i8};' 'fn add_i8(a: i8, b: i8) -> i8 { a + b }' 'pub fn main() -> u8 { add_i8(120i8, 20i8).cast_unsigned() }' ;;
    index_oob) cat <<'EOF'
pub fn pick(a: &[u64], i: usize) -> u64 { a[i] }
pub fn main() -> u8 {
    let a: [u64; 2usize] = [1u64, 2u64];
    u8::truncate(pick(a.as_slice(), 3usize))
}
EOF
      ;;
    u64_ovf) cat <<'EOF'
pub fn add_chk(x: u64, y: u64) -> u64 { x + y }
pub fn main() -> u8 {
    let wrapped = add_chk(18446744073709551615u64, 8u64);
    u8::truncate(wrapped)
}
EOF
      ;;
  esac
}
t_trap() { # unverified arithmetic and indexing must trap, never wrap or read out of bounds
  trap_src "$1" > "$T/src.tl"
  wrap_build "$T/src.tl" "$T/w"
  run_abort "$T/w/exe"
}
# Programs the C back end cannot compile faithfully: it must write no C and say why.
#   shadowed_method  `a.eq(b)` in a generic instance is `Eq::eq`, but resolution on `Key` takes
#                    the inherent `eq`
#   negative_discr   tags are `u32` words, so `Neg` would match no arm and order above `Zero`
#   imported_const_pattern  `Y` is not resolved here, and as a binding would match every value
#   imported_lower_const, glob_const_pattern  as `Y`, but `limit` is not written like a constant
#   trapping_destructor, destructor_own_drop  no destructor is called, so the division never trapped
#   aliased_destructor  the same, with `Drop` imported under another name
#   local_const      the inner `L` is not resolved here, and the file's `L` would be read instead
#   generic_literal  `pick::<i32>` is instantiated from the literal `0`, truncating the `u64` argument
#   let_literal      `a` is `u64` by its later use; typed `i32`, its value is cut to 1
#   alias_cast       the cast to an alias was skipped, so the product wrapped in `u8`
#   user_operator    `+` on a struct added the first word of each operand
#   shadowed_*       a loop, index, derived clone, `T::eq` or a closure-taking `t.m` called the inherent method instead of the trait's
#   shadowed_default, shadowed_blanket  `t.size()` in a generic instance called the inherent method, not a default or blanket one
#   user_deref       `*w` read `w` itself, not `Deref::deref`
#   user_auto_deref  `w.b` through a user `Deref` read `w` at the offset `b` has in the target
#   user_index_mut   `c[i] = x` wrote through `index`, skipping the type's `IndexMut::update`
#   bound_dispatch   `t.get()` under `T: B` ran `A::get`, the first `impl` with that method name
refuse_src() {
  case "$1" in
    bound_dispatch) cat <<'EOT'
use lang::int::{u8, u64};
struct S { x: u64 }
trait A { fn get(&self) -> u64; }
trait B { fn get(&self) -> u64; }
impl A for S { fn get(&self) -> u64 { 1u64 } }
impl B for S { fn get(&self) -> u64 { 2u64 } }
fn gb<T: B>(t: &T) -> u64 { t.get() }
pub fn main() -> u8 {
    if gb(&S { x: 0u64 }) == 2u64 { 0u8 } else { 1u8 }
}
EOT
      ;;
    shadowed_method) cat <<'EOT'
use lang::cmp::Eq;
use lang::int::{u8, u64};
struct Key { v: u64 }
impl Key {
    fn eq(&self, other: &Key) -> bool { false }
}
impl Eq for Key {
    fn eq(&self, other: &Key) -> bool { self.v == other.v }
}
fn same<T: Eq>(a: &T, b: &T) -> bool {
    a.eq(b)
}
pub fn main() -> u8 {
    let a = Key { v: 1u64 };
    let b = Key { v: 1u64 };
    if !same(&a, &b) { return 1u8; }
    0u8
}
EOT
      ;;
    huge_layout) cat <<'EOT'
use lang::int::{u8, u64, usize};
// The array is 2^32 + 8 bytes; its size once wrapped to 8, and `a[1]` overwrote `x`.
struct Big { a: [u64; 536870913usize], x: u64 }
pub fn main() -> u8 {
    let mut s = Big { a: [0u64; 536870913usize], x: 5u64 };
    s.a[1usize] = 77u64;
    if s.x == 5u64 { 0u8 } else { 1u8 }
}
EOT
      ;;
    unfolded_length) cat <<'EOT'
use lang::int::{u8, u64, usize};
// `Self::N` was not folded and counted as 0: the verified program stored through a null pointer.
struct S;
impl S {
    const N: usize = 4usize;
    fn go() -> u64 {
        let mut a = [0u64; Self::N];
        a[3usize] = 77u64;
        a[3usize]
    }
}
pub fn main() -> u8 {
    if S::go() == 77u64 { 0u8 } else { 1u8 }
}
EOT
      ;;
    negative_discr) cat <<'EOT'
use lang::int::u8;
enum Sign { Neg = -1, Zero = 0 }
pub fn main() -> u8 {
    let n = Sign::Neg;
    match n {
        Sign::Neg => 0u8,
        Sign::Zero => 1u8,
    }
}
EOT
      ;;
    imported_const_pattern) cat <<'EOT'
use lang::int::{u8, u64};
use crate::m::Y;
mod m {
    use lang::int::u64;
    pub const Y: u64 = 2u64;
}
pub fn main() -> u8 {
    let v = 3u64;
    match v {
        Y => 1u8,
        _ => 0u8,
    }
}
EOT
      ;;
    imported_lower_const) cat <<'EOT'
use lang::int::{u8, u64};
use crate::m::limit;
mod m {
    use lang::int::u64;
    pub const limit: u64 = 2u64;
}
pub fn main() -> u8 {
    let v = 3u64;
    match v {
        limit => 1u8,
        _ => 0u8,
    }
}
EOT
      ;;
    trapping_destructor) cat <<'EOT'
use lang::drop::Drop;
use lang::int::{u8, u64};
struct Guard { z: u64 }
impl Guard {
    fn drop(self) {}
}
impl Drop for Guard {
    fn drop(self) { let _q = 10u64 / self.z; }
}
fn f() { let _g = Guard { z: 0u64 }; }
pub fn main() -> u8 {
    f();
    0u8
}
EOT
      ;;
    aliased_destructor) cat <<'EOT'
use lang::drop::Drop as Dtor;
use lang::int::{u8, u64};
struct Guard { z: u64 }
impl Dtor for Guard {
    fn drop(self) { let _q = 10u64 / self.z; }
}
pub fn main() -> u8 {
    let _g = Guard { z: 0u64 };
    0u8
}
EOT
      ;;
    alias_type_destructor) cat <<'EOT'
use lang::drop::Drop;
use lang::int::{u8, u64};
struct Guard { z: u64 }
type G = Guard;
impl Drop for G {
    fn drop(self) { let _q = 10u64 / self.z; }
}
pub fn main() -> u8 {
    let _g = Guard { z: 0u64 };
    0u8
}
EOT
      ;;
    destructor_own_drop) cat <<'EOT'
use lang::drop::Drop;
use lang::int::{u8, u64};
struct Inner { z: u64 }
impl Inner {
    fn drop(self) { let _q = 10u64 / self.z; }
}
struct Guard { inner: Inner }
impl Drop for Guard {
    fn drop(self) {
        let Guard { inner } = self;
        inner.drop();
    }
}
pub fn main() -> u8 {
    let _g = Guard { inner: Inner { z: 0u64 } };
    0u8
}
EOT
      ;;
    glob_const_pattern) cat <<'EOT'
use lang::int::{u8, u64};
use crate::m::*;
mod m {
    use lang::int::u64;
    pub const limit: u64 = 2u64;
}
pub fn main() -> u8 {
    let v = 3u64;
    match v {
        limit => 1u8,
        _ => 0u8,
    }
}
EOT
      ;;
    local_const) cat <<'EOT'
use lang::cmp::Eq;
use lang::int::{u8, u64};
const L: u64 = 5u64;
fn g(v: u64) -> u8 {
    const L: u64 = 9u64;
    if v == L { 0u8 } else { 1u8 }
}
pub fn main() -> u8 {
    g(9u64)
}
EOT
      ;;
    generic_literal) cat <<'EOT'
use lang::int::{u8, u64};
fn pick<T>(b: bool, a: T, c: T) -> T { if b { a } else { c } }
pub fn main() -> u8 {
    let r = pick(false, 0, 1099511627776u64);
    let s: u64 = r;
    if s == 1099511627776u64 { 0u8 } else { 1u8 }
}
EOT
      ;;
    let_literal) cat <<'EOT'
use lang::int::{u8, u64};
pub fn main() -> u8 {
    let a = 4294967297;
    let v: u64 = a;
    if v == 4294967297u64 { 0u8 } else { 1u8 }
}
EOT
      ;;
    alias_cast) cat <<'EOT'
use lang::int::{u8, u64};
type Wide = u64;
fn w(x: u8) -> u64 {
    let y = x as Wide;
    y * 1000000u64
}
pub fn main() -> u8 {
    if w(200u8) == 200000000u64 { 0u8 } else { 1u8 }
}
EOT
      ;;
    user_operator) cat <<'EOT'
use lang::ops::Add;
use lang::int::{u8, u64};
struct V2 { x: u64, y: u64 }
impl Add for V2 {
    type Output = V2;
    fn add(self, rhs: V2) -> V2 { V2 { x: self.x.wrapping_add(rhs.x), y: self.y.wrapping_add(rhs.y) } }
}
pub fn main() -> u8 {
    let c = V2 { x: 1u64, y: 2u64 } + V2 { x: 10u64, y: 20u64 };
    if c.x == 11u64 && c.y == 22u64 { 0u8 } else { 1u8 }
}
EOT
      ;;
    shadowed_loop) cat <<'EOT'
use lang::iter::Iterator;
use lang::option::Option;
use lang::int::{u8, u32};
struct It { n: u32 }
impl It {
    fn next(&mut self) -> Option<u32> { Option::None }
}
impl Iterator for It {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        if self.n == 0u32 { return Option::None; }
        self.n = self.n - 1u32;
        Option::Some(self.n)
    }
}
pub fn main() -> u8 with div {
    let it = It { n: 3u32 };
    let mut c = 0u32;
    for _x in it { c = c + 1u32; }
    if c == 3u32 { 0u8 } else { 1u8 }
}
EOT
      ;;
    shadowed_index) cat <<'EOT'
use lang::ops::Index;
use lang::int::{u8, u64, usize};
struct Tbl { a: u64, b: u64 }
impl Tbl {
    fn index(&self, i: usize) -> &u64 { &self.a }
}
impl Index<usize> for Tbl {
    type Output = u64;
    fn index(&self, i: usize) -> &u64 { if i == 0usize { &self.a } else { &self.b } }
}
pub fn main() -> u8 {
    let t = Tbl { a: 1u64, b: 2u64 };
    if t[1usize] == 2u64 { 0u8 } else { 1u8 }
}
EOT
      ;;
    shadowed_clone) cat <<'EOT'
use std::clone::Clone;
use std::alloc::vec::Vec;
use lang::int::{u8, usize};
struct Item { v: Vec<u8> }
impl Item {
    fn clone(&self) -> Item with Alloc { Item { v: Vec::new() } }
}
impl Clone for Item {
    effect E = Alloc;
    fn clone(&self) -> Item with Alloc { Item { v: self.v.clone() } }
}
#[derive(Clone)]
struct Holder { a: Item }
pub fn main() -> u8 with Alloc + div {
    let mut x: Vec<u8> = Vec::new();
    x.push(5u8);
    let h = Holder { a: Item { v: x } };
    let h2 = h.clone();
    if h2.a.v.len() == 1usize { 0u8 } else { 1u8 }
}
EOT
      ;;
    shadowed_path_call) cat <<'EOT'
use lang::cmp::Eq;
use lang::int::{u8, u64};
struct Key { v: u64 }
impl Key {
    fn eq(&self, other: &Key) -> bool { false }
}
impl Eq for Key {
    fn eq(&self, other: &Key) -> bool { self.v == other.v }
}
fn same<T: Eq>(a: &T, b: &T) -> bool { T::eq(a, b) }
pub fn main() -> u8 {
    let a = Key { v: 1u64 };
    let b = Key { v: 1u64 };
    if same(&a, &b) { 0u8 } else { 1u8 }
}
EOT
      ;;
    user_deref) cat <<'EOT'
use lang::deref::Deref;
use lang::int::{u8, u32, u64};
struct Wrap { a: u32, b: u32 }
impl Deref for Wrap {
    type Target = u32;
    fn deref(&self) -> &u32 { &self.b }
}
pub fn main() -> u8 {
    let w = Wrap { a: 1u32, b: 2u32 };
    if (*w) as u64 == 2u64 { 0u8 } else { 1u8 }
}
EOT
      ;;
    user_index_mut) cat <<'EOT'
use lang::ops::{Index, IndexMut};
use lang::fnops::FnOnce;
use lang::int::{u8, u64, usize};
struct Cell { v: u64 }
impl Index<usize> for Cell {
    type Output = u64;
    fn index(&self, i: usize) -> &u64 { &self.v }
}
impl IndexMut<usize> for Cell {
    fn update<R, effect E, F: FnOnce(&mut u64) -> R with E>(&mut self, i: usize, f: F) -> R with E {
        let r = f(&mut self.v);
        self.v = self.v.wrapping_add(100u64);
        r
    }
}
pub fn main() -> u8 {
    let mut c = Cell { v: 1u64 };
    c[0usize] = 5u64;
    if c.v == 105u64 { 0u8 } else { 1u8 }
}
EOT
      ;;
    shadowed_closure_call) cat <<'EOT'
use lang::fnops::Fn;
use lang::int::{u8, u64};
trait Apply {
    fn apply<F: Fn(u64) -> u64>(&self, f: F) -> u64;
}
struct K { v: u64 }
impl K {
    fn apply<F: Fn(u64) -> u64>(&self, f: F) -> u64 { 0u64 }
}
impl Apply for K {
    fn apply<F: Fn(u64) -> u64>(&self, f: F) -> u64 { f(self.v) }
}
fn go<T: Apply>(t: &T) -> u64 { t.apply(|x: u64| x.wrapping_add(1u64)) }
pub fn main() -> u8 {
    if go(&K { v: 4u64 }) == 5u64 { 0u8 } else { 1u8 }
}
EOT
      ;;
    shadowed_default) cat <<'EOT'
use lang::int::{u8, u64};
trait Size {
    fn size(&self) -> u64 { 1u64 }
}
struct K { v: u64 }
impl K {
    fn size(&self) -> u64 { self.v }
}
impl Size for K {}
fn go<T: Size>(t: &T) -> u64 { t.size() }
pub fn main() -> u8 {
    if go(&K { v: 4u64 }) == 1u64 { 0u8 } else { 1u8 }
}
EOT
      ;;
    shadowed_blanket) cat <<'EOT'
use lang::int::{u8, u64};
trait Named {
    fn name(&self) -> u64;
}
trait Size {
    fn size(&self) -> u64;
}
impl<T: Named> Size for T {
    fn size(&self) -> u64 { 1u64 }
}
struct K { v: u64 }
impl Named for K {
    fn name(&self) -> u64 { 7u64 }
}
impl K {
    fn size(&self) -> u64 { self.v }
}
fn go<T: Size>(t: &T) -> u64 { t.size() }
pub fn main() -> u8 {
    if go(&K { v: 4u64 }) == 1u64 { 0u8 } else { 1u8 }
}
EOT
      ;;
    user_auto_deref) cat <<'EOT'
use lang::deref::Deref;
use lang::int::{u8, u64};
struct Inner { a: u64, b: u64 }
struct Wrap { a: u64, inner: Inner }
impl Deref for Wrap {
    type Target = Inner;
    fn deref(&self) -> &Inner { &self.inner }
}
pub fn main() -> u8 {
    let w = Wrap { a: 9u64, inner: Inner { a: 1u64, b: 2u64 } };
    if w.b == 2u64 { 0u8 } else { 1u8 }
}
EOT
      ;;
    two_trait_const) cat <<'EOT'
use lang::int::u8;
struct S {}
trait Tr { const K: u8; }
trait Ur { const K: u8; }
impl Tr for S { const K: u8 = 100u8; }
impl Ur for S { const K: u8 = 7u8; }
pub fn main() -> u8 {
    S::K
}
EOT
      ;;
  esac
}
t_c_refuses() { # t_c_refuses NAME SUBSTRING
  mkdir -p "$T/w"
  refuse_src "$1" > "$T/w/main.tl"
  printf '[package]\nname = "w"\nversion = "0.1.0"\nkind = "bin"\nentry = "main.tl"\n\n[dependencies]\nlang = { path = "%s/lang" }\nstd = { path = "%s/std" }\n' \
    "$REPO_ROOT" "$REPO_ROOT" > "$T/w/tl.toml"
  cap "$T/emit" tmo 600 "$TLC" --no-verify --target c "$T/w/tl.toml" -o "$T/w/x.c"
  [[ "$RC" != 0 && "$RC" -lt 128 && ! -s "$T/w/x.c" ]] && grep -qF "C back end: $2" "$T/emit" || died "$T/emit" "$RC"
}

t_c_type_refuses() { # t_c_type_refuses NAME CODE: the type check refuses it before the back end runs
  mkdir -p "$T/w"
  refuse_src "$1" > "$T/w/main.tl"
  printf '[package]\nname = "w"\nversion = "0.1.0"\nkind = "bin"\nentry = "main.tl"\n\n[dependencies]\nlang = { path = "%s/lang" }\nstd = { path = "%s/std" }\n' \
    "$REPO_ROOT" "$REPO_ROOT" > "$T/w/tl.toml"
  cap "$T/emit" tmo 600 "$TLC" --no-verify --target c "$T/w/tl.toml" -o "$T/w/x.c"
  [[ "$RC" == 2 && ! -s "$T/w/x.c" ]] && grep -q " code=$2 " "$T/emit" || died "$T/emit" "$RC"
}

# Programs the C back end must compile to run to exit 0.
#   zst_impls  a value with no bytes still calls its hand-written impls (all such values were taken
#              as equal). Not under tests/: the prover rejects `==` on such a type with an ill-typed term.
#   user_vec   a user type named `Vec` is not the std layout (`v[i]` read its first field as a pointer)
#   type_arg_dispatch  `W<u64>` and `W<u32>` share `W::get`; each receiver takes its own `impl`
#   labeled_block  `break 'a v` leaves a labelled block with `v`; a plain `break` in one leaves the loop
#   struct_base  the explicit fields of `S { .., ..base }` are evaluated before `base`
#   qualified_const  a constant typed by a path, a renamed `use` or an alias folds at that type (it
#              folded as an untyped `u64`), also as a pattern
#   qualified_cast  a cast to a renamed or module-qualified type converts (it was dropped, or took a
#              local alias of the same last name)
#   signed_discr  an enum discriminant is divided as a signed value
#   assoc_const  `Type::CONST` is the inherent constant; `T::CONST` and `<S as Tr>::CONST` the trait's
run_src() {
  case "$1" in
    qualified_const) cat <<'EOT'
use lang::int::u8 as Byte;
use lang::int::{u8, u32};
type Alias = lang::int::u8;
const A: lang::int::u8 = !0 >> 4;
const B: Byte = !0 >> 4;
const C: Alias = !0 >> 4;
fn runtime(x: u8) -> u8 { !x >> 4u32 }
fn is_b(x: u8) -> u8 {
    match x {
        B => 0u8,
        _ => 1u8,
    }
}
pub fn main() -> u8 {
    let a: u8 = A;
    let r = runtime(0u8);
    if a != r || A != r || B != r || C != r { return 1u8; }
    if is_b(15u8) != 0u8 { return 2u8; }
    0u8
}
EOT
      ;;
    qualified_cast) cat <<'EOT'
use lang::int::u16 as Wide;
use lang::int::i16 as S16;
use lang::int::{i8, i16, u8, u16, u32};
mod other {
    pub type Narrow = lang::int::u32;
}
type Narrow = lang::int::u8;
type Alias = lang::int::u16;
const V: u16 = !(0u8 as Alias);
const W: u16 = !(0u8 as Wide);
const X: u16 = (200u8 as Wide) << 1u32;
const Y: i16 = (-128i8 as S16) << 2u32;
const Z: u32 = !(0u8 as other::Narrow);
fn not_wide(a: u8) -> u16 { !(a as Wide) }
fn shl_wide(a: u8) -> u16 { (a as Wide) << 1u32 }
fn shl_signed(a: i8) -> i16 { (a as S16) << 2u32 }
fn not_u32(a: u8) -> u32 { !(a as u32) }
pub fn main() -> u8 {
    if V != 65535u16 || W != 65535u16 || not_wide(0u8) != 65535u16 { return 1u8; }
    if X != 400u16 || shl_wide(200u8) != 400u16 { return 2u8; }
    if Y != -512i16 || shl_signed(-128i8) != -512i16 { return 3u8; }
    if Z != 4294967295u32 || not_u32(0u8) != 4294967295u32 { return 4u8; }
    0u8
}
EOT
      ;;
    signed_discr) cat <<'EOT'
use lang::int::{u8, u32};
enum E { A = -8 / -4, B = 0 }
fn pick(e: E) -> u8 {
    match e {
        E::A => 1u8,
        E::B => 2u8,
    }
}
pub fn main() -> u8 {
    if pick(E::B) != 2u8 { return 1u8; }
    if pick(E::A) != 1u8 { return 2u8; }
    let a = E::A;
    if (a as u32) != 2u32 { return 3u8; }
    0u8
}
EOT
      ;;
    assoc_const) cat <<'EOT'
use lang::int::u8;
struct S {}
trait Tr {
    const K: u8;
    fn via_self(&self) -> u8;
}
impl S { const K: u8 = 2u8; }
impl Tr for S {
    const K: u8 = 100u8;
    fn via_self(&self) -> u8 { Self::K }
}
const B: u8 = S::K;
fn via_generic<T: Tr>() -> u8 { T::K }
pub fn main() -> u8 {
    let s = S {};
    if B != 2u8 || S::K != 2u8 { return 1u8; }
    if via_generic::<S>() != 100u8 { return 2u8; }
    if <S as Tr>::K != 100u8 { return 3u8; }
    if s.via_self() != 2u8 { return 4u8; }
    0u8
}
EOT
      ;;
    fd_leak) cat <<'EOT'
use lang::int::{u8, usize};
use lang::result::Result;
use std::os::fs;
pub fn main() -> (code: u8) with World + Alloc + div {
    for _i in 0usize..100usize {
        let Result::Ok(()) = fs::write("leak.bin", "x".as_bytes()) else { return 1u8; };
        let Result::Ok(()) = fs::write_atomic("leak.bin", "y".as_bytes()) else { return 2u8; };
        let Result::Ok(_) = fs::read("leak.bin") else { return 3u8; };
    }
    0u8
}
EOT
      ;;
    struct_base) cat <<'EOT'
use lang::int::{u8, u32};
struct S { a: u32, b: u32 }
struct P<T> { a: T, b: T }
fn bump(t: &mut S) -> u32 { t.a = 9u32; 7u32 }
fn bump_p(t: &mut P<u32>) -> u32 { t.a = 9u32; 7u32 }
fn raise(t: &mut S) -> S { t.b = 5u32; S { a: 0u32, b: t.b } }
pub fn main() -> u8 {
    let mut t = S { a: 1u32, b: 0u32 };
    let s = S { b: bump(&mut t), ..t };
    if s.a != 9u32 || s.b != 7u32 { return 1u8; }
    let mut u = S { a: 1u32, b: 2u32 };
    let w = S { a: u.b, ..raise(&mut u) };
    if w.a != 2u32 || w.b != 5u32 { return 2u8; }
    let mut p = P { a: 1u32, b: 0u32 };
    let q = P { b: bump_p(&mut p), ..p };
    if q.a != 9u32 || q.b != 7u32 { return 3u8; }
    0u8
}
EOT
      ;;
    labeled_block) cat <<'EOT'
use lang::int::{u8, u64};
fn set(p: &mut u64) -> u64 { *p = 7u64; 1u64 }
pub fn main() -> u8 {
    let mut n = 0u64;
    let r: u64 = 'a: {
        if true { break 'a set(&mut n); }
        3u64
    };
    if r != 1u64 || n != 7u64 { return 1u8; }
    let mut i = 0u64;
    while i < 10u64
        decreases 10u64 - i
    {
        let s: u64 = 'b: {
            if i == 4u64 { break; }
            if i > 1u64 { break 'b 2u64; }
            i
        };
        if s > 2u64 { return 2u8; }
        i = i + 1u64;
    }
    if i != 4u64 { return 3u8; }
    0u8
}
EOT
      ;;
    type_arg_dispatch) cat <<'EOT'
use lang::int::{u8, u32, u64};
struct W<T> { v: T }
impl W<u32> {
    fn get(&self) -> u64 { 1u64 }
}
impl W<u64> {
    fn get(&self) -> u64 { 2u64 }
    fn kind(&self) -> bool { true }
}
impl W<u8> {
    fn kind(&self) -> u8 { 3u8 }
}
pub fn main() -> u8 {
    let a: W<u32> = W { v: 0u32 };
    let b: W<u64> = W { v: 0u64 };
    let c: W<u8> = W { v: 0u8 };
    if a.get() != 1u64 { return 1u8; }
    if b.get() != 2u64 { return 2u8; }
    if !b.kind() || c.kind() != 3u8 { return 3u8; }
    0u8
}
EOT
      ;;
    zst_impls) cat <<'EOT'
use lang::cmp::{Eq, Ord};
use lang::int::{u8, u64};
use lang::option::Option;
use lang::ordering::Ordering;
struct Unequal;
impl Eq for Unequal {
    fn eq(&self, other: &Unequal) -> bool { false }
}
impl Ord for Unequal {
    fn cmp(&self, other: &Unequal) -> Ordering { Ordering::Less }
}
#[derive(Eq)]
struct Wrapped { u: Unequal }
fn same<T: Eq>(a: &T, b: &T) -> bool { a == b }
pub fn main() -> u8 {
    let a = Unequal;
    let b = Unequal;
    if a == b { return 1u8; }
    if same(&a, &b) { return 2u8; }
    let x = (Unequal, 1u64);
    let y = (Unequal, 1u64);
    if x == y { return 3u8; }
    if !(a < b) { return 4u8; }
    let w = Wrapped { u: Unequal };
    let v = Wrapped { u: Unequal };
    if w == v { return 5u8; }
    let s = Option::Some(Unequal);
    let t = Option::Some(Unequal);
    if s == t { return 6u8; }
    if same(&s, &t) { return 7u8; }
    if !(s < t) { return 8u8; }
    let p = (Unequal, Unequal);
    let q = (Unequal, Unequal);
    if p == q { return 9u8; }
    let m: [Unequal; 2] = [Unequal, Unequal];
    let n: [Unequal; 2] = [Unequal, Unequal];
    if m == n { return 10u8; }
    let sm: &[Unequal] = &m;
    let sn: &[Unequal] = &n;
    if sm == sn { return 11u8; }
    0u8
}
EOT
      ;;
    user_vec) cat <<'EOT'
use lang::ops::Index;
use lang::int::{u8, u64, usize};
struct Vec<T> { a: T, b: T }
impl<T> Index<usize> for Vec<T> {
    type Output = T;
    fn index(&self, i: usize) -> &T { if i == 0usize { &self.a } else { &self.b } }
}
pub fn main() -> u8 {
    let v: Vec<u64> = Vec { a: 3u64, b: 4u64 };
    if v[0usize] != 3u64 { return 1u8; }
    if v[1usize] != 4u64 { return 2u8; }
    0u8
}
EOT
      ;;
  esac
}
# The C back end calls no destructor, so `fs::read`, `write` and `write_atomic`, which left their
# `File` to be dropped, each kept a descriptor: a third load of the compiler workspace in one process
# failed under `ulimit -n 1024`.
t_c_fd_leak() {
  local exe
  run_src fd_leak > "$T/src.tl"
  wrap_build "$T/src.tl" "$T/w"
  exe="$(cd "$T/w" && pwd)/exe"
  cap "$T/run" tmo 60 bash -c 'cd "$1" && ulimit -n 64 && exec "$2"' _ "$T/w" "$exe"
  [[ "$RC" == 0 ]] || { echo "want: exit 0 with 64 descriptors"; fail "exit $RC"; }
}
t_c_runs() { # t_c_runs NAME
  run_src "$1" > "$T/src.tl"
  wrap_build "$T/src.tl" "$T/w"
  run_exit "$T/w/exe" 0
}


# Paths the back ends once resolved their own way, so the binary called a `World` function (which
# exits 7) from a caller with no effect row, after `verdict=pass`. Each program must exit 0.
#   submodule_crate         `crate::util::f` in `dep/a/m.tl` is the `use`d `a/util.tl`, not `util.tl`
#   inline_over_dependency  an inline `mod util` wins over a dependency named `util`
#   inline_over_file        `crate::m::f` in `dep/m.tl` is the inline `mod m`'s `f`
# And one the checker left unbound, so that no binary could be emitted:
#   prim_named_module       modules named like primitives: `crate::str::f` beside `use lang::str::str;`,
#                           and `use crate::char::g;`
t_c_paths() { # t_c_paths NAME
  local w="$T/w" main dep_deps=()
  mkdir -p "$w/app" "$w/dep/a" "$w/util"
  pkg() { # pkg NAME KIND [DEP...]
    local name="$1" kind="$2" x; shift 2
    { printf '[package]\nname = "%s"\nversion = "0.1.0"\nkind = "%s"\n' "$name" "$kind"
      [[ "$kind" == bin ]] && printf 'entry = "main.tl"\n'
      printf '\n[dependencies]\n'
      for x in "$@"; do printf '%s = { path = "../%s" }\n' "$x" "$x"; done
      printf 'lang = { path = "%s/lang" }\nstd = { path = "%s/std" }\n' "$REPO_ROOT" "$REPO_ROOT"; } > "$w/$name/tl.toml"
  }
  local boom='pub fn f() with World {\n    std::os::exit::exit(7u8)\n}\n'
  case "$1" in
    submodule_crate)
      main=a::m
      printf 'use crate::a::util;\npub fn quiet() {\n    crate::util::f();\n}\n' > "$w/dep/a/m.tl"
      printf 'pub fn f() {}\n' > "$w/dep/a/util.tl"
      printf "$boom" > "$w/dep/util.tl" ;;
    inline_over_dependency)
      main=c dep_deps=(util)
      printf 'mod util {\n    pub mod x {\n        pub fn f() {}\n    }\n}\npub fn quiet() {\n    util::x::f();\n}\n' > "$w/dep/c.tl"
      printf "$boom" > "$w/util/x.tl"
      pkg util lib ;;
    inline_over_file)
      main=m
      { printf 'pub mod m {\n    pub fn f() {}\n}\n'; printf "$boom"
        printf 'pub fn quiet() {\n    crate::m::f();\n}\n'; } > "$w/dep/m.tl" ;;
    prim_named_module)
      main=m
      printf 'use crate::char::g;\nuse lang::str::str;\npub fn quiet() {\n    crate::str::f();\n    g();\n}\n' > "$w/dep/m.tl"
      printf 'pub fn f() {}\n' > "$w/dep/str.tl"
      printf 'pub fn g() {}\n' > "$w/dep/char.tl" ;;
  esac
  pkg dep lib "${dep_deps[@]}"
  pkg app bin dep "${dep_deps[@]}"
  printf 'use dep::%s::quiet;\nfn main() -> u8 {\n    quiet();\n    0u8\n}\n' "$main" > "$w/app/main.tl"
  c_build "$w/app/tl.toml" "$w/exe"
  run_exit "$w/exe" 0
}

# The C back end keys a trait's methods by the trait's name alone, so a path call of one of two
# same-named traits could reach the other's impl. It refuses such a program.
t_c_trait_names() {
  mkdir -p "$T/w"
  { printf 'use lang::int::u8;\nmod a {\n    pub trait Go {\n        fn go(&self);\n    }\n}\nmod b {\n    pub trait Go {\n        fn go(&self);\n    }\n}\n'
    printf 'pub struct S {\n    pub x: u8,\n}\nimpl crate::b::Go for S {\n    fn go(&self) {}\n}\nimpl crate::a::Go for S {\n    fn go(&self) {}\n}\n'
    printf 'pub fn main() -> u8 {\n    let s = S { x: 0u8 };\n    crate::a::Go::go(&s);\n    s.x\n}\n'; } > "$T/w/main.tl"
  printf '[package]\nname = "w"\nversion = "0.1.0"\nkind = "bin"\nentry = "main.tl"\n\n[dependencies]\nlang = { path = "%s/lang" }\nstd = { path = "%s/std" }\n' \
    "$REPO_ROOT" "$REPO_ROOT" > "$T/w/tl.toml"
  cap "$T/emit" tmo 600 "$TLC" --no-verify --target c "$T/w/tl.toml" -o "$T/w/x.c"
  [[ "$RC" != 0 && "$RC" -lt 128 && ! -s "$T/w/x.c" ]] && grep -qF "two traits of one name" "$T/emit" || died "$T/emit" "$RC"
}
# ---- x86_64-linux back end ---------------------------------------------------------------------------

# tools/x64_exec_test.sh: native binaries against known answers and the C target, traps, refusals,
# the soundness fixtures, verified builds, the shape-v1 golden listings and seeded miscompiles. The
# floor keeps the set from shrinking unnoticed.
t_x64_exec() {
  cap "$T/out" tmo 900 tools/x64_exec_test.sh "$TLC" "$T/work"
  local n
  n="$(sed -n 's/^x64_exec: \([0-9]*\) passed, 0 failed .*/\1/p' "$T/out")"
  [[ "$RC" == 0 && -n "$n" ]] || fail "rc=$RC $(grep -m1 '^FAIL:' "$T/out" | head -c 300)"
  [ "$n" -ge 150 ] || fail "x64_exec ran $n checks, expected at least 150"
}

# tools/x64_base/build.sh: the x86_64 proof base on all three kernels and its pinned sha256, then
# tests/x64_base/run.sh (golden statement, non-vacuity, statement mutants, `#[kernel]` bindings).
t_x64_base() {
  cap "$T/out" tmo 1800 env TLC="$(realpath "$TLC")" tools/x64_base/build.sh "$T/base"
  [[ "$RC" == 0 ]] || fail "rc=$RC $(grep -m1 -E 'FAIL|failed|pinned|missing' "$T/out" | head -c 300)"
  [ "$(grep -c '^  caught ' "$T/out")" -ge 10 ] && [ "$(grep -c '^  binding ' "$T/out")" -ge 14 ] \
    && grep -q '^PASS tlc accepts the declared bindings and rejects wrong ones by name$' "$T/out" \
    || fail "x64_base tests ran fewer mutants or bindings than expected"
}

# tools/x64model/run.sh proofs: the machine model, check_sound and its loaded-image instances
# build, and none of the named theorems needs more than propext and Quot.sound. The base holds
# only what the M1 statement and check_sound use, so this covers the rest.
t_x64_model() {
  cap "$T/out" tmo 900 env X64MODEL_OUT="$T/model" tools/x64model/run.sh proofs
  [[ "$RC" == 0 ]] || fail "rc=$RC $(grep -m1 -E 'error|theorems=' "$T/out" | head -c 300)"
  local n
  n="$(sed -n 's/^theorems=\([0-9]*\) within_propext_quotsound=\1$/\1/p' "$T/out")"
  [ "${n:-0}" -ge 65 ] || fail "x64 model audit covered ${n:-0} theorems, expected at least 65"
}

# ---- Lean certificates (bootstrap [12/19]-[16/19]) --------------------------------------------------

# bound_tactic without the userland tactic module, which does not elaborate to AsmFn certificates.
clamp_pure() {
  sed -e '/^mod bound;/d' -e '/^use crate::bound::/d' \
    -e 's/by bound_with_pivots(256u32);/by crush;/' -e 's/by bound;/by crush;/' -e 's/by bound$/by crush/' \
    examples/bound_tactic/main.tl
}
# cert_src NAME: put source NAME in $T and set SRC to what tlc should be given.
cert_src() {
  case "$1" in
    clamp) clamp_pure > "$T/clamp.tl"; SRC="$T/clamp.tl" ;;
    trim|sum) SRC="examples/${1}_loop/tl.toml" ;;
  esac
}
# emit_cert SRC: tlc must pass and emit a certificate to $T/cert.lean.
emit_cert() {
  cap "$T/emit" tmo 900 "$TLC" "$1" --kernel internal --no-ndjson --emit-pcc "$T/cert.lean"
  [[ "$RC" == 0 && -s "$T/cert.lean" ]] && passed "$T/emit" || died "$T/emit" "$RC"
}
lean_accepts() {
  lean_check "$1" "$1.log"
  [[ "$RC" == 0 ]] && ! grep -q ': error' "$1.log" || fail "lean rejects ${1##*/}: $(grep -m1 ': error' "$1.log" | sed "s|$T/|@T/|")"
}
# lean_rejects FILE DECL_REGEX MESSAGE: Lean refuses FILE with MESSAGE inside a declaration
# whose first line matches DECL_REGEX (the same message elsewhere is the wrong reason).
lean_rejects() {
  lean_check "$1" "$1.log"
  [[ "$RC" != 0 && "$RC" -lt 124 ]] || fail "lean did not reject ${1##*/} (rc=$RC)"
  local line decl
  while IFS= read -r line; do
    decl="$(awk -v L="$line" '/^(def|theorem|abbrev|instance|lemma|example)[ (:]/{d=$0} NR==L{print d; exit}' "$1")"
    if [[ "$decl" =~ $2 ]]; then return 0; fi
  done < <(grep -F -- "$3" "$1.log" | sed -n 's/^.*\.lean:\([0-9]*\):[0-9]*: error.*/\1/p')
  fail "lean rejected ${1##*/} for another reason: $(grep -m1 ': error' "$1.log" | sed "s|$T/|@T/|")"
}
disk_words() { # disk_words OBJ SYMBOL: machine words of SYMBOL, nop padding excluded
  llvm-objdump -d --disassemble-symbols="$2" "$1" | awk '/^[[:space:]]*[0-9a-f]+:/{ if ($2 != "d503201f") print "0x" $2 }'
}
# audit_cert CERT OBJ FN N_WORDS STATEMENT: closed theorem with that exact statement, the object's
# machine words equal to the certified bytes, and no axioms beyond propext and Quot.sound.
audit_cert() {
  local cert="$1" obj="$2" fn="$3" n="$4" stmt="$5" words w i=0
  words="$(disk_words "$obj" "_$fn")"
  [ "$(echo "$words" | wc -l)" = "$n" ] || fail "$fn has $(echo "$words" | wc -l) machine words, expected $n"
  {
    cat "$cert"
    echo
    echo "theorem audit_${fn}_statement :"
    echo "    $stmt :="
    echo "  ${fn}_correct"
    for w in $words; do
      echo "theorem audit_${fn}_word_$i : Pcb.readLe32 ${fn}_bytes $((i * 4)) = some $w := rfl"
      i=$((i + 1))
    done
    echo "#print axioms ${fn}_correct"
  } > "$T/audit_$fn.lean"
  lean_check "$T/audit_$fn.lean" "$T/audit_$fn.log"
  [[ "$RC" == 0 ]] || fail "audit of $fn: $(grep -m1 ': error' "$T/audit_$fn.log" | sed "s|$T/|@T/|")"
  # The certificate has its own `#print axioms` lines; every one, and ours, must be answered.
  axiom_budget "$T/audit_$fn.log" "$(grep -c '^#print axioms ' "$T/audit_$fn.lean")"
}
no_omega_simp() { # no_omega_simp CERT AWK_START_REGEX: contract proofs are CIC terms, not tactics
  if grep -vE '^[[:space:]]*--' "$1" | grep -qE '\bomega\b'; then fail "certificate uses omega"; fi
  if awk -v s="$2" '$0 ~ s {p=1} /^def [A-Za-z0-9_]+_iface/{p=0} p && !/^[[:space:]]*--/' "$1" | grep -qE '\bomega\b|\bsimp\b'; then
    fail "contract proof uses omega or simp"
  fi
}
t_cert_clamp() { # [13/19] and [16/19] N-ary: three kernels, then the Lean audits
  cert_src clamp
  prove3 c "$SRC" -o "$T/clamp.o" --emit-pcc "$T/cert.lean"
  grep -q ' brks=0 ' "$T/c.prove" || fail "brks != 0"
  [ -s "$T/cert.lean" ] || fail "no certificate"
  [ "$(grep -c 'Machine\.AsmFn ' "$T/cert.lean")" = 3 ] && [ "$(grep -c '^theorem cert_.*_end_to_end' "$T/cert.lean")" = 3 ] \
    || fail "expected 3 AsmFn and 3 end_to_end certificates"
  no_omega_simp "$T/cert.lean" '^(def|theorem) (min_u64|clamp_u64|select_band_u64)_(coreSym|tactile_|symRet_eq|contract_post|post_proof|fn_certified|correct)'
  lean_accepts "$T/cert.lean"
  audit_cert "$T/cert.lean" "$T/clamp.o" clamp_u64 9 'Machine.AsmFn Machine.A64 clamp_u64_img "clamp_u64"
      (requires := fun (x lo hi : UInt64) => lo ≤ hi)
      (ensures  := fun (x lo hi r : UInt64) => lo ≤ r ∧ r ≤ hi ∧ r = Spec.clamp x lo hi)'
  audit_cert "$T/cert.lean" "$T/clamp.o" min_u64 5 'Machine.AsmFn Machine.A64 min_u64_img "min_u64"
      (requires := fun (_ _ : UInt64) => True)
      (ensures  := fun (a b r : UInt64) => r ≤ a ∧ r ≤ b ∧ r = Spec.min2 a b)'
  audit_cert "$T/cert.lean" "$T/clamp.o" select_band_u64 13 'Machine.AsmFn Machine.A64 select_band_u64_img "select_band_u64"
      (requires := fun (_ lo mid hi : UInt64) => lo ≤ mid ∧ mid ≤ hi)
      (ensures  := fun (x lo mid hi r : UInt64) => lo ≤ r ∧ r ≤ hi ∧ r = Spec.selectBand x lo mid hi)'
}
t_cert_slice() { # t_cert_slice trim|sum: [15/19], [16/19]
  local fn spec nw pre
  cert_src "$1"
  if [ "$1" = trim ]; then fn=trim_limbs_len; spec='r.toNat ≤ xs.length ∧ r.toNat = TrimSpec.trimLen xs'; nw=10
  else fn=sum_u32_widened; spec='r = SumSpec.sumList xs'; nw=''; fi
  prove3 s "$SRC" -o "$T/s.o" --emit-pcc "$T/cert.lean"
  grep -q ' brks=0 ' "$T/s.prove" && grep -q ' fast_cert=OK ' "$T/s.prove" || fail "brks or fast_cert: $(summary "$T/s.prove" 0)"
  no_omega_simp "$T/cert.lean" "^(def|theorem) ${fn}_(tactile_|contract_post|post_proof|fn_certified|correct)"
  [ -n "$nw" ] || nw="$(disk_words "$T/s.o" "_$fn" | wc -l)"
  [ "$nw" -gt 0 ] || fail "no machine words for $fn"
  audit_cert "$T/cert.lean" "$T/s.o" "$fn" "$nw" "Machine.AsmFnSliceU32 Machine.A64 ${fn}_img \"$fn\"
      (requires := fun _ => True)
      (ensures  := fun xs r => $spec)"
}
# A flipped certified byte (or register field) must fail the bridge theorem of that function.
t_cert_tamper() { # t_cert_tamper NAME FN first|bytes|reg
  cert_src "$1"
  emit_cert "$SRC"
  case "$3" in
    first) awk '/\.chunks16 \(/{ if (!done) { sub(/Pcb\.Radix\.leaf \([0-9]+/, "Pcb.Radix.leaf (1234567890123"); done=1 } } { print }' ;;
    bytes) awk -v d="def $2_bytes" 'index($0, d) { sub(/Pcb\.Radix\.leaf \([0-9]+/, "Pcb.Radix.leaf (1234567890123") } { print }' ;;
    reg) sed "s/def $2_bytes : Pcb\.ByteMap := \.chunks16 (Pcb\.Radix\.leaf (\([0-9]*\)))/def $2_bytes : Pcb.ByteMap := .chunks16 (Pcb.Radix.leaf (\1 + 5 * 2^224))/" ;;
  esac < "$T/cert.lean" > "$T/tampered.lean"
  cmp -s "$T/cert.lean" "$T/tampered.lean" && fail "tamper made no edit"
  lean_rejects "$T/tampered.lean" "^theorem cert_$2_bridge( |$)" "Not a definitional equality"
}
# mutant NAME KIND: law-free variants. "orig" is the positive control; the others are wrong
# implementations or a wrong specification binding.
mutant() {
  local name="$1" kind="$2" f
  case "$name" in
    clamp) clamp_pure | strip_laws /dev/stdin '^main_returns_' > "$T/orig.tl" ;;
    trim|sum)
      strip_laws "examples/${name}_loop/main.tl" '^main_returns_' > "$T/orig.tl" ;;
  esac
  case "$kind" in
    orig) cp "$T/orig.tl" "$T/mut.tl" ;;
    clamp) awk '/^pub fn clamp_u64/{f=1} f && /else if x > hi \{/{g=1} f && g && /^[[:space:]]*hi$/{sub(/hi/, "lo"); g=0} f && /^}/{f=0} {print}' "$T/orig.tl" > "$T/mut.tl" ;;
    select) awk '/^pub fn select_band_u64/{f=1} f && /^        mid$/{sub(/mid/, "lo")} f && /^}/{f=0} {print}' "$T/orig.tl" > "$T/mut.tl" ;;
    sig) sed -e 's/pub ghost fn spec_clamp(x: u64, lo: u64, hi: u64) -> u64;/pub ghost fn spec_clamp(x: u64, lo: u64) -> u64;/' \
           -e 's/spec_clamp(x, lo, hi)/spec_clamp(x, lo)/' "$T/orig.tl" > "$T/mut.tl" ;;
    trim) sed 's/!= 0u32/== 0u32/' "$T/orig.tl" > "$T/mut.tl" ;;
    sum) sed 's/wrapping_add/wrapping_sub/' "$T/orig.tl" > "$T/mut.tl" ;;
    xor) sed 's/acc = acc.wrapping_add(xs\[i\] as u64);/acc = acc ^ (xs[i] as u64);/' "$T/orig.tl" > "$T/mut.tl" ;;
  esac
  [ "$kind" = orig ] || ! cmp -s "$T/orig.tl" "$T/mut.tl" || fail "mutation made no edit"
  if [ "$name" = clamp ]; then SRC="$T/mut.tl"; return; fi
  mkdir -p "$T/w"
  sed "s|\.\./\.\./|$REPO_ROOT/|g" "examples/${name}_loop/tl.toml" > "$T/w/tl.toml"
  cp "$T/mut.tl" "$T/w/main.tl"
  SRC="$T/w/tl.toml"
}
t_law_free_control() { mutant "$1" orig; emit_cert "$SRC"; lean_accepts "$T/cert.lean"; }
# t_cert_mutant NAME KIND DECL_PREFIX MESSAGE: tlc refuses the mutant because Lean refuses its
# certificate, and Lean refuses the emitted file for the same reason.
t_cert_mutant() {
  mutant "$1" "$2"
  cap "$T/emit" tmo 900 "$TLC" "$SRC" --kernel internal --no-ndjson --emit-pcc "$T/cert.lean"
  [[ "$RC" == 3 ]] && grep -q ' verdict=unproved .* cert_status=lean_rejected ' "$T/emit" \
    || { echo "want: rc=3 verdict=unproved cert_status=lean_rejected"; died "$T/emit" "$RC"; }
  [ -s "$T/cert.lean" ] || fail "no certificate"
  lean_rejects "$T/cert.lean" "$3" "$4"
}
t_cert_refused() { # t_cert_refused NAME KIND DETAIL: no certificate template covers the mutant
  mutant "$1" "$2"
  tlc_want 3 "verdict=unproved detail=$3" "$SRC" --kernel internal --no-ndjson
  grep -q ' cert_status=refused ' "$T/tlc.log" || fail "cert_status is not refused"
}
t_honest_mutant() { # t_honest_mutant NAME KIND: tlc itself must not call a wrong implementation "pass"
  mutant "$1" "$2"
  cap "$T/p" tmo 900 "$TLC" "$SRC" --kernel internal --no-ndjson
  [[ "$RC" != 0 && "$RC" -lt 128 ]] && grep -qE 'verdict=(unproved|refuted|check_err|reject)' "$T/p" \
    || { echo "want: a non-pass verdict"; fail "$(summary "$T/p" "$RC")"; }
  ! grep -q ' cert_status=lean_unavailable ' "$T/p" || fail "refused only because Lean could not check"
}
t_unit_certs() { # every certificate the unit proofs emitted
  local f n=0
  for f in "$OUT"/t/unit.prove.*/cert.lean "$OUT"/t/ws.prove.*/cert.lean; do
    [ -s "$f" ] || continue
    n=$((n + 1)); cp "$f" "$T/c$n.lean"
    lean_check "$T/c$n.lean" "$T/c$n.log"
    [[ "$RC" == 0 ]] || fail "lean rejects the certificate of $(basename "$(dirname "$f")"): $(grep -m1 ': error' "$T/c$n.log" | sed "s|$T/|@T/|")"
  done
  echo "certificates checked: $n"
  [ "$n" -gt 0 ] || fail "no unit or workspace proof emitted a certificate"
}

# ---- Accelerated receipts and the Lean fallback (bootstrap [18/19] 18e) -----------------------------

owed_receipt() { # owed_receipt SRC TLC_ARGS...: a Tier-2 run that records a receipt in $T/store
  cap "$T/rec" tmo 900 "$TLC" "$1" --kernel internal --store "$T/store" "${@:2}"
  [[ "$RC" == 0 ]] && grep -q 'accel_receipt=' "$T/rec" || died "$T/rec" "$RC"
  REC="$(ls "$T"/store/accel_receipts/*.acc1 | head -n 1)"
}
# owed_audit KERNELS RC SUBSTRING: `--replay-owed` exits RC with SUBSTRING in its audit line.
owed_audit() {
  local line
  cap "$T/audit" tmo 900 "$TLC" --replay-owed "$T/store" --kernel "$1" --base "$BASE" --lean-path "$LEAN_DIR"
  line="$(grep -m1 '^ACCEL_OWED_AUDIT ' "$T/audit" | sed 's/ store=[^ ]*//' || true)"
  [[ "$RC" == "$2" && "$line" == *"$3"* ]] || { echo "want: rc=$2 ... $3"; fail "rc=$RC ${line:-no audit line}"; }
}
FRESH='owed_replayed=1 already_confirmed=0 lean_pcc=1 evicted=0 verdict=pass'
AGAIN='owed_replayed=0 already_confirmed=1 lean_pcc=0 evicted=0 verdict=pass'
t_owed() { # t_owed lean|lean,nanoda
  owed_receipt examples/trim_loop/tl.toml --ndjson-out "$T/u.ndjson" -o "$T/o.o" --emit-pcc "$T/pcc.lean"
  owed_audit "$1" 0 "$FRESH"
  grep -q 'tcb-replay: accepted' "$T/audit" || fail "audit did not run the Lean replay"
  owed_audit lean 0 "$AGAIN"
}
t_owed_deferred() {
  owed_receipt examples/trim_loop/tl.toml --no-ndjson
  grep -q 'ndjson=none' "$T/rec" || fail "NDJSON emitted"
  grep -q '^unit_ndjson_hash=deferred$' "$REC" && grep -q '^pcc_lean_hash=deferred$' "$REC" && grep -q '^lean_confirmed=0$' "$REC" \
    || fail "receipt lacks the deferred fields"
  owed_audit lean 0 "$FRESH"
  owed_audit lean 0 "$AGAIN"
}
t_owed_tampered_receipt() {
  owed_receipt examples/trim_loop/tl.toml --ndjson-out "$T/u.ndjson" -o "$T/o.o" --emit-pcc "$T/pcc.lean"
  sed -i 's/trim_loop/trim_looX/' "$REC"
  owed_audit lean 4 'detail=tampered_accel_receipt'
  [ ! -f "$REC" ] || fail "tampered receipt not evicted"
}
t_owed_forged_cert() { # a hash-consistent receipt for an invalid certificate: only Lean can catch it
  owed_receipt examples/trim_loop/tl.toml --ndjson-out "$T/u.ndjson" -o "$T/o.o" --emit-pcc "$T/pcc.lean"
  local h b
  printf 'theorem forged_bad : False := by decide\n' > "$T/forged.pcc.lean"
  h="$(tmo 60 "$TLC" --blake3 "$T/forged.pcc.lean")"
  cp "$T/forged.pcc.lean" "$T/store/accel_payloads/$h.pcc.lean"
  grep -v '^receipt_blake3=' "$REC" | sed "s/^pcc_lean_hash=.*/pcc_lean_hash=$h/" > "$T/body"
  b="$(tmo 60 "$TLC" --blake3 "$T/body")"
  { cat "$T/body"; printf 'receipt_blake3=%s\n' "$b"; } > "$REC"
  owed_audit lean 4 'detail=lean_fallback_rejected'
  [ ! -f "$REC" ] || fail "forged receipt not evicted"
}
t_owed_tampered_source() {
  cp examples/midpoint.tl "$T/mid.tl"
  owed_receipt "$T/mid.tl" --no-ndjson
  printf '\n// source tampered after receipt\n' >> "$T/mid.tl"
  owed_audit lean 4 'detail=tampered_accel_source'
  [ ! -f "$REC" ] || fail "receipt for tampered source not evicted"
}

# ---- Whole-run checks ------------------------------------------------------------------------------

t_batch_replay() { # one process re-checks every unit NDJSON the run emitted
  local files=() f total acc
  for f in "$OUT"/t/*/*.u.ndjson; do [ -s "$f" ] && files+=("$f"); done
  cap "$T/batch" tmo 900 "$TLC" --replay --base "$BASE" --kernel internal "${files[@]}"
  total="$(grep -c '^KERNEL_CHECK ' "$T/batch" || true)"
  acc="$(grep -c '^KERNEL_CHECK .*verdict=accept$' "$T/batch" || true)"
  [[ "$RC" == 0 && "$total" == "${#files[@]}" && "$acc" == "$total" && "$total" -ge 7 ]] \
    || fail "rc=$RC accepted=$acc checked=$total files=${#files[@]}"
}
CORE0_EXEC="args10:134 arr_swap_sort:99 enum_val_ref:200 option_match:168 signed_div_shr:139 multi_payload_enum:165
  nested_stack_args:109 two_arrays:48 short_circuit_oob:70 struct_32b_abi:105 subword_alu_traps:148
  repeat_6kb_probe:77 args9_verified:99"
ALLOC_OOM="push_sum:10 try_reports:31 vec_cap_max:137 vec_cap_wrap:137 vec_reserve_huge:137 string_cap_max:137 hashmap_cap_max:137"
lookup() { # lookup TABLE KEY
  local pair
  for pair in $1; do [ "${pair%%:*}" != "$2" ] || { echo "${pair#*:}"; return 0; }; done
  return 1
}
t_inventory() { # a test set that shrinks (or a source no glob reaches) is a failure
  local spec n min stray
  stray="$(find tests examples -name '*.tl' \
    | grep -vE '^examples/[^/]+(\.tl$|/)|^tests/alloc_oom/|^tests/certs/[^/]+/|^tests/(L0_prim|L1_data|L2_poly|L3_proof|L4_eff|L5_reify|L6_apps|zero_cost|certs|store|kernel_replay|checker_corpus|core0_ghost|core0_exec|x64_exec|keyword_names)/[^/]+\.tl$' \
    | head -n 1 || true)"
  [ -z "$stray" ] || fail "no test runs $stray"
  local d
  for d in tests/certs/*/; do [ -f "${d}tl.toml" ] || fail "no test runs $d"; done
  for spec in "$N_STANDALONE:197:standalone" "$N_CORPUS:4:checker_corpus" "$N_GHOST:2:core0_ghost" \
    "$N_EXEC:13:core0_exec" "$N_FIXTURES:32:fixtures" "$N_ALLOC:7:alloc_oom" "$N_EXAMPLES:6:example_workspaces" \
    "$N_KACC:7:kernel_replay_accept" "$N_KREJ:23:kernel_replay_reject" "$N_CERT_WS:2:cert_workspaces" \
    "$N_CERT_LEAN:1:cert_lean_units" "$N_X64:14:x64_exec"; do
    IFS=: read -r n min spec <<<"$spec"
    [ "$n" -ge "$min" ] || fail "$spec has $n tests, expected at least $min"
  done
}

# ---- Registration ----------------------------------------------------------------------------------
# reg PHASE ID FUNCTION ARGS...  Phases run in order: pre (serial), bg, pool, tools, lean, final.

IDS=(); PHASES=(); CMDS=()
declare -A INDEX=() SKIPPED=()
reg() {
  local phase="$1" id="$2"; shift 2
  [ -z "${INDEX[$id]:-}" ] || preflight_fail "duplicate test id $id"
  INDEX[$id]=${#IDS[@]}
  IDS+=("$id"); PHASES+=("$phase"); CMDS+=("$(printf '%q ' "$@")")
}
skip() { SKIPPED[$1]="$2"; }
tag_of() { local t="${1%.tl}"; echo "${t//\//.}"; }
run_of() { local r; r="$(sed -n 's/.*#!\[run(\([0-9]*\))\].*/\1/p' "$1" | head -n 1)"; echo "${r:-0}"; }

reg pre seed.lock t_seed_lock
reg pre seed.build t_seed_build
reg pre fixpoint.stage1 t_stage1
reg pre fixpoint.stage2 t_stage2
reg bg replay.build t_replay_build
reg bg lean.oleans t_oleans
reg bg tools.build t_tools_build

reg pool fixpoint.stage3 t_stage3
reg pool fixpoint.seed-regen t_seed_regen
reg pool static.sources t_static_placeholders
reg tools static.ratchets t_static_ratchets
reg pool inventory t_inventory

# Workspaces
N_EXAMPLES=0
for m in compiler/tl.toml compiler/seed_tl.toml tools/tl.toml kernel/tl.toml bench/kernel/tl.toml \
  examples/*/tl.toml tests/alloc_oom/*/tl.toml; do
  t="${m%/tl.toml}"; t="${t%.toml}"
  reg pool "ws.check.${t//\//.}" ws_clean "$m"
done
for m in examples/*/tl.toml; do
  N_EXAMPLES=$((N_EXAMPLES + 1))
  n="$(basename "$(dirname "$m")")"
  if [ "$n" = hello_exe ]; then reg pool "ws.run.$n" t_ws_run "$m" 0 'hello, tactile!'
  else reg pool "ws.run.$n" t_ws_run "$m" 0; fi
  case "$n" in
    trim_loop|sum_loop) ;; # proven by cert.trim and cert.sum
    mul_pow2_pass) reg pool "ws.prove.$n" t_pass_prove ;;
    *) reg pool "ws.prove.$n" t_ws_prove "$m" ;;
  esac
done
N_ALLOC=0
for m in tests/alloc_oom/*/tl.toml; do
  N_ALLOC=$((N_ALLOC + 1))
  n="$(basename "$(dirname "$m")")"
  reg pool "alloc_oom.$n" t_ws_run "$m" "$(lookup "$ALLOC_OOM" "$n" || echo unlisted)"
done
reg pool pass.ablation t_pass_ablation
reg pool pass.refuse-ratchet t_pass_refuse

# Tools
reg pool tools.c-strict t_tools_c_strict
for c in fmt policy codedb test-runner; do reg tools "tools.$c" t_tools_cmd "$c"; done
reg tools tools.lsp t_tools_cmd lsp --smoke

# Standalone units, checker corpus and known-answer programs
N_STANDALONE=0; N_CORPUS=0; N_GHOST=0; N_EXEC=0
for f in examples/*.tl tests/{L0_prim,L1_data,L2_poly,L3_proof,L4_eff,L5_reify,L6_apps,zero_cost,certs,store,kernel_replay}/*.tl \
  tests/checker_corpus/*.tl tests/core0_ghost/*.tl; do
  case "$f" in
    tests/checker_corpus/*) N_CORPUS=$((N_CORPUS + 1)) ;;
    tests/core0_ghost/*) N_GHOST=$((N_GHOST + 1)) ;;
    *) N_STANDALONE=$((N_STANDALONE + 1)) ;;
  esac
  t="$(tag_of "$f")"
  reg pool "unit.check.$t" t_unit_check "$f"
  reg pool "unit.prove.$t" t_unit_prove "$f"
  o="$(oracle_of "$f")"
  if { [ "$o" = pass ] || [ "$o" = certified ] || [ "$o" = faithful ]; } && has_main "$f"; then
    reg pool "unit.run.$t" t_unit_run "$f" "$(run_of "$f")"
  fi
done
# Certificate units that need a workspace (tests/certs/<name>/, oracle in main.tl) and Lean units.
# A `check_err` one is also checked as a single file, which must refuse it too.
N_CERT_WS=0
for m in tests/certs/*/tl.toml; do
  N_CERT_WS=$((N_CERT_WS + 1))
  d="${m%/tl.toml}"
  t="$(tag_of "$d")"
  o="$(oracle_of "$d/main.tl")"
  if [[ "$o" == "check_err "* ]]; then
    reg pool "unit.check.$t" tlc_want 2 "code=${o#check_err }" --no-verify "$m"
    reg pool "unit.prove.$t" tlc_want 2 "verdict=check_err" "$m" --kernel internal --no-ndjson
    # `//! alone: check_err <detail>` says what a file that calls into its dependency gets alone.
    alone="$(sed -n 's|^//! alone: check_err ||p' "$d/main.tl")"
    if [ -n "$alone" ]; then
      reg pool "unit.single.$t" tlc_want 2 "verdict=check_err detail=$alone" "$d/main.tl" --kernel internal --no-ndjson
    else
      reg pool "unit.single.$t" t_unit_prove "$d/main.tl"
    fi
  else
    reg pool "unit.check.$t" ws_clean "$m"
    reg pool "unit.prove.$t" t_unit_prove "$d/main.tl" "$m"
  fi
done
N_CERT_LEAN=0
for f in tests/certs/*.lean; do
  [ "$f" != tests/certs/CertTestSpec.lean ] || continue
  N_CERT_LEAN=$((N_CERT_LEAN + 1))
  reg lean "unit.lean.$(tag_of "${f%.lean}")" t_lean_unit "$f"
done
for f in tests/core0_exec/*.tl; do
  N_EXEC=$((N_EXEC + 1))
  t="$(tag_of "$f")"; n="$(basename "$f" .tl)"
  reg pool "unit.check.$t" t_unit_check "$f"
  reg pool "unit.run.$t" t_unit_run "$f" "$(lookup "$CORE0_EXEC" "$n" || echo unlisted)"
done
reg pool unit.prove.tests.core0_exec.args9_verified t_args9
reg pool gate.ghost_div_fuel t_ghost_div_fuel
reg pool unit.run.tests.keyword_names.contextual t_unit_run tests/keyword_names/contextual.tl 0
reg pool unit.refuse.tests.keyword_names.law_binding t_keyword_name
reg pool unit.refuse.cli.leaves_unverified t_leaves_unverified
for t in sdiv_min u8_ovf i8_ovf index_oob u64_ovf; do reg pool "trap.c-target.$t" t_trap "$t"; done
reg pool refuse.c-target.bound_dispatch t_c_refuses bound_dispatch 'a method name that several `impl`s share cannot be resolved here'
reg pool refuse.c-target.shadowed_method t_c_refuses shadowed_method 'a type this generic instance was made with has both an inherent and a trait method'
reg pool refuse.c-target.unfolded_length t_c_refuses unfolded_length 'a repeat count that cannot be evaluated'
reg pool refuse.c-target.huge_layout t_c_refuses huge_layout 'a type of 2 GiB or more is not supported'
reg pool refuse.c-target.negative_discr t_c_refuses negative_discr 'an enum discriminant that is negative'
reg pool refuse.c-target.imported_const_pattern t_c_refuses imported_const_pattern 'cannot resolve a pattern name written like a constant'
reg pool refuse.c-target.imported_lower_const t_c_refuses imported_lower_const 'cannot resolve an imported constant used as a pattern'
reg pool refuse.c-target.glob_const_pattern t_c_refuses glob_const_pattern 'cannot resolve an imported constant used as a pattern'
reg pool refuse.c-target.trapping_destructor t_c_type_refuses trapping_destructor impl-shadowed
reg pool refuse.c-target.destructor_own_drop t_c_refuses destructor_own_drop 'a destructor does more than release memory'
reg pool refuse.c-target.aliased_destructor t_c_refuses aliased_destructor 'a destructor does more than release memory'
reg pool refuse.c-target.alias_type_destructor t_c_refuses alias_type_destructor 'a destructor does more than release memory'
reg pool refuse.c-target.local_const t_c_refuses local_const 'an item declared inside a function'
reg pool refuse.c-target.generic_literal t_c_refuses generic_literal 'an integer type was inferred wrongly'
reg pool refuse.c-target.let_literal t_c_refuses let_literal 'an integer literal does not fit its inferred type'
reg pool refuse.c-target.alias_cast t_c_refuses alias_cast 'cast to a type alias is not supported'
reg pool refuse.c-target.two_trait_const t_c_refuses two_trait_const 'cannot compile the path `S::K`'
reg pool refuse.c-target.user_operator t_c_refuses user_operator 'operators on user types are not supported'
reg pool refuse.c-target.shadowed_loop t_c_type_refuses shadowed_loop impl-shadowed
reg pool refuse.c-target.shadowed_index t_c_type_refuses shadowed_index impl-shadowed
reg pool refuse.c-target.shadowed_clone t_c_type_refuses shadowed_clone impl-shadowed
reg pool refuse.c-target.shadowed_path_call t_c_refuses shadowed_path_call 'an inherent method would be called in place of the trait'
reg pool refuse.c-target.shadowed_closure_call t_c_refuses shadowed_closure_call 'an inherent method would be called in place of the trait'
reg pool refuse.c-target.user_deref t_c_refuses user_deref '`*` on a type with a `Deref` impl is not supported'
reg pool refuse.c-target.user_index_mut t_c_refuses user_index_mut 'indexing a type with its own `IndexMut` is not supported'
reg pool refuse.c-target.shadowed_default t_c_type_refuses shadowed_default impl-shadowed
reg pool refuse.c-target.shadowed_blanket t_c_type_refuses shadowed_blanket impl-shadowed
reg pool refuse.c-target.user_auto_deref t_c_refuses user_auto_deref 'auto-deref through a user `Deref` impl is not supported'
reg pool run.c-target.zero_size_impls t_c_runs zst_impls
reg pool run.c-target.user_vec t_c_runs user_vec
reg pool run.c-target.type_arg_dispatch t_c_runs type_arg_dispatch
reg pool run.c-target.labeled_block t_c_runs labeled_block
reg pool run.c-target.struct_base t_c_runs struct_base
reg pool run.c-target.qualified_const t_c_runs qualified_const
reg pool run.c-target.qualified_cast t_c_runs qualified_cast
reg pool run.c-target.signed_discr t_c_runs signed_discr
reg pool run.c-target.assoc_const t_c_runs assoc_const
reg pool run.c-target.fd_leak t_c_fd_leak
reg pool run.c-target.path_submodule_crate t_c_paths submodule_crate
reg pool run.c-target.path_inline_over_dependency t_c_paths inline_over_dependency
reg pool run.c-target.path_inline_over_file t_c_paths inline_over_file
reg pool run.c-target.path_prim_named_module t_c_paths prim_named_module
reg pool refuse.c-target.same_named_traits t_c_trait_names

# The x86_64-linux back end
N_X64=0
for f in tests/x64_exec/*.tl; do N_X64=$((N_X64 + 1)); done
reg pool x64.exec t_x64_exec
reg pool x64.base t_x64_base
reg pool x64.model t_x64_model

# Kernel checkers
reg pool replay.base t_replay_base
N_FIXTURES=0
while IFS='|' read -r name file mode expect err; do
  N_FIXTURES=$((N_FIXTURES + 1))
  reg pool "fixture.tlc.$name" t_fixture_tlc "$file" "$mode" "$expect" "$err"
  reg pool "fixture.precheck.$name" t_fixture_precheck "$name"
  if [ -n "$(nanoda_want "$name")" ]; then reg pool "fixture.nanoda.$name" t_fixture_nanoda "$name"
  else skip "fixture.nanoda.$name" "nanoda stops before the flaw (duplicate Expr entries, missing Init, or 0 declarations)"; fi
done < <(awk '
  function val(s) { sub(/^[a-z_]+ = "/, "", s); sub(/"$/, "", s); return s }
  function emit() { if (n != "") print n "|" f "|" m "|" x "|" c; n = f = m = x = c = "" }
  /^\[\[fixture\]\]/ { emit() }
  /^name = "/ { n = val($0) } /^file = "/ { f = val($0) } /^mode = "/ { m = val($0) }
  /^expect = "/ { x = val($0) } /^error_contains = "/ { c = val($0) }
  END { emit() }' "$FIXDIR/manifest.toml")
reg pool fixture.lean-manifest t_fixture_lean
reg pool tamper.ok t_tamper_ok
reg pool tamper.app t_tamper app
reg pool tamper.rfl t_tamper rfl
reg pool tamper.swap-midpoint t_tamper_swap
reg pool precheck.base t_precheck_base
reg pool precheck.tamper-space t_precheck_space
reg pool precheck.unit-axiom t_precheck_axiom
reg pool replay.nested-inductive t_replay_nested
reg pool replay.pinned-closure t_pinned_closure
N_KACC=0; N_KREJ=0
for f in tests/kernel_replay/*.ndjson; do
  case "$(head -n 1 "$f")" in
    *'#![oracle(replay_accept)]'*) N_KACC=$((N_KACC + 1)) ;;
    *'#![oracle(replay_reject('*) N_KREJ=$((N_KREJ + 1)) ;;
  esac
  reg pool "kreplay.$(basename "$f" .ndjson)" t_kreplay "$f"
done

# Kernel-proof gate, bignat, accelerators
reg pool kernel.gate t_kernel_gate
reg pool kernel.file-bundle t_kernel_file_bundle
reg pool kernel.file-checks t_kernel_file_checks
reg pool kernel.file-requires t_kernel_file_requires
reg pool kernel.file-writes t_kernel_file_writes
reg pool kernel.file-links t_kernel_file_links
reg pool kernel.file-outside t_kernel_file_outside
reg pool kernel.file-identity t_kernel_file_identity
reg pool kernel.store t_kernel_store
reg pool neg.spec-false.induct t_spec_false induct bad_induct_is_valid
reg pool neg.spec-false.axiom t_spec_false axiom bad_axiom_is_valid
reg pool mirror.spec t_mirror
reg pool neg.mirror.inst-var t_mirror_drift
reg pool neg.mirror.struct-eta t_mirror_drift_rule
reg pool neg.mirror.wf-empty t_mirror_drift_wf
reg pool neg.mirror.sorry t_mirror_sorry
reg fuzz fuzz.kernel.quick t_fuzz_kernel
reg fuzz fuzz.x64-arrays t_fuzz_x64_arrays
reg fuzz fuzz.verdict-mut t_fuzz_verdict_mut

# The tiny compiler proven by contracts (compiler/proved): its theorem, checked by three kernels.
t_cc_proved() {
  # The mutants are proved side by side: run.sh alone uses 4, which made this most of a full run.
  cap "$T/cc.log" tmo 1800 env TLC="$TLC" CC_JOBS="${CC_JOBS:-$(( $(nproc) / 3 + 1 ))}" tools/cc_base/build.sh "$T/cc_base"
  [[ "$RC" == 0 ]] || fail "rc=$RC $(grep -m3 -E 'rror|FAIL|verdict=reject' "$T/cc.log" | head -c 400)"
}
reg pool cc.proved t_cc_proved
reg fuzz neg.fuzz-kernel.level t_fuzz_wrong level level.tl \
  'self.is_leq(a, b) && self.is_leq(b, a)' 'self.is_leq(a, b) || self.is_leq(b, a)'
reg fuzz neg.fuzz-kernel.bignat t_fuzz_wrong bignat bignat.tl \
  'out.push(0xffff_ffffu32); borrow = 1u64;' 'out.push(0xffff_ffffu32); borrow = 0u64;'
reg pool bignat.tier1 t_bignat_tier1
reg pool bignat.tier2 t_bignat_tier2
reg pool bignat.tier3 t_bignat_tier3
reg pool bignat.control t_bignat_control
reg pool bignat.overflow t_bignat_overflow
reg pool bignat.oob t_bignat_oob
reg pool accel.core t_accel_core
reg pool accel.edges t_accel_edges
reg pool accel.mutant.control t_accel_mutant control
for t in mask lia sim; do reg pool "accel.mutant.$t" t_accel_mutant "$t"; done
reg pool accel.bench t_accel_bench
reg pool accel.parity14 t_accel_parity
reg pool accel.pins-tamper.bench t_accel_pins bench
reg pool accel.pins-tamper.compile t_accel_pins compile
reg lean accel.equiv-audit t_accel_equiv_audit

# Soundness probes and negatives
for p in bogus_law bogus_exec m1 m2 m3; do
  for mode in mem int all; do reg pool "neg.false-spec.$p.$mode" t_false_spec "$p" "$mode"; done
done
for p in bogus_law bogus_exec s1 s2 s3 s4 p5 r14 k1 k3 h6_inv_pres h7_trap_caller h8_generic_lie h9a_join \
  h9b_invented_bound h9c_measure h9d_mut_post h16a_assert h16b_ghost_ensures h16c_law_assert callpre_false r11; do
  reg pool "neg.control.$p" t_probe_control "$p"
done
probe() { reg pool "neg.probe.$1" t_probe "$1" "$2" "$3"; }
probe s1 3 'verdict=refuted detail=addv.overflow(r0 + r1)'
probe s2 3 'verdict=unproved detail=proof failed for law `sumv_safe_add_1`'
probe s3 3 'verdict=refuted detail=getv.bounds'
probe s4 3 'verdict=refuted detail=mulv.overflow(x * y)'
probe p5 3 'verdict=refuted detail=bump.overflow(x + 1)'
probe r14 3 'verdict=refuted detail=f.ensures'
probe k1 3 'verdict=unproved detail=proof failed for law `f`: loop inv_next'
probe k3 3 'verdict=refuted detail=find.ensures'
# The walk models the &mut write: without an ensures on `clobber` the new value is unknown.
probe r11 3 'verdict=unproved detail=proof failed for law `f_safe_post_0`'
probe u4 3 'verdict=unproved detail=proof failed for law `f_safe_add_1`'
probe m2 3 'verdict=unproved detail=proof failed for law `f_safe_add_1`'
probe h6_inv_pres 3 'verdict=unproved detail=proof failed for law `smash_safe_inv_pres_'
probe h7_trap_caller 3 'verdict=unproved detail=proof failed for law `bad_safe_pre_'
probe h8_generic_lie 3 'verdict=unproved detail=unsupported expr: no theorem states the ensures of crate::lie'
probe h9a_join 3 'verdict=unproved detail=proof failed for law `f_safe_bounds_'
probe h9b_invented_bound 3 'verdict=unproved detail=proof failed for law `f_safe_sub_'
probe h9c_measure 3 'verdict=unproved detail=proof failed for law `count_incl_safe_decreases_'
probe h9d_mut_post 3 'verdict=unproved detail=proof failed for law `f_safe_post_'
probe h16a_assert 3 'verdict=unproved detail=proof failed for law `f_safe_assert_'
probe h16b_ghost_ensures 3 'verdict=unproved detail=proof failed for law `double.ensures`'
probe h16c_law_assert 3 'verdict=unproved detail=proof failed for law `l`'
probe callpre_false 3 'verdict=unproved detail=proof failed for law `f`: callee `requires` of `g` cannot be expressed'
for g in dep_false_call neg_ens_call imp_ens_call eqf_ens_call; do
  reg pool "neg.ens-gate.$g" t_ens_gate "$g" 3 'verdict=unproved detail=proof failed for law `boom_safe_div0_1`'
done
reg pool neg.ens-gate.rec_self t_ens_gate rec_self 2 'verdict=check_err detail=undeclared-div'
reg pool neg.ens-gate.rec_mut t_ens_gate rec_mut 2 'verdict=check_err detail=undeclared-div'
reg pool neg.ens-gate.rec_mut_div t_ens_gate rec_mut_div 3 'verdict=unproved detail=unsupported expr: unsupported non-div recursive/mutually-recursive executable fn'
reg pool neg.div_spin t_div_spin
for c in suffix view; do
  reg pool "neg.byname.$c" t_byname "$c" 3 'verdict=unproved detail=unsupported expr: unexpressible ensures in f'
done
reg pool neg.byname.import t_byname import 3 "verdict=unproved detail=a spec's bare \`Seq\`"
reg pool neg.byname.local t_byname local 3 "verdict=unproved detail=a spec's bare \`Seq\`"
reg pool neg.byname.std t_byname std 0 'verdict=pass'
reg pool neg.borrowck-in-prove t_borrowck_in_prove
reg pool "neg-ws.app_ok" t_neg_ws app_ok
for t in app_ty:types:type-mismatch app_move:borrow:use-after-move app_closed:check8:closed-body-unfold \
  app_cast:types:narrowing-cast app_loan:loans:escaping-local-loan app_div:check8:undeclared-div; do
  IFS=: read -r app phase code <<<"$t"
  reg pool "neg-ws.$app" t_neg_ws "$app" "$phase" "$code"
done

# CLI contract
n=0
for t in "nondjson-lean|$ERR_NONDJSON_KERNEL|@M --no-ndjson --kernel lean" \
  "nondjson-nanoda|$ERR_NONDJSON_KERNEL|@M --no-ndjson --kernel nanoda" \
  "nondjson-nando|$ERR_NONDJSON_KERNEL|@M --no-ndjson --kernel nando" \
  "nondjson-none|$ERR_NONDJSON_KERNEL|@M --no-ndjson --kernel none" \
  'nondjson-ndjson|error: `--no-ndjson` cannot be combined with `--ndjson`|@M --no-ndjson --ndjson' \
  'nondjson-out|error: `--no-ndjson` cannot be combined with `--ndjson-out` or `--merged-out`|@M --no-ndjson --ndjson-out @T/x.ndjson' \
  'noverify-kernel|error: `--no-verify` cannot be combined with `--kernel`|--no-verify --kernel internal @M' \
  'noverify-ndjson|error: `--no-verify` cannot be combined with NDJSON flags|--no-verify --ndjson @M' \
  'noverify-nondjson|error: `--no-verify` cannot be combined with NDJSON flags|--no-verify --no-ndjson @M' \
  'retired-check|error: retired legacy flag: --check|--check @M' \
  'retired-prove|error: retired legacy flag: --prove|--prove @M' \
  'retired-fast-cert|error: retired legacy flag: --fast-cert|--fast-cert @M' \
  'retired-verify-lean|error: retired legacy flag: --verify-lean|--verify-lean @M' \
  'retired-prove-spec|error: retired legacy flag: --prove-spec|--prove-spec @M' \
  "retired-kernel-check|error: retired legacy flag: --kernel-check|--kernel-check $BASE" \
  'retired-emit-ndjson|error: retired legacy flag: --emit-ndjson|@M --emit-ndjson @T/x.ndjson' \
  'retired-emit-merged|error: retired legacy flag: --emit-merged|@M --emit-merged @T/x.ndjson' \
  "owed-internal|$ERR_REPLAY_OWED|--replay-owed @T --kernel internal" \
  "owed-none|$ERR_REPLAY_OWED|--replay-owed @T --kernel none"; do
  IFS='|' read -r id msg args <<<"$t"
  # shellcheck disable=SC2086
  reg pool "cli.$id" t_cli_error "$msg" $args
done
reg pool cli.default t_cli_default
reg pool cli.kernels t_cli_kernels
reg pool cli.ill-typed t_cli_ill_typed
reg pool cli.c-standalone t_cli_c_standalone
reg pool cli.noverify-verdict t_cli_noverify_verdict

# Lean certificates and owed receipts
reg lean cert.clamp t_cert_clamp
reg lean cert.tamper.clamp-chunks t_cert_tamper clamp select_band_u64 bytes
reg lean cert.tamper.clamp-bytes t_cert_tamper clamp clamp_u64 bytes
reg lean cert.tamper.clamp-register t_cert_tamper clamp clamp_u64 reg
reg lean cert.trim t_cert_slice trim
reg lean cert.sum t_cert_slice sum
reg lean cert.tamper.trim t_cert_tamper trim trim_limbs_len bytes
reg lean cert.tamper.sum t_cert_tamper sum sum_u32_widened bytes
for t in clamp trim sum; do reg lean "cert.law-free.$t" t_law_free_control "$t"; done
reg lean cert.mutant.clamp t_cert_mutant clamp clamp '^theorem clamp_u64_tactile_cic_post ' 'Tactic `assumption` failed'
reg lean cert.mutant.select-band t_cert_mutant clamp select '^theorem select_band_u64_tactile_cic_post ' 'Tactic `assumption` failed'
reg lean cert.mutant.forged-signature t_cert_mutant clamp sig '^example .*Spec\.clamp' 'Type mismatch'
reg lean cert.mutant.trim t_cert_mutant trim trim '^(def|theorem) trim_limbs_len_' 'Application type mismatch'
reg lean cert.mutant.sum t_cert_refused sum sum 'crate::sum_u32_widened: unsupported result type for a countdown loop'
reg lean cert.mutant.sum-xor t_cert_mutant sum xor '^(def|theorem) sum_u32_widened_' 'Type mismatch'
reg pool honest.verdict.clamp t_honest_mutant clamp clamp
reg pool honest.verdict.select-band t_honest_mutant clamp select
reg pool honest.verdict.forged-signature t_honest_mutant clamp sig
reg pool honest.verdict.trim t_honest_mutant trim trim
reg pool honest.verdict.sum t_honest_mutant sum sum
reg lean owed.lean t_owed lean
reg lean owed.lean-nanoda t_owed lean,nanoda
reg lean owed.deferred t_owed_deferred
reg lean owed.tampered-receipt t_owed_tampered_receipt
reg lean owed.forged-cert t_owed_forged_cert
reg lean owed.tampered-source t_owed_tampered_source

reg final batch.replay t_batch_replay
reg final cert.units t_unit_certs

skip seed.object-route "bootstrap Route 1 (.o seed, stage2/3 .o identity, promote): the seed object is arm64 Mach-O"
skip exec.arm64-objects "running tlc -o objects (workspaces, corpus, core0_exec, alloc_oom A64): arm64 Mach-O; the C target is run instead"
skip gate.arm64-object-code "arm64 object inspection: mul/lsl ablation, Mach-O stackmap sections, ghost-erasure words, 4KB stack probes, brk counts, -o CWD invariance, unrelocated bl"
skip gate.perf-budgets "time budgets calibrated on Apple Silicon (lines/s, replay, elaboration, bench us/insn, cold-c seconds)"
skip gate.tinycc "optional TinyCC compile (TL_TCC)"
skip gate.parity-corpus "tests/checker_corpus/manifest.toml bundles are pending-export and not in the tree"

# ---- Runner ----------------------------------------------------------------------------------------

matches() { [ -z "$ONLY" ] || [[ "${IDS[$1]}" =~ $ONLY ]]; }
phase_selected() { # phase_selected PHASE: --only picks at least one test of PHASE
  local i
  for i in "${!IDS[@]}"; do
    [ "${PHASES[$i]}" != "$1" ] || ! matches "$i" || return 0
  done
  return 1
}
selected() { # --only still runs the seed phase, tl_replay and whatever build its tests need
  matches "$1" && return 0
  case "${IDS[$1]}" in
    replay.build) return 0 ;;
    lean.oleans) phase_selected pool || phase_selected lean || phase_selected final ;;
    tools.build) phase_selected tools ;;
    *) [ -z "$QUICK_TLC" ] && [ "${PHASES[$1]}" = pre ] ;;
  esac
}
run_one() { # run_one INDEX: run one test, record exit status and seconds
  local i="$1" d t0=$SECONDS rc
  d="$OUT/t/${IDS[$i]}"
  mkdir -p "$d"
  (
    set -Eeuo pipefail
    trap 'echo "ERR-DIAG: line $LINENO: ${BASH_COMMAND:0:200}" >&2' ERR
    T="$d"
    eval "${CMDS[$i]}"
  ) >"$d/log" 2>&1
  rc=$?
  echo "$rc $((SECONDS - t0))" >"$d/status"
}
run_phase() { # run_phase PHASE: all selected tests of PHASE, at most JOBS at a time
  local i
  for i in "${!IDS[@]}"; do
    [ "${PHASES[$i]}" = "$1" ] && selected "$i" || continue
    while [ "$(jobs -rp | wc -l)" -ge "$JOBS" ]; do wait -n || true; done
    run_one "$i" &
  done
}
run_serial() { # run_serial PHASE: one test at a time, for tests that start their own processes
  local i
  for i in "${!IDS[@]}"; do
    [ "${PHASES[$i]}" = "$1" ] && selected "$i" || continue
    run_one "$i"
  done
}
note() { echo "check-linux: [$((SECONDS - START))s] $*"; }

note "$((${#IDS[@]})) tests, $JOBS jobs"
declare -A BG=()
launch() { # launch ID: start a selected background build
  selected "${INDEX[$1]}" || return 0
  run_one "${INDEX[$1]}" &
  BG[$1]=$!
}
await_bg() { [ -z "${BG[$1]:-}" ] || wait "${BG[$1]}" || true; } # await_bg ID
launch replay.build
launch lean.oleans
if [ -n "$QUICK_TLC" ]; then build_runsig; STAGES=""
else STAGES="seed.lock seed.build fixpoint.stage1 fixpoint.stage2"
fi
for id in $STAGES; do
  run_one "${INDEX[$id]}"
  note "$id: exit $(cut -d' ' -f1 "$OUT/t/$id/status")"
done
if [ -x "$TLC" ]; then
  launch tools.build
  await_bg replay.build
  await_bg lean.oleans # tlc checks certificates against them
  note "running tests"
  run_phase pool
  await_bg tools.build
  run_phase tools
  note "running certificate tests"
  run_phase lean
  wait
  note "fuzzing the proof kernels"
  run_serial fuzz
  note "final checks"
  run_phase final
  wait
else
  wait
  for i in "${!IDS[@]}"; do
    case "${PHASES[$i]}" in
      pre|bg) [ -f "$OUT/t/${IDS[$i]}/status" ] && continue ;;
    esac
    mkdir -p "$OUT/t/${IDS[$i]}"
    echo 'FAIL-DIAG: blocked: no stage2 compiler' >"$OUT/t/${IDS[$i]}/log"
    echo "1 0" >"$OUT/t/${IDS[$i]}/status"
  done
fi

# ---- Report ----------------------------------------------------------------------------------------

declare -A L_KIND=() L_DIAG=() L_WHY=()
load_list() { # load_list FILE: id<TAB>kind<TAB>diagnostic<TAB>reason
  local id kind diag why
  [ -f "$1" ] || preflight_fail "missing $1"
  while IFS=$'\t' read -r id kind diag why; do
    case "$id" in ''|'#'*) continue ;; esac
    [[ "$kind" == xfail || "$kind" == skip || "$kind" == known ]] && [ -n "$diag" ] || preflight_fail "$1: bad entry $id"
    [ -z "${L_KIND[$id]:-}" ] || preflight_fail "$1: $id is listed twice"
    L_KIND[$id]="$kind"; L_DIAG[$id]="$diag"; L_WHY[$id]="$why"
  done <"$1"
}
load_list "$EXPECTED"
[ "$USE_KNOWN" = 0 ] || load_list "$KNOWN"

diag_of() { # diag_of ID: the first explicit failure, else the first command that failed
  local log="$OUT/t/$1/log" d
  d="$(grep -m1 '^FAIL-DIAG: ' "$log" || grep -m1 '^ERR-DIAG: ' "$log" || true)"
  d="${d#*-DIAG: }"
  # Drop what differs between checkouts and builds: absolute paths and mangled function numbers.
  echo "${d:-no diagnostic (killed or crashed)}" \
    | sed -e "s|$REPO_ROOT/||g" -e "s|$OUT/t/$1/|@T/|g" -e 's/tl_f_[0-9]*_/tl_f_N_/g' -e 's/[[:space:]]*$//'
}

RESULTS="$OUT/results.tsv"
: >"$RESULTS"
record() { printf '%s\t%s\t%s\t%s\n' "$1" "$2" "$3" "$4" >>"$RESULTS"; } # id result seconds detail
for i in "${!IDS[@]}"; do
  id="${IDS[$i]}"
  selected "$i" || continue
  if [ ! -f "$OUT/t/$id/status" ]; then record "$id" FAIL 0 "did not run"; continue; fi
  read -r rc secs <"$OUT/t/$id/status"
  kind="${L_KIND[$id]:-}"
  if [ "$rc" = 0 ]; then
    if [ -z "$kind" ]; then record "$id" PASS "$secs" ""
    else record "$id" FAIL "$secs" "passed, but is listed as $kind: remove the entry"; fi
  else
    diag="$(diag_of "$id")"
    if [ -z "$kind" ]; then record "$id" FAIL "$secs" "$diag"
    elif [ "$diag" != "${L_DIAG[$id]}" ]; then record "$id" FAIL "$secs" "$diag  (listed $kind: ${L_DIAG[$id]})"
    else
      case "$kind" in xfail) k=XFAIL ;; skip) k=SKIP ;; known) k=KNOWN ;; esac
      record "$id" "$k" "$secs" "$diag  # ${L_WHY[$id]}"
    fi
  fi
done
for id in "${!SKIPPED[@]}"; do
  [ -z "$ONLY" ] || [[ "$id" =~ $ONLY ]] || continue
  record "$id" SKIP 0 "${SKIPPED[$id]}"
done
if [ -z "$ONLY" ]; then
  for id in "${!L_KIND[@]}"; do
    [ -n "${INDEX[$id]:-}" ] || record "$id" FAIL 0 "listed, but there is no such test"
  done
fi

count() { awk -F'\t' -v r="$1" '$2 == r' "$RESULTS" | wc -l; }
echo
for r in SKIP XFAIL KNOWN FAIL; do
  awk -F'\t' -v r="$r" '$2 == r { printf "%-5s %s: %s\n", r, $1, $4 }' "$RESULTS" | LC_ALL=C sort
done
echo
echo "check-linux: $(count PASS) passed, $(count FAIL) failed, $(count XFAIL) expected failures, $(count KNOWN) known failures, $(count SKIP) skipped in $((SECONDS - START))s"
echo "check-linux: results in $RESULTS, logs in $OUT/t/<id>/log"
[ -z "$ONLY" ] || echo "check-linux: partial run (--only): not a gate"
if [ "$(count FAIL)" != 0 ]; then echo "check-linux: FAIL"; exit 1; fi
echo "check-linux: PASS${ONLY:+ (partial run)}"
