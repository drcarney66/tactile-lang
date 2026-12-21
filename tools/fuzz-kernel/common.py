"""Shared paths and helpers for the proof-kernel fuzzers (tools/fuzz-kernel).

Every tool the fuzzers call is found through the environment, so tools/check-linux.sh can hand
them the binaries it built itself:
  TLC            tlc built from this tree (default build/native/tlc)
  TL_REPLAY_BIN  the Lean replayer built from tcb/replay (default build/bin/tl_replay)
  TL_NANODA      nanoda (default: nanoda_bin on PATH)
"""

import os
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
BASE = os.path.join(REPO, "tcb", "checker", "base", "init_closure.ndjson")
RT_C = os.path.join(REPO, "std", "os", "rt", "tl_rt_posix.c")
# Parallel processes a run starts unless --jobs says otherwise; machines that run this are shared.
DEFAULT_JOBS = min(4, os.cpu_count() or 4)


def tool(env, default):
    path = os.environ.get(env) or default
    if path and os.path.sep not in path:
        path = shutil.which(path)
    if not path or not os.path.exists(path):
        sys.exit(f"fuzz-kernel: missing {env} ({default}); build it or set {env}")
    return os.path.abspath(path)


def tlc():
    return tool("TLC", os.path.join(REPO, "build", "native", "tlc"))


def tl_replay():
    return tool("TL_REPLAY_BIN", os.path.join(REPO, "build", "bin", "tl_replay"))


def nanoda():
    return tool("TL_NANODA", "nanoda_bin")


def run(cmd, timeout=600, stdin=None, cwd=None, env=None):
    """Run cmd; returns (returncode, stdout+stderr). A timeout returns rc 124."""
    try:
        p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout,
                           input=stdin, cwd=cwd, env=env)
    except subprocess.TimeoutExpired as exc:
        out = exc.stdout or b""
        return 124, out.decode("utf-8", "replace")
    return p.returncode, p.stdout.decode("utf-8", "replace")


def must(cmd, **kw):
    rc, out = run(cmd, **kw)
    if rc != 0:
        sys.exit(f"fuzz-kernel: command failed ({rc}): {' '.join(cmd)}\n{out[-4000:]}")
    return out


def tactile_exe(name, source, work, deps):
    """Compile the Tactile program `source` into an executable through the C target.

    `deps` are the repository crates the program uses. The C target runs with --no-verify: the
    drivers only execute kernel code, they prove nothing."""
    d = os.path.join(work, name)
    os.makedirs(d, exist_ok=True)
    shutil.copyfile(source, os.path.join(d, "main.tl"))
    with open(os.path.join(d, "tl.toml"), "w") as f:
        f.write(f'[package]\nname = "{name}"\nversion = "0.1.0"\nkind = "bin"\nentry = "main.tl"\n\n[dependencies]\n')
        for c in deps:
            f.write(f'{c} = {{ path = "{os.path.join(REPO, c)}" }}\n')
    c_file, exe = os.path.join(d, name + ".c"), os.path.join(d, name)
    # tlc needs an unlimited stack.
    out = must(["bash", "-c", 'ulimit -s unlimited; exec "$0" "$@"', tlc(), "--no-verify", "--target", "c",
                os.path.join(d, "tl.toml"), "-o", c_file], timeout=900)
    if "verdict=unverified" not in out:
        sys.exit(f"fuzz-kernel: tlc did not emit C for {name}:\n{out[-4000:]}")
    must(["clang", "-std=c99", "-O2", "-w", RT_C, c_file, "-o", exe], timeout=900)
    return exe


def lean_exe(name, source, work):
    """Compile a self-contained Lean program (the reference oracle) into an executable."""
    d = os.path.join(work, name)
    os.makedirs(d, exist_ok=True)
    c_file, exe = os.path.join(d, name + ".c"), os.path.join(d, name)
    must(["lean", "-c", c_file, source], timeout=900)
    must(["leanc", "-O2", c_file, "-o", exe], timeout=900)
    return exe


def unlimited(cmd):
    """Wrap cmd so it runs with an unlimited stack (tlc and deep kernel terms need it)."""
    return ["bash", "-c", 'ulimit -s unlimited; exec "$0" "$@"'] + cmd
