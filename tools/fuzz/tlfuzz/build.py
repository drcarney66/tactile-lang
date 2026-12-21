"""Runs tlc, clang and the built programs."""
from __future__ import annotations

import os
import re
import resource
import subprocess
from dataclasses import dataclass

BASE_REL = "tcb/checker/base/init_closure.ndjson"
RT_REL = "std/os/rt/tl_rt_posix.c"


def unlimit_stack():
    """tlc needs an unlimited stack; children inherit it."""
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if soft != resource.RLIM_INFINITY:
        try:
            resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))
        except (ValueError, OSError):
            pass


@dataclass
class Result:
    status: str  # "ok" | "refused" | "crash" | "timeout"
    message: str = ""


@dataclass
class Verdict:
    verdict: str  # "pass" | "refuted" | "unproved" | "check_err" | "parse_err" | ... | "crash" | "timeout"
    detail: str = ""
    rc: int = 0


def normalize(msg: str) -> str:
    """A diagnostic with names and numbers replaced, to group refusals."""
    msg = re.sub(r"/\S+", "PATH", msg)
    msg = re.sub(r"`[^`]*`", "`X`", msg)
    msg = re.sub(r"\b\d+\b", "N", msg)
    return msg[:200]


def error_text(out: str, err: str) -> str:
    """One line saying why tlc refused a program."""
    text = err + "\n" + out
    for line in text.splitlines():
        if line.startswith("SAMPLE "):
            m = re.search(r"code=(\S+) msg=(.*)$", line)
            if m:
                return f"{m.group(1)}: {m.group(2)}"
    for line in text.splitlines():
        if line.startswith("error"):
            return line.strip()
    for line in text.splitlines():
        if "verdict=" in line:
            m = re.search(r"verdict=(\S+)(?: .*?detail=(.*?))?(?: kernels=|$)", line)
            if m:
                return f"verdict={m.group(1)} {m.group(2) or ''}".strip()
    for line in text.splitlines():
        if line.startswith("HIST "):
            return line[5:]
    return (text.strip().splitlines() or ["no output"])[0][:200]


class Toolchain:
    """One compiler: its binary and the checkout its libraries and pins come from."""

    def __init__(self, tlc: str, root: str, label: str = "tlc"):
        self.tlc = os.path.abspath(tlc)
        self.root = os.path.abspath(root)
        self.label = label

    def _run(self, args: list, timeout: float):
        try:
            p = subprocess.run(args, cwd=self.root, capture_output=True, timeout=timeout,
                               text=True, errors="replace")
        except subprocess.TimeoutExpired:
            return None, "", ""
        return p.returncode, p.stdout, p.stderr

    def _classify(self, rc, out, err) -> Result:
        if rc is None:
            return Result("timeout")
        if rc < 0:
            return Result("crash", f"signal {-rc}: {error_text(out, err)}")
        if rc >= 128:
            return Result("crash", f"rc {rc}: {error_text(out, err)}")
        if rc != 0:
            return Result("refused", error_text(out, err))
        return Result("ok")

    def compile_x86(self, src: str, exe: str, timeout: float = 20.0) -> Result:
        """The Core0 x86_64 back end, the path the proofs are about."""
        if os.path.exists(exe):
            os.unlink(exe)
        rc, out, err = self._run([self.tlc, "--no-verify", "--target", "x86_64-linux", src, "-o", exe], timeout)
        r = self._classify(rc, out, err)
        if r.status == "ok" and not os.path.exists(exe):
            return Result("crash", "rc 0 but no executable")
        return r

    def emit_c(self, src: str, workdir: str, timeout: float = 60.0) -> tuple:
        """The C back end, through a workspace of one crate that depends on `lang`."""
        os.makedirs(workdir, exist_ok=True)
        main = os.path.join(workdir, "main.tl")
        with open(src) as f:
            text = f.read()
        with open(main, "w") as f:
            f.write(text)
        toml = os.path.join(workdir, "tl.toml")
        with open(toml, "w") as f:
            f.write('[package]\nname = "w"\nversion = "0.1.0"\nkind = "bin"\nentry = "main.tl"\n\n'
                    f'[dependencies]\nlang = {{ path = "{self.root}/lang" }}\n')
        c_path = os.path.join(workdir, "out.c")
        if os.path.exists(c_path):
            os.unlink(c_path)
        rc, out, err = self._run([self.tlc, "--no-verify", "--target", "c", toml, "-o", c_path], timeout)
        r = self._classify(rc, out, err)
        if r.status == "ok" and not os.path.exists(c_path):
            r = Result("crash", "rc 0 but no C output")
        return r, c_path

    def compile_c(self, src: str, workdir: str, opt: str = "-O2", timeout: float = 120.0) -> tuple:
        r, c_path = self.emit_c(src, workdir)
        exe = os.path.join(workdir, "exe")
        if r.status != "ok":
            return r, exe
        if os.path.exists(exe):
            os.unlink(exe)
        rt = os.path.join(self.root, RT_REL)
        try:
            p = subprocess.run(["clang", "-std=c99", opt, "-w", rt, c_path, "-o", exe],
                               capture_output=True, timeout=timeout, text=True, errors="replace")
        except subprocess.TimeoutExpired:
            return Result("timeout", "clang"), exe
        if p.returncode != 0:
            lines = [l for l in p.stderr.splitlines() if "error" in l]
            return Result("crash", "clang: " + (lines[0] if lines else p.stderr[:200])), exe
        return Result("ok"), exe

    def prove(self, src: str, timeout: float = 30.0, extra: list | None = None) -> Verdict:
        args = [self.tlc, src, "--kernel", "internal", "--base", BASE_REL, "--no-ndjson"] + (extra or [])
        rc, out, err = self._run(args, timeout)
        if rc is None:
            return Verdict("timeout")
        if rc < 0 or rc >= 128:
            return Verdict("crash", error_text(out, err), rc)
        for line in out.splitlines():
            if " verdict=" in line:
                m = re.search(r" verdict=(\S+)", line)
                d = re.search(r" detail=(.*?)(?: kernels=| ndjson=| records=|$)", line)
                return Verdict(m.group(1), d.group(1) if d else "", rc)
        return Verdict("check_err", error_text(out, err), rc)


def run_exe(exe: str, timeout: float = 10.0) -> tuple:
    try:
        p = subprocess.run([exe], capture_output=True, timeout=timeout, cwd=os.path.dirname(exe) or ".")
    except subprocess.TimeoutExpired:
        return ("timeout",)
    except OSError as e:
        return ("oserror", str(e))
    if p.returncode < 0:
        return ("signal", -p.returncode)
    return ("exit", p.returncode)


TRAP_SIGNALS = (4, 5, 6, 8)  # SIGILL, SIGTRAP, SIGABRT, SIGFPE


def agrees(expected: tuple, got: tuple) -> bool:
    """Whether the binary's outcome is the reference's. A segfault is never a clean stop."""
    if expected[0] == "exit":
        return got == expected
    return got[0] == "signal" and got[1] in TRAP_SIGNALS
