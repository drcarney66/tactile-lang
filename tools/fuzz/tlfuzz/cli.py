"""Command line of the fuzzer: campaigns over seed ranges, run in parallel."""
from __future__ import annotations

import argparse
import multiprocessing
import os
import pickle
import random
import sys
import time
import traceback

from .build import Toolchain, unlimit_stack
from .gen import Gen
from . import arrays
from . import oracles
from . import verdict
from . import lines

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))

_CTX: dict = {}


def _init(ctx):
    _CTX.update(ctx)
    unlimit_stack()


def _workdir() -> str:
    d = os.path.join(_CTX["out"], "w%d" % os.getpid())
    os.makedirs(d, exist_ok=True)
    return d


def _exec_one(seed: int):
    level, avoid = _CTX["level"], _CTX["avoid"]
    tc = Toolchain(_CTX["tlc"], _CTX["root"])
    try:
        g = Gen(seed, level, avoid)
        prog = g.program(n_tests=_CTX.get("n_tests", 6))
        stats, fails = oracles.exec_check(prog, tc, _workdir(), _CTX["backends"],
                                          header=f"seed={seed} level={level}")
    except RecursionError:
        return {"error:recursion": 1}, []
    except Exception:
        return {"error:harness": 1, "harness:trace": [traceback.format_exc()]}, []
    for f in fails:
        f.seed, f.level = seed, level
    return stats, fails


def _arrays_one(seed: int):
    tc = Toolchain(_CTX["tlc"], _CTX["root"])
    try:
        prog = arrays.Gen(seed).program()
        stats, fails = oracles.exec_check(prog, tc, _workdir(), _CTX["backends"], header=f"arrays seed={seed}")
    except Exception:
        return {"error:harness": 1, "harness:trace": [traceback.format_exc()]}, []
    for f in fails:
        f.seed, f.level = seed, "arrays"
    return stats, fails


def _lines_one(seed: int):
    level, avoid = _CTX["level"], _CTX["avoid"]
    tc = Toolchain(_CTX["tlc"], _CTX["root"])
    try:
        prog = Gen(seed, level, avoid).program(n_tests=_CTX.get("n_tests", 4))
        stats, fails = lines.check_program(prog, tc, _workdir(), _CTX["backend"], _CTX["n_mutants"],
                                           random.Random(seed), f"seed={seed} level={level}",
                                           _CTX["deletions"])
    except RecursionError:
        return {"error:recursion": 1}, []
    except Exception:
        return {"error:harness": 1, "harness:trace": [traceback.format_exc()]}, []
    for f in fails:
        f.seed, f.level = seed, level
    return stats, fails


def _verdict_one(seed: int):
    tc = Toolchain(_CTX["tlc"], _CTX["root"])
    try:
        stats, fails = verdict.check_seed(seed, tc, _workdir(), _CTX["n_mutants"], _CTX["shapes"])
    except RecursionError:
        return {"error:recursion": 1}, []
    except Exception:
        return {"error:harness": 1, "harness:trace": [traceback.format_exc()]}, []
    return stats, fails


def merge(total: dict, stats: dict):
    for k, v in stats.items():
        if isinstance(v, list):
            total.setdefault(k, []).extend(v[:50] if len(total.get(k, [])) < 2000 else [])
        else:
            total[k] = total.get(k, 0) + v


def campaign(worker, seeds, ctx, jobs: int, budget: float | None = None, progress: bool = True):
    """Runs `worker(seed)` over `seeds`; stops early when `budget` seconds are spent."""
    total: dict = {}
    failures: list = []
    done = 0
    t0 = time.time()
    last = t0
    with multiprocessing.Pool(jobs, initializer=_init, initargs=(ctx,)) as pool:
        for stats, fails in pool.imap_unordered(worker, seeds, chunksize=1):
            done += 1
            merge(total, stats)
            failures.extend(fails)
            now = time.time()
            if progress and now - last > 30:
                last = now
                print(f"  ... {done} seeds, {len(failures)} failures, {now - t0:.0f}s", file=sys.stderr, flush=True)
            if budget is not None and now - t0 > budget:
                pool.terminate()
                break
    total["seeds"] = done
    total["seconds"] = round(time.time() - t0, 1)
    return total, failures


def summarize(total: dict, failures: list, show: int = 3) -> str:
    lines = []
    for k in sorted(total):
        v = total[k]
        if isinstance(v, list):
            continue
        lines.append(f"  {k}: {v}")
    for k in sorted(total):
        v = total[k]
        if not isinstance(v, list):
            continue
        if k.endswith("trace"):
            for t in v[:3]:
                lines.append(t)
            continue
        counts: dict = {}
        from .build import normalize
        for m in v:
            counts[normalize(m)] = counts.get(normalize(m), 0) + 1
        lines.append(f"  {k}:")
        for m, c in sorted(counts.items(), key=lambda x: -x[1])[:15]:
            lines.append(f"    {c:6d}  {m}")
    groups: dict = {}
    for f in failures:
        groups.setdefault(f.signature(), []).append(f)
    lines.append(f"failures: {len(failures)} in {len(groups)} groups")
    for sig, fs in sorted(groups.items(), key=lambda x: -len(x[1])):
        ex = min(fs, key=lambda f: len(f.source))
        lines.append(f"  [{len(fs)}] {sig}")
        seeds = sorted(f.seed for f in fs if f.seed is not None)[:show * 3]
        lines.append(f"      seeds {seeds}; smallest seed={ex.seed} ({len(ex.source)} bytes): {ex.message[:300]}")
    return "\n".join(lines)


def save_failures(failures: list, path: str):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "wb") as f:
        pickle.dump(failures, f)


def _shrink_one(item):
    i, f = item
    tc = Toolchain(_CTX["tlc"], _CTX["root"])
    try:
        return i, oracles.shrink_failure(f, tc, _workdir())
    except Exception:
        return i, f


def shrink_all(failures: list, ctx, jobs: int, per_group: int = 4) -> list:
    """Shrinks up to `per_group` of the smallest failures of each group, in parallel."""
    groups: dict = {}
    for f in failures:
        groups.setdefault((f.signature(), oracles.shape(f.expected, f.got)), []).append(f)
    work = []
    for fs in groups.values():
        work += sorted(fs, key=lambda f: len(f.source))[:per_group]
    with multiprocessing.Pool(jobs, initializer=_init, initargs=(ctx,)) as pool:
        out = dict(pool.map(_shrink_one, list(enumerate(work)), chunksize=1))
    return [out[i] for i in sorted(out)]


def strip_boilerplate(source: str) -> str:
    return "\n".join(l for l in source.splitlines() if l.strip() and not l.startswith("use lang::int")
                     and not l.startswith("//"))


def parse_seeds(s: str):
    if ":" in s:
        a, b = s.split(":")
        return range(int(a), int(b))
    return [int(x) for x in s.split(",")]


def common(p: argparse.ArgumentParser):
    p.add_argument("--tlc", default=os.path.join(ROOT, "build/native/tlc"))
    p.add_argument("--root", default=ROOT, help="checkout whose lang/, std/, base and pins tlc uses")
    p.add_argument("--jobs", type=int, default=8, help="parallel workers (the machine may be shared)")
    p.add_argument("--out", default=os.path.join(ROOT, "build/fuzz-e2e"))
    p.add_argument("--level", type=int, default=1)
    p.add_argument("--seeds", default="0:100")
    p.add_argument("--avoid", default="", help="comma-separated constructs with known defects")
    p.add_argument("--budget", type=float, default=None, help="seconds")
    p.add_argument("--save", default=None, help="pickle the failures here")


def context(a) -> dict:
    return {"tlc": os.path.abspath(a.tlc), "root": os.path.abspath(a.root), "out": os.path.abspath(a.out),
            "level": a.level, "avoid": frozenset(x for x in a.avoid.split(",") if x)}


def main(argv=None):
    ap = argparse.ArgumentParser(prog="tlfuzz")
    sub = ap.add_subparsers(dest="cmd", required=True)
    ex = sub.add_parser("exec", help="execution oracle: x86_64 and C binaries against the reference")
    common(ex)
    ex.add_argument("--backends", default="x86,c")
    ex.add_argument("--n-tests", type=int, default=6)
    ar = sub.add_parser("arrays", help="execution oracle on array-and-loop programs (value semantics)")
    common(ar)
    ar.add_argument("--backends", default="x86,c")
    ar.add_argument("--print", action="store_true", help="print the program of the first seed and stop")
    em = sub.add_parser("emit", help="print the program of one seed")
    common(em)
    vd = sub.add_parser("verdict", help="verdict oracle: pass means no input breaks a contract")
    common(vd)
    vd.add_argument("--n-mutants", type=int, default=12)
    vd.add_argument("--shapes", default="",
                    help="comma-separated: expr, loop, call, data, mut (default: the first four, in the usual mix)")
    ln = sub.add_parser("lines", help="line oracle: deleting or changing a line changes the binary as it should")
    common(ln)
    ln.add_argument("--backend", default="x86", choices=["x86", "c"])
    ln.add_argument("--n-tests", type=int, default=4)
    ln.add_argument("--n-mutants", type=int, default=40)
    ln.add_argument("--no-deletions", action="store_true")
    sh = sub.add_parser("shrink", help="shrink saved failures and print the minimal programs")
    common(sh)
    sh.add_argument("--load", required=True)
    sh.add_argument("--per-group", type=int, default=6)
    sh.add_argument("--dir", default=None, help="write each minimal program here")
    a = ap.parse_args(argv)
    unlimit_stack()
    if a.cmd == "exec":
        ctx = context(a)
        ctx["backends"] = tuple(a.backends.split(","))
        ctx["n_tests"] = a.n_tests
        total, fails = campaign(_exec_one, parse_seeds(a.seeds), ctx, a.jobs, a.budget)
        print(summarize(total, fails))
        if a.save:
            save_failures(fails, a.save)
        return 1 if fails else 0
    if a.cmd == "arrays":
        ctx = context(a)
        ctx["backends"] = tuple(a.backends.split(","))
        if a.print:
            seed = list(parse_seeds(a.seeds))[0]
            source, _, outcome = oracles.prepare(arrays.Gen(seed).program(), f"arrays seed={seed}")
            print(source)
            print(f"// reference: {outcome}")
            return 0
        total, fails = campaign(_arrays_one, parse_seeds(a.seeds), ctx, a.jobs, a.budget)
        print(summarize(total, fails))
        if a.save:
            save_failures(fails, a.save)
        broken = total.get("error:harness", 0) or any(total.get(f"{b}:refused", 0) for b in ctx["backends"])
        return 1 if fails or broken else 0
    if a.cmd == "lines":
        ctx = context(a)
        ctx.update(backend=a.backend, n_tests=a.n_tests, n_mutants=a.n_mutants, deletions=not a.no_deletions)
        total, fails = campaign(_lines_one, parse_seeds(a.seeds), ctx, a.jobs, a.budget)
        print(summarize(total, fails))
        if a.save:
            save_failures(fails, a.save)
        return 1 if fails else 0
    if a.cmd == "verdict":
        ctx = context(a)
        ctx["n_mutants"] = a.n_mutants
        ctx["shapes"] = tuple(x for x in a.shapes.split(",") if x) or None
        total, fails = campaign(_verdict_one, parse_seeds(a.seeds), ctx, a.jobs, a.budget)
        print(summarize(total, fails))
        if a.save:
            save_failures(fails, a.save)
        return 1 if fails else 0
    if a.cmd == "shrink":
        with open(a.load, "rb") as f:
            fails = pickle.load(f)
        small = shrink_all(fails, context(a), a.jobs, a.per_group)
        small.sort(key=lambda f: len(f.source))
        for i, f in enumerate(small):
            body = strip_boilerplate(f.source)
            print(f"---- [{i}] {f.backend} seed={f.seed} level={f.level} {f.message[:120]} ({len(body)} bytes)")
            print(body)
            if a.dir:
                os.makedirs(a.dir, exist_ok=True)
                with open(os.path.join(a.dir, f"{f.backend}_{f.level}_{f.seed}.tl"), "w") as out:
                    out.write(f.source)
        return 0
    if a.cmd == "emit":
        ctx = context(a)
        g = Gen(int(a.seeds.split(":")[0]), a.level, ctx["avoid"])
        source, _, outcome = oracles.prepare(g.program(), f"seed={a.seeds} level={a.level}")
        print(source)
        print(f"// reference: {outcome}")
        return 0
    return 2
