"""Fuzz the proof kernels. Exits 0 only when every finding is one of the documented differences.

  python3 tools/fuzz-kernel/run.py [--long] [--seed N] [--jobs N] [--only bignat,level,kernels]
                                   [--work DIR]

Without --long the run is small and deterministic: it is what tools/check-linux.sh runs. Tools are
found through TLC, TL_REPLAY_BIN and TL_NANODA (see common.py). Needs lean, leanc and clang.
"""

import argparse
import os
import shutil
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import bignat  # noqa: E402
import common  # noqa: E402
import kernel  # noqa: E402
import level  # noqa: E402

# Class keys explained in FINDINGS.md. Any other finding fails the run.
DOCUMENTED = ("LEVEL-MISSED lean", "LEAN-INCOMPLETE ", "NANODA-LENIENT ", "NANODA-STRICT ")

SIZES = {
    "quick": {"bignat": (2, 20000),
              "level": {"rounds": 20, "per_round": 200, "exhaustive": 4},
              "kernels": {"programs": 2, "count": 20, "mutants_per_seed": 6, "level_cases": 100},
              "min_accepted": 25},
    "long": {"bignat": (50, 100000),
             "level": {"rounds": 200, "per_round": 1000, "exhaustive": 5, "sample": 200000},
             "kernels": {"programs": 16, "count": 40, "mutants_per_seed": 16, "level_cases": 2000},
             "min_accepted": 400},
}


def report(found, log):
    """Prints every finding class; returns the keys that are not documented."""
    bad = []
    for key, (count, examples) in sorted(found.items()):
        known = key.startswith(DOCUMENTED)
        log(f"{'documented' if known else 'FINDING'} {key}: {count} case(s)")
        if not known:
            bad.append(key)
            for ex in examples:
                log(f"    {ex}")
    return bad


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--long", action="store_true")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--jobs", type=int, default=common.DEFAULT_JOBS)
    ap.add_argument("--only", default="bignat,level,kernels")
    ap.add_argument("--work", default=os.path.join(common.REPO, "build", "fuzz-kernel"))
    args = ap.parse_args()
    parts = args.only.split(",")
    if not parts or any(p not in ("bignat", "level", "kernels") for p in parts):
        ap.error(f"--only takes bignat, level and kernels, not {args.only!r}")
    size = SIZES["long" if args.long else "quick"]
    work = os.path.abspath(args.work)
    shutil.rmtree(work, ignore_errors=True)
    os.makedirs(work)

    def log(line):
        print(line, flush=True)

    failed = []
    if "bignat" in parts:
        rounds, per_round = size["bignat"]
        findings, cases = bignat.fuzz(os.path.join(work, "bignat"), args.seed, rounds, per_round, log=log)
        for f in findings:
            log(f"FINDING {f}")
        if findings or cases != rounds * per_round:
            failed.append("bignat")
    if "level" in parts:
        found, cases = level.fuzz(os.path.join(work, "level"), args.seed, jobs=args.jobs, log=log,
                                  **size["level"])
        if report(found, log) or cases < size["level"]["rounds"] * size["level"]["per_round"]:
            failed.append("level")
    if "kernels" in parts:
        found, stats = kernel.fuzz(os.path.join(work, "kernels"), args.seed, jobs=args.jobs, log=log,
                                   **size["kernels"])
        bad = report(found, log)
        # A run that accepted or mutated next to nothing checked nothing.
        if stats["accepted"] < size["min_accepted"] or stats["mutants"] < size["min_accepted"]:
            log(f"FINDING kernels: only {stats} seeds and mutants; the generator is broken")
            bad.append("starved")
        if bad:
            failed.append("kernels")
    log(f"fuzz-kernel: {'FAIL: ' + ', '.join(failed) if failed else 'PASS'} ({','.join(parts)})")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
