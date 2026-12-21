"""Run the three proof kernels on the same declarations.

Each case is a unit on top of the pinned base: tlc's internal kernel and Lean (tl_replay) get the
unit, nanoda gets the merged closed stream. A verdict is 'A' (accepted), 'R' (refused) or
'C' (crashed, hung or unreadable output).
"""

import json
import os
from concurrent.futures import ThreadPoolExecutor

import common
import ndjson

KERNELS = ("tlc", "lean", "nanoda")


class Checkers:
    def __init__(self, work, jobs=None, timeout=120):
        self.work = work
        self.timeout = timeout
        self.jobs = jobs or common.DEFAULT_JOBS
        self.tlc, self.replay, self.nanoda = common.tlc(), common.tl_replay(), common.nanoda()
        self.base = ndjson.Base(common.BASE)
        os.makedirs(work, exist_ok=True)
        self.n = 0

    def _tlc(self, unit):
        rc, out = common.run(common.unlimited([self.tlc, "--replay", "--base", common.BASE, unit,
                                               "--kernel", "internal"]), timeout=self.timeout)
        line = next((ln for ln in out.splitlines() if ln.startswith("KERNEL_CHECK ")), "")
        if rc == 0 and " verdict=accept" in line:
            return "A", ""
        if 0 < rc < 124 and "verdict=reject" in out:
            why = out.split("verdict=reject", 1)[1].strip().splitlines()[0]
            return "R", why.replace("detail=", "")
        return "C", f"rc={rc} {out[-300:]}"

    def _lean(self, unit):
        rc, out = common.run(common.unlimited([self.replay, "--base", common.BASE, unit]), timeout=self.timeout)
        lines = out.splitlines()
        if rc == 0 and any("tcb-replay: accepted" in ln for ln in lines) and "PANIC" not in out:
            return "A", ""
        if rc == 1 and "REFUSED" in out:
            return "R", out.split("REFUSED", 1)[1].strip(" :").splitlines()[0]
        return "C", f"rc={rc} {out[-300:]}"

    def _nanoda(self, merged, cfg):
        with open(cfg, "w") as f:
            json.dump({"export_file_path": merged, "permitted_axioms": ["propext", "Quot.sound"],
                       "unpermitted_axiom_hard_error": True, "unfold_dist": 0, "nat_extension": True,
                       "string_extension": True, "num_threads": 1, "print_success_message": True}, f)
        rc, out = common.run(common.unlimited([self.nanoda, cfg]), timeout=self.timeout)
        if rc == 0 and "with no typechecker errors" in out:
            return "A", ""
        if rc == 101 and "panicked" in out:
            at = out.split("panicked at ", 1)[-1].splitlines()
            return "R", " ".join(at[:2])[:200]
        if rc == 1 and out.startswith("Error: "):
            return "R", " ".join(out.split()[1:])[:200]
        return "C", f"rc={rc} {out[-300:]}"

    def check_texts(self, unit_text, merged_text, tag):
        unit = os.path.join(self.work, f"{tag}.ndjson")
        merged = os.path.join(self.work, f"{tag}.merged.ndjson")
        with open(unit, "w", encoding="utf-8") as f:
            f.write(unit_text)
        with open(merged, "w", encoding="utf-8") as f:
            f.write(merged_text)
        res = {"tlc": self._tlc(unit), "lean": self._lean(unit),
               "nanoda": self._nanoda(merged, merged + ".json")}
        return res

    def check(self, decls, tag):
        return self.check_texts(ndjson.unit_text(decls), self.base.merged(decls), tag)

    def check_many(self, cases):
        """cases: a list of decl lists. Returns one result dict per case, in order."""
        texts = [(ndjson.unit_text(d), self.base.merged(d)) for d in cases]
        first = self.n
        self.n += len(texts)

        def one(k):
            unit, merged = texts[k]
            tag = f"c{first + k}"
            res = self.check_texts(unit, merged, tag)
            if len({v for v, _ in res.values()}) == 1 and "C" not in {v for v, _ in res.values()}:
                for suffix in (".ndjson", ".merged.ndjson", ".merged.ndjson.json"):
                    os.remove(os.path.join(self.work, tag + suffix))
            return res

        with ThreadPoolExecutor(self.jobs) as pool:
            return list(pool.map(one, range(len(texts))))


def verdicts(res):
    return "".join(res[k][0] for k in KERNELS)


def agree(res):
    v = verdicts(res)
    return v in ("AAA", "RRR")


def describe(res):
    return ", ".join(f"{k}={res[k][0]}" + (f" ({res[k][1][:160]})" if res[k][1] else "") for k in KERNELS)
