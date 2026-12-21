"""Regenerates the large-elimination fixtures in tcb/replay/fixtures (see FINDINGS.md, K3).

  python3 tools/fuzz-kernel/elim_prop_false.py [--work DIR]

`Two : Sort u` is a proposition at u = 0 and has two constructors, so its recursor may only
eliminate into Prop. A kernel that allows large elimination whenever the result level is not
always zero (instead of never zero) accepts the refused stream: `Two.a` and `Two.b` are equal by
proof irrelevance and the recursor tells them apart, which proves `boom : False`. The accept
fixture holds honest `Sort u` types, which such a kernel refuses.
"""

import argparse
import hashlib
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import common  # noqa: E402
import kernel  # noqa: E402
import ndjson  # noqa: E402
import rec_rule_false  # noqa: E402

HEADER = """import FuzzExport
set_option genInjectivity false
set_option genSizeOfSpec false
set_option autoImplicit false
set_option linter.all false
set_option bootstrap.inductiveCheckResultingUniverse false
"""

# Lean only gives `Two` a large recursor in `Sort (u+1)`; main() then lowers the header to `Sort u`.
FORGE = """
inductive Two.{u} : Sort (u+1) where
  | a : Two
  | b : Two
noncomputable def pick (x : Two.{0}) : Bool := Two.rec (motive := fun _ => Bool) true false x
theorem boom : True := True.intro
"""

HONEST = """
inductive Two.{u} : Sort u where
  | a : Two
  | b : Two
inductive Solo.{u} : Sort u where
  | mk : Solo
theorem same : (Two.a : Two.{0}) = Two.b := rfl
noncomputable def pick (x : Solo.{0}) : Bool := Solo.rec (motive := fun _ => Bool) true x
"""

ZERO = ('zero',)
TYPE = ('succ', ZERO)


def const(dotted, *levels):
    return ('const', ndjson.name_of(dotted), levels)


def forge(decls):
    """Lowers `Two` to `Sort u` and turns `boom` into a proof of False."""
    app = rec_rule_false.app
    two, a, b = const("Two", ZERO), const("Two.a", ZERO), const("Two.b", ZERO)
    pick, boolean = const("pick"), const("Bool")
    # `Two.a = Two.a` is accepted as `Two.a = Two.b` by proof irrelevance.
    cong = app(const("congrArg", ZERO, TYPE), two, boolean, a, b, pick, app(const("rfl", ZERO), two, a))
    false_is_true = app(const("Eq.symm", TYPE), boolean, app(pick, a), app(pick, b), cong)
    hits = 0
    for d in decls:
        if d["tag"] == "inductive" and ndjson.dotted(d["types"][0]["name"]) == "Two":
            d["types"][0]["type"] = ('sort', ('param', ndjson.name_of("u")))
            hits += 1
        elif d["tag"] == "thm" and ndjson.dotted(d["name"]) == "boom":
            d["type"] = const("False")
            d["value"] = app(const("Bool.false_ne_true"), false_is_true)
            hits += 1
    assert hits == 2, hits
    return decls


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--work", default=os.path.join(common.REPO, "build", "fuzz-kernel", "elim-prop"))
    args = ap.parse_args()
    work = os.path.abspath(args.work)
    os.makedirs(work, exist_ok=True)
    exporter, _ = kernel.build_exporter(work)
    streams = {
        "elim_sometimes_prop_false": forge(rec_rule_false.export(
            work, exporter, "forge", HEADER + FORGE,
            ["Two", "pick", "rfl", "congrArg", "Eq.symm", "Bool.false_ne_true", "boom"])),
        "accept_elim_sometimes_prop": rec_rule_false.export(
            work, exporter, "honest", HEADER + HONEST, ["Two", "Solo", "same", "pick"]),
    }
    for name, decls in streams.items():
        text = ndjson.unit_text(decls)
        with open(os.path.join(rec_rule_false.FIXTURES, name + ".ndjson"), "w", encoding="utf-8") as f:
            f.write(text)
        print(name, "lines", len(text.splitlines()), "sha256", hashlib.sha256(text.encode()).hexdigest())


if __name__ == "__main__":
    main()
