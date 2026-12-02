#!/usr/bin/env python3
"""Transcribe pinned LVfa inputs, and propose bit masks later rechecked by Lean."""
# SPDX-License-Identifier: MIT
import argparse
import hashlib
import json
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("input", type=Path, help="path to the pinned bpz_seed.json")
p.add_argument("output", type=Path, help="path to GeoSeedData.lean")
args = p.parse_args()
raw = args.input.read_bytes()
expected = "fc10630c2b33803fbac4987fb3d195cfa0c7af308e1cc46a66a0f39e74fdc5e8"
if hashlib.sha256(raw).hexdigest() != expected:
    p.error("seed input does not match the pinned publication")
seed = json.loads(raw)
abc = "BNADOHVZ"


def digits(w):
    return tuple((w // 7**i) % 7 for i in range(5))


def close(d, e):
    return (d - e) % 7 in (0, 1, 6)


def near(x, y):
    return all(close(d, e) for d, e in zip(digits(x), digits(y)))


def row_lists():
    h, v = seed["PH"], seed["PV"]
    o = [a for a, _ in seed["private_pairs"]]
    a = [x for x in seed["X"] if any(near(x, y) for y in v)]
    d = [x for x in seed["X"] if any(near(x, y) for y in h)]
    n = [x for x in seed["X"] if x not in a and x not in d]
    b = [x for x in seed["I0"] if x not in o]
    z = [x for x in n if x not in (4092, 15643)] + [6494, 15685]
    return dict(zip(abc, [b, n, a, d, o, h, v, z]))


def line(s=""):
    lines.append(s)


def lean_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


rows = row_lists()
lines = []
line("/-")
line("Seed input copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam.")
line("SPDX-License-Identifier: Apache-2.0. Original 367-word code: Polak and Schrijver.")
line("LVfa transcribed and sorted the published data. This file renders the integers")
line("as Lean lists, computes candidate label lists, and supplies checkable mask tables.")
line("Only the literal data are inputs. GeoSeed proves the derived lists and tables.")
line("Source: LVfa/c7-shannon-capacity@49bbfc1cb79f2ab570b1b6644fefd1facd610851")
line("data/bpz_seed.json SHA-256 " + hashlib.sha256(raw).hexdigest())
line("-/")
line("import Std")
line("namespace C7Geo")
line("inductive Label | B | N | A | D | O | H | V | Z deriving DecidableEq, BEq, Repr, Inhabited")
for key, name in [("I0", "sourceI"), ("X", "sourceX"), ("PH","sourceH"), ("PV","sourceV")]:
    line(f"def {name} : List Nat := {lean_list(seed[key])}")
line("def sourcePairs : List (Nat × Nat) := [" + ", ".join(f"({a}, {b})" for a,b in seed["private_pairs"]) + "]")
line("def row : Label → List Nat")
for label in abc:
    line(f"  | .{label} => {lean_list(rows[label])}")
line("def colTable : Label → List (List Nat)")
for label in abc:
    table = []
    for i in range(5):
        col = []
        for d in range(7):
            col.append(sum(1 << j for j, y in enumerate(rows[label]) if close(digits(y)[i], d)))
        table.append(lean_list(col))
    line(f"  | .{label} => [" + ",\n             ".join(table) + "]")
line("end C7Geo")
args.output.write_text("\n".join(lines) + "\n")
