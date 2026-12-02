#!/usr/bin/env python3
"""Emit ordinary-view proofs for exactly the flat-side calls in the released DAG.

Usage: python3 generate_views.py rectangles.json.gz OUTPUT_DIRECTORY
The emitted files are elaborated and checked by Lean. The generator supplies
tree syntax and proof terms; it cannot introduce a numerical side premise.
"""
# SPDX-License-Identifier: MIT
import gzip
import json
import sys
from pathlib import Path

data, out = Path(sys.argv[1]), Path(sys.argv[2])
with gzip.open(data, "rt") as source:
    nodes = json.load(source)["nodes"]
used = sorted({row[1] for row in nodes if row[0] == "h" and "flat" in row[4:]})
width, trees, proofs = {}, {}, {}

def tree(i):
    if i in width:
        return
    op, *args = nodes[i]
    if op == "b":
        width[i], trees[i], proofs[i] = 5, ".leaf", "view_seed"
    elif op == "f":
        a, = args
        tree(a)
        width[i], trees[i], proofs[i] = width[a], f".flip tree{a}", f"view_flip (v{a} ten)"
    elif op == "p":
        a,b = args
        tree(a)
        tree(b)
        width[i] = width[a]+width[b]
        trees[i] = f".prod tree{a} tree{b}"
        proofs[i] = f"view_product (v{a} ten) (v{b} ten)"
    else:
        raise ValueError(f"side operand {i} is not an ordinary tree")

for i in used:
    tree(i)
ks = sorted({width[i]//5 for i in used if width[i] != 10})
if sorted({width[i] for i in used}) != list(range(10,50,5)):
    raise ValueError("unexpected side dimensions")

head = ["/- Generated from the released rectangle program; kernel-checked. SPDX-License-Identifier: MIT -/",
        "import OrdinaryView", "import CardInputs", *[f"import Side{k}" for k in ks],
        "namespace C7Parity", "open C7Rec C7Sides", "set_option autoImplicit false",
        "set_option maxRecDepth 16000", "set_option maxHeartbeats 6000000", ""]
body = ["def flatWith (ten : Side 10) : (n : Nat) → Side n", "  | 10 => ten"]
for k in ks:
    body.append(f"  | {5*k} => mkSide {k} F{k}.rows (entries_pw {k} F{k}.rows F{k}.separated)")
body += ["  | _ => ⟨fun _ => False,fun _ _ h => h.elim⟩",
         "def inputsWith (ten : Side 10) : Inputs := ⟨C7Geo.seed,flatWith ten⟩", "",
         "def TenCorrect (ten : Side 10) : Prop := ∀ (t : Tree), t.blocks = 2 → ∀ f : Bool,",
         "  Count (part ten (physRowAt 10 t .n) f) (flatPartSize 2 f)", ""]
for k in ks:
    body += [f"theorem count{k} (ten : Side 10) (t : Tree) (h : t.blocks = {k}) (f : Bool) :",
             f"    Count (part (flatWith ten {5*k}) (physRowAt {5*k} t .n) f) (flatPartSize {k} f) := by",
             f"  exact bookPartCount_of_counts t {k} h F{k}.rows (entries_pw {k} F{k}.rows F{k}.separated) f F{k}.counts", ""]
for i in sorted(width):
    body += [f"def tree{i} : Tree := {trees[i]}",
             f"theorem v{i} (ten : Side 10) : View (nd{i} (inputsWith ten)) tree{i} :=",
             f"  {proofs[i]}", ""]
for i in used:
    k = width[i]//5
    ten_arg = " (ht : TenCorrect ten)" if k == 2 else ""
    proof = f"ht tree{i} rfl f" if k == 2 else f"count{k} ten tree{i} rfl f"
    body += [f"theorem operand{i} (ten : Side 10){ten_arg} (f : Bool) :",
             f"    Count (part ((inputsWith ten).flat {5*k}) ((nd{i} (inputsWith ten)).sets 1) f) (flatPartSize {k} f) := by",
             f"  rw [(v{i} ten).neutral]", f"  exact {proof}", ""]
body += ["end C7Parity", "#print axioms C7Parity.operand35", "#print axioms C7Parity.operand61"]
(out/"FlatInputs.lean").write_text("\n".join(head+body)+"\n")

body = ["/- Concrete private verification of the public flat-side program. SPDX-License-Identifier: MIT -/",
        "import FlatInputs", "import GeoTen", "namespace C7Parity", "open C7Rec",
        "set_option autoImplicit false", "set_option maxRecDepth 16000", "",
        "def concreteInputs : Inputs := inputsWith C7Geo.tenSide", "",
        "theorem tenCorrect : TenCorrect C7Geo.tenSide := fun t ht f => C7Geo.ten_count t ht f", ""]
for i in used:
    k = width[i]//5
    extra = " tenCorrect" if k == 2 else ""
    body += [f"theorem sideCount{i} (f : Bool) :",
             f"    Count (part (concreteInputs.flat {5*k}) ((nd{i} concreteInputs).sets 1) f) (flatPartSize {k} f) :=",
             f"  operand{i} C7Geo.tenSide{extra} f", ""]
body += ["end C7Parity", "#print axioms C7Parity.sideCount2", "#print axioms C7Parity.sideCount35"]
(out/"ConcreteParity.lean").write_text("\n".join(body)+"\n")
