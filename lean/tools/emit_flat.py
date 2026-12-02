#!/usr/bin/env python3
"""Transcribe pinned CC BY 4.0 C7 side arrays; all proposed masks and counts are checked in Lean."""
from pathlib import Path
import argparse, gzip, hashlib, json

ALPH = "BNADOHVZ"
EDGES = ("BO", "BH", "BV", "NA", "ND", "NO", "NH", "NV", "AD", "AH", "DV", "ZA", "ZD", "ZH")
HIST = [(0, 320, 39, 0), (0, 206, 0, 116), (0, 4, 0, 15), (0, 0, 0, 26),
        (0, 2, 6, 0), (0, 2, 6, 0), (0, 2, 6, 0), (0, 206, 2, 114)]
PART = 96

def member(a, b):
    return a+b in EDGES or b+a in EDGES

def column_table(name, values):
    lines = [f"def {name} (a : Letter) : Nat :=", "  match a.val with"]
    lines.extend(f"  | {i} => {v:#x}" for i, v in enumerate(values[:-1]))
    lines.append(f"  | _ => {values[-1]:#x}")
    return "\n".join(lines)

def weight(w):
    # Treat this result only as a candidate for exact kernel reduction in Lean.
    h = (0, 1, 0, 0)
    for a in w:
        b, e, o, f = HIST[ALPH.index(a)]
        B, E, O, F = h
        h = (b * sum(h) + (e+o+f)*B, e*E+o*O, e*O+o*E, f*(E+O+F) + (e+o)*F)
    return h

def lit_hist(h):
    return "⟨" + ",".join(map(str, h)) + "⟩"

def emit(out, k, words):
    lines = [
        "/- CC BY 4.0 data from Emirhan Inan, adapted by LVfa. The Python transcription",
        "   changes representation only; supplied separation tables and counts are rechecked. -/",
        "import SideCore", "namespace C7Sides", f"namespace F{k}",
        "set_option maxRecDepth 100000", "set_option maxHeartbeats 20000000",
    ]
    for c in range(k):
        occ = [sum(1 << i for i,w in enumerate(words) if w[c] == a) for a in ALPH]
        miss = [sum(v for b,v in zip(ALPH,occ) if not member(a,b)) for a in ALPH]
        lines.extend([column_table(f"hit{c}", occ), column_table(f"miss{c}", miss),
                      f"def c{c} : Column := ⟨hit{c},miss{c}⟩"])
    names = ",".join(f"c{i}" for i in range(k))
    lines.extend([
        f"def cols : List Column := [{names}]", f"def u : Nat := {((1<<len(words))-1):#x}",
        "theorem good : ∀ c ∈ cols, c.Good := by",
        "  have h : cols.all (fun c => decide c.Good) = true := by decide +kernel",
        "  intro c hc", "  exact of_decide_eq_true (List.all_eq_true.mp h c hc)",
    ])
    nodes = []
    for lo in range(0, len(words), PART):
        subset = words[lo:lo+PART]
        name = f"b{len(nodes)}"
        raw = [sum(ALPH.index(a) << (3*j) for j,a in enumerate(w)) for w in subset]
        assert all(len(w) == k for w in subset)
        hh = tuple(map(sum, zip(*map(weight, subset))))
        lines.extend([
            f"def {name} : Book := .leaf [" + ",".join(map(str, raw)) + "]",
            f"theorem {name}_rows : {name}.checked cols u {lo} = true := by decide +kernel",
            f"theorem {name}_hist : {name}.count {k} = {lit_hist(hh)} := by decide +kernel",
        ])
        nodes.append((name, lo, hh))
    level = 0
    while len(nodes) > 1:
        next_nodes = []
        for i in range(0, len(nodes), 2):
            a, lo, h = nodes[i]
            if i+1 == len(nodes):
                next_nodes.append(nodes[i])
                continue
            b, _, h2 = nodes[i+1]
            name = f"g{level}_{i//2}"
            hh = tuple(x+y for x,y in zip(h, h2))
            lines.extend([
                f"def {name} : Book := .merge {a} {b}",
                f"theorem {name}_rows : {name}.checked cols u {lo} = true :=",
                f"  Bool.and_eq_true_iff.mpr ⟨{a}_rows, {b}_rows⟩",
                f"theorem {name}_hist : {name}.count {k} = {lit_hist(hh)} := by",
                f"  change ({a}.count {k}).add ({b}.count {k}) = _",
                f"  rw [{a}_hist, {b}_hist]", "  rfl",
            ])
            next_nodes.append((name, lo, hh))
        nodes, level = next_nodes, level+1
    root, _, _ = nodes[0]
    lines.extend([
        f"abbrev rows := {root}",
        f"theorem size_eq : rows.size = {len(words)} := by decide +kernel",
        f"theorem separated (i j : Fin rows.size) (hne : i ≠ j) :",
        f"    WordSep {k} (rows.wordAt i) (rows.wordAt j) := book_separated good {root}_rows i j hne",
        f"theorem counts : (rows.count {k}).total = sideJ {k} ∧ (rows.count {k}).avoid = sideQ {k} := by",
        f"  rw [{root}_hist]", "  decide +kernel", f"end F{k}", "end C7Sides",
    ])
    (out / f"Side{k}.lean").write_text("\n".join(lines)+"\n", encoding="utf-8")

def main():
    p=argparse.ArgumentParser()
    p.add_argument("side_codes", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--width", type=int, choices=range(3,10))
    args=p.parse_args()
    raw=args.side_codes.read_bytes()
    arrays=json.loads(gzip.decompress(raw))
    for k in ([args.width] if args.width else range(3,10)):
        emit(args.output, k, arrays[str(k)])
    print(hashlib.sha256(raw).hexdigest(), args.side_codes.name)
if __name__ == "__main__":
    main()

