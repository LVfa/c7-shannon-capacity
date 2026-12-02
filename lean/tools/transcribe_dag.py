#!/usr/bin/env python3
"""Transcribe the public JSON and supply untrusted witnesses checked by DAGCheck.lean.

The JSON order and indices are unchanged. All product, count, compatibility and mask
annotations are recomputed or checked by the Lean modules. No Lean theorem is generated.
"""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path

ALPH = "BNADOHV"
RELATED = {"".join(sorted(p)) for p in "BO BH BV NA ND NO NH NV AD AH DV".split()}
SWAP = {c: d for c, d in zip(ALPH, "BNDAOVH")}
# Reconciled with the physical input checker in the accompanying modules.
SEED = [359, 322, 19, 26, 8, 8, 8]
SIDE = [(0, 0), (0, 0), (134753, 27512), (49496015, 12845591),
        (18185380033, 5419732352), (6682859200815, 2169998393375),
        (2456189457170401, 842098072687136), (902811969467537039, 320078883384751271),
        (331856002501885176641, 119951089236350818536),
        (121990569825869329058799, 44483816296595156742055)]


def packed(xs):
    xs = tuple(xs)
    assert all(0 <= x < 128 for x in xs)
    return sum(x << (7 * i) for i, x in enumerate(xs))


def arr(xs):
    return "#[" + ", ".join(map(str, xs)) + "]"


def lst(xs):
    return "[" + ", ".join(map(str, xs)) + "]"


def rawop(op):
    name, *args = op
    if name == "b":
        return ".base"
    if name == "f":
        return f".flip {args[0]}"
    if name == "p":
        return f".product {args[0]} {args[1]}"
    l, r, s, h, v = args
    return f".hetero {l} {r} {s} {str(h=='flat').lower()} {str(v=='flat').lower()}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("public_data", type=Path, help="data/ of the pinned LVfa release")
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    pinned = {
        "rectangles.json.gz": "3ce42a57757da666b9ed07b705b023d28907be6bf02f97636f247e7f3092055c",
        "rules.json": "074adea9b28907e5a14cb40a1f7f34509e6c0a99d103ad915cd8c6044e479e80",
        "claim.json": "7d3d4a30d56e071bd94c92d88be528515a4880f48fcc04b4ade5827e719ef2bb",
    }
    for name, expected in pinned.items():
        if sha256((args.public_data / name).read_bytes()).hexdigest() != expected:
            raise ValueError(f"input digest mismatch: {name}")
    with gzip.open(args.public_data / "rectangles.json.gz", "rt") as f:
        cert = json.load(f)
    rules = json.loads((args.public_data / "rules.json").read_text())
    claim = json.loads((args.public_data / "claim.json").read_text())
    nodes = cert["nodes"]
    reps = cert["representations"]
    ts = cert["tokens"]
    tails = cert["tail_triples"]
    templates = cert["templates"]
    parents = cert["parents"]
    assert cert["version"] == 1 and len(nodes) == 264
    assert all(len(p) == 8 for p in parents) and all(len(q) == 3 for q in tails)
    ell = ALPH.index
    def rule_counts(rule, inputs):
        from math import prod
        return [sum(prod(v[ell(c)] for v, c in zip(inputs, w, strict=True)) for w in rule[a])
                for a in ALPH]
    def aux(op):
        if op[0] == "h":
            return op[1:]
        if op[0] == "p":
            return [op[1], op[2], op[1], "own", "own"]
        return None
    annotations = []
    for op in nodes:
        if op[0] == "b":
            w, f, ordinary, size = 5, 0, True, SEED
        elif op[0] == "f":
            w, f0, ordinary, count = annotations[op[1]]
            f = f0 ^ 1
            size = [count[ell(SWAP[a])] for a in ALPH]
        else:
            l, r, s, h, v = aux(op)
            lw, _, lp, lc = annotations[l]
            rw, _, rp, rc = annotations[r]
            w, f, ordinary = lw + rw, 2 + 2*(264*l + r), op[0] == "p" and lp and rp
            size = rule_counts(rules["S2a"], [lc, rc])
            if op[0] == "h":
                assert annotations[l][:2] == annotations[s][:2]
                own = lc[1]+lc[2]+lc[3], lc[2]+lc[3]
                jh, qh = own if h == "own" else SIDE[lw//5]
                jv, qv = own if v == "own" else SIDE[lw//5]
                sc = annotations[s][3]
                size[1] = sc[1]*rc[1] + qh*rc[3]+qv*rc[2]
                size[2] = sc[2]*rc[1] + (jh-qh)*rc[3]
                size[3] = sc[3]*rc[1] + (jv-qv)*rc[2]
        annotations.append((w, f, ordinary, size))
    def sep(i, a, j, b):
        ab = "".join(sorted((a, b)))
        if ab not in RELATED:
            return False
        if i == j:
            return True
        if annotations[i][:2] != annotations[j][:2]:
            return False
        if a in "BOHV" or b in "BOHV":
            return True
        u, v = nodes[i], nodes[j]
        if u[0] == v[0] == "f":
            return sep(u[1], SWAP[a], v[1], SWAP[b])
        if aux(u) is None or aux(v) is None or u[1:3] != v[1:3]:
            return False
        _, _, s, h1, v1 = aux(u)
        _, _, t, h2, v2 = aux(v)
        return (ab != "AN" or h1 == h2) and (ab != "DN" or v1 == v2) and sep(s, a, t, b)
    def token_sep(x, y):
        i, a = ts[x]
        j, b = ts[y]
        if reps[i] == reps[j]:
            return "".join(sorted((a, b))) in RELATED
        return len(reps[i]) == len(reps[j]) == 1 and sep(reps[i][0], a, reps[j][0], b)
    def tail_sep(a, b):
        return any(token_sep(x, y) for x, y in zip(tails[a], tails[b], strict=True))
    def template_sep(i, j):
        return all(tail_sep(a, b) for a in templates[i] for b in templates[j])
    def tokenData(t):
        i, a = ts[t]
        g = [annotations[j] for j in reps[i]]
        weight = g[0][3] if len(g)==1 else rule_counts(rules["S3b"], [x[3] for x in g])
        return weight[ell(a)], sum(x[0] for x in g)
    edges = [sum(1<<j for j in range(len(ts)) if token_sep(i,j)) for i in range(len(ts))]
    tedges = [sum(1<<j for j in range(len(templates)) if template_sep(i,j))
              for i in range(len(templates))]
    columns = []
    for c, values in enumerate(zip(*parents, strict=True)):
        masks = {v: 0 for v in sorted(set(values))}
        for i, v in enumerate(values):
            masks[v] |= 1 << i
        lookup = edges if c < 7 else tedges
        entries = []
        for a, mask in masks.items():
            hits = sum(m for b,m in masks.items() if (lookup[a] >> b) & 1)
            entries.append(f"⟨{a}, {mask}, {hits}⟩")
        columns.append(f"⟨{c}, {lst(entries)}⟩")
    sections = [
        """import DAGTypes

/- Generated by transcribe_dag.py. LVfa's rectangles and claim data from
commit 49bbfc1cb79f2ab570b1b6644fefd1facd610851, CC BY 4.0.
S2a/S3b rule listing converted from the BPZ Apache-2.0 data in rules.json.
See LICENSE.md and accompanying notices. -/
namespace C7DAG
set_option maxRecDepth 20000
""",
        "def seedSizes : Array Nat := " + arr(SEED),
        "def flatSides : Array (Nat × Nat) := "+arr(f"({a},{b})" for a,b in SIDE),
    ]
    def encode_rule(key):
        return arr(lst(packed([ell(s) for s in w]) for w in rules[key][a]) for a in ALPH)
    sections.append("def S2a : Array (List Nat) := "+encode_rule("S2a"))
    sections.append("def S3b : Array (List Nat) := "+encode_rule("S3b"))
    sections.append("def ops : Array Op := "+arr(rawop(op) for op in nodes))
    sections.append("def infos : Array Info := "+arr(f"⟨{w},{f},{str(b).lower()},{arr(size)}⟩" for w,f,b,size in annotations))
    sections.append("def representations : Array (List Nat) := "+arr(lst(r) for r in reps))
    sections.append("def tokens : Array (Nat × Nat) := "+arr(f"({i},{ell(a)})" for i,a in ts))
    sections.append("def tokenWeights : Array Nat := "+arr(tokenData(t)[0] for t in range(len(ts))))
    sections.append("def tokenWidths : Array Nat := "+arr(tokenData(t)[1] for t in range(len(ts))))
    sections.append("def edgeMasks : Array Nat := "+arr(edges))
    sections.append("def tailTriples : Array Nat := "+arr(packed(x) for x in tails))
    sections.append("def templates : Array (List Nat) := "+arr(lst(t) for t in templates))
    sections.append("def templateEdgeMasks : Array Nat := "+arr(tedges))
    parent_chunks = [parents[i:i+64] for i in range(0,len(parents),64)]
    sections.extend(f"def ps{i} : List Nat := "+lst(packed(x) for x in part) for i,part in enumerate(parent_chunks))
    sections.append("def parentChunks : List (List Nat) := "+lst("ps"+str(i) for i in range(len(parent_chunks))))
    sections.append("def parents : List Nat := parentChunks.flatten")
    sections.append("def columns : List Col := "+lst(columns))
    sections.append("def claimedMass : Nat := "+claim["M"])
    sections.append("end C7DAG")
    out = "\n\n".join(sections) + "\n"
    args.destination.write_text(out, encoding="utf-8")


if __name__ == "__main__":
    main()
