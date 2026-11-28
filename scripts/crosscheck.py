#!/usr/bin/env python3
"""Independent outer replay, using all physical fibre pairs and full rectangle rows."""
# Copyright (c) 2026 LVfa. SPDX-License-Identifier: MIT
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from math import prod
from pathlib import Path
import gzip
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from foundation import foundation

ALPH = "BNADOHV"
SEPARATED = {frozenset(pair) for pair in "BO BH BV NA ND NO NH NV AD AH DV".split()}
PROTECTED = frozenset("BOHV")
SWAP = dict(zip(ALPH, "BNDAOVH"))
GAO = dict(B="BB HD VA DV AH", N="NN DD DA AD AA", A="AN ND", D="DN NA",
           O="ON NO", H="HN NV", V="VN NH")
GAO = {a: words.split() for a, words in GAO.items()}

def require(check, message):
    if not check:
        raise ValueError(message)


def cover(rows, class_of, nlevels=3):
    n = len(rows)
    width = len(rows[0])
    require(all(len(row) == width for row in rows), "mixed arity")
    separated = [{} for unused in range(width)]
    block_categories = Counter()
    for c, entries in enumerate(zip(*rows)):
        # The byte arrays have disjoint bits; this avoids N growing int
        # allocations per column while assembling a type's membership set.
        nbytes = (n + 7) // 8
        masks = {t: bytearray(nbytes) for t in set(entries)}
        for i, t in enumerate(entries):
            masks[t][i >> 3] |= 1 << (i & 7)
        masks = {t: int.from_bytes(data, 'little') for t, data in masks.items()}
        hits = {t: [0] * nlevels for t in masks}
        for x, y in combinations_with_replacement(masks, 2):
            level = class_of(c, x, y)
            require(type(level) is int and 0 <= level <= nlevels, "unknown proof rule")
            require(level == class_of(c, y, x), "asymmetric physical proof rule")
            block_categories[level] += 1
            if level:
                hits[x][level - 1] |= masks[y]
                if x != y:
                    hits[y][level - 1] |= masks[x]
        separated[c] = hits
    by_level_col = [[0] * width for unused in range(nlevels)]
    for i, row in enumerate(rows):
        # Exhaust exactly its i predecessors, with each contributing once.
        pending = (1 << i) - 1
        for level in range(nlevels):
            if not pending:
                break
            for c, t in enumerate(row):
                if not pending:
                    break
                witness = pending & separated[c][t][level]
                if witness:
                    by_level_col[level][c] += witness.bit_count()
                    pending ^= witness
        if pending:
            j = (pending & -pending).bit_length() - 1
            raise ValueError(f"uncertified rectangle pair {j}/{i}: {rows[j]} versus {row}")
    by_level = list(map(sum, by_level_col))
    expected = n * (n - 1) // 2
    require(sum(by_level) == expected, "triangular coverage count mismatch")
    return dict(rows=n, columns=width, rectangle_pairs=expected, by_level=by_level,
                by_level_column=by_level_col, block_type_pairs_by_level=dict(sorted(block_categories.items())))


def sep(x, y):
    return frozenset((x, y)) in SEPARATED


def validate_code(words, d):
    require(all(isinstance(w, str) and len(w) == d and set(w) <= set(ALPH)
                for w in words), "rule alphabet/width")
    for x, y in combinations(words, 2):
        require(any(sep(a, b) for a, b in zip(x, y)), f"nonseparated terms {x}/{y}")


def validate_rule(rule, d):
    require(set(rule) == set(ALPH), "missing output label in rule")
    for words in rule.values():
        validate_code(words, d)
    for p in SEPARATED:
        a, b = sorted(p)
        for x, y in product(rule[a], rule[b]):
            require(any(sep(i, j) for i, j in zip(x, y)), f"rule conflict {a}:{x}/{b}:{y}")


def expand_count(rule, values):
    return {a: sum(prod(v[c] for v, c in zip(values, w)) for w in rule[a]) for a in ALPH}


@dataclass
class Node:
    key: tuple
    dim: int
    frame: tuple
    pure: bool
    sizes: dict


class PhysicalAudit:
    def __init__(self, seed, sides, terminal):
        self.seed = seed
        self.sides = sides
        self.terminal = terminal
        self.nodes = []
        self.registry = {}

    def intern(self, key):
        if key in self.registry:
            return self.registry[key]
        op = key[0]
        if op == "b":
            node = Node(key, 5, ('base',), True, self.seed)
        elif op == "f":
            child = self.nodes[key[1]]
            frame = child.frame[1] if child.frame[0] == 'f' else ('f', child.frame)
            node = Node(key, child.dim, frame, child.pure,
                        {a: child.sizes[SWAP[a]] for a in ALPH})
        else:
            left, right = (self.nodes[v] for v in key[1:3])
            fam = expand_count(GAO, (left.sizes, right.sizes))
            if op == 'h':
                source = self.nodes[key[3]]
                require((source.dim, source.frame) == (left.dim, left.frame),
                        "heterogeneous neutral source has a different physical frame")
                def side(mode):
                    if mode == 'own':
                        rest = left.sizes['A'] + left.sizes['D']
                        return left.sizes['N'] + rest, rest
                    require(mode == 'flat' and left.pure and left.dim % 5 == 0 and
                            left.dim // 5 in self.sides, "ineligible external side code")
                    return self.sides[left.dim // 5]

                h, far_h = side(key[4])
                v, far_v = side(key[5])
                n, d, a = (right.sizes[c] for c in "NDA")
                fam['N'] = source.sizes['N'] * n + far_h * d + far_v * a
                fam['A'] = source.sizes['A'] * n + (h - far_h) * d
                fam['D'] = source.sizes['D'] * n + (v - far_v) * a
                require(sum(fam[c] for c in "NDA") == sum(source.sizes[c] for c in "NDA") * n
                        + h * d + v * a, "auxiliary partition cardinality")
            # Full ordered input expressions, not volume profiles or dimensions.
            frame = ('product', key[1], key[2])
            node = Node(key, left.dim + right.dim, frame, op == 'p' and left.pure and right.pure, fam)
        require(all(type(z) is int and z >= 0 for z in node.sizes.values()) and
                node.sizes['H'] == node.sizes['V'] == node.sizes['O'],
                "invalid physical family cardinalities")
        i = len(self.nodes)
        self.nodes.append(node)
        self.registry[key] = i
        return i

    def fibres(self, node, a):
        """Physical left pieces over right N,D,A, for one auxiliary port.

        Side tags identify the ordered left input, the physical side choice,
        the right orientation and the near/far part of that independent code.
        With mode own, the same physical description is equivalent to GAO.
        """
        key = self.nodes[node].key
        left = key[1]
        source, h, v = key[3:] if key[0] == 'h' else (left, 'own', 'own')
        f = [('N', ('family', source, a))]
        if a in 'NA':
            f.append(('D', ('side', left, 'horizontal', h, a == 'N')))
        if a in 'ND':
            f.append(('A', ('side', left, 'vertical', v, a == 'N')))
        return f

    @lru_cache(None)
    def primitive(self, u, a, v, b):
        if not sep(a, b):
            return 0
        if u == v:
            return 1
        left, right = self.nodes[u], self.nodes[v]
        if left.dim != right.dim or left.frame != right.frame:
            return 0
        if a in PROTECTED or b in PROTECTED:
            return 2
        # The only remaining SEP pairs lie within the auxiliary triple N,A,D.
        p, q = left.key, right.key
        if p[0] == q[0] == 'f':
            return 3 if self.primitive(p[1], SWAP[a], q[1], SWAP[b]) else 0
        if p[0] not in ('p', 'h') or q[0] not in ('p', 'h') or p[1:3] != q[1:3]:
            return 0
        for (r, x), (s, y) in product(self.fibres(u, a), self.fibres(v, b)):
            if sep(r, s):
                continue  # Same physical right input p[2] == q[2].
            if x[0] == y[0] == 'family' and self.primitive(x[1], x[2], y[1], y[2]):
                continue
            if x[0] == y[0] == 'side' and x[:-1] == y[:-1] and x[-1] != y[-1]:
                continue  # Disjoint subsets of one independent physical side.
            return 0
        return 3



    def same_coordinate(self, x, y):
        u, a = x
        v, b = y
        if u == v:
            return int(sep(a, b))
        if len(u) == len(v) == 1:
            return self.primitive(u[0], a, v[0], b)
        return 0


def checked_floor(n, degree, places):
    target = n * 10**(places * degree)
    lo, hi = 0, 1
    while hi**degree <= target:
        hi *= 2
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid**degree <= target:
            lo = mid
        else:
            hi = mid
    require(lo**degree < target < hi**degree, "root equals a decimal endpoint")
    digits = str(lo).zfill(places + 1)
    return digits[:-places] + "." + digits[-places:]


def main():
    data = Path(__file__).resolve().parents[1] / "data"
    seed, sides, rule = foundation(data)
    validate_rule(GAO, 2)
    validate_rule(rule, 3)
    engine = PhysicalAudit(seed, sides, rule)
    with gzip.open(data / "rectangles.json.gz", "rt") as f:
        c = json.load(f)
    require(c["version"] == 1, "certificate schema")
    canon = []
    for i, row in enumerate(c["nodes"]):
        arity = dict(b=0, f=1, p=2, h=3)[row[0]]
        require(len(row) == 1 + arity + 2 * (row[0] == "h"), "DAG syntax")
        args = row[1:1 + arity]
        require(all(type(j) is int and 0 <= j < i for j in args), "DAG ordering")
        rest = row[1 + arity:]
        require(all(k in ("flat", "own") for k in rest), "side choice")
        canon.append(engine.intern((row[0], *(canon[j] for j in args), *rest)))
    reps = []
    for ids in c["representations"]:
        require(len(ids) in (1, 3) and all(type(j) is int and 0 <= j < len(canon) for j in ids),
                "representation")
        line = tuple(canon[j] for j in ids)
        factors = [engine.nodes[i] for i in line]
        widths = tuple(x.dim for x in factors)
        require(len(line) == 1 or widths == (40, 80, 55), "S3b widths")
        sizes = factors[0].sizes if len(line) == 1 else expand_count(rule, [n.sizes for n in factors])
        reps.append((line, sum(widths), sizes))
    tokens, dims, weight = [], [], []
    for i, a in c["tokens"]:
        require(type(i) is int and 0 <= i < len(reps) and a in list(ALPH), "token")
        rep, d, sizes = reps[i]
        require(sizes[a] > 0, "empty local family")
        tokens.append((rep, a))
        dims.append(d)
        weight.append(sizes[a])

    # Materialize the rectangle descriptions and sum their individual volumes.
    rows = []
    M = 0
    for parent in c["parents"]:
        require(0 <= parent[-1] < len(c["templates"]), "template reference")
        for j in c["templates"][parent[-1]]:
            require(0 <= j < len(c["tail_triples"]), "tail reference")
            ids = parent[:-1] + c["tail_triples"][j]
            require(all(type(v) is int and 0 <= v < len(tokens) for v in ids), "row index")
            require(tuple(dims[v] for v in ids) == (40, 80, 55, 40, 80, 55, 175, 40, 80, 55),
                    "misaligned row")
            rows.append(tuple(ids))
            M += prod(weight[v] for v in ids)
    audit = cover(rows, lambda col, i, j: engine.same_coordinate(tokens[i], tokens[j]))
    claim = json.loads((data / "claim.json").read_bytes())
    prior = claim["comparison"]
    require(sha256(("700 " + prior["M"] + "\n").encode("ascii")).hexdigest()
            == "95b640a2ba662764cddd1d9bf2b589cae3d4d9b157234748426dd6d2859ed7b1",
            "published comparison certificate digest")
    require(str(M) == claim["M"] and claim["dimension"] == prior["dimension"] == 700
            and M > int(prior["M"]), "exact cardinality comparison")
    edits = claim["coordinated_edits"]
    require(edits["dimension"] == 700 and M > int(edits["M"]) > int(prior["M"])
            and checked_floor(int(edits["M"]), 700, 18) == edits["floor18"], "second comparison")
    floor = checked_floor(M, 700, 30)
    require(floor == claim["floor30"], "root comparison")
    print(json.dumps({"M": str(M), "floor30": floor, "rectangles": len(rows),
                      "all_pairs": audit["rectangle_pairs"],
                      "identical_realization": audit["by_level"][0],
                      "common_frame": audit["by_level"][1],
                      "recursive_fibres": audit["by_level"][2]}, indent=2))


if __name__ == "__main__":
    main()
