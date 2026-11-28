#!/usr/bin/env python3
"""Exact grouped verification of the C7 rectangle certificate (Python 3.10+)."""
# Copyright (c) 2026 LVfa. SPDX-License-Identifier: MIT
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
import gzip
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from foundation import foundation

ALPHABET = "BNADOHV"
RELATED = set("BO BH BV NA ND NO NH NV AD AH DV".split())
RELATED |= {word[::-1] for word in RELATED}
WIDTHS = (40, 80, 55, 40, 80, 55, 175, 40, 80, 55)
FLIP = str.maketrans("ADHV", "DAVH")
PRODUCT = {
    "B": ["BB", "HD", "VA", "DV", "AH"], "O": ["ON", "NO"],
    "H": ["HN", "NV"], "V": ["VN", "NH"], "N": ["NN", "DD", "DA", "AD", "AA"],
    "D": ["DN", "NA"], "A": ["AN", "ND"],
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def valid_index(value, limit):
    return type(value) is int and 0 <= value < limit


def weight_rule(rule, factors):
    return {a: sum(prod(f[c] for f, c in zip(factors, w, strict=True)) for w in words)
            for a, words in rule.items()}


def check_rule(rule, arity):
    def check_words(u, v):
        require(any(a + b in RELATED for a, b in zip(u, v, strict=True)), "rule separation")
    require(set(rule) == set(ALPHABET), "rule output alphabet")
    for words in rule.values():
        require(all(len(u) == arity and set(u) <= set(ALPHABET) for u in words), "rule word")
        for u, v in combinations(words, 2):
            check_words(u, v)
    for a, b in RELATED:
        for u, v in product(rule[a], rule[b]):
            check_words(u, v)


@dataclass
class Gadget:
    operation: tuple
    frame: tuple
    width: int
    ordinary: bool
    sizes: dict


class Geometry:
    def __init__(self, seed, sides, rule, instructions):
        self.nodes = []
        self.indices = []
        self.sides = sides
        self.rule = rule
        self.seed = seed
        known = {}
        for raw in instructions:
            op = raw[0]
            arity = {"b": 0, "f": 1, "p": 2, "h": 3}[op]
            require(len(raw) == 1 + arity + 2 * (op == "h"), "wrong instruction length")
            args = raw[1:1 + arity]
            require(all(valid_index(i, len(self.indices)) for i in args), "forward node reference")
            modes = raw[1 + arity:]
            require(all(s in ("own", "flat") for s in modes), "unknown side code")
            key = (op, *(self.indices[i] for i in args), *modes)
            if key not in known:
                known[key] = len(self.nodes)
                self.nodes.append(self.make_node(key))
            self.indices.append(known[key])

    def make_node(self, key):
        op = key[0]
        if op == "b":
            return Gadget(key, ("base",), 5, True, self.seed)
        left = self.nodes[key[1]]
        if op == "f":
            frame = left.frame[1] if left.frame[0] == "flip" else ("flip", left.frame)
            return Gadget(key, frame, left.width, left.ordinary,
                          {a: left.sizes[a.translate(FLIP)] for a in ALPHABET})
        right = self.nodes[key[2]]
        sizes = weight_rule(PRODUCT, [left.sizes, right.sizes])
        if op == "h":
            source = self.nodes[key[3]]
            require(source.width == left.width and source.frame == left.frame, "neutral source frame")
            side = []
            for mode in key[4:]:
                if mode == "own":
                    far = left.sizes["D"] + left.sizes["A"]
                    side.append((left.sizes["N"] + far, far))
                else:
                    require(left.ordinary and left.width % 5 == 0, "external side lacks parity proof")
                    side.append(self.sides[left.width // 5])
            (h, qh), (v, qv) = side
            r, x = right.sizes, source.sizes
            sizes["N"] = x["N"] * r["N"] + qh * r["D"] + qv * r["A"]
            sizes["A"] = x["A"] * r["N"] + (h - qh) * r["D"]
            sizes["D"] = x["D"] * r["N"] + (v - qv) * r["A"]
        require(all(type(n) is int and n >= 0 for n in sizes.values()), "family size")
        require(sizes["H"] == sizes["V"] == sizes["O"], "private-pair counts")
        return Gadget(key, ("ordered product", key[1], key[2]), left.width + right.width,
                      op == "p" and left.ordinary and right.ordinary, sizes)

    @staticmethod
    def auxiliary_operands(key):
        return key[3:] if key[0] == "h" else (key[1], "own", "own")

    @lru_cache(None)
    def node_separates(self, i, a, j, b):
        if a + b not in RELATED:
            return False
        if i == j:
            return True
        u, v = self.nodes[i], self.nodes[j]
        if u.width != v.width or u.frame != v.frame:
            return False
        if a in "BOHV" or b in "BOHV":
            return True
        p, q = u.operation, v.operation
        if p[0] == q[0] == "f":
            return self.node_separates(p[1], a.translate(FLIP), q[1], b.translate(FLIP))
        if p[0] not in ("p", "h") or q[0] not in ("p", "h") or p[1:3] != q[1:3]:
            return False
        source, h, vside = self.auxiliary_operands(p)
        other, h2, vside2 = self.auxiliary_operands(q)
        # Distinct right classes already separate. On a common right D or A,
        # the two left pieces must be complementary parts of the same side.
        if {a, b} == {"N", "A"} and h != h2:
            return False
        if {a, b} == {"N", "D"} and vside != vside2:
            return False
        return self.node_separates(source, a, other, b)

    def representation(self, raw):
        require(len(raw) in (1, 3) and all(valid_index(i, len(self.indices)) for i in raw),
                "invalid representation")
        ids = tuple(self.indices[i] for i in raw)
        factors = [self.nodes[i] for i in ids]
        if len(ids) == 1:
            return ids, factors[0].width, factors[0].sizes
        require(tuple(g.width for g in factors) == (40, 80, 55), "unaligned S3b representation")
        return ids, sum(g.width for g in factors), weight_rule(self.rule, [g.sizes for g in factors])

    def separated(self, x, y):
        (u, a), (v, b) = x, y
        if u == v:
            return a + b in RELATED
        return len(u) == len(v) == 1 and self.node_separates(u[0], a, v[0], b)


def load_tables(certificate, geometry):
    c = certificate
    require(c["version"] == 1, "unsupported format")
    reps = [geometry.representation(r) for r in c["representations"]]
    ports, sizes, dimensions = [], [], []
    for i, a in c["tokens"]:
        require(valid_index(i, len(reps)) and isinstance(a, str) and a in tuple(ALPHABET), "port")
        ids, width, family = reps[i]
        require(family[a] > 0, "empty port")
        ports.append((ids, a))
        sizes.append(family[a])
        dimensions.append(width)

    def check_block(block, widths):
        require(len(block) == len(widths) and all(valid_index(i, len(ports)) for i in block), "block")
        require(tuple(dimensions[i] for i in block) == widths, "misaligned block")
    triples = c["tail_triples"]
    templates = c["templates"]
    parents = c["parents"]
    for t in triples:
        check_block(t, WIDTHS[7:])
    for t in templates:
        require(t and len(set(t)) == len(t) and all(valid_index(i, len(triples)) for i in t), "template")
    for row in parents:
        check_block(row[:-1], WIDTHS[:7])
        require(valid_index(row[-1], len(templates)), "parent template")
    lookup = [[geometry.separated(x, y) for y in ports] for x in ports]
    require(lookup == list(map(list, zip(*lookup))), "asymmetric separator")
    return sizes, lookup, triples, templates, parents


def grouped_check(sizes, lookup, triples, templates, parents):
    def weight(row):
        return prod(sizes[i] for i in row)
    tvol = [sum(weight(triples[i]) for i in t) for t in templates]
    counts = Counter(p[-1] for p in parents)
    mass = Counter()
    for p in parents:
        mass[p[-1]] += weight(p[:-1])
    M = sum(mass[i] * tvol[i] for i in counts)
    by_column = []
    for j in range(7):
        at_type = defaultdict(int)
        for i, p in enumerate(parents):
            at_type[p[j]] |= 1 << i
        by_column.append({v: sum(mask for u, mask in at_type.items() if lookup[v][u])
                          for v in at_type})
    unresolved = Counter()
    prefix_pairs = 0
    by_length = defaultdict(int)
    for i, p in enumerate(parents):
        t = p[-1]
        n = len(templates[t])
        excluded = 0
        for j in range(7):
            excluded |= by_column[j][p[j]]
        previous = (1 << i) - 1
        hits = excluded & previous
        prefix_pairs += n * sum(k * (hits & mask).bit_count() for k, mask in by_length.items())
        missing = previous ^ hits
        while missing:
            bit = missing & -missing
            q = parents[bit.bit_length() - 1][-1]
            unresolved[tuple(sorted((t, q)))] += 1
            missing ^= bit
        by_length[n] |= 1 << i

    required = set()
    same = cross = 0
    for t, multiplicity in counts.items():
        members = templates[t]
        same += multiplicity * comb(len(members), 2)
        required.update(tuple(sorted(pair)) for pair in combinations(members, 2))
    for (t, u), multiplicity in unresolved.items():
        cross += multiplicity * len(templates[t]) * len(templates[u])
        required.update(tuple(sorted(pair)) for pair in product(templates[t], templates[u]))
    for a, b in required:
        require(any(lookup[x][y] for x, y in zip(triples[a], triples[b], strict=True)),
                f"uncovered tail pair {a}/{b}")
    nrows = sum(n * len(templates[t]) for t, n in counts.items())
    require(prefix_pairs + same + cross == comb(nrows, 2), "pair partition")
    return {"rectangles": nrows, "parents": len(parents), "templates": len(templates),
            "tail_triples": len(triples), "unresolved_parent_pairs": sum(unresolved.values()),
            "exceptional_cross_classes": len(unresolved), "distinct_tail_checks": len(required),
            "prefix_pairs": prefix_pairs, "within_parent_pairs": same, "cross_tail_pairs": cross,
            "all_pairs": comb(nrows, 2), "M": str(M)}


def check_terminal_origin(certificate, rules):
    """Recover the unweighted label rows directly from the public K4a and S3b tables."""
    s3 = rules["S3b"]
    expected = Counter()
    for a, b, c, d in rules["K4a"]:
        for x, y, z in product(s3[a], s3[b], s3[d]):
            expected[x + y + c + z] += 1
    actual = Counter()
    tokens = certificate["tokens"]
    for row in certificate["parents"]:
        for i in certificate["templates"][row[-1]]:
            ids = row[:-1] + certificate["tail_triples"][i]
            actual["".join(tokens[t][1] for t in ids)] += 1
    require(actual == expected and set(actual.values()) == {1}, "K4a expansion on positions 1, 2, 4")


def exact_claim(claim, M):
    d = sum(WIDTHS)
    require(claim["dimension"] == d == 700 and str(M) == claim["M"], "size claim")
    floor = claim["floor30"]
    require(re.fullmatch(r"[0-9]+\.[0-9]{30}", floor) is not None, "decimal format")
    q = int(floor.replace(".", ""))
    require(q**d < M * 10**(30*d) < (q+1)**d, "root bracket")
    prior = claim["comparison"]
    require(prior["dimension"] == d and len(prior["M"]) == 360, "comparison dimensions")
    expected = "95b640a2ba662764cddd1d9bf2b589cae3d4d9b157234748426dd6d2859ed7b1"
    require(sha256(("700 " + prior["M"] + "\n").encode("ascii")).hexdigest() == expected,
            "published comparison certificate digest")
    delta = M - int(prior["M"])
    require(delta > 0, "comparison with Inan")
    edits = claim["coordinated_edits"]
    m_edits = int(edits["M"])
    low = int(edits["floor18"].replace(".", ""))
    require(edits["dimension"] == d and len(edits["M"]) == 360, "second comparison dimension")
    require(low**d < m_edits * 10**(18*d) < (low+1)**d, "coordinated-edits root")
    require(M > m_edits > int(prior["M"]), "second cardinality comparison")
    return {"dimension": d, "floor30": floor, "M_minus_Inan": str(delta),
            "M_minus_coordinated_edits": str(M-m_edits)}


def main():
    data = ROOT / "data"
    with gzip.open(data / "rectangles.json.gz", "rt", encoding="ascii") as f:
        certificate = json.load(f)
    seed, sides, rule = foundation(data)
    check_rule(PRODUCT, 2)
    check_rule(rule, 3)
    geo = Geometry(seed, sides, rule, certificate["nodes"])
    tables = load_tables(certificate, geo)
    check_terminal_origin(certificate, json.loads((data / "rules.json").read_bytes()))
    result = grouped_check(*tables)
    result.update(exact_claim(json.loads((data / "claim.json").read_bytes()), int(result["M"])))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
