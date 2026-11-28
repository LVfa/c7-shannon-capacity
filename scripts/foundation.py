#!/usr/bin/env python3
"""Exact finite inputs for the C7 construction. Uses only the Python standard library."""
# Copyright (c) 2026 LVfa. SPDX-License-Identifier: MIT
import gzip
import json
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import prod
from pathlib import Path

ALPHABET = "BNADOHV"
EDGES = ("BO", "BH", "BV", "NA", "ND", "NO", "NH", "NV", "AD", "AH", "DV")
REQUIRED = {a: frozenset(e.replace(a, "") for e in EDGES if a in e) for a in ALPHABET}
POWERS = (1, 7, 49, 343, 2401)
BLOCK_SIZE = 7**5
# The output coordinate is sign times the indicated input coordinate, plus shift (mod 7).
T = ((1, -1, 2), (3, 1, 0), (0, 1, 0), (2, -1, 2), (4, 1, 0))
STAR = ((0, 1, 0), (2, -1, 2), (4, 1, 0), (1, 1, 0), (3, -1, 2))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_json(path):
    return json.loads(path.read_bytes())


@lru_cache(maxsize=None)
def digits(word):
    return tuple((word // place) % 7 for place in POWERS)


def validate_isometry(transform):
    require(sorted(index for index, sign, shift in transform) == list(range(5)),
            "five-coordinate permutation")
    require(all(sign in (-1, 1) and type(shift) is int for index, sign, shift in transform),
            "independent cycle isometries")


@lru_cache(maxsize=None)
def image(word, transform):
    w = digits(word)
    return sum(p * ((s * w[i] + c) % 7) for p, (i, s, c) in zip(POWERS, transform))


@lru_cache(maxsize=None)
def closed_ball(word):
    ranges = [[p * ((d + t) % 7) for t in (-1, 0, 1)]
              for p, d in zip(POWERS, digits(word))]
    return frozenset(map(sum, product(*ranges)))


def independent(points):
    return all(closed_ball(x).intersection(points) == {x} for x in points)


def neighborhood(points):
    return set().union(*(closed_ball(x) for x in points))


def valid_point(x):
    return type(x) is int and 0 <= x < BLOCK_SIZE


def distance_spectrum(points):
    histogram = Counter()
    for x, y in combinations(map(digits, points), 2):
        d = max(min((a-b) % 7, (b-a) % 7) for a, b in zip(x, y))
        histogram[d] += 1
    require(all(d >= 2 for d in histogram), "confusable points in a physical seed")
    return dict(sorted(histogram.items()))


def seed_families(seed):
    for name in ("I0", "X", "PH", "PV"):
        points = seed[name]
        require(all(valid_point(p) for p in points) and len(set(points)) == len(points),
                f"invalid or repeated five-word in {name}")
    main, auxiliary, h, v = (set(seed[name]) for name in ("I0", "X", "PH", "PV"))
    spectra = {name: distance_spectrum(points) for name, points in
               (("I0", main), ("X", auxiliary), ("PH", h), ("PV", v))}
    pairs = seed["private_pairs"]
    require(len(main) == len(auxiliary) == 367 and len(h) == len(v) == len(pairs) == 8,
            "base gadget sizes")
    require(all(len(pair) == 2 and all(valid_point(p) for p in pair) for pair in pairs),
            "invalid private pair")
    endpoints = {x for pair in pairs for x in pair}
    require(len(endpoints) == 2 * len(pairs) and h.isdisjoint(v) and h | v == endpoints,
            "endpoint-disjoint complementary transversals")
    for center, other in pairs:
        require(center in main and other not in main and closed_ball(other) & main == {center},
                f"private-neighbor condition at {other}")
        require((center in h) != (other in h), f"transversal at {center}")

    centers = {center for center, other in pairs}
    row_d = auxiliary & neighborhood(h)
    row_a = auxiliary & neighborhood(v)
    require(row_d.isdisjoint(row_a), "auxiliary word near both transversals")
    neutral = auxiliary - row_d - row_a
    regions = dict(B=main-centers, N=neutral, A=row_a, D=row_d, O=centers, H=h, V=v)
    require([len(regions[a]) for a in ALPHABET] == [359, 322, 19, 26, 8, 8, 8],
            "seven physical seed sizes")
    removed, inserted = {4092, 15643}, {6494, 15685}
    require(removed <= neutral and neutral.isdisjoint(inserted), "auxiliary label edit")
    regions["Z"] = (neutral - removed) | inserted
    require(all(independent(row) for row in regions.values()), "within-label independence")
    neighborhoods = {a: neighborhood(s) for a, s in regions.items()}
    separated = {a: {b for b, t in regions.items() if t.isdisjoint(neighborhoods[a])}
                 for a in regions}
    require(all(REQUIRED[a] <= separated[a] for a in ALPHABET), "physical BPZ separation")
    return regions, neighborhoods, separated, spectra


def words_separate(x, y, relation):
    return any(b in relation[a] for a, b in zip(x, y))


def check_rules(rules):
    def words_ok(words, arity):
        require(len(words) == len(set(words)) and
                all(len(w) == arity and set(w) <= set(ALPHABET) for w in words),
                "repeated or malformed abstract word")
        require(all(words_separate(w, v, REQUIRED) for w, v in combinations(words, 2)),
                "abstract within-family separation")

    for key, arity in (("S2a", 2), ("S3b", 3)):
        rule = rules[key]
        require(set(rule) == set(ALPHABET), f"missing {key} output label")
        for words in rule.values():
            words_ok(words, arity)
        for a, b in EDGES:
            require(all(words_separate(w, v, REQUIRED) for w in rule[a] for v in rule[b]),
                    f"{key} cross-family separation for {a},{b}")
    words_ok(rules["K4a"], 4)
    require(len(rules["K4a"]) == 49, "K4a arity-four terminal")


def ten_block_side(file, regions, separated, even, odd, rules):
    # I10 is the disjoint union of the B and O rows of the ordinary product.
    blocks = rules["S2a"]["B"] + rules["S2a"]["O"]
    require(all(words_separate(u, v, separated) for u, v in combinations(blocks, 2)),
            "C7^10 core rectangles overlap or conflict")
    core = {(image(x, T), image(y, T)) for a, b in blocks for x in regions[a] for y in regions[b]}
    require(len(core) == 134753, "C7^10 unexchanged size")

    exchange = {"-": set(), "+": set()}
    for line in file.read_text(encoding="ascii").splitlines():
        if not line or line.startswith("#"):
            continue
        mark, first, second = line.split()
        word = int(first), int(second)
        require(mark in exchange and all(valid_point(x) for x in word)
                and word not in exchange[mark], "malformed exchange")
        exchange[mark].add(word)
    drop, add = exchange["-"], exchange["+"]
    require(len(drop) == len(add) == 272 and drop <= core and core.isdisjoint(add),
            "272 removals and 272 fresh insertions")

    # An inserted pair sees a kept or earlier inserted pair precisely when
    # its first closed ball meets a first-coordinate fibre whose second
    # coordinates also meet its second closed ball.
    kept = core - drop
    fibers = defaultdict(set)
    for x, y in kept:
        fibers[x].add(y)
    for x, y in sorted(add):
        second_ball = closed_ball(y)
        require(all(second_ball.isdisjoint(fibers.get(first, ())) for first in closed_ball(x)),
                f"exchange introduces a conflict at {x},{y}")
        fibers[x].add(y)
    result = kept | add
    outside = sum(not ((x in even and y in even) or (x in odd and y in odd))
                  for x, y in result)
    require((len(result), outside) == (134753, 27512), "ten-dimensional side counts")
    return len(result), outside


def mask_histograms(regions, even, odd):
    hist = {}
    for label, points in regions.items():
        masks = Counter(int(p in even) + 2 * int(p in odd) for p in
                        (image(x, STAR) for x in points))
        hist[label] = tuple(masks[i] for i in range(4))
    return hist


def count_flat(words, arity, separated, hist):
    require(bool(words) and len(words) == len(set(words)) and
            all(len(w) == arity and set(w) <= set(separated) for w in words),
            f"invalid flat side of arity {arity}")

    # Exact bitset intersection retains precisely those indices with no
    # separated label coordinate. Only the word itself may survive.
    columns = [{a: 0 for a in separated} for _ in range(arity)]
    for i, w in enumerate(words):
        bit = 1 << i
        for pos, a in enumerate(w):
            columns[pos][a] |= bit
    compatible = [{a: sum(bits for b, bits in column.items() if b not in separated[a])
                   for a in separated} for column in columns]
    for i, w in enumerate(words):
        remaining = compatible[0][w[0]]
        for pos in range(1, arity):
            remaining &= compatible[pos][w[pos]]
        require(remaining == 1 << i, f"unseparated length-{arity} flat word {i}")

    # For each letter count S (all points), U (nonempty parity mask), V (singleton
    # parity mask) and D (#even-only minus #odd-only). A product avoids even
    # parity iff a mask is empty, or all masks are singletons with odd total.
    profiles = {}
    for a, (empty, even, odd, both) in hist.items():
        profiles[a] = (empty + even + odd + both, even + odd + both, even + odd, even - odd)
    size = outside = 0
    for w, count in Counter("".join(sorted(w)) for w in words).items():
        total, nonempty, single, difference = (prod(profiles[a][i] for a in w) for i in range(4))
        require((single - difference) % 2 == 0, "parity convolution not integral")
        size += count * total
        outside += count * (total - nonempty + (single - difference) // 2)
    require(0 <= outside <= size, "flat avoidance count out of range")
    return size, outside


def combine(rule, factors):
    return {a: sum(prod(f[w[i]] for i, f in enumerate(factors)) for w in words)
            for a, words in rule.items()}


def reference_size(seed, side, rules, slots):
    """Independently evaluate Inan's pinned three public slot expressions."""
    def ordinary(left, right):
        return combine(rules["S2a"], (left, right))

    def flip(ports):
        return {**ports, "H": ports["V"], "V": ports["H"], "D": ports["A"], "A": ports["D"]}

    def own(p):
        return p["N"] + p["A"] + p["D"], p["A"] + p["D"]

    def hetero(left, right, aux, horizontal, vertical):
        jh, qh = horizontal
        jv, qv = vertical
        ports = ordinary(left, right)
        ports["N"] = right["N"]*aux["N"] + right["D"]*qh + right["A"]*qv
        ports["A"] = right["N"]*aux["A"] + right["D"]*(jh-qh)
        ports["D"] = right["N"]*aux["D"] + right["A"]*(jv-qv)
        return ports

    ten = ordinary(seed, seed)
    ten_a = ordinary(flip(seed), seed)
    fifteen = ordinary(ten_a, seed)
    first_aux = hetero(ten_a, seed, ten_a, side[2], own(ten))
    factors = {"G5": (1, seed), "sG5": (1, flip(seed)), "sG10A": (2, flip(ten_a)),
               "sG15AX": (3, flip(fifteen))}

    # A pattern stores an ordinary left gadget, an auxiliary over its transversals,
    # and horizontal/vertical side counts. N<pattern,right> advances the pattern
    # by one ordinary product, carrying the matching heterogeneous auxiliary.
    def attach(start, chain, final):
        if start == "P10A":
            width, left, aux, hor, ver = 2, ten_a, ten_a, side[2], own(ten)
        else:
            require(start == "P15A8", "unknown initial published pattern")
            width, left, aux, hor, ver = 3, fifteen, first_aux, side[3], side[3]
        name = start
        for factor in chain:
            step, right = factors[factor]
            aux = hetero(left, right, aux, hor, ver)
            left = ordinary(left, right)
            width += step
            hor = ver = side[width]
            name = f"N<{name},{factor}>"
        step, right = factors[final]
        return f"s(H[{name}]({final}))", (width + step, flip(hetero(left, right, aux, hor, ver)))

    small_name, small = attach("P15A8", ["G5"] * 3, "G5")
    factors[small_name] = small
    top = [
        attach("P15A8", ["G5", "sG5", "G5", "sG5"], "sG5"),
        attach("P10A", ["sG10A", "sG10A", "sG15AX"], small_name),
        attach("P15A8", ["G5"] * 4 + ["sG10A"], "sG10A"),
    ]
    require([name for name, _ in top] == slots and [w for _, (w, _) in top] == [8, 16, 11],
            "published slot expressions or dimensions differ")
    parents = combine(rules["S3b"], [table for name, (w, table) in top])
    return sum(prod(parents[a] for a in word) for word in rules["K4a"])


def audit(data_dir):
    """Reconstruct physical atoms, side cardinalities and the public reference."""
    data = Path(data_dir)
    for transform in (T, STAR):
        validate_isometry(transform)
    rules = read_json(data / "rules.json")
    check_rules(rules)
    regions, balls, separated, spectra = seed_families(read_json(data / "bpz_seed.json"))
    seed = {a: len(regions[a]) for a in ALPHABET}
    even, odd = balls["N"], balls["A"] | balls["D"]
    hist = mask_histograms(regions, even, odd)
    two = ten_block_side(data / "exchanges.txt", regions, separated, even, odd, rules)
    side, public_side = {2: two}, {2: two}
    with gzip.open(data / "side_codes.json.gz", "rt", encoding="ascii") as stream:
        code = json.load(stream)
    require(set(code) == {str(k) for k in range(3, 10)}, "seven flat side-code lists")
    lengths = {}
    edits = {}
    for k in range(3, 10):
        words = code[str(k)]
        edits[k] = sum(w.count("Z") for w in words)
        lengths[k] = len(words)
        side[k] = count_flat(words, k, separated, hist)
        if edits[k]:
            projected = [w.replace("Z", "N") for w in words]
            public_side[k] = count_flat(projected, k, separated, hist)
        else:
            public_side[k] = side[k]
        require(side[k][0] == public_side[k][0] and side[k][1] >= public_side[k][1],
                f"edited and original side at arity {k}")

    reference = read_json(data / "inan_700.json")
    ref_m = reference_size(seed, public_side, rules, reference["slots"])
    require(reference["dimension"] == 700 and ref_m == int(reference["size"]),
            "Inan's published 700-dimensional integer")
    floor30 = "3.258840587664197635098417303468"
    lower = int(floor30.replace(".", ""))
    scaled = ref_m * 10**(30 * 700)
    require(lower**700 < scaled < (lower+1)**700, "published root bracket")
    return {"seed": seed, "side": side, "public_side": public_side, "rules": rules,
            "spectra": spectra, "hist": hist, "lengths": lengths, "edits": edits,
            "Z_separated": sorted(separated["Z"]), "public_integer": ref_m, "public_floor30": floor30}


def foundation(data_dir):
    """Return (seven seed sizes, width-to-(j,q) dictionary, ternary BPZ rule)."""
    result = audit(data_dir)
    return result["seed"], result["side"], result["rules"]["S3b"]


if __name__ == "__main__":
    import sys

    data = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1] / "data"
    verified = audit(data)
    print(json.dumps({k: v for k, v in verified.items() if k != "rules"}, indent=2))
