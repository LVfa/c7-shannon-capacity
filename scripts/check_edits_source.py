#!/usr/bin/env python3
"""Compare the pinned Coordinated Edits witness with the distributed side codes.

Pass a local copy of coordinated-edits/witness.json for an offline check.
Without that argument the script reads the pinned URL into memory.
"""
# Copyright (c) 2026 LVfa. SPDX-License-Identifier: MIT

import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
from urllib.request import urlopen


WITNESS_URL = (
    "https://raw.githubusercontent.com/k4its1t/c7-shannon-capacity-certificates/"
    "3f675ffc63f3d9f6189dbca61c8e7cc9d8c0002a/coordinated-edits/witness.json"
)
WITNESS_SHA256 = "593531e9ad7cd7ff14c60cb1672e1df1df6e12518ebec95d6b8219d02647dcf8"

# Canonical JSON digest of the codes dictionary in the original Inan input.
# Its source file has SHA-256 0b74f3fda95c1ee02032fb0d792a63798d1c1089bd2da54ee36659d8fe05e399.
# verify_sources.py checks the full file under its pinned Git revision.
INAN_ROW_DIGEST = "280a192d89d3b6abfc17731655a1a1c8469051b0437c287c28427001a570c83d"


def require(value, message):
    if not value:
        raise ValueError(message)


def load_source(path):
    if path is None:
        with urlopen(WITNESS_URL, timeout=45) as response:
            raw = response.read()
    else:
        raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == WITNESS_SHA256, "witness SHA-256")
    return json.loads(raw)


def digits(word):
    return tuple(word // (7**i) % 7 for i in range(5))


def confusable(left, right):
    return all((a - b) % 7 in (0, 1, 6) for a, b in zip(left, right))


def physical_z(base):
    endpoints = [digits(p) for p in base["PH"] + base["PV"]]
    neutral = {
        w for w in base["X"] if not any(confusable(digits(w), p) for p in endpoints)
    }
    removed, added = {4092, 15643}, {6494, 15685}
    require(len(neutral) == 322 and removed <= neutral and not (neutral & added),
            "five-coordinate neutral factor")
    return (neutral - removed) | added


def compare(data, witness):
    with gzip.open(data / "side_codes.json.gz", "rt", encoding="ascii") as stream:
        books = json.load(stream)
    base = json.loads((data / "bpz_seed.json").read_bytes())
    z = physical_z(base)
    original = {k: [w.replace("Z", "N") for w in rows] for k, rows in books.items()}
    canonical = json.dumps(original, sort_keys=True, separators=(",", ":")).encode("ascii")
    require(hashlib.sha256(canonical).hexdigest() == INAN_ROW_DIGEST,
            "ordered rows of Inan's original side books")
    require(books.keys() >= witness["edits"].keys(), "source book widths")

    common, paper, published = set(), set(), set()
    original_labels = Counter()
    print("width   LVfa-Z   earlier-Z   same-position")
    for k in sorted(books, key=int):
        rows = books[k]
        ours = {(i, t) for i, row in enumerate(rows) for t, label in enumerate(row)
                if label == "Z"}
        old = set()
        if k in witness["edits"]:
            entry = witness["edits"][k]
            atoms = [set(points) for points in entry["sets"]]
            seen = set()
            for row, pos, atom in entry["edits"]:
                require(0 <= row < len(rows) and 0 <= pos < int(k) and 0 <= atom < len(atoms),
                        "source edit address")
                address = (row, pos)
                require(address not in seen, "duplicate source edit address")
                seen.add(address)
                if atoms[atom] == z:
                    old.add(address)
                    original_labels[original[k][row][pos]] += 1
        print(f"{k:>5} {len(ours):>8} {len(old):>11} {len(ours & old):>15}")
        paper.update((k, i, t) for i, t in ours)
        published.update((k, i, t) for i, t in old)
        common.update((k, i, t) for i, t in ours & old)
    require(common == paper & published, "row and position intersection")
    require((len(paper), len(published), len(common)) == (2222, 1870, 1791),
            "occurrences of the identical five-coordinate factor")
    require(original_labels == {"N": 1868, "V": 2}, "source labels of earlier Z positions")
    print("Total", len(paper), len(published), len(common))
    print("Among the earlier Z positions, 1868 originally carried N and 2 carried V.")

    claim = json.loads((data / "claim.json").read_bytes())
    comparison = claim["coordinated_edits"]
    integer = int(witness["M"])
    require(claim["dimension"] == comparison["dimension"] == 700, "common dimension")
    require(len(str(integer)) == 360 and integer == int(comparison["M"]),
            "earlier cardinality")
    lower = 3258840600867091819
    require(lower**700 < integer * 10**12600 < (lower + 1)**700,
            "strict integer enclosure of earlier root")
    require(int(claim["M"]) > integer, "comparison with the paper's code")
    print("Earlier cardinality", integer)
    print("Earlier root lies strictly between 3.258840600867091819 and 3.258840600867091820.")
    print("The paper's cardinality is greater in the same dimension 700.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path, nargs="?", help="local pinned witness.json")
    parser.add_argument("--data", type=Path, default=Path(__file__).resolve().parents[1] / "data",
                        help="directory containing the preprint's release data")
    args = parser.parse_args()
    compare(args.data, load_source(args.witness))


if __name__ == "__main__":
    main()
