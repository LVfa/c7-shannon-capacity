#!/usr/bin/env python3
"""Optional provenance check against pinned primary sources. The numerical replay is offline."""
# Copyright (c) 2026 LVfa. SPDX-License-Identifier: MIT
import gzip
import hashlib
import json
import re
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.request import urlopen

BPZ = ("https://raw.githubusercontent.com/spectra-research/shannon-capacity-lean/"
       "aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65/")
INAN = ("https://raw.githubusercontent.com/emirhaninan/shannon-capacity-c7/"
        "a710d89afaf32cf1dd85c3b0c7cff556f1f49afb/")
SOURCES = {
    "seed": (BPZ + "ShannonBounds/BaseC7Data.lean",
             "bb50af06aeefdd1a2aafce35802e6f129fa16132b1a070a9d3806a0227f718ba"),
    "substitutions": (BPZ + "ShannonBounds/Substitutions.lean",
                      "fd9f47de04fc3019c483b716d12d4371146b3e9beef5bde151ffeb09f66768ec"),
    "terminal": (BPZ + "ShannonBounds/TerminalCodes.lean",
                 "f3b082926f921fd28a2a413aaeeee26d95931e0a3098929c19355c5a21dfda03"),
    "exchange": (INAN + "c7/exchanges.txt",
                 "6c51c1bb85045e7afb575f1d570ea9e13ac52211375a646f854b645b3c9be131"),
    "flat": (INAN + "c7/construction.json",
             "0b74f3fda95c1ee02032fb0d792a63798d1c1089bd2da54ee36659d8fe05e399"),
    "integer": (INAN + "c7/certificate.txt",
                "95b640a2ba662764cddd1d9bf2b589cae3d4d9b157234748426dd6d2859ed7b1"),
}


def require(value, message):
    if not value:
        raise ValueError(message)


def fetch(item):
    name, (url, digest) = item
    with urlopen(url, timeout=45) as response:
        raw = response.read()
    require(hashlib.sha256(raw).hexdigest() == digest, f"source digest for {name}")
    return name, raw


def pinned_sources():
    with ThreadPoolExecutor(max_workers=6) as pool:
        return dict(pool.map(fetch, SOURCES.items()))


def lean_seed(text):
    def codes(name):
        match = re.search(r"def " + name + r" : List Code :=\s*\[([\d\s,]+)\]", text)
        require(match, f"Lean array {name}")
        return sorted(map(int, re.findall(r"\d+", match[1])))

    rows = re.search(r"def pairs : [^\n]+ :=\s*\[([^\]]+)\]", text)
    require(rows, "Lean private-pair array")
    pairs = [(int(r), int(q), flag == "true")
             for r, q, flag in re.findall(r"\((\d+), (\d+), (true|false)\)", rows[1])]
    require(len(pairs) == 8, "eight source pairs")
    return {
        "I0": codes("Ilist"),
        "X": codes("Xlist"),
        "private_pairs": [[r, q] for r, q, _ in pairs],
        "PH": sorted(r if flag else q for r, q, flag in pairs),
        "PV": sorted(q if flag else r for r, q, flag in pairs),
    }


def lean_words(text):
    return ["".join(re.findall("[BNADOHV]", w)) for w in re.findall(r"!\[([^\]]+)\]", text)]


def lean_rule(text, name):
    block = text.split("def " + name + " :", 1)[1].split("/--", 1)[0]
    return {key: lean_words(row) for key, row in re.findall(
        r"\| ([BNADOHV]) =>(.*?)(?=\n  \| |\Z)", block, flags=re.S)}


def lean_terminal(text):
    return lean_words(text.split("def C4a :", 1)[1].split("/--", 1)[0])


def verify_sources(data):
    inputs = pinned_sources()
    seed = json.loads((data / "bpz_seed.json").read_bytes())
    require("_notice" in seed, "notice on modified Apache data")
    source_seed = lean_seed(inputs["seed"].decode())
    physical = {k: v for k, v in seed.items() if k != "_notice"}
    require(physical == source_seed, "BPZ seed transcription")
    rules = json.loads((data / "rules.json").read_bytes())
    for public_name, key in [("T2a", "S2a"), ("T3b", "S3b")]:
        require(rules[key] == lean_rule(inputs["substitutions"].decode(), public_name),
                f"BPZ {key} transcription")
    require(sorted(rules["K4a"]) == sorted(lean_terminal(inputs["terminal"].decode())),
            "BPZ K4a transcription")
    require((data / "exchanges.txt").read_bytes() == inputs["exchange"],
            "Inan's complete exchange file")
    with gzip.open(data / "side_codes.json.gz", "rt", encoding="ascii") as stream:
        extended = json.load(stream)
    public = json.loads(inputs["flat"])
    projected = {k: [w.replace("Z", "N") for w in words] for k, words in extended.items()}
    require(projected == public["codes"], "projection onto Inan's seven label-code lists")
    reference = json.loads((data / "inan_700.json").read_bytes())
    dimension, integer = inputs["integer"].decode().split()
    require((reference["dimension"], reference["size"]) == (int(dimension), integer),
            "Inan's exact published integer")
    require(reference["slots"] == public["slots"], "Inan's slot expressions")
    print("Six SHA-256-pinned source files agree with the distributed data.")


if __name__ == "__main__":
    import sys

    verify_sources(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1] / "data")
