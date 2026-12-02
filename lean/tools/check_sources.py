#!/usr/bin/env python3
"""Compare raw pinned inputs to the Lean literals, then regenerate the proof/data sources."""
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
TOOLS=ROOT/"tools"
REPOSITORY = ROOT.parent
DATA = REPOSITORY / "data"
SRC=ROOT/"src"

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run(name,*args):
    subprocess.run([sys.executable,"-I","-B",str(TOOLS/name),*map(str,args)],check=True)

def main():
    # Hashes of the seven raw files from the pinned 2026-11-28 certificate.
    pins = (ROOT / "inputs.sha256").read_text().splitlines()
    for line in pins:
        digest, path = line.split("  ", 1)
        if sha(REPOSITORY / path) != digest:
            sys.exit("Pinned public input digest failed for " + path)
    c=json.loads((DATA/"claim.json").read_bytes())
    text=(SRC/"Arithmetic.lean").read_text()
    for name,value in [("M",c["M"]),("editsM",c["coordinated_edits"]["M"]),
                       ("inanM",c["comparison"]["M"]),("floor30Numerator",c["floor30"].replace(".","")),
                       ("edits18Numerator",c["coordinated_edits"]["floor18"].replace(".",""))]:
        m=re.search(r"^def "+name+r" : Nat := ([0-9]+)$",text,re.M)
        if m is None or m[1]!=value:
            sys.exit("Arithmetic input mismatch: "+name)
    print(f"{len(pins)} raw inputs and 5 exact comparison/decimal literals match the pinned release.", flush=True)
    run("check_side_sources.py",DATA,"--sources",SRC)
    with tempfile.TemporaryDirectory() as temp:
        out=Path(temp)
        run("geo_data.py",DATA/"bpz_seed.json",out/"GeoSeedData.lean")
        run("transcribe_dag.py",DATA,out/"DAGData.lean")
        run("emit_dag_chunks.py",DATA,out)
        run("generate_physical.py",DATA/"rectangles.json.gz",out)
        run("generate_counts.py",DATA.parent,out)
        run("generate_views.py",DATA/"rectangles.json.gz",out)
        names=sorted(out.glob("*.lean"))
        for path in names:
            other=SRC/path.name
            if not other.is_file() or path.read_bytes()!=other.read_bytes():
                sys.exit("Generated source differs: "+path.name)
        print(f"All {len(names)} further generated proof/data modules match byte for byte.")
    print("Source correspondence PASS. Mathematical acceptance is checked separately by Lean.")
if __name__=="__main__":
    main()
