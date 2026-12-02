#!/usr/bin/env python3
"""Compare proof-source data modules byte for byte with fresh pinned-data transcription."""
import argparse, hashlib, subprocess, sys, tempfile
from pathlib import Path

PINS={
    "bpz_seed.json":"fc10630c2b33803fbac4987fb3d195cfa0c7af308e1cc46a66a0f39e74fdc5e8",
    "side_codes.json.gz":"f2ea7024449d3ead04400230b39c5fbca54c667844a1a52c4d360a3e3e392db1",
    "exchanges.txt":"6c51c1bb85045e7afb575f1d570ea9e13ac52211375a646f854b645b3c9be131",
}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("data",type=Path,help="the pinned release's data directory")
    p.add_argument("--sources",type=Path,help="directory containing generated .lean files; defaults to script directory")
    args=p.parse_args()
    generator=Path(__file__).resolve().parent
    sources=args.sources or generator
    for name,digest in PINS.items():
        if hashlib.sha256((args.data/name).read_bytes()).hexdigest()!=digest:
            raise SystemExit(f"{name} has the wrong digest")
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp)
        scripts=[("emit_flat.py",args.data/"side_codes.json.gz",d),
                 ("split_side9.py",d),("emit_ten.py",args.data,d),
                 ("emit_edit_data.py",args.data,d)]
        for name,*params in scripts:
            subprocess.run([sys.executable,"-I","-B",str(generator/name),*map(str,params)],check=True)
        files=sorted(d.glob("*.lean"))
        for f in files:
            if f.read_bytes() != (sources/f.name).read_bytes():
                raise SystemExit(f"Lean source differs: {f.name}")
        print(f"All {len(files)} generated Lean modules match the pinned source transcription.")
if __name__=="__main__":
    main()
