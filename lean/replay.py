#!/usr/bin/env python3
"""Elaborate proof sources in dependency order into an empty build directory.

Use --core for the finite result (Lean's standard distribution suffices).
For real supremum and graph theorems --mathlib points to a prepared pinned checkout.
"""
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "src"
MATHLIB = "905b95818eb32af7874a58b427f50c1711a5e96c"
LEAN_VERSION = "4.32.2"
IMPORT = re.compile(r"^(?:public\s+)?import\s+([A-Za-z0-9_.]+)", re.M)

def modules(target):
    files = {p.stem: p for p in SRC.glob("*.lean")}
    order, seen = [], set()
    def visit(name):
        if name not in seen:
            seen.add(name)
            for dep in IMPORT.findall(files[name].read_text()):
                if dep in files:
                    visit(dep)
            order.append(name)
    visit(target)
    return order

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--core", action="store_true", help="kernel proof of the concrete Fin M physical encoder")
    ap.add_argument("--mathlib", type=Path, help="path to the pinned mathlib git checkout with cache installed")
    ap.add_argument("--build-dir", type=Path, help="new or empty directory for objects and verification logs")
    ap.add_argument("--lean", default="lean", help="Lean 4 executable (default: lean on PATH)")
    args=ap.parse_args()
    lean=shutil.which(args.lean)
    if not lean:
        sys.exit("Lean 4.32.2 is required, see README.md")
    version=subprocess.check_output([lean,"--version"], text=True).strip()
    if f"version {LEAN_VERSION}," not in version:
        sys.exit("Expected Lean "+LEAN_VERSION+", got "+version)
    out=args.build_dir.resolve() if args.build_dir else Path(tempfile.mkdtemp(prefix="c7-lean-replay-"))
    if out.exists() and any(out.iterdir()):
        sys.exit("Use an empty build directory for an independent replay")
    out.mkdir(parents=True,exist_ok=True)
    env=os.environ.copy()
    env["PATH"]=str(Path(lean).parent)+os.pathsep+env.get("PATH","")
    search=[str(out)]
    if not args.core:
        math=args.mathlib.resolve() if args.mathlib else ROOT/".lake"/"packages"/"mathlib"
        rev=subprocess.check_output(["git","-C",str(math),"rev-parse","HEAD"],text=True).strip()
        if rev!=MATHLIB:
            sys.exit("Wrong mathlib revision: "+rev)
        lake=shutil.which("lake", path=env["PATH"])
        if not lake:
            sys.exit("Lake from the Lean distribution is required for the mathlib environment")
        math_env=subprocess.check_output([lake,"env","printenv","LEAN_PATH"],cwd=math,env=env,text=True).strip()
        search += [str((math/p).resolve()) for p in math_env.split(os.pathsep) if p]
    env["LEAN_PATH"]=os.pathsep.join(search)
    order=modules("CertificateCore" if args.core else "FinalAudit")
    start=time.monotonic()
    print(version, flush=True)
    print(f"Building {len(order)} proof modules from source", flush=True)
    with (out/"verification.log").open("w",encoding="utf-8") as log:
        log.write(version+"\n")
        for name in order:
            t=time.monotonic()
            run=subprocess.run([lean,"-o",str(out/(name+".olean")),name+".lean"],
                text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env,cwd=SRC)
            line=f"{name}: {time.monotonic()-t:.2f}s"
            print(line,flush=True)
            log.write(line+"\n"+run.stdout); log.flush()
            if run.returncode or "declaration uses 'sorry'" in run.stdout:
                print(run.stdout, file=sys.stderr)
                sys.exit(f"Lean check failed at {name}")
            if name in {"CertificateCore","Certificate","FinalAudit"}:
                print(run.stdout, end="", flush=True)
        elapsed=time.monotonic()-start
        done=f"PASS: {len(order)} modules from an empty build directory; {elapsed:.2f}s"
        print(done,flush=True); log.write(done+"\n")

if __name__=="__main__":
    main()
