#!/usr/bin/env python3
"""Replay two changed-coordinate controls using a completed local Lean build."""
import argparse
import os
import shutil
import subprocess
import sys
from pathlib import Path

root=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
p.add_argument("build",type=Path)
p.add_argument("--lean",default="lean")
args=p.parse_args()
env=os.environ.copy()
env["LEAN_PATH"]=str(args.build.resolve())
for name,code in [("SeedGood",0),("SeedMutation",1)]:
    run=subprocess.run([args.lean,name+".lean"],cwd=root,env=env,text=True,
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(name,"exit",run.returncode)
    print(run.stdout,end="")
    if run.returncode!=code:
        sys.exit("Unexpected Lean result")
    if code and run.stdout.count("is false")!=2:
        sys.exit("Lean did not reject both physical separator claims")
print("PASS: authentic pair separated; one-coordinate mutation correctly rejected.")
