#!/usr/bin/env python3
"""Emit proof terms of the weighted induction. Lean typechecks every reference and numeral."""
import argparse
import gzip
import json
from pathlib import Path

def emit(baseline, output):
    with gzip.open(baseline / "data" / "rectangles.json.gz", "rt") as stream:
        cert = json.load(stream)
    ops = cert["nodes"]
    widths = []
    used = set()
    for op in ops:
        if op[0] == "b":
            widths.append(5)
        elif op[0] == "f":
            widths.append(widths[op[1]])
        else:
            widths.append(widths[op[1]] + widths[op[2]])
        if op[0] == "h" and "flat" in op[4:]:
            used.add(op[1])
    header = """namespace C7Rec
open C7
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
"""
    def write(name, imports, body):
        target = output / (name+".lean")
        target.write_text("".join("import "+s+"\n" for s in imports) +
            "\n/- Generated from the public rectangle program; SPDX-License-Identifier: MIT -/\n" +
            header+"\n"+"\n".join(body)+"\nend C7Rec\n")
    def val(i):
        return f"(nodeWeight {i})"
    def nodeproof(i):
        return f"(nodeCount{i} I inputs)"
    base = ["""def nodeWeight (i : Nat) (p : Port) := C7DAG.value i p.val
def flatPartSize (blocks : Nat) (f : Bool) : Nat :=
  let jq := C7DAG.flatSides.getD blocks (0,0)
  if f then jq.2 else jq.1-jq.2
def ownSize (i : Nat) (f : Bool) : Nat :=
  if f then nodeWeight i 2 + nodeWeight i 3 else nodeWeight i 1

/-- Only the physically used side splits are required by this particular program. -/
structure CardinalInputs (I : Inputs) : Prop where
  seedCount (p : Port) : Count (I.seed.sets p) (nodeWeight 0 p)"""]
    for j in sorted(used):
        w=widths[j]
        base.append(f"  sideCount{j} (f : Bool) : Count (part (I.flat {w}) ((nd{j} I).sets 1) f) (flatPartSize {w//5} f)")
    write("CardInputs", ["PhysicalCount", "ConcreteNodes"], base)
    chunks=[]
    for i, op in enumerate(ops):
        part=i//28
        if len(chunks)==part:
            chunks.append([])
        body=chunks[part]
        op_type=op[0]
        title=f"theorem nodeCount{i} (I : Inputs) (inputs : CardinalInputs I) (p : Port) :\n    Count ((nd{i} I).sets p) (nodeWeight {i} p) := by"
        if op_type=="b":
            body.extend([title,"  exact inputs.seedCount p\n"])
        elif op_type=="f":
            x=op[1]
            body.extend([f"private theorem weights{i} : ∀ p : Port, nodeWeight {i} p = nodeWeight {x} (swap p) := by decide +kernel",
                title,f"  rw [weights{i}]\n  exact nodeCount{x} I inputs (swap p)\n"])
        else:
            l,r0=op[1:3]
            src=op[3] if op_type=='h' else l
            modes=op[4:] if op_type=='h' else ["own","own"]
            def side(m):
                if m=='own':
                    return f"(ownSize {l})",f"(own_count (nd{l} I) {val(l)} {nodeproof(l)})"
                return f"(flatPartSize {widths[l]//5})",f"(inputs.sideCount{l})"
            (hc,hp),(vc,vp)=map(side,modes)
            # The source guard is proof-irrelevant. Synthesize its shared equality
            # from the concrete constructor's existing choice (generated name below).
            sidearg=lambda m: str(m=='flat').lower()
            body.extend([f"private theorem weights{i} : ∀ p : Port, nodeWeight {i} p = buildWeight {val(l)} {val(src)} {val(r0)} {hc} {vc} p := by decide +kernel",
              title,f"  rw [weights{i}]",f"  unfold nd{i}",
              f"  apply binary_count _ _ _ _ _ _ {val(l)} {val(src)} {val(r0)} {hc} {vc} {nodeproof(l)} {nodeproof(src)} {nodeproof(r0)} {hp} {vp}\n"])
    prev='CardInputs'
    for i,body in enumerate(chunks):
        name=f"NodeCard{i:02d}"
        write(name,[prev],body)
        prev=name
    t=["theorem token_counts (I : Inputs) (inputs : CardinalInputs I) : (t : Fin 87) → Count (token I t).points (C7DAG.tokenWeight t.val)"]
    for i,(rep,label) in enumerate(cert["tokens"]):
        a="BNADOHV".index(label)
        ids=cert["representations"][rep]
        if len(ids)==1:
            j=ids[0]
            exp=f"nodeWeight {j} {a}"
            proof=f"nodeCount{j} I inputs {a}"
        else:
            l,m,n=ids
            exp=f"triWeight {val(l)} {val(m)} {val(n)} {a}"
            proof=f"tri_card (nd{l} I) (nd{m} I) (nd{n} I) {val(l)} {val(m)} {val(n)} {nodeproof(l)} {nodeproof(m)} {nodeproof(n)} {a}"
        t.extend([f"  | {i} => by",f"    have e : C7DAG.tokenWeight {i} = {exp} := by decide +kernel",f"    rw [show C7DAG.tokenWeight (Fin.val ({i} : Fin 87)) = {exp} from e]", f"    exact {proof}"])
    t.append("  | ⟨x+87,h⟩ => False.elim (by omega)")
    t.append("\n#print axioms token_counts")
    write("TokenCount",[prev],t)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("baseline",type=Path)
    p.add_argument("output",type=Path)
    args=p.parse_args()
    emit(args.baseline,args.output)
