#!/usr/bin/env python3
"""Transcribe the physical ten-coordinate exchange into 15 nonempty product fibres."""
from __future__ import annotations
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
import argparse, hashlib, json

LABELS="BNADOHV"
ORDINARY=("BB","HD","VA","DV","AH","ON","NO")

@lru_cache(None)
def digits(x):
    return tuple((x//7**i)%7 for i in range(5))

def near(x,y):
    return all((a-b)%7 in (0,1,6) for a,b in zip(digits(x),digits(y)))

def trans(x):
    a,b,c,d,e=digits(x)
    return sum((v%7)*7**i for i,v in enumerate((2-b,d,a,2-c,e)))

def word_bits(xs):
    return sum(1<<x for x in set(xs))

def read(data):
    seed=json.loads((data/"bpz_seed.json").read_bytes())
    O={c for c,_ in seed["private_pairs"]}
    H,V,X=map(set,(seed["PH"],seed["PV"],seed["X"]))
    A={x for x in X if any(near(x,v) for v in V)}
    D={x for x in X if any(near(x,h) for h in H)}
    s={"B":set(seed["I0"])-O,"N":X-A-D,"A":A,"D":D,"O":O,"H":H,"V":V}
    old={a:set(map(trans,xs)) for a,xs in s.items()}
    raw={"-":[],"+":[]}
    for line in (data/"exchanges.txt").read_text().splitlines():
        if line and not line.startswith("#"):
            sign,x,y=line.split()
            raw[sign].append((int(x),int(y)))
    fibres=defaultdict(set)
    for a,b in ORDINARY:
        for x in old[a]:
            fibres[x].update(old[b])
    for x,y in raw["-"]:
        fibres[x].remove(y)
    for x,y in raw["+"]:
        assert y not in fibres[x]
        fibres[x].add(y)
    grouped=defaultdict(list)
    for x,ys in fibres.items():
        if ys:
            grouped[tuple(sorted(ys))].append(x)
    rects=sorted((tuple(sorted(xs)),ys) for ys,xs in grouped.items())
    return s,old,raw,rects

def lit(xs):return "["+",".join(map(str,xs))+"]"

def gen_result(s,rects,out):
    axes=sorted(set(xs for r in rects for xs in r))
    p=[]
    lines=["/- CC BY 4.0: Emirhan Inan's ten-coordinate exchange of the BPZ/Gao ordinary code;",
           "   the 15-fibre grouping and checked metadata are a representation change. -/",
           "import TenCore","namespace C7Ten","open C7Geo","set_option maxRecDepth 20000",
           "set_option maxHeartbeats 20000000"]
    @lru_cache(None)
    def m(x):
        return int(any(near(x,n) for n in s["N"])) + 2*int(any(near(x,n) for n in s["A"]|s["D"]))
    for i,xs in enumerate(axes):
        cols=[[sum(1<<j for j,x in enumerate(xs) if (d-digits(x)[k])%7 in (0,1,6))
               for d in range(7)] for k in range(5)]
        counts=[sum((z&m(x))==0 for x in xs) for z in range(4)]
        lines.extend([f"def axis{i} : Axis :=",
          "  ⟨"+lit(xs)+", ["+", ".join(lit(hex(c) for c in col) for col in cols)+"],",
          "   (fun m => ("+lit(counts)+f" : List Nat).getD m 0), {hex(word_bits(xs))}⟩",
          f"theorem axis{i}_valid : axis{i}.Valid := by",
          "  constructor",
          "  · unfold Axis.goodCols; decide +kernel",
          "  · unfold Axis.goodSelf; decide +kernel",
          "  · unfold Axis.goodCount; decide +kernel",
          "  · decide +kernel","  · decide +kernel"])
    for j,(xs,ys) in enumerate(rects):
        a,b=axes.index(xs),axes.index(ys)
        lines.extend([f"def r{j} : Rect := ⟨axis{a},axis{b}⟩",
                      f"theorem r{j}_ok : r{j}.Valid := ⟨axis{a}_valid,axis{b}_valid⟩"])
        p.append(f"r{j}_ok")
    lines.extend(["def rects : List Rect := ["+",".join(f"r{i}" for i in range(len(rects)))+"]",
          "def code := whole rects",
          "theorem valids : ∀ r ∈ rects, r.Valid := by",
          "  simp only [rects, List.forall_mem_cons]",
          "  exact ⟨"+",".join(p)+", by simp⟩",
          "theorem rects_pairwise : rects.Pairwise (fun a b => a.far b = true) := by",
          "  decide +kernel",
          "theorem code_independent : code.Pairwise PairSep := whole_independent rects valids rects_pairwise",
          "theorem code_nodup : code.Nodup := whole_nodup rects code_independent",
          "theorem code_bounded (p : Nat × Nat) (hp : p ∈ code) : p.1 < 7^5 ∧ p.2 < 7^5 :=",
          "  whole_bounded rects valids p hp",
          "theorem code_size : code.length = 134753 := by",
          "  rw [code, whole_length]; decide +kernel",
          "theorem code_outside : code.countP outside = 27512 := by",
          "  rw [code, whole_avoid rects valids]; decide +kernel",
          "end C7Ten"])
    (out/"TenResult.lean").write_text("\n".join(lines)+"\n")
def main():
    p=argparse.ArgumentParser()
    p.add_argument("data",type=Path)
    p.add_argument("out",type=Path)
    a=p.parse_args()
    s,old,raw,rects=read(a.data)
    gen_result(s,rects,a.out)
    assert len(rects)==15
    print(f"{len(rects)} nonempty rectangles; {sum(len(x)*len(y) for x,y in rects)} pairs of 5-words.")
    print(hashlib.sha256((a.data/"exchanges.txt").read_bytes()).hexdigest(),"exchanges.txt")
if __name__=="__main__":
    main()
