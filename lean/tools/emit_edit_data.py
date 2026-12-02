#!/usr/bin/env python3
"""Exact transcription of the 544 signed input lines and auxiliary kernel-checkable views."""
import argparse, importlib.util
from pathlib import Path

def main():
    p=argparse.ArgumentParser()
    p.add_argument("data",type=Path);p.add_argument("out",type=Path)
    a=p.parse_args()
    spec=importlib.util.spec_from_file_location("emit_ten",Path(__file__).with_name("emit_ten.py"))
    gen=importlib.util.module_from_spec(spec);spec.loader.exec_module(gen)
    s,old,raw,rects=gen.read(a.data)
    s["Z"]=(s["N"]-{4092,15643})|{6494,15685}
    old["Z"]=set(map(gen.trans,s["Z"]))
    support=sorted(set.union(*old.values(),set(x for _,pairs in raw.items() for x,_ in pairs),
                            set(x for xs,ys in rects for x in xs)))
    L=["/- Inan's CC BY 4.0 exchange lines in their original order; other tables are hints checked in Lean. -/",
       "import TenCore", "namespace C7Ten", "open C7Geo", "set_option maxRecDepth 30000",
       "set_option maxHeartbeats 20000000",
       "def transformedBits : Label → Nat"]
    for c in "BNADOHVZ": L.append(f"  | .{c} => {gen.word_bits(old[c]):#x}")
    L+=["theorem transformed_exact (a : Label) : transformedBits a = bitList ((row a).map imageT) := by",
        "  cases a <;> decide +kernel"]
    for name,sign in (("removed","-"),("inserted","+")):
        L.append(f"def {name} : List (Nat × Nat) := ["+",".join(f"({x},{y})" for x,y in raw[sign])+"]")
    L+=["def labelsBO : List (Label × Label) := [(.B,.B),(.H,.D),(.V,.A),(.D,.V),(.A,.H),(.O,.N),(.N,.O)]",
        "def coreBits (x : Nat) (rs : List (Label × Label)) : Nat :=",
        "  (rs.map (fun ab => if (transformedBits ab.1).testBit x then transformedBits ab.2 else 0)).foldr (· ||| ·) 0",
        "def editedBits (x : Nat) (ps : List (Nat × Nat)) : Nat :=",
        "  bitList ((ps.filter (fun p => p.1 == x)).map Prod.snd)",
        "def afterEdits (x : Nat) : Nat :=",
        "  let base := coreBits x labelsBO",
        "  (base ^^^ (base &&& editedBits x removed)) ||| editedBits x inserted"]
    cs=[f"support{i//48}" for i in range(0,len(support),48)]
    for i,name in enumerate(cs):
        L.append(f"def {name} : List Nat := "+gen.lit(support[48*i:48*(i+1)]))
    L+=["def support : List Nat := ["+",".join(cs)+"].flatten",
        f"def supportBits : Nat := {gen.word_bits(support):#x}",
        "theorem supportBits_eq : supportBits = bitList support := by decide +kernel",
        "theorem lines_exact : removed.length=272 ∧ inserted.length=272 ∧ removed.Nodup ∧ inserted.Nodup := by",
        "  decide +kernel", "end C7Ten"]
    (a.out/"TenEditData.lean").write_text("\n".join(L)+"\n")
    H=["import TenResult","import TenEditData","namespace C7Ten","open C7Geo",
       "set_option maxRecDepth 30000","set_option maxHeartbeats 20000000"]
    for name in cs:
        H.append(f"theorem {name}_check : {name}.all (fun x => fibre x rects == afterEdits x) = true := by decide +kernel")
    H+=["theorem support_check : support.all (fun x => fibre x rects == afterEdits x) = true := by",
        "  simp only [support, List.all_flatten, List.all_cons, List.all_nil, Bool.and_true, "+
        ", ".join(n+"_check" for n in cs)+"]",
        "end C7Ten"]
    (a.out/"TenEditChecks.lean").write_text("\n".join(H)+"\n")
if __name__=="__main__": main()
