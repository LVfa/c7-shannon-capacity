/-
Count on a fixed-width physical alphabet for any ordinary tree with that many
blocks, including the actual neutral family. SPDX-License-Identifier: MIT
-/
import ParityPhysical
import PhysicalCount
namespace C7Parity
open C7Sides
set_option autoImplicit false

def physRowAt (n : Nat) (t : Tree) (tag : Tag) (w : C7.Word n) : Prop :=
  ∃ ys, t.mem baseNat tag ys ∧ pack n ys = w

theorem bookPartCount (t : Tree) (k : Nat) (hk : t.blocks = k) (b : Book)
    (ok : (entries b).Pairwise (WordSep k)) (f : Bool) :
    C7Rec.Count (C7Rec.part (mkSide k b ok) (physRowAt (5*k) t .n) f)
      (if f then (b.count k).avoid else (b.count k).total - (b.count k).avoid) := by
  subst k
  exact ⟨physPart _ b f,phys_part_nodup ok f,
    by cases f <;> first | exact (sizes _ b).2.2 | exact (sizes _ b).2.1,
    phys_part_iff t b ok f⟩

theorem bookPartCount_of_counts (t : Tree) (k : Nat) (hk : t.blocks = k) (b : Book)
    (ok : (entries b).Pairwise (WordSep k)) (f : Bool)
    (h : (b.count k).total = sideJ k ∧ (b.count k).avoid = sideQ k) :
    C7Rec.Count (C7Rec.part (mkSide k b ok) (physRowAt (5*k) t .n) f)
      (if f then sideQ k else sideJ k - sideQ k) := by
  rw [← h.1, ← h.2]
  exact bookPartCount t k hk b ok f

end C7Parity
#print axioms C7Parity.bookPartCount
