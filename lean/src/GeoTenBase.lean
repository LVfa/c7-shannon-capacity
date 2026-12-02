/- From an exact list of physical two-block points to its parity-split side gadget.
   SPDX-License-Identifier: MIT -/
import GeoPhysical
import TenCore
import ParityPhysical

namespace C7Geo
open C7Parity C7Rec

/-- Fixed physical order: the first input fills coordinates 0–4. -/
def bothBlocks (n : Nat) (z : Nat × Nat) : C7.Word n :=
  C7Parity.pack n [z.1,z.2]

theorem bothBlocks_sep {n : Nat} (width : n = 10) {p q : Nat × Nat} (h : C7Ten.PairSep p q) :
    C7.Separated (bothBlocks n p) (bothBlocks n q) := by
  apply (C7Parity.apart_pack (xs := [p.1,p.2]) (ys := [q.1,q.2])
    (by simp [width]) (by simp [width])).1
  intro hn
  rcases h with hp | hq
  · exact C7Parity.nearN_of_apartB hp hn.1
  · exact C7Parity.nearN_of_apartB hq hn.2.1

def pairSideAt (n : Nat) (width : n = 10) (xs : List (Nat × Nat)) (h : xs.Pairwise C7Ten.PairSep) :
    C7Rec.Side n where
  points w := w ∈ xs.map (bothBlocks n)
  indep := C7Parity.pw_indep (List.pairwise_map.mpr (h.imp (fun e => bothBlocks_sep width e)))

theorem pairSide_count {n : Nat} (width : n = 10) (xs : List (Nat × Nat)) (ok : xs.Pairwise C7Ten.PairSep) :
    Count (pairSideAt n width xs ok).points xs.length := by
  refine ⟨xs.map (bothBlocks n),?_,by simp,fun _ => Iff.rfl⟩
  apply List.pairwise_map.mpr
  apply ok.imp
  intro x y e eq
  exact C7.separated_irrefl _ (eq ▸ bothBlocks_sep width e)

def pairPartWords (n : Nat) (xs : List (Nat × Nat)) (far : Bool) : List (C7.Word n) :=
  (xs.filter (fun p => C7Ten.outside p == far)).map (bothBlocks n)

theorem pairPart_mem (t : Tree) (ht : t.blocks = 2) (xs : List (Nat × Nat))
    (ok : xs.Pairwise C7Ten.PairSep) (far : Bool) (w : C7.Word (5*t.blocks)) :
    w ∈ pairPartWords _ xs far ↔
      part (pairSideAt _ (by rw [ht]) xs ok) (physRow t .n) far w := by
  have good (p : Nat × Nat) : C7Ten.outside p = true ↔ avoids (physRow t .n) (bothBlocks _ p) := by
    rw [C7Ten.outside, beq_iff_eq]
    exact ten_avoids t ht p.1 p.2
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨hin,he⟩ := List.mem_filter.mp hp
    have eq : C7Ten.outside p = far := beq_iff_eq.mp he
    have hw : (pairSideAt (5*t.blocks) (by rw [ht]) xs ok).points (bothBlocks _ p) :=
      List.mem_map.mpr ⟨p,hin,rfl⟩
    cases far with
    | true => exact ⟨hw,(good p).1 eq⟩
    | false => exact ⟨hw,fun hh => by rw [(good p).2 hh] at eq; contradiction⟩
  · intro h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (part_sub h)
    apply List.mem_map.mpr
    refine ⟨p,List.mem_filter.mpr ⟨hp,?_⟩,rfl⟩
    cases far with
    | true => simp [(good p).2 h.2]
    | false =>
      cases e : C7Ten.outside p with
      | false => rfl
      | true => exact (h.2 ((good p).1 e)).elim

theorem pairPart_count (t : Tree) (ht : t.blocks = 2) (xs : List (Nat × Nat))
    (ok : xs.Pairwise C7Ten.PairSep) (far : Bool) :
    Count (part (pairSideAt _ (by rw [ht]) xs ok) (physRow t .n) far)
      (if far then xs.countP C7Ten.outside else xs.length - xs.countP C7Ten.outside) := by
  refine ⟨pairPartWords _ xs far,?_,?_, pairPart_mem t ht xs ok far⟩
  · apply List.Sublist.nodup (List.Sublist.map _ List.filter_sublist)
    apply List.pairwise_map.mpr
    apply ok.imp
    intro p q h eq
    have width : 5*t.blocks = 10 := by rw [ht]
    exact C7.separated_irrefl _ (eq ▸ bothBlocks_sep width h)
  · have h := List.length_eq_countP_add_countP C7Ten.outside (l := xs)
    simp at h
    cases far <;> simp [pairPartWords, ← List.countP_eq_length_filter] <;> omega

#print axioms pairPart_count
end C7Geo
