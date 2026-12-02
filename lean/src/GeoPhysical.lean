/- Actual five-coordinate seed as a seven-family physical gadget.
   SPDX-License-Identifier: MIT -/
import GeoSeed
import PhysicalCount

namespace C7Geo

theorem separated_iff (x y : Nat) :
    C7.Separated (digit x) (digit y) ↔ apartB x y = true := by
  rw [apartB_iff]
  have eqv : ∀ a b : Fin 7, C7.Far a b ↔ 2 ≤ (a.val + 7 - b.val) % 7 ∧
      (a.val + 7 - b.val) % 7 ≤ 5 := by
    unfold C7.Far
    decide +kernel
  exact exists_congr (fun i => eqv (digit x i) (digit y i))

def points (a : Label) (w : C7.Word 5) : Prop := ∃ x ∈ row a, digit x = w

theorem points_list (a : Label) (w : C7.Word 5) :
    w ∈ (row a).map digit ↔ points a w := List.mem_map

theorem points_pairwise (a : Label) : ((row a).map digit).Pairwise C7.Separated :=
  List.pairwise_map.mpr ((independent a).imp (fun h => (separated_iff _ _).2 h))

theorem points_indep (a : Label) : C7Rec.Indep (points a) := by
  intro u v hu hv ne
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ((points_list a _).mpr hu)
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ((points_list a _).mpr hv)
  by_cases lt : i < j
  · exact List.pairwise_iff_getElem.mp (points_pairwise a) _ _ _ _ lt
  · have neq : i ≠ j := by rintro rfl; exact ne rfl
    exact C7.separated_symm (List.pairwise_iff_getElem.mp (points_pairwise a) j i hj hi (by omega))

theorem points_cross {a b : Label} (h : edges a b = true) : C7Rec.Apart (points a) (points b) := by
  rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  exact (separated_iff _ _).2 (cross a b h hx hy)

theorem row_count (a : Label) : C7Rec.Count (points a) (rowSize a) := by
  refine ⟨(row a).map digit,?_,by simp [row_length],points_list a⟩
  apply (points_pairwise a).imp
  intro x y h eq
  subst y
  exact C7.separated_irrefl x h

def ofPort (p : C7Rec.Port) : Label :=
  #[Label.B,.N,.A,.D,.O,.H,.V].getD p.val .B

theorem port_edges (a b : C7Rec.Port) : C7Rec.rel a b = edges (ofPort a) (ofPort b) := by
  have raw : ∀ a b : C7Rec.Port, C7Rec.rel a b = edges (ofPort a) (ofPort b) := by decide +kernel
  exact raw _ _

def seed : C7Rec.Valid 5 where
  sets p := points (ofPort p)
  good := {
    inside := fun p => points_indep (ofPort p)
    across := fun a b hab => points_cross ((port_edges a b) ▸ hab)
  }

theorem seed_count (p : C7Rec.Port) :
    C7Rec.Count (seed.sets p) (C7DAG.seedSizes.getD p.val 0) := by
  have raw : ∀ p : C7Rec.Port, C7DAG.seedSizes.getD p.val 0 = rowSize (ofPort p) := by decide +kernel
  rw [raw p]
  exact row_count (ofPort p)

theorem near_physical (x y : Nat) : nearB x y = true ↔ ¬ C7.Separated (digit x) (digit y) := by
  rw [separated_iff]
  simp [apartB]

theorem sees_physical (a : Label) (x : Nat) :
    sees a x = true ↔ ∃ w, points a w ∧ ¬ C7.Separated (digit x) w := by
  rw [sees_iff]
  constructor
  · rintro ⟨y,hy,h⟩
    exact ⟨_,⟨y,hy,rfl⟩,(near_physical x y).1 h⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,h⟩
    exact ⟨y,hy,(near_physical x y).2 h⟩

theorem mask_even (x : Nat) : (mask x).testBit 0 = true ↔
    ∃ w, seed.sets 1 w ∧ ¬ C7.Separated (digit x) w := by
  change _ ↔ ∃ w, points .N w ∧ _
  rw [← sees_physical]
  unfold mask
  cases sees .N x <;> cases sees .A x <;> cases sees .D x <;> decide

theorem mask_odd (x : Nat) : (mask x).testBit 1 = true ↔
    ∃ w, (seed.sets 2 w ∨ seed.sets 3 w) ∧ ¬ C7.Separated (digit x) w := by
  have hval : (mask x).testBit 1 = (sees .A x || sees .D x) := by
    unfold mask
    cases sees .N x <;> cases sees .A x <;> cases sees .D x <;> decide
  rw [hval, Bool.or_eq_true, sees_physical, sees_physical]
  constructor
  · rintro (⟨w,hw,hn⟩|⟨w,hw,hn⟩)
    · exact ⟨w,Or.inl hw,hn⟩
    · exact ⟨w,Or.inr hw,hn⟩
  · rintro ⟨w,(ha|hd),hn⟩
    · exact Or.inl ⟨w,ha,hn⟩
    · exact Or.inr ⟨w,hd,hn⟩

#print axioms row_from_source
#print axioms independent
#print axioms cross
#print axioms colMask_correct
#print axioms imageT_apart
#print axioms imageStar_apart
#print axioms hist_correct
#print axioms seed
#print axioms seed_count
#print axioms mask_even
#print axioms mask_odd
end C7Geo
