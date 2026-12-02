/- Exact equality of the physical fifteen-fibre code with the signed public exchange. -/
import TenEditChecks

namespace C7Ten
open C7Geo

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def Original (p : Nat × Nat) : Prop := ∃ ab ∈ labelsBO,
  p.1 ∈ (row ab.1).map imageT ∧ p.2 ∈ (row ab.2).map imageT

theorem transformed_at (a : Label) (x : Nat) :
  (transformedBits a).testBit x = true ↔ x ∈ (row a).map imageT := by
  rw [transformed_exact, bitList_mem]

theorem gated_bit (b : Bool) (n y : Nat) :
    (if b then n else 0).testBit y = true ↔ b = true ∧ n.testBit y = true := by cases b <;> simp

theorem core_spec (rs : List (Label × Label)) (x y : Nat) :
    (coreBits x rs).testBit y = true ↔
      ∃ ab ∈ rs, x ∈ (row ab.1).map imageT ∧ y ∈ (row ab.2).map imageT := by
  induction rs with
  | nil => simp [coreBits]
  | cons ab rs ih =>
    change ((if (transformedBits ab.1).testBit x then transformedBits ab.2 else 0) |||
        coreBits x rs).testBit y = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true_iff, gated_bit, transformed_at, transformed_at, ih]
    constructor
    · rintro (hh | ⟨cd,hcd,hh⟩)
      · exact ⟨ab, by simp, hh⟩
      · exact ⟨cd, List.mem_cons_of_mem ab hcd, hh⟩
    · rintro ⟨cd,hcd,hh⟩
      rcases List.mem_cons.mp hcd with eq | hcd
      · subst cd; exact Or.inl hh
      · exact Or.inr ⟨cd,hcd,hh⟩

theorem edit_spec (ps : List (Nat × Nat)) (x y : Nat) :
    (editedBits x ps).testBit y = true ↔ (x,y) ∈ ps := by
  rw [editedBits, bitList_mem, List.mem_map]
  constructor
  · rintro ⟨⟨u,v⟩,hu,hv⟩
    rcases List.mem_filter.mp hu with ⟨hm,eq⟩
    have e : u = x := beq_iff_eq.mp eq
    have f : v = y := hv
    simpa [e,f] using hm
  · intro h
    exact ⟨(x,y),List.mem_filter.mpr ⟨h, by simp⟩,rfl⟩

theorem after_spec (x y : Nat) :
    (afterEdits x).testBit y = true ↔ ((Original (x,y) ∧ (x,y) ∉ removed) ∨ (x,y) ∈ inserted) := by
  rw [afterEdits, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
  change _ ↔ (((∃ ab ∈ labelsBO, x ∈ (row ab.1).map imageT ∧ y ∈ (row ab.2).map imageT) ∧ _) ∨ _)
  rw [← core_spec, ← edit_spec, ← edit_spec]
  cases (coreBits x labelsBO).testBit y <;>
    cases (editedBits x removed).testBit y <;> cases (editedBits x inserted).testBit y <;> decide

theorem code_supported (x y : Nat) (h : (x,y) ∈ code) : x ∈ support := by
  have hc : rects.all (fun r => r.left.words.all (fun z => supportBits.testBit z)) = true := by decide +kernel
  obtain ⟨r,hr,hp⟩ := List.mem_flatMap.mp h
  have hx := ((rect_mem r (x,y)).mp hp).1
  have bit := List.all_eq_true.mp (List.all_eq_true.mp hc r hr) x hx
  simpa [supportBits_eq, bitList_mem] using bit

theorem original_supported (x y : Nat) (h : Original (x,y)) : x ∈ support := by
  have hc : labelsBO.all (fun ab => (transformedBits ab.1 &&& supportBits) == transformedBits ab.1) = true := by decide +kernel
  obtain ⟨ab,hab,hx,_⟩ := h
  have he := beq_iff_eq.mp (List.all_eq_true.mp hc ab hab)
  have bit := congrArg (fun n : Nat => n.testBit x) he
  have hx' := (transformed_at ab.1 x).mpr hx
  simp only [Nat.testBit_and,hx', Bool.true_and] at bit
  simpa [supportBits_eq, bitList_mem] using bit

theorem inserted_supported (x y : Nat) (h : (x,y) ∈ inserted) : x ∈ support := by
  have hc : inserted.all (fun p => supportBits.testBit p.1) = true := by decide +kernel
  have bit := List.all_eq_true.mp hc _ h
  simpa [supportBits_eq, bitList_mem] using bit

/-- Equality of sets for all natural-coordinate pairs, hence in particular all 10-words. -/
theorem exact_update (p : Nat × Nat) :
    p ∈ code ↔ (Original p ∧ p ∉ removed) ∨ p ∈ inserted := by
  rcases p with ⟨x,y⟩
  by_cases hx : x ∈ support
  · have he := beq_iff_eq.mp (List.all_eq_true.mp support_check x hx)
    change (x,y) ∈ whole rects ↔ _
    rw [← fibre_spec rects valids, he, after_spec]
  · constructor
    · intro h; exact False.elim (hx (code_supported x y h))
    · rintro (⟨h,_⟩|h)
      · exact False.elim (hx (original_supported x y h))
      · exact False.elim (hx (inserted_supported x y h))

theorem removal_was_present (p : Nat × Nat) (hp : p ∈ removed) : Original p := by
  have h : removed.all (fun p => (coreBits p.1 labelsBO).testBit p.2) = true := by decide +kernel
  exact (core_spec labelsBO p.1 p.2).mp (List.all_eq_true.mp h p hp)

theorem insertion_was_fresh (p : Nat × Nat) (hp : p ∈ inserted) : ¬ Original p := by
  have h : inserted.all (fun p => !(coreBits p.1 labelsBO).testBit p.2) = true := by decide +kernel
  intro h'
  have hn := List.all_eq_true.mp h p hp
  have hb := (core_spec labelsBO p.1 p.2).mpr h'
  simp [hb] at hn

end C7Ten
