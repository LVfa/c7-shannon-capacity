import DAGCheck

namespace C7DAG

set_option maxRecDepth 20000

theorem union_bit {α : Type} (xs : List α) (f : α → Nat) (j : Nat) :
    (unionMask xs f).testBit j = true ↔ ∃ a ∈ xs, (f a).testBit j = true := by
  induction xs with
  | nil => simp [unionMask]
  | cons a xs ih =>
    simp only [unionMask, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨b,hb,h⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨b, Or.inr hb, h⟩
    · rintro ⟨b,hb,h⟩
      rcases hb with rfl | hb
      · exact Or.inl h
      · exact Or.inr ⟨b,hb,h⟩

theorem chosen_mem {p i : Nat} {c : Col} (h : (chosen p c).mask.testBit i = true) :
    chosen p c ∈ c.cells ∧ (chosen p c).token = field p c.slot := by
  cases he : c.cells.find? (fun e => e.token == field p c.slot) with
  | none =>
    change (((c.cells.find? _).getD default).mask).testBit i = true at h
    rw [he] at h
    change Nat.testBit 0 i = true at h
    simp at h
  | some e =>
    exact ⟨by simpa [chosen,he] using List.mem_of_find?_eq_some he,
           by simpa [chosen,he] using List.find?_some he⟩

theorem read_checked_row {f : Nat → Nat → Bool} {xs : List Nat} {offset i : Nat}
    (h : allRows f offset xs = true) (hi : i < xs.length) :
    f (offset+i) (xs[i]?.getD 0) = true := by
  induction xs generalizing i offset with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [allRows, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have hx := ih h.2 (i := i) (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hx

/-- The compressed bitset criterion implies a concrete coordinate (or a tail-template
    separator). This proof does not assume symmetry of the relation or completeness of
    bits supplied by an external checker. -/
theorem parent_cover_sound {n i j p q : Nat}
    (hc : columns.all columnOK = true) (hp : rowOK n i p = true)
    (hq : rowOK n j q = true) (hj : j < n) (hij : i ≠ j) :
    ∃ c ∈ columns, slotRelation c.slot (field p c.slot) (field q c.slot) = true := by
  unfold rowOK at hp hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hp hq
  have tall := congrArg (fun x : Nat => x.testBit j) hp.2
  simp only [Nat.testBit_or, Nat.testBit_two_pow_of_ne hij,
             Bool.false_or, Nat.testBit_two_pow_sub_one, decide_eq_true hj] at tall
  obtain ⟨c,hcMem,hjhit⟩ := (union_bit _ _ _).mp tall
  have pair := (List.all_eq_true.mp hc) c hcMem
  unfold columnOK at pair
  simp only [Bool.and_eq_true] at pair
  have hall := pair.2
  have hpBit := (List.all_eq_true.mp hp.1) c hcMem
  have hqBit := (List.all_eq_true.mp hq.1) c hcMem
  obtain ⟨pe,pt⟩ := chosen_mem hpBit
  obtain ⟨qe,qt⟩ := chosen_mem hqBit
  have pentry := List.all_eq_true.mp hall _ pe
  simp only [Bool.and_eq_true, beq_iff_eq] at pentry
  rw [pentry.1.2] at hjhit
  obtain ⟨u,hu,hit⟩ := (union_bit _ _ _).mp hjhit
  by_cases hr : slotRelation c.slot (chosen p c).token u.token = true
  · simp [hr] at hit
    have uentry := List.all_eq_true.mp hall _ hu
    simp only [Bool.and_eq_true] at uentry
    have disjoint := List.all_eq_true.mp uentry.1.1 _ qe
    simp only [Bool.or_eq_true, beq_iff_eq] at disjoint
    rcases disjoint with eq | hz
    · exact ⟨c,hcMem,by simpa only [← pt,← qt,← eq] using hr⟩
    · have contra := congrArg (fun w : Nat => w.testBit j) hz
      simp [Nat.testBit_and,hit,hqBit] at contra
  · simp [hr] at hit

end C7DAG
