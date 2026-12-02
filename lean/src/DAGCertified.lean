import DAGFacts
import DAGCoverage

namespace C7DAG

set_option maxRecDepth 30000

theorem checked_node {i : Nat} (hi : i < ops.size) : nodeOK i = true :=
  List.all_eq_true.mp all_nodes_checked i (List.mem_range.mpr hi)

theorem checked_token {x : Nat} (hx : x < tokens.size) : tokenOK x = true :=
  List.all_eq_true.mp all_tokens_checked x (List.mem_range.mpr hx)

theorem apart_is_recursive {x y : Nat} (hx : x < tokens.size) (hy : y < tokens.size) :
    apart x y = computedApart x y := by
  have h := List.all_eq_true.mp all_token_edges_checked x (List.mem_range.mpr hx)
  exact beq_iff_eq.mp (List.all_eq_true.mp h y (List.mem_range.mpr hy))

theorem cross_is_universal {u v : Nat} (hu : u < templates.size) (hv : v < templates.size) :
    cross u v = computedCross u v := by
  have h := List.all_eq_true.mp all_cross_edges_checked u (List.mem_range.mpr hu)
  exact beq_iff_eq.mp (List.all_eq_true.mp h v (List.mem_range.mpr hv))

theorem parent_count : parents.length = 2401 := by decide +kernel
theorem slots_complete : (columns.map Col.slot) = List.range 8 := by decide +kernel

private theorem checked_parent {i : Nat} (hi : i < parents.length) :
    rowOK 2401 i (parentAt i) = true := by
  simpa [parentAt] using read_checked_row all_parents_checked hi

private theorem slot_present {k : Nat} (hk : k < 8) : ∃ c ∈ columns, c.slot = k := by
  apply List.mem_map.mp
  rw [slots_complete]
  exact List.mem_range.mpr hk

private theorem parent_field_valid {i k : Nat} (hi : i < parents.length) (hk : k < 8) :
    if k < 7 then
      field (parentAt i) k < tokens.size ∧
        tokenWidth (field (parentAt i) k) = widths.getD k 0
    else field (parentAt i) k < templates.size := by
  obtain ⟨c,cm,cs⟩ := slot_present hk
  have hr := checked_parent hi
  unfold rowOK at hr
  simp only [Bool.and_eq_true] at hr
  have hm := List.all_eq_true.mp hr.1 c cm
  obtain ⟨he,ht⟩ := chosen_mem hm
  have hc := List.all_eq_true.mp all_columns_checked c cm
  simp only [columnOK, Bool.and_eq_true] at hc
  have hentry := List.all_eq_true.mp hc.2 _ he
  simp only [Bool.and_eq_true] at hentry
  replace hentry := hentry.2
  rw [ht,cs] at hentry
  by_cases hb : k < 7
  · simpa only [hb,if_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using hentry
  · simpa only [hb,if_false,decide_eq_true_eq] using hentry

private theorem template_valid {i : Nat} (hi : i < parents.length) :
    field (parentAt i) 7 < templates.size := by
  simpa using parent_field_valid hi (k := 7) (by decide)

theorem checked_template {u : Nat} (hu : u < templates.size) : templateOK u = true :=
  List.all_eq_true.mp all_templates_checked u (List.mem_range.mpr hu)

theorem children_nodup {i : Nat} (hi : i < parents.length) : (children i).Nodup := by
  have h := checked_template (template_valid hi)
  simp only [templateOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

private theorem child_valid {i s : Nat} (hi : i < parents.length) (hs : s ∈ children i) :
    s < tailTriples.size := by
  have h := checked_template (template_valid hi)
  simp only [templateOK, Bool.and_eq_true] at h
  have ht := List.all_eq_true.mp h.2 s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  exact ht.1

theorem rectangle_slots {i s c : Nat} (hi : i < parents.length) (hs : s ∈ children i)
    (hc : c < 10) :
    wordPort i s c < tokens.size ∧ tokenWidth (wordPort i s c) = widths.getD c 0 := by
  by_cases h : c < 7
  · simpa [wordPort,h] using parent_field_valid hi (k := c) (by omega)
  · have htail := List.all_eq_true.mp all_tails_checked s (List.mem_range.mpr (child_valid hi hs))
    have hk : c-7 < 3 := by omega
    have hslot := List.all_eq_true.mp htail (c-7) (List.mem_range.mpr hk)
    have hadd : 7+(c-7)=c := by omega
    simpa [wordPort,h,hadd] using hslot

private theorem template_inside {i s t : Nat} (hi : i < parents.length) (hs : s ∈ children i)
    (ht : t ∈ children i) (hne : s ≠ t) : tailSep s t = true := by
  have h := checked_template (template_valid hi)
  simp only [templateOK, Bool.and_eq_true] at h
  have hx := List.all_eq_true.mp h.2 s hs
  simp only [Bool.and_eq_true] at hx
  have hy := List.all_eq_true.mp hx.2 t ht
  simpa [hne] using hy

private theorem lift_tail {i j s t : Nat} (h : tailSep s t = true) :
    ∃ c, c < 10 ∧ apart (wordPort i s c) (wordPort j t c) = true := by
  have ⟨k,hk,hb⟩ := List.any_eq_true.mp h
  have hk' := List.mem_range.mp hk
  refine ⟨7+k,by omega,?_⟩
  simpa [wordPort,show ¬ (7+k < 7) by omega] using hb

/-- Every ordered pair of different listed rectangles has at least one common
physical slot whose two tokens satisfy the verified recursive separator. -/
theorem rectanglesSeparated {i j s t : Nat} (hi : i < parents.length)
    (hj : j < parents.length) (hs : s ∈ children i) (ht : t ∈ children j)
    (hne : i ≠ j ∨ s ≠ t) :
    ∃ c, c < 10 ∧ apart (wordPort i s c) (wordPort j t c) = true := by
  by_cases hij : i = j
  · subst j
    exact lift_tail (template_inside hi hs ht (hne.resolve_left (by simp)))
  · obtain ⟨c,cm,hr⟩ := parent_cover_sound all_columns_checked (checked_parent hi)
      (checked_parent hj) (by rwa [← parent_count]) hij
    have cv := List.all_eq_true.mp all_columns_checked c cm
    simp only [columnOK, Bool.and_eq_true, decide_eq_true_eq] at cv
    by_cases hk : c.slot < 7
    · exact ⟨c.slot,by omega,by simpa [wordPort,slotRelation,hk] using hr⟩
    · have eq : c.slot = 7 := by omega
      simp only [slotRelation,eq,show ¬(7<7) by decide,if_false] at hr
      rw [cross_is_universal (template_valid hi) (template_valid hj)] at hr
      exact lift_tail (List.all_eq_true.mp (List.all_eq_true.mp hr s hs) t ht)

theorem rectangle_tokens_recursive {i j s t : Nat} (hi : i < parents.length)
    (hj : j < parents.length) (hs : s ∈ children i) (ht : t ∈ children j)
    (hne : i ≠ j ∨ s ≠ t) :
    ∃ c, c < 10 ∧ computedApart (wordPort i s c) (wordPort j t c) = true := by
  obtain ⟨c,hc,h⟩ := rectanglesSeparated hi hj hs ht hne
  exact ⟨c,hc,(apart_is_recursive (rectangle_slots hi hs hc).1 (rectangle_slots hj ht hc).1) ▸ h⟩

#print axioms rectanglesSeparated
#print axioms rectangle_tokens_recursive
#print axioms rectangle_slots
#print axioms children_nodup

end C7DAG
