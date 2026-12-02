import DAGCertified

namespace C7DAG

/-- Unweighted list of precisely the published rectangles. The pair consists of
a parent number and the original absolute tail-triple identifier. -/
def publicRows : List (Nat × Nat) :=
  (List.range parents.length).flatMap fun i => (children i).map (i,·)

def rectangleWeight (r : Nat × Nat) : Nat :=
  ((List.range 10).map (fun c => tokenWeight (wordPort r.1 r.2 c))).prod

theorem total_width : ((List.range 10).map (fun c => widths.getD c 0)).sum = 700 :=
  by decide +kernel

theorem mem_publicRows {i t : Nat} :
    (i,t) ∈ publicRows ↔ i < parents.length ∧ t ∈ children i := by
  constructor
  · intro h
    obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨u,hu,h⟩ := List.mem_map.mp hm
    cases h
    exact ⟨List.mem_range.mp hj, hu⟩
  · rintro ⟨hi,ht⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨t,ht,rfl⟩⟩

theorem publicRows_nodup : publicRows.Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i hi
    exact List.pairwise_map.mpr ((children_nodup (List.mem_range.mp hi)).imp
      (fun h eq => h (congrArg Prod.snd eq)))
  · apply List.nodup_range.imp
    intro i j hij a ha b hb eq
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
    exact hij (congrArg Prod.fst eq)

theorem rectangleWeight_eq (i t : Nat) :
    rectangleWeight (i,t) = prefixWeight (parentAt i) * tailWeight t := by
  unfold rectangleWeight
  rw [show List.range 10 = List.range 7 ++ (List.range 3).map (7+·) by decide]
  rw [List.map_append,List.prod_append,List.map_map]
  unfold prefixWeight tailWeight
  congr 1

private theorem sum_scaled {α : Type} (xs : List α) (k : Nat) (f : α → Nat) :
    (xs.map (fun x => k*f x)).sum = k*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Nat.mul_add]

theorem children_volume (i : Nat) :
    ((children i).map (fun t => rectangleWeight (i,t))).sum = rowVolume (parentAt i) := by
  simp only [rectangleWeight_eq, sum_scaled]
  rfl

private theorem sum_over_parents (indices : List Nat) :
    (((indices.flatMap (fun i => (children i).map (i,·))).map rectangleWeight).sum) =
      (indices.map (fun i => rowVolume (parentAt i))).sum := by
  induction indices with
  | nil => simp
  | cons i is ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
    rw [List.map_map]
    exact congrArg (· + _) (children_volume i)

private theorem recover (xs : List Nat) :
    (List.range xs.length).map (fun i => xs[i]?.getD 0) = xs := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getElem?_eq_getElem h₂]

theorem publicRows_mass : (publicRows.map rectangleWeight).sum = claimedMass := by
  rw [publicRows,sum_over_parents]
  have hm := congrArg (List.map rowVolume) (recover parents)
  simp only [List.map_map,Function.comp_def] at hm
  change ((List.range parents.length).map (fun i => rowVolume (parents[i]?.getD 0))).sum = _
  rw [hm]
  exact total_volume

theorem publicRows_length : publicRows.length = 22001 := by
  rw [publicRows,List.length_flatMap]
  simp only [List.length_map]
  have hn := congrArg (List.map numChildren) (recover parents)
  simp only [List.map_map,Function.comp_def] at hn
  change ((List.range parents.length).map (fun i => numChildren (parents[i]?.getD 0))).sum = _
  rw [hn]
  exact number_of_rectangles

theorem publicRows_pair_count :
    publicRows.length * (publicRows.length - 1) / 2 = 242011000 := by
  rw [publicRows_length]

#print axioms publicRows_nodup
#print axioms publicRows_mass
#print axioms publicRows_length

end C7DAG
