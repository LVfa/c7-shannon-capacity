/-
The book/row checks imply separation on actual C7 words. The mask partition is
the exact near/far partition against the ordinary physical neutral.
SPDX-License-Identifier: MIT
-/
import ParityCount
import PhysicalProduct

namespace C7Parity
open C7Sides
set_option autoImplicit false
set_option maxHeartbeats 5000000

/-- Physical digits, in the original order of the 5-blocks. The default is
irrelevant whenever the supplied length equality holds. -/
def pack (n : Nat) (xs : List Nat) : C7.Word n :=
  fun i => C7Geo.digit (xs.getD (i.val / 5) 0) ⟨i.val % 5,Nat.mod_lt _ (by decide)⟩

theorem aligned_iff {xs ys : List Nat} (h : xs.length = ys.length) :
    Aligned nearNat xs ys ↔ ∀ j, j < xs.length → nearNat (xs.getD j 0) (ys.getD j 0) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Aligned]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have hl : xs.length = ys.length := by simpa using h
      constructor
      · rintro ⟨hxy,ht⟩ j hj
        cases j with
        | zero => exact hxy
        | succ j =>
          simpa only [List.getD_cons_succ] using (ih hl).1 ht j (by simpa using hj)
      · intro ha
        exact ⟨ha 0 (by simp),(ih hl).2 (fun j hj =>
          by simpa only [List.getD_cons_succ] using ha (j+1) (by simpa using hj))⟩

theorem near_digit (a b : Fin 7) : C7Geo.closeDigit a b = true ↔ ¬ C7.Far a b := by
  have h : ∀ a b : Fin 7, C7Geo.closeDigit a b = true ↔ ¬ C7.Far a b := by unfold C7.Far; decide +kernel
  exact h a b

theorem pack_aligned {n : Nat} {xs ys : List Nat} (hx : 5*xs.length = n) (hy : 5*ys.length = n) :
    Aligned nearNat xs ys ↔ ¬ C7.Separated (pack n xs) (pack n ys) := by
  rw [aligned_iff (by omega)]
  constructor
  · intro h hs
    obtain ⟨i,hf⟩ := hs
    have hnear := (C7Geo.nearB_iff _ _).1 (h (i.val/5) (by have := i.isLt; omega))
    exact (near_digit _ _).1 (hnear ⟨i.val % 5,Nat.mod_lt _ (by decide)⟩) hf
  · intro no j hj
    apply (C7Geo.nearB_iff _ _).2
    intro d
    apply (near_digit _ _).2
    intro hf
    let i : Fin n := ⟨5*j+d.val, by have := d.isLt; omega⟩
    apply no
    refine ⟨i,?_⟩
    have hd : i.val / 5 = j := by change (5*j+d.val)/5 = j; have := d.isLt; omega
    have hm : (⟨i.val%5,Nat.mod_lt _ (by decide)⟩ : Fin 5) = d := by
      apply Fin.ext
      change (5*j+d.val)%5 = d.val
      have := d.isLt; omega
    simpa only [pack,hd,hm] using hf

theorem apart_pack {n : Nat} {xs ys : List Nat} (hx : 5*xs.length = n) (hy : 5*ys.length = n) :
    (¬ Aligned nearNat xs ys) ↔ C7.Separated (pack n xs) (pack n ys) := by
  rw [pack_aligned hx hy]
  exact Classical.not_not

def physRow (t : Tree) (tag : Tag) (w : C7.Word (5*t.blocks)) : Prop :=
  ∃ ys, t.mem baseNat tag ys ∧ pack (5*t.blocks) ys = w

theorem avoid_iff {t : Tree} {xs : List Nat} (h : xs.length = t.blocks) :
    (whole maskNat xs).away = true ↔ C7Rec.avoids (physRow t .n) (pack (5*t.blocks) xs) := by
  constructor
  · intro ha w hw
    obtain ⟨ys,ht,rfl⟩ := hw
    apply (apart_pack (congrArg (5*·) h) (congrArg (5*·) ((neutral_iff _ _ _).1 ht).1)).1
    intro hn
    have he := (mask_hits_neutral t h).2 ⟨ys,ht,hn⟩
    simp [Mask.away,he] at ha
  · intro ha
    cases e : (whole maskNat xs).has false with
    | false => simp [Mask.away,e]
    | true =>
      obtain ⟨ys,ht,hn⟩ := (mask_hits_neutral t h).1 e
      have hs := ha _ ⟨ys,ht,rfl⟩
      exact ((pack_aligned (congrArg (5*·) h) (congrArg (5*·) ((neutral_iff _ _ _).1 ht).1)).1 hn hs).elim

theorem ten_avoids (t : Tree) (width : t.blocks = 2) (x y : Nat) :
    (C7Geo.mask x &&& C7Geo.mask y) = 0 ↔
      C7Rec.avoids (physRow t .n) (pack (5*t.blocks) [x,y]) := by
  rw [← avoid_iff (by simp [width])]
  have := ten_mask x y
  cases h : C7Geo.mask x &&& C7Geo.mask y with
  | zero => simp_all [Mask.away]
  | succ z => simp_all [Mask.away]

def atomApart (x y : Nat) := ¬ nearNat x y
def listApart (x y : List Nat) := ¬ Aligned nearNat x y

theorem nearN_of_apartB {x y : Nat} (e : C7Geo.apartB x y = true) : atomApart x y := by
  intro h
  change C7Geo.nearB x y = true at h
  simp [C7Geo.apartB,h] at e

theorem atoms_inside (a : Letter) : (atoms a).Pairwise atomApart := by
  apply List.pairwise_map.2
  exact (C7Geo.independent _).imp (fun {x y} h =>
    nearN_of_apartB (by rwa [C7Geo.imageStar_apart]))

theorem atoms_across {a b : Letter} (h : edge a b = true) {x y : Nat}
    (hx : x ∈ atoms a) (hy : y ∈ atoms b) : atomApart x y := by
  have tab : ∀ a b : Letter, edge a b = C7Geo.edges (labelOf a) (labelOf b) := by decide +kernel
  obtain ⟨u,hu,rfl⟩ := List.mem_map.1 hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hy
  apply nearN_of_apartB
  rw [C7Geo.imageStar_apart]
  exact C7Geo.cross _ _ ((tab a b) ▸ h) hu hv

theorem mem_cons_points {k w : Nat} {xs : List Nat} (h : xs ∈ points (k+1) w) :
    ∃ x ∈ atoms (headLetter w), ∃ tail ∈ points k (w/8), x::tail = xs := by
  obtain ⟨x,hx,ht⟩ := List.mem_flatMap.1 h
  obtain ⟨us,hu,rfl⟩ := List.mem_map.1 ht
  exact ⟨x,hx,us,hu,rfl⟩

theorem points_length {k w : Nat} {xs : List Nat} (h : xs ∈ points k w) : xs.length = k := by
  induction k generalizing w xs with
  | zero => simpa [points] using h
  | succ k ih =>
    obtain ⟨x,_,u,hu,rfl⟩ := mem_cons_points h
    simp [ih hu]

theorem points_inside (k w : Nat) : (points k w).Pairwise listApart := by
  induction k generalizing w with
  | zero => simp [points]
  | succ k ih =>
    apply List.pairwise_flatMap.2
    constructor
    · intro x _
      apply List.pairwise_map.2
      exact (ih (w/8)).imp (fun h hn => h hn.2)
    · apply (atoms_inside (headLetter w)).imp
      intro x y h u hu v hv
      obtain ⟨r,_,rfl⟩ := List.mem_map.1 hu
      obtain ⟨s,_,rfl⟩ := List.mem_map.1 hv
      exact fun hn => h hn.1

theorem points_across {k w v : Nat} (h : WordSep k w v) {xs ys : List Nat}
    (hx : xs ∈ points k w) (hy : ys ∈ points k v) : listApart xs ys := by
  induction k generalizing w v xs ys with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨x,hax,s,hs,rfl⟩ := mem_cons_points hx
    obtain ⟨y,hay,t,ht,rfl⟩ := mem_cons_points hy
    rcases h with h | h
    · exact fun hn => atoms_across h hax hay hn.1
    · exact fun hn => ih h hs ht hn.2

theorem entries_pw (k : Nat) (b : Book) (ok : ∀ i j : Fin b.size,
    i ≠ j → WordSep k (b.wordAt i.val) (b.wordAt j.val)) :
    (entries b).Pairwise (WordSep k) := by
  apply List.pairwise_iff_getElem.2
  intro i j hi hj hij
  have ei : i < b.size := (entries_length b) ▸ hi
  have ej : j < b.size := (entries_length b) ▸ hj
  have h := ok ⟨i,ei⟩ ⟨j,ej⟩ (fun eq => (Nat.ne_of_lt hij) (congrArg Fin.val eq))
  rw [← entries_at b i ei,← entries_at b j ej] at h
  simpa [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using h

theorem all_inside {k : Nat} {b : Book} (ok : (entries b).Pairwise (WordSep k)) :
    (allPoints k b).Pairwise listApart := by
  apply List.pairwise_flatMap.2
  exact ⟨fun w _ => points_inside k w,
    ok.imp (fun h x hx y hy => points_across h hx hy)⟩

theorem all_len {k : Nat} {b : Book} {xs : List Nat} (h : xs ∈ allPoints k b) : xs.length = k := by
  obtain ⟨w,_,hx⟩ := List.mem_flatMap.1 h
  exact points_length hx

def physWords (k : Nat) (b : Book) : List (C7.Word (5*k)) :=
  (allPoints k b).map (pack (5*k))

theorem phys_inside {k : Nat} {b : Book} (ok : (entries b).Pairwise (WordSep k)) :
    (physWords k b).Pairwise C7.Separated := by
  apply List.pairwise_map.2
  apply List.pairwise_iff_getElem.2
  intro i j hi hj hij
  have hs := List.pairwise_iff_getElem.1 (all_inside ok) i j hi hj hij
  exact (apart_pack (congrArg (5*·) (all_len (List.getElem_mem hi)))
    (congrArg (5*·) (all_len (List.getElem_mem hj)))).1 hs

theorem phys_nodup {k : Nat} {b : Book} (ok : (entries b).Pairwise (WordSep k)) :
    (physWords k b).Nodup := by
  apply (phys_inside ok).imp
  intro x y h he
  subst y
  exact C7.separated_irrefl x h

theorem pw_indep {n : Nat} {ws : List (C7.Word n)} (hs : ws.Pairwise C7.Separated) :
    C7Rec.Indep (fun w => w ∈ ws) := by
  intro x y hx hy ne
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.1 hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.1 hy
  by_cases lt : i < j
  · exact List.pairwise_iff_getElem.1 hs i j hi hj lt
  · have neq : i ≠ j := by rintro rfl; exact ne rfl
    exact C7.separated_symm (List.pairwise_iff_getElem.1 hs j i hj hi (by omega))

def mkSide (k : Nat) (b : Book) (ok : (entries b).Pairwise (WordSep k)) : C7Rec.Side (5*k) :=
  ⟨fun x => x ∈ physWords k b,pw_indep (phys_inside ok)⟩

/-- The near/far lists are selected on the small original factors, before
the injective map to the physical alphabet. -/
def physPart (k : Nat) (b : Book) (far : Bool) : List (C7.Word (5*k)) :=
  ((allPoints k b).filter (fun xs => (whole maskNat xs).away == far)).map (pack (5*k))

theorem phys_part_iff (t : Tree) (b : Book) (ok : (entries b).Pairwise (WordSep t.blocks))
    (f : Bool) (x : C7.Word (5*t.blocks)) :
    x ∈ physPart t.blocks b f ↔ C7Rec.part (mkSide _ b ok) (physRow t .n) f x := by
  have sound (xs : List Nat) (hs : xs ∈ allPoints t.blocks b) :=
    avoid_iff (t := t) (xs := xs) (all_len hs)
  constructor
  · intro h
    obtain ⟨xs,hs,rfl⟩ := List.mem_map.1 h
    obtain ⟨mem,ht⟩ := List.mem_filter.1 hs
    have part : (whole maskNat xs).away = f := eq_of_beq ht
    have inside : (mkSide _ b ok).points (pack (5*t.blocks) xs) :=
      List.mem_map.2 ⟨xs,mem,rfl⟩
    cases f with
    | true => exact ⟨inside,(sound xs mem).1 part⟩
    | false =>
      exact ⟨inside,fun h => by have he := (sound xs mem).2 h; simp [part] at he⟩
  · intro h
    have mem := C7Rec.part_sub h
    obtain ⟨xs,hx,rfl⟩ := List.mem_map.1 mem
    apply List.mem_map.2
    refine ⟨xs,List.mem_filter.2 ⟨hx,?_⟩,rfl⟩
    cases f with
    | true => have e := (sound xs hx).2 h.2; simp [e]
    | false =>
      cases e : (whole maskNat xs).away with
      | false => rfl
      | true => exact (h.2 ((sound xs hx).1 e)).elim

theorem phys_part_nodup {k : Nat} {b : Book} (ok : (entries b).Pairwise (WordSep k)) (f : Bool) :
    (physPart k b f).Nodup := by
  apply List.Sublist.nodup _ (phys_nodup ok)
  exact List.Sublist.map _ (List.filter_sublist)

theorem sizes (k : Nat) (b : Book) :
    (physWords k b).length = (b.count k).total ∧
    (physPart k b true).length = (b.count k).avoid ∧
    (physPart k b false).length = (b.count k).total - (b.count k).avoid := by
  obtain ⟨h,hf⟩ := all_count k b
  have c := List.length_eq_countP_add_countP (fun x => (whole maskNat x).away) (l := allPoints k b)
  simp only [List.countP_eq_length_filter] at c
  simp [physWords,physPart,h,hf]
  simp [h,hf] at c
  omega

end C7Parity

#print axioms C7Parity.avoid_iff
#print axioms C7Parity.phys_inside
#print axioms C7Parity.phys_part_iff
#print axioms C7Parity.sizes
