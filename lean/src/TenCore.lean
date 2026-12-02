import GeoSeed

namespace C7Ten
open C7Geo

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

structure Axis where
  words : List Nat
  columns : List (List Nat)
  avoided : Nat → Nat
  bits : Nat

def bitList : List Nat → Nat
  | [] => 0
  | x::xs => (1 <<< x) ||| bitList xs

theorem bitList_mem (xs : List Nat) (y : Nat) : (bitList xs).testBit y = true ↔ y ∈ xs := by
  induction xs with
  | nil => simp [bitList]
  | cons x xs ih =>
    simp only [bitList, Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_two_pow,
      Bool.or_eq_true_iff, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def Axis.col (s : Axis) (i : Fin 5) (d : Fin 7) := (s.columns.getD i.val []).getD d.val 0

def Axis.hits (s : Axis) (x : Nat) :=
  let c := fun i => s.col i (digit x i)
  c 0 &&& (c 1 &&& (c 2 &&& (c 3 &&& c 4)))

def Axis.goodCols (s : Axis) := ∀ (i : Fin 5) (d : Fin 7),
  s.col i d = pack (fun y => closeDigit d (digit y i)) s.words

def Axis.goodSelf (s : Axis) := ∀ i : Fin s.words.length,
  s.hits s.words[i.val] = 2^i.val

def Axis.goodCount (s : Axis) := ∀ m : Fin 4,
  s.words.countP (fun y => (m.val &&& mask y) == 0) = s.avoided m.val

structure Axis.Valid (s : Axis) : Prop where
  cols : s.goodCols
  self : s.goodSelf
  counts : s.goodCount
  codeBits : bitList s.words = s.bits
  bounded : s.words.all (fun x => decide (x < 7^5)) = true

theorem Axis.hits_at {s : Axis} (ok : s.Valid) (x j : Nat) :
    (s.hits x).testBit j = s.words[j]?.any (fun y => nearB x y) := by
  have hcol : ∀ (i : Fin 5) (d : Fin 7), s.col i d = pack (fun y => closeDigit d (digit y i)) s.words := ok.cols
  simp only [hits, Nat.testBit_and, hcol, pack_testBit]
  cases e : s.words[j]? with
  | none => rfl
  | some y => rfl

theorem Axis.independent {s : Axis} (ok : s.Valid) :
    s.words.Pairwise (fun x y => apartB x y = true) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have e := s.hits_at ok s.words[i] j
  rw [ok.self ⟨i,hi⟩, Nat.testBit_two_pow, List.getElem?_eq_getElem hj] at e
  have hne := Nat.ne_of_lt hij
  simp [hne, Ne.symm hne] at e
  simp [apartB, e]

def Axis.far (s t : Axis) := s.words.all (fun x => t.hits x == 0)

theorem Axis.far_sound {s t : Axis} (ok : t.Valid) (h : s.far t = true) {x y : Nat}
    (hx : x ∈ s.words) (hy : y ∈ t.words) : apartB x y = true := by
  have hz : t.hits x = 0 := beq_iff_eq.mp (List.all_eq_true.mp h x hx)
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hy
  have e := t.hits_at ok x i
  rw [hz, List.getElem?_eq_getElem hi, he] at e
  have hn : nearB x y = false := by simpa using e.symm
  simp [apartB, hn]

structure Rect where
  left : Axis
  right : Axis

def Rect.words (r : Rect) :=
  r.left.words.flatMap (fun x => r.right.words.map (fun y => (x,y)))

def Rect.Valid (r : Rect) := r.left.Valid ∧ r.right.Valid

def PairSep (x y : Nat × Nat) := apartB x.1 y.1 = true ∨ apartB x.2 y.2 = true

theorem rect_mem (r : Rect) (p : Nat × Nat) :
  p ∈ r.words ↔ p.1 ∈ r.left.words ∧ p.2 ∈ r.right.words := by
  rcases p with ⟨x,y⟩
  simp [Rect.words, List.mem_flatMap]

theorem Rect.independent {r : Rect} (ok : r.Valid) : r.words.Pairwise PairSep := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x hx
    apply List.pairwise_map.mpr
    exact (Axis.independent ok.2).imp (fun h => Or.inr h)
  · apply (Axis.independent ok.1).imp
    intro u v huv p hp q hq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hq
    exact Or.inl huv

def Rect.far (r s : Rect) := r.left.far s.left || r.right.far s.right

theorem Rect.far_sound {r s : Rect} (ok : s.Valid) (h : r.far s = true)
    {p q : Nat × Nat} (hp : p ∈ r.words) (hq : q ∈ s.words) : PairSep p q := by
  rcases (rect_mem r p).mp hp with ⟨hp₁,hp₂⟩
  rcases (rect_mem s q).mp hq with ⟨hq₁,hq₂⟩
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact Or.inl (Axis.far_sound ok.1 h hp₁ hq₁)
  · exact Or.inr (Axis.far_sound ok.2 h hp₂ hq₂)

def whole (rs : List Rect) := rs.flatMap Rect.words

theorem whole_independent (rs : List Rect) (oks : ∀ r ∈ rs, r.Valid)
    (far : rs.Pairwise (fun a b => a.far b = true)) : (whole rs).Pairwise PairSep := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun r hr => Rect.independent (oks r hr), ?_⟩
  apply far.imp_of_mem
  intro r s _ hs far p hp q hq
  exact Rect.far_sound (oks s hs) far hp hq

theorem whole_nodup (rs : List Rect) (indep : (whole rs).Pairwise PairSep) : (whole rs).Nodup := by
  apply indep.imp
  intro p q h eq
  subst q
  rcases h with h | h <;> simpa [apartB_self] using h

theorem whole_bounded (rs : List Rect) (oks : ∀ r ∈ rs, r.Valid) (p : Nat × Nat)
    (hp : p ∈ whole rs) : p.1 < 7^5 ∧ p.2 < 7^5 := by
  obtain ⟨r,hr,hp⟩ := List.mem_flatMap.mp hp
  rcases (rect_mem r p).mp hp with ⟨hx,hy⟩
  exact ⟨of_decide_eq_true (List.all_eq_true.mp (oks r hr).1.bounded _ hx),
         of_decide_eq_true (List.all_eq_true.mp (oks r hr).2.bounded _ hy)⟩

def outside (p : Nat × Nat) := (mask p.1 &&& mask p.2) == 0

def sizeSum (rs : List Rect) := (rs.map (fun r => r.left.words.length * r.right.words.length)).sum

theorem whole_length (rs : List Rect) : (whole rs).length = sizeSum rs := by
  unfold whole sizeSum
  rw [List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  simp [Rect.words, List.length_flatMap, List.map_const', List.sum_replicate_nat]

def Rect.farCount (r : Rect) := (r.left.words.map (fun x => r.right.avoided (mask x))).sum

theorem Rect.farCount_eq {r : Rect} (ok : r.Valid) :
    r.words.countP outside = r.farCount := by
  simp only [words, List.countP_flatMap, Function.comp_def, List.countP_map, farCount]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  exact ok.2.counts ⟨mask x,mask_lt_four x⟩

def avoidSum (rs : List Rect) := (rs.map Rect.farCount).sum

theorem whole_avoid (rs : List Rect) (oks : ∀ r ∈ rs, r.Valid) :
    (whole rs).countP outside = avoidSum rs := by
  rw [whole,List.countP_flatMap, avoidSum]
  apply congrArg List.sum
  exact List.map_congr_left (fun r hr => Rect.farCount_eq (oks r hr))

def Rect.fibre (r : Rect) (x : Nat) : Nat :=
  if r.left.bits.testBit x then r.right.bits else 0

def fibre (x : Nat) (rs : List Rect) : Nat := (rs.map (fun r => r.fibre x)).foldr (· ||| ·) 0

theorem fibre_spec (rs : List Rect) (oks : ∀ r ∈ rs, r.Valid) (x y : Nat) :
    (fibre x rs).testBit y = true ↔ (x,y) ∈ whole rs := by
  induction rs with
  | nil => simp [fibre, whole]
  | cons r rs ih =>
    have ok := oks r (by simp)
    have tail := ih (fun a ha => oks a (List.mem_cons_of_mem r ha))
    change ((r.fibre x) ||| fibre x rs).testBit y = true ↔ (x,y) ∈ r.words ++ whole rs
    rw [Nat.testBit_or, Bool.or_eq_true_iff, List.mem_append, ← tail, rect_mem]
    simp only [Rect.fibre, ← ok.1.codeBits, ← ok.2.codeBits]
    by_cases hx : x ∈ r.left.words
    · have h := (bitList_mem r.left.words x).mpr hx
      simp [hx,h,bitList_mem]
    · have h : (bitList r.left.words).testBit x = false := by
        cases e : (bitList r.left.words).testBit x <;> simp_all [bitList_mem]
      simp [hx, h]

end C7Ten
