/- Exact ordinary fibres and three-factor substitution on physical coordinates. -/
import PhysicalProduct
import DAGData

namespace C7Rec
open C7
set_option autoImplicit false
set_option maxHeartbeats 3000000

structure Valid (n : Nat) where
  sets : Gadget n
  good : Good sets

def own {n : Nat} (L : Valid n) : Side n where
  points := fun x => L.sets 1 x ∨ L.sets 2 x ∨ L.sets 3 x
  indep := by
    intro x y hx hy hne
    rcases hx with h₁ | h₂ | h₃ <;> rcases hy with h₄ | h₅ | h₆
    · exact L.good.inside 1 x y h₁ h₄ hne
    · exact L.good.across 1 2 (by decide) x y h₁ h₅
    · exact L.good.across 1 3 (by decide) x y h₁ h₆
    · exact L.good.across 2 1 (by decide) x y h₂ h₄
    · exact L.good.inside 2 x y h₂ h₅ hne
    · exact L.good.across 2 3 (by decide) x y h₂ h₆
    · exact L.good.across 3 1 (by decide) x y h₃ h₄
    · exact L.good.across 3 2 (by decide) x y h₃ h₅
    · exact L.good.inside 3 x y h₃ h₆ hne

theorem own_far {n : Nat} (L : Valid n) (x : Word n) :
    part (own L) (L.sets 1) true x ↔ L.sets 2 x ∨ L.sets 3 x := by
  constructor
  · intro ⟨hx,hfar⟩
    rcases hx with hn | q
    · exact False.elim (separated_irrefl x (hfar x hn))
    · exact q
  · intro h
    refine ⟨Or.inr h, ?_⟩
    intro y hy
    rcases h with ha | hd
    · exact L.good.across 2 1 (by decide) x y ha hy
    · exact L.good.across 3 1 (by decide) x y hd hy

theorem own_near {n : Nat} (L : Valid n) (x : Word n) :
    part (own L) (L.sets 1) false x ↔ L.sets 1 x := by
  constructor
  · intro ⟨hx,hnear⟩
    rcases hx with hn | q
    · exact hn
    · exact False.elim (hnear ((own_far L x).2 q).2)
  · intro hx
    exact ⟨Or.inl hx, fun hf => separated_irrefl x (hf x hx)⟩

def ordinary {l r : Nat} (L : Valid l) (R : Valid r) : Gadget (l+r) :=
  build L.sets L.sets R.sets (own L) (own L)

theorem ordinary_N {l r : Nat} (L : Valid l) (R : Valid r) (w : Word (l+r)) :
    ordinary L R 1 w ↔ (L.sets 1 (left w) ∧ R.sets 1 (right w)) ∨
      ((L.sets 2 (left w) ∨ L.sets 3 (left w)) ∧ (R.sets 2 (right w) ∨ R.sets 3 (right w))) := by
  simp [ordinary, build, terms, fiber, leftMeaning, own_far]
  grind

theorem ordinary_A {l r : Nat} (L : Valid l) (R : Valid r) (w : Word (l+r)) :
    ordinary L R 2 w ↔ (L.sets 2 (left w) ∧ R.sets 1 (right w)) ∨
      (L.sets 1 (left w) ∧ R.sets 3 (right w)) := by
  simp [ordinary, build, terms, fiber, leftMeaning, own_near]

theorem ordinary_D {l r : Nat} (L : Valid l) (R : Valid r) (w : Word (l+r)) :
    ordinary L R 3 w ↔ (L.sets 3 (left w) ∧ R.sets 1 (right w)) ∨
      (L.sets 1 (left w) ∧ R.sets 2 (right w)) := by
  simp [ordinary, build, terms, fiber, leftMeaning, own_near,show (3 : Port).val = 3 from rfl]

def mkBinary {n m : Nat} (L S : Valid n) (R : Valid m) (h v : Side n)
    (shared : Shared L.sets S.sets) : Valid (n+m) :=
  ⟨build L.sets S.sets R.sets h v,build_good L.good S.good R.good shared h v⟩

def mkFlip {n : Nat} (G : Valid n) : Valid n := ⟨flip G.sets,flip_good G.good⟩

def digitPort (w c : Nat) : Port := ⟨C7DAG.field w c % 7,Nat.mod_lt _ (by decide)⟩

def triSep (t u : Nat) : Bool := rel (digitPort t 0) (digitPort u 0) ||
  rel (digitPort t 1) (digitPort u 1) || rel (digitPort t 2) (digitPort u 2)

def triTerms (p : Port) : List Nat := C7DAG.S3b.getD p.val []

theorem tri_within : ∀ p : Port,
    (triTerms p).all (fun t => (triTerms p).all (fun u => decide (t=u) || triSep t u)) = true := by
  decide +kernel

theorem tri_across : ∀ p q : Port, rel p q = true →
    (triTerms p).all (fun t => (triTerms q).all (fun u => triSep t u)) = true := by
  decide +kernel

theorem tri_valid_digits : ∀ p : Port,
    (triTerms p).all (fun t => (List.range 3).all (fun j => decide (C7DAG.field t j < 7))) = true := by
  decide +kernel

def triRow {l m n : Nat} (L : Valid l) (M : Valid m) (N : Valid n) (t : Nat) : Family (l+(m+n)) :=
  fun w => L.sets (digitPort t 0) (left w) ∧
    M.sets (digitPort t 1) (left (right w : Word (m+n))) ∧
    N.sets (digitPort t 2) (right (right w : Word (m+n)))

theorem triApart {l m n : Nat} (L : Valid l) (M : Valid m) (N : Valid n) (t u : Nat)
    (edge : triSep t u = true) : Apart (triRow L M N t) (triRow L M N u) := by
  intro x y hx hy
  rcases Bool.or_eq_true_iff.mp edge with e | e
  · rcases Bool.or_eq_true_iff.mp e with e | e
    · exact apart_left (L.good.across _ _ e _ _ hx.1 hy.1)
    · exact apart_right (apart_left (M.good.across _ _ e _ _ hx.2.1 hy.2.1))
  · exact apart_right (apart_right (N.good.across _ _ e _ _ hx.2.2 hy.2.2))

theorem triInside {l m n : Nat} (L : Valid l) (M : Valid m) (N : Valid n) (t : Nat) :
    Indep (triRow L M N t) := by
  intro x y hx hy ne
  by_cases e1 : (left x : Word l) = left y
  · have ne' : (right x : Word (m+n)) ≠ right y := fun eq => ne (split_ext e1 eq)
    by_cases e2 : (left (right x : Word (m+n)) : Word m) = left (right y : Word (m+n))
    · have e3 : (right (right x : Word (m+n)) : Word n) ≠ right (right y : Word (m+n)) :=
        fun eq => ne' (split_ext e2 eq)
      exact apart_right (apart_right (N.good.inside _ _ _ hx.2.2 hy.2.2 e3))
    · exact apart_right (apart_left (M.good.inside _ _ _ hx.2.1 hy.2.1 e2))
  · exact apart_left (L.good.inside _ _ _ hx.1 hy.1 e1)

def triSets {l m n : Nat} (L : Valid l) (M : Valid m) (N : Valid n) : Gadget (l+(m+n)) :=
  fun p w => ∃ t ∈ triTerms p, triRow L M N t w

theorem triGood {l m n : Nat} (L : Valid l) (M : Valid m) (N : Valid n) : Good (triSets L M N) := by
  constructor
  · intro p x y hx hy ne
    obtain ⟨t,ht,xt⟩ := hx
    obtain ⟨u,hu,yu⟩ := hy
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp (tri_within p) t ht) u hu) with e | e
    · have eq : t=u := of_decide_eq_true e
      subst u
      exact triInside L M N t x y xt yu ne
    · exact triApart L M N t u e x y xt yu
  · intro p q edge x y hx hy
    obtain ⟨t,ht,xt⟩ := hx
    obtain ⟨u,hu,yu⟩ := hy
    exact triApart L M N t u (List.all_eq_true.mp (List.all_eq_true.mp (tri_across p q edge) t ht) u hu) x y xt yu

def mkTri {l m n : Nat} (L : Valid l) (M : Valid m) (N : Valid n) : Valid (l+(m+n)) :=
  ⟨triSets L M N,triGood L M N⟩

#print axioms ordinary_N
#print axioms triGood
end C7Rec
