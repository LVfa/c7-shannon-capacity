import Std

/-!
Coordinates and abstract codes for strong powers of the seven-cycle.
All digit, length and code-index bounds are carried by the types.
-/
namespace C7

abbrev Word (n : Nat) := Fin n → Fin 7

/-- For representatives between 0 and 6, ordinary distance in [2,5] is
equivalent to circular distance at least two. -/
def Far (a b : Fin 7) : Prop :=
  (a.val + 2 ≤ b.val ∧ b.val ≤ a.val + 5) ∨
  (b.val + 2 ≤ a.val ∧ a.val ≤ b.val + 5)

def Separated {n : Nat} (x y : Word n) : Prop :=
  ∃ i : Fin n, Far (x i) (y i)

/-- An index set of exactly k elements is mapped into actual coordinate words.
The separation requirement implies injectivity. -/
def CodeAt (n k : Nat) : Prop :=
  ∃ w : Fin k → Word n, ∀ i j, i ≠ j → Separated (w i) (w j)

theorem far_symm {a b : Fin 7} (h : Far a b) : Far b a := h.symm

theorem far_irrefl (a : Fin 7) : ¬ Far a a := by
  unfold Far
  omega

theorem separated_irrefl {n : Nat} (w : Word n) : ¬ Separated w w := by
  rintro ⟨i, hi⟩
  exact far_irrefl (w i) hi

theorem separated_symm {n : Nat} {u v : Word n} : Separated u v → Separated v u := by
  rintro ⟨i, hi⟩
  exact ⟨i, far_symm hi⟩

theorem encoder_injective {n k : Nat} {e : Fin k → Word n}
    (h : ∀ i j, i ≠ j → Separated (e i) (e j)) : Function.Injective e := by
  intro i j he
  by_cases hij : i = j
  · exact hij
  · exact False.elim (separated_irrefl _ (he ▸ h i j hij))

end C7
