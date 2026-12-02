import CapacityCore
import Arithmetic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Lattice.Nat

/-!
The independence number is the maximum cardinality of an independent family of
distinct actual words. Shannon capacity is the real supremum of the associated
rates over all positive block lengths. Positive length is enforced by n+1.
-/
namespace C7

set_option maxRecDepth 10000
set_option exponentiation.threshold 21001

/-- Equality or adjacency on the seven-cycle, including the 0--6 edge. -/
def SymbolConfusable (a b : Fin 7) : Prop :=
  a = b ∨ (a.val + 1) % 7 = b.val ∨ (b.val + 1) % 7 = a.val

theorem far_iff_not_confusable (a b : Fin 7) : Far a b ↔ ¬ SymbolConfusable a b := by
  have ha := a.isLt
  have hb := b.isLt
  unfold Far SymbolConfusable
  rw [← Fin.val_inj]
  omega

/-- Closed confusability in the strong power: every coordinate may be
equal or joined by a cycle edge. This relation includes the diagonal. -/
def StrongConfusable {n : ℕ} (x y : Word n) : Prop :=
  ∀ i, SymbolConfusable (x i) (y i)

theorem separated_iff_not_strongConfusable {n : ℕ} (x y : Word n) :
    Separated x y ↔ ¬ StrongConfusable x y := by
  unfold Separated StrongConfusable
  simp only [far_iff_not_confusable, Classical.not_forall]

/-- Candidate cardinalities in the independence-number maximum. -/
def codeSizes (n : ℕ) : Set ℕ := { k | CodeAt n k }

theorem codeSize_le {n k : ℕ} (h : CodeAt n k) : k ≤ 7 ^ n := by
  obtain ⟨e, he⟩ := h
  simpa [Word, Fintype.card_fun] using Fintype.card_le_of_injective e (encoder_injective he)

theorem codeSizes_nonempty (n : ℕ) : (codeSizes n).Nonempty :=
  ⟨0, (⟨Fin.elim0, fun i => Fin.elim0 i⟩ : CodeAt n 0)⟩

theorem codeSizes_bdd (n : ℕ) : BddAbove (codeSizes n) :=
  ⟨7 ^ n, fun _ h => codeSize_le h⟩

/-- Each code is exactly an independent family, and the maximum exists. -/
noncomputable def alpha (n : ℕ) : ℕ := sSup (codeSizes n)

theorem alpha_realized (n : ℕ) : CodeAt n (alpha n) :=
  Nat.sSup_mem (codeSizes_nonempty n) (codeSizes_bdd n)

theorem code_le_alpha {n k : ℕ} (h : CodeAt n k) : k ≤ alpha n :=
  le_csSup (codeSizes_bdd n) h

noncomputable def rootRate (n k : ℕ) : ℝ := (k : ℝ) ^ (n : ℝ)⁻¹

/-- The supremum is taken over precisely the positive powers. -/
noncomputable def shannonCapacity : ℝ := ⨆ n : ℕ, rootRate (n + 1) (alpha (n + 1))

private theorem rootRate_mono {n j k : ℕ} (h : j ≤ k) : rootRate n j ≤ rootRate n k := by
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h) (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem rootRate_universal_le {n k : ℕ} (hn : n ≠ 0) (h : CodeAt n k) : rootRate n k ≤ 7 := by
  calc
    rootRate n k ≤ rootRate n (7 ^ n) := rootRate_mono (codeSize_le h)
    _ = (7 : ℝ) := by
      simp only [rootRate, Nat.cast_pow, Nat.cast_ofNat]
      exact Real.pow_rpow_inv_natCast (by norm_num) hn

/-- Every physical code supplies a rate below or equal to the real supremum. -/
theorem codeRate_le_capacity {n k : ℕ} (hn : n ≠ 0) (h : CodeAt n k) :
    rootRate n k ≤ shannonCapacity := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    apply (rootRate_mono (code_le_alpha h)).trans
    apply le_ciSup (f := fun d : ℕ => rootRate (d+1) (alpha (d+1))) _ n
    exact ⟨7, Set.forall_mem_range.mpr fun d =>
      rootRate_universal_le (Nat.succ_ne_zero d) (alpha_realized (d+1))⟩

/-- Rationals strictly below/above the positive n-th root can be certified
using only a strict natural-number power inequality. -/
theorem fraction_lt_rootRate {p q n k : ℕ} (hq : 0 < q) (hn : 0 < n)
    (h : p ^ n < k * q ^ n) : (p : ℝ) / q < rootRate n k := by
  have hp' : (p : ℝ) ^ n < (k : ℝ) * (q : ℝ) ^ n := by exact_mod_cast h
  unfold rootRate
  apply (Real.lt_rpow_inv_iff_of_pos (by positivity) (Nat.cast_nonneg _) (by exact_mod_cast hn)).2
  rw [Real.rpow_natCast, div_pow]
  exact (div_lt_iff₀ (pow_pos (Nat.cast_pos.mpr hq) n)).2 hp'

theorem rootRate_lt_fraction {p q n k : ℕ} (hq : 0 < q) (hn : 0 < n)
    (h : k * q ^ n < p ^ n) : rootRate n k < (p : ℝ) / q := by
  have hp' : (k : ℝ) * (q : ℝ) ^ n < (p : ℝ) ^ n := by exact_mod_cast h
  unfold rootRate
  apply (Real.rpow_inv_lt_iff_of_pos (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast hn)).2
  rw [Real.rpow_natCast, div_pow]
  exact (lt_div_iff₀ (pow_pos (Nat.cast_pos.mpr hq) n)).2 hp'

/-- Both strict real endpoints, hence all 30 fractional digits for this rate. -/
theorem rootRate_30_places :
    (floor30Numerator : ℝ) / 10 ^ 30 < rootRate 700 M ∧
    rootRate 700 M < ((floor30Numerator : ℝ) + 1) / 10 ^ 30 := by
  constructor
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      fraction_lt_rootRate (p := floor30Numerator) (n := 700) (k := M) (q := 10 ^ 30) (by decide) (by decide) floor30Bracket.1
  · simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
      rootRate_lt_fraction (p := floor30Numerator + 1) (n := 700) (k := M) (q := 10 ^ 30) (by decide) (by decide) floor30Bracket.2

/-- Ordinary floor of the scaled real root agrees with the printed integer. -/
theorem scaledRoot_floor :
    ⌊rootRate 700 M * (10 : ℝ) ^ 30⌋₊ = floor30Numerator := by
  have hp : (0 : ℝ) < 10 ^ 30 := by positivity
  apply (Nat.floor_eq_iff' (by decide +kernel : floor30Numerator ≠ 0)).2
  exact ⟨((div_lt_iff₀ hp).1 rootRate_30_places.1).le,
    (lt_div_iff₀ hp).1 rootRate_30_places.2⟩

theorem rootRate_beats_edits : rootRate 700 editsM < rootRate 700 M :=
  Real.rpow_lt_rpow (Nat.cast_nonneg _) (Nat.cast_lt.mpr sameLengthOrdering.2) (by norm_num)

theorem rootRate_beats_table : (edits18Numerator : ℝ) / 10 ^ 18 < rootRate 700 M := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    fraction_lt_rootRate (p := edits18Numerator) (n := 700) (k := M) (q := 10 ^ 18) (by decide) (by decide) exceedsTablePower

theorem certificateCapacity (h : CodeAt 700 M) :
    (floor30Numerator : ℝ) / 10 ^ 30 < shannonCapacity :=
  rootRate_30_places.1.trans_le (codeRate_le_capacity (by decide) h)

theorem certificateBeatsEdits (h : CodeAt 700 M) :
    rootRate 700 editsM < shannonCapacity :=
  rootRate_beats_edits.trans_le (codeRate_le_capacity (by decide) h)

end C7
