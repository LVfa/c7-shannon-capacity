import Capacity
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
Bridge between the constructive code indexing convention and mathlib finite
independent sets in the graph on physical words. The graph relation spells
out all coordinates in the strong product, including the wraparound edge.
-/
namespace C7

def strongPower (n : ℕ) : SimpleGraph (Word n) where
  Adj x y := x ≠ y ∧ StrongConfusable x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun i => (h.2 i).elim (fun e => .inl e.symm)
    (fun t => .inr t.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Standard coordinate definition of the strong power of any simple graph. -/
def graphStrongPower {V : Type} (G : SimpleGraph V) (n : ℕ) : SimpleGraph (Fin n → V) where
  Adj x y := x ≠ y ∧ ∀ i, x i = y i ∨ G.Adj (x i) (y i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun i => (h.2 i).elim (fun e => .inl e.symm)
    (fun e => .inr e.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem symbolConfusable_iff_cycleGraph (a b : Fin 7) :
    SymbolConfusable a b ↔ a = b ∨ (SimpleGraph.cycleGraph 7).Adj a b := by
  revert a b
  unfold SymbolConfusable
  decide +kernel

theorem strongPower_eq_cycleStrongPower (n : ℕ) :
    strongPower n = graphStrongPower (SimpleGraph.cycleGraph 7) n := by
  ext x y
  change (x ≠ y ∧ ∀ i, SymbolConfusable (x i) (y i)) ↔ _
  exact and_congr_right (fun _ => forall_congr' fun i => symbolConfusable_iff_cycleGraph (x i) (y i))

theorem codeAt_iff_graphIndependent (n k : ℕ) :
    CodeAt n k ↔ ∃ s : Finset (Word n), (strongPower n).IsNIndepSet k s := by
  classical
  constructor
  · rintro ⟨e, he⟩
    let f : Fin k ↪ Word n := ⟨e, encoder_injective he⟩
    refine ⟨Finset.univ.map f, ⟨?_, by simp⟩⟩
    intro x hx y hy hxy hadj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
    exact (separated_iff_not_strongConfusable _ _).1
      (he i j (fun hij => hxy (congrArg f hij))) hadj.2
  · rintro ⟨s, hs⟩
    let f : Fin k ≃ s := (s.equivFinOfCardEq hs.card_eq).symm
    refine ⟨fun i => (f i).val, ?_⟩
    intro i j hij
    have hxy : (f i).val ≠ (f j).val :=
      fun he => hij (f.injective (Subtype.ext he))
    apply (separated_iff_not_strongConfusable _ _).2
    intro h
    exact hs.isIndepSet (f i).property (f j).property hxy ⟨hxy, h⟩

theorem alpha_eq_indepNum (n : ℕ) : alpha n = (strongPower n).indepNum := by
  unfold alpha SimpleGraph.indepNum
  apply congrArg sSup
  ext k
  exact codeAt_iff_graphIndependent n k

/-- The actual supremum of root independence numbers of all positive strong powers. -/
theorem shannonCapacity_eq_graph_sup :
    shannonCapacity = ⨆ d : ℕ, (((strongPower (d + 1)).indepNum : ℕ) : ℝ) ^
      (((d+1 : ℕ) : ℝ)⁻¹) := by
  simp only [shannonCapacity, rootRate, alpha_eq_indepNum]

/-- Conventional Shannon-capacity formula using mathlib’s seven-cycle
and mathlib’s independence number. -/
theorem shannonCapacity_eq_cycleGraph_sup :
    shannonCapacity = ⨆ d : ℕ,
      (((graphStrongPower (SimpleGraph.cycleGraph 7) (d + 1)).indepNum : ℕ) : ℝ) ^
      (((d+1 : ℕ) : ℝ)⁻¹) := by
  simp only [shannonCapacity_eq_graph_sup, strongPower_eq_cycleStrongPower]

end C7
