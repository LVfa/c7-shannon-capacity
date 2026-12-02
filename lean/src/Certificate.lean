import CertificateCore
import GraphCapacity

namespace C7
set_option maxRecDepth 100000

theorem publishedIndependentSet :
    ∃ s : Finset (Word 700), (strongPower 700).IsNIndepSet M s :=
  (codeAt_iff_graphIndependent 700 M).mp publishedCode700

theorem publishedRate : rootRate 700 M ≤ shannonCapacity :=
  codeRate_le_capacity (by decide) publishedCode700

theorem publishedLowerBound :
    (3258840740007218172580904627979 : ℝ) / 10 ^ 30 < shannonCapacity :=
  certificateCapacity publishedCode700

theorem publishedBeatsEdits : rootRate 700 editsM < shannonCapacity :=
  certificateBeatsEdits publishedCode700

theorem publishedBeatsEditsTable :
    (3258840600867091819 : ℝ) / 10 ^ 18 < shannonCapacity :=
  rootRate_beats_table.trans_le publishedRate

/-- The statement with mathlib’s cycleGraph 7 and independence number visible. -/
theorem sevenCycleSupremum :
    (3258840740007218172580904627979 : ℝ) / 10 ^ 30 <
      ⨆ d : ℕ, (((graphStrongPower (SimpleGraph.cycleGraph 7) (d + 1)).indepNum : ℕ) : ℝ) ^
        (((d+1 : ℕ) : ℝ)⁻¹) := by
  rw [← shannonCapacity_eq_cycleGraph_sup]
  exact publishedLowerBound

#print axioms sevenCycleSupremum
#print axioms publishedIndependentSet
#print axioms publishedRate
#print axioms publishedLowerBound
#print axioms publishedBeatsEdits
#print axioms publishedBeatsEditsTable
#print axioms scaledRoot_floor
#print axioms shannonCapacity_eq_graph_sup
end C7
