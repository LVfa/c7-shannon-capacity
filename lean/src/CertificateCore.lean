import ActualInputs
import AssembleActual
import TenOrigin

namespace C7
set_option maxRecDepth 100000

/-- Unconditional 700-dimensional result. An index in Fin M is mapped to
a physical word; any two different indices have a separating coordinate. -/
theorem publishedCode700 : CodeAt 700 M :=
  C7Rec.certificateCodeFromInputs C7Parity.concreteInputs C7Rec.actualInputCounts

theorem actualEncoder :
    ∃ e : Fin M → (Fin 700 → Fin 7), Function.Injective e ∧
      ∀ i j, i ≠ j → ∃ c, Far (e i c) (e j c) := by
  obtain ⟨e, he⟩ := publishedCode700
  exact ⟨e, encoder_injective he, he⟩

#print axioms publishedCode700
#print axioms actualEncoder
#print axioms C7Ten.exact_update
#print axioms floor30Bracket
#print axioms sameLengthOrdering
end C7
