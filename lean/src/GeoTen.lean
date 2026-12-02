/- Canonical ten-dimensional physical side, shared by all ordinary views of width ten.
   SPDX-License-Identifier: MIT -/
import GeoTenBase
import TenResult
import ParitySideCount

namespace C7Geo
open C7Rec C7Parity

/-- Every call at width ten selects this identical, coordinate-aligned side. -/
def tenSide : Side 10 := pairSideAt 10 rfl C7Ten.code C7Ten.code_independent

theorem ten_total : Count tenSide.points 134753 := by
  rw [← C7Ten.code_size]
  exact pairSide_count rfl C7Ten.code C7Ten.code_independent

/-- Exact near and far cardinalities against the ordinary neutral set for any shape and flips. -/
theorem ten_count (t : Tree) (h : t.blocks = 2) (far : Bool) :
    Count (part tenSide (physRowAt 10 t .n) far) (if far then 27512 else 134753-27512) := by
  have H (n : Nat) (width : n = 10) (coordinates : n = 5*t.blocks) :
      Count (part (pairSideAt n width C7Ten.code C7Ten.code_independent) (physRowAt n t .n) far)
        (if far then C7Ten.code.countP C7Ten.outside else C7Ten.code.length - C7Ten.code.countP C7Ten.outside) := by
    revert width
    rw [coordinates]
    intro width
    exact pairPart_count t h C7Ten.code C7Ten.code_independent far
  rw [← C7Ten.code_size, ← C7Ten.code_outside]
  exact H 10 rfl (by rw [h])

#print axioms tenSide
#print axioms ten_total
#print axioms ten_count
end C7Geo
