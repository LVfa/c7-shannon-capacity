import GeoSeed
open C7Geo
-- Replace the actual first B word 45 by 94, moving just its third digit 0 to 1.
def mutated : List Nat := (row .B).set 0 94
example : apartB (mutated.getD 0 0) (mutated.getD 2 0) = true := by decide +kernel
example : (hits .B (mutated.getD 0 0)).testBit 2 = false := by decide +kernel
