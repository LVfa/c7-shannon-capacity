import GeoSeed
open C7Geo
example : (row .B).getD 0 0 = 45 ∧ (row .B).getD 2 0 = 137 := by decide +kernel
example : apartB 45 137 = true ∧ (hits .B 45).testBit 2 = false := by decide +kernel
example : apartB 94 137 = false ∧ (hits .B 94).testBit 2 = true := by decide +kernel
example : closeDigit 0 6 = true ∧ closeDigit 0 5 = false := by decide +kernel
