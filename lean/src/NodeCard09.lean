import NodeCard08

/- Generated from the public rectangle program; SPDX-License-Identifier: MIT -/
namespace C7Rec
open C7
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem weights252 : ∀ p : Port, nodeWeight 252 p = buildWeight (nodeWeight 237) (nodeWeight 249) (nodeWeight 27) (flatPartSize 9) (flatPartSize 9) p := by decide +kernel
theorem nodeCount252 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd252 I).sets p) (nodeWeight 252 p) := by
  rw [weights252]
  unfold nd252
  apply binary_count _ _ _ _ _ _ (nodeWeight 237) (nodeWeight 249) (nodeWeight 27) (flatPartSize 9) (flatPartSize 9) (nodeCount237 I inputs) (nodeCount249 I inputs) (nodeCount27 I inputs) (inputs.sideCount237) (inputs.sideCount237)

private theorem weights253 : ∀ p : Port, nodeWeight 253 p = nodeWeight 252 (swap p) := by decide +kernel
theorem nodeCount253 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd253 I).sets p) (nodeWeight 253 p) := by
  rw [weights253]
  exact nodeCount252 I inputs (swap p)

private theorem weights254 : ∀ p : Port, nodeWeight 254 p = buildWeight (nodeWeight 4) (nodeWeight 190) (nodeWeight 15) (flatPartSize 4) (flatPartSize 4) p := by decide +kernel
theorem nodeCount254 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd254 I).sets p) (nodeWeight 254 p) := by
  rw [weights254]
  unfold nd254
  apply binary_count _ _ _ _ _ _ (nodeWeight 4) (nodeWeight 190) (nodeWeight 15) (flatPartSize 4) (flatPartSize 4) (nodeCount4 I inputs) (nodeCount190 I inputs) (nodeCount15 I inputs) (inputs.sideCount4) (inputs.sideCount4)

private theorem weights255 : ∀ p : Port, nodeWeight 255 p = buildWeight (nodeWeight 236) (nodeWeight 254) (nodeWeight 18) (flatPartSize 6) (flatPartSize 6) p := by decide +kernel
theorem nodeCount255 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd255 I).sets p) (nodeWeight 255 p) := by
  rw [weights255]
  unfold nd255
  apply binary_count _ _ _ _ _ _ (nodeWeight 236) (nodeWeight 254) (nodeWeight 18) (flatPartSize 6) (flatPartSize 6) (nodeCount236 I inputs) (nodeCount254 I inputs) (nodeCount18 I inputs) (inputs.sideCount236) (inputs.sideCount236)

private theorem weights256 : ∀ p : Port, nodeWeight 256 p = buildWeight (nodeWeight 237) (nodeWeight 255) (nodeWeight 27) (flatPartSize 9) (flatPartSize 9) p := by decide +kernel
theorem nodeCount256 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd256 I).sets p) (nodeWeight 256 p) := by
  rw [weights256]
  unfold nd256
  apply binary_count _ _ _ _ _ _ (nodeWeight 237) (nodeWeight 255) (nodeWeight 27) (flatPartSize 9) (flatPartSize 9) (nodeCount237 I inputs) (nodeCount255 I inputs) (nodeCount27 I inputs) (inputs.sideCount237) (inputs.sideCount237)

private theorem weights257 : ∀ p : Port, nodeWeight 257 p = nodeWeight 256 (swap p) := by decide +kernel
theorem nodeCount257 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd257 I).sets p) (nodeWeight 257 p) := by
  rw [weights257]
  exact nodeCount256 I inputs (swap p)

private theorem weights258 : ∀ p : Port, nodeWeight 258 p = buildWeight (nodeWeight 236) (nodeWeight 248) (nodeWeight 18) (flatPartSize 6) (flatPartSize 6) p := by decide +kernel
theorem nodeCount258 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd258 I).sets p) (nodeWeight 258 p) := by
  rw [weights258]
  unfold nd258
  apply binary_count _ _ _ _ _ _ (nodeWeight 236) (nodeWeight 248) (nodeWeight 18) (flatPartSize 6) (flatPartSize 6) (nodeCount236 I inputs) (nodeCount248 I inputs) (nodeCount18 I inputs) (inputs.sideCount236) (inputs.sideCount236)

private theorem weights259 : ∀ p : Port, nodeWeight 259 p = buildWeight (nodeWeight 237) (nodeWeight 258) (nodeWeight 27) (flatPartSize 9) (flatPartSize 9) p := by decide +kernel
theorem nodeCount259 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd259 I).sets p) (nodeWeight 259 p) := by
  rw [weights259]
  unfold nd259
  apply binary_count _ _ _ _ _ _ (nodeWeight 237) (nodeWeight 258) (nodeWeight 27) (flatPartSize 9) (flatPartSize 9) (nodeCount237 I inputs) (nodeCount258 I inputs) (nodeCount27 I inputs) (inputs.sideCount237) (inputs.sideCount237)

private theorem weights260 : ∀ p : Port, nodeWeight 260 p = nodeWeight 259 (swap p) := by decide +kernel
theorem nodeCount260 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd260 I).sets p) (nodeWeight 260 p) := by
  rw [weights260]
  exact nodeCount259 I inputs (swap p)

private theorem weights261 : ∀ p : Port, nodeWeight 261 p = buildWeight (nodeWeight 236) (nodeWeight 238) (nodeWeight 18) (ownSize 236) (flatPartSize 6) p := by decide +kernel
theorem nodeCount261 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd261 I).sets p) (nodeWeight 261 p) := by
  rw [weights261]
  unfold nd261
  apply binary_count _ _ _ _ _ _ (nodeWeight 236) (nodeWeight 238) (nodeWeight 18) (ownSize 236) (flatPartSize 6) (nodeCount236 I inputs) (nodeCount238 I inputs) (nodeCount18 I inputs) (own_count (nd236 I) (nodeWeight 236) (nodeCount236 I inputs)) (inputs.sideCount236)

private theorem weights262 : ∀ p : Port, nodeWeight 262 p = buildWeight (nodeWeight 237) (nodeWeight 261) (nodeWeight 27) (ownSize 237) (flatPartSize 9) p := by decide +kernel
theorem nodeCount262 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd262 I).sets p) (nodeWeight 262 p) := by
  rw [weights262]
  unfold nd262
  apply binary_count _ _ _ _ _ _ (nodeWeight 237) (nodeWeight 261) (nodeWeight 27) (ownSize 237) (flatPartSize 9) (nodeCount237 I inputs) (nodeCount261 I inputs) (nodeCount27 I inputs) (own_count (nd237 I) (nodeWeight 237) (nodeCount237 I inputs)) (inputs.sideCount237)

private theorem weights263 : ∀ p : Port, nodeWeight 263 p = nodeWeight 262 (swap p) := by decide +kernel
theorem nodeCount263 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd263 I).sets p) (nodeWeight 263 p) := by
  rw [weights263]
  exact nodeCount262 I inputs (swap p)

end C7Rec
