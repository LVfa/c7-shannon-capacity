import NodeCard07

/- Generated from the public rectangle program; SPDX-License-Identifier: MIT -/
namespace C7Rec
open C7
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem weights224 : ∀ p : Port, nodeWeight 224 p = buildWeight (nodeWeight 33) (nodeWeight 201) (nodeWeight 15) (flatPartSize 7) (ownSize 33) p := by decide +kernel
theorem nodeCount224 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd224 I).sets p) (nodeWeight 224 p) := by
  rw [weights224]
  unfold nd224
  apply binary_count _ _ _ _ _ _ (nodeWeight 33) (nodeWeight 201) (nodeWeight 15) (flatPartSize 7) (ownSize 33) (nodeCount33 I inputs) (nodeCount201 I inputs) (nodeCount15 I inputs) (inputs.sideCount33) (own_count (nd33 I) (nodeWeight 33) (nodeCount33 I inputs))

private theorem weights225 : ∀ p : Port, nodeWeight 225 p = buildWeight (nodeWeight 155) (nodeWeight 224) (nodeWeight 15) (flatPartSize 9) (ownSize 155) p := by decide +kernel
theorem nodeCount225 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd225 I).sets p) (nodeWeight 225 p) := by
  rw [weights225]
  unfold nd225
  apply binary_count _ _ _ _ _ _ (nodeWeight 155) (nodeWeight 224) (nodeWeight 15) (flatPartSize 9) (ownSize 155) (nodeCount155 I inputs) (nodeCount224 I inputs) (nodeCount15 I inputs) (inputs.sideCount155) (own_count (nd155 I) (nodeWeight 155) (nodeCount155 I inputs))

private theorem weights226 : ∀ p : Port, nodeWeight 226 p = nodeWeight 225 (swap p) := by decide +kernel
theorem nodeCount226 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd226 I).sets p) (nodeWeight 226 p) := by
  rw [weights226]
  exact nodeCount225 I inputs (swap p)

private theorem weights227 : ∀ p : Port, nodeWeight 227 p = buildWeight (nodeWeight 33) (nodeWeight 206) (nodeWeight 15) (flatPartSize 7) (flatPartSize 7) p := by decide +kernel
theorem nodeCount227 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd227 I).sets p) (nodeWeight 227 p) := by
  rw [weights227]
  unfold nd227
  apply binary_count _ _ _ _ _ _ (nodeWeight 33) (nodeWeight 206) (nodeWeight 15) (flatPartSize 7) (flatPartSize 7) (nodeCount33 I inputs) (nodeCount206 I inputs) (nodeCount15 I inputs) (inputs.sideCount33) (inputs.sideCount33)

private theorem weights228 : ∀ p : Port, nodeWeight 228 p = buildWeight (nodeWeight 155) (nodeWeight 227) (nodeWeight 15) (flatPartSize 9) (flatPartSize 9) p := by decide +kernel
theorem nodeCount228 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd228 I).sets p) (nodeWeight 228 p) := by
  rw [weights228]
  unfold nd228
  apply binary_count _ _ _ _ _ _ (nodeWeight 155) (nodeWeight 227) (nodeWeight 15) (flatPartSize 9) (flatPartSize 9) (nodeCount155 I inputs) (nodeCount227 I inputs) (nodeCount15 I inputs) (inputs.sideCount155) (inputs.sideCount155)

private theorem weights229 : ∀ p : Port, nodeWeight 229 p = nodeWeight 228 (swap p) := by decide +kernel
theorem nodeCount229 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd229 I).sets p) (nodeWeight 229 p) := by
  rw [weights229]
  exact nodeCount228 I inputs (swap p)

private theorem weights230 : ∀ p : Port, nodeWeight 230 p = buildWeight (nodeWeight 33) (nodeWeight 211) (nodeWeight 15) (ownSize 33) (flatPartSize 7) p := by decide +kernel
theorem nodeCount230 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd230 I).sets p) (nodeWeight 230 p) := by
  rw [weights230]
  unfold nd230
  apply binary_count _ _ _ _ _ _ (nodeWeight 33) (nodeWeight 211) (nodeWeight 15) (ownSize 33) (flatPartSize 7) (nodeCount33 I inputs) (nodeCount211 I inputs) (nodeCount15 I inputs) (own_count (nd33 I) (nodeWeight 33) (nodeCount33 I inputs)) (inputs.sideCount33)

private theorem weights231 : ∀ p : Port, nodeWeight 231 p = buildWeight (nodeWeight 155) (nodeWeight 230) (nodeWeight 15) (ownSize 155) (flatPartSize 9) p := by decide +kernel
theorem nodeCount231 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd231 I).sets p) (nodeWeight 231 p) := by
  rw [weights231]
  unfold nd231
  apply binary_count _ _ _ _ _ _ (nodeWeight 155) (nodeWeight 230) (nodeWeight 15) (ownSize 155) (flatPartSize 9) (nodeCount155 I inputs) (nodeCount230 I inputs) (nodeCount15 I inputs) (own_count (nd155 I) (nodeWeight 155) (nodeCount155 I inputs)) (inputs.sideCount155)

private theorem weights232 : ∀ p : Port, nodeWeight 232 p = nodeWeight 231 (swap p) := by decide +kernel
theorem nodeCount232 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd232 I).sets p) (nodeWeight 232 p) := by
  rw [weights232]
  exact nodeCount231 I inputs (swap p)

private theorem weights233 : ∀ p : Port, nodeWeight 233 p = buildWeight (nodeWeight 33) (nodeWeight 216) (nodeWeight 15) (flatPartSize 7) (flatPartSize 7) p := by decide +kernel
theorem nodeCount233 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd233 I).sets p) (nodeWeight 233 p) := by
  rw [weights233]
  unfold nd233
  apply binary_count _ _ _ _ _ _ (nodeWeight 33) (nodeWeight 216) (nodeWeight 15) (flatPartSize 7) (flatPartSize 7) (nodeCount33 I inputs) (nodeCount216 I inputs) (nodeCount15 I inputs) (inputs.sideCount33) (inputs.sideCount33)

private theorem weights234 : ∀ p : Port, nodeWeight 234 p = buildWeight (nodeWeight 155) (nodeWeight 233) (nodeWeight 15) (flatPartSize 9) (flatPartSize 9) p := by decide +kernel
theorem nodeCount234 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd234 I).sets p) (nodeWeight 234 p) := by
  rw [weights234]
  unfold nd234
  apply binary_count _ _ _ _ _ _ (nodeWeight 155) (nodeWeight 233) (nodeWeight 15) (flatPartSize 9) (flatPartSize 9) (nodeCount155 I inputs) (nodeCount233 I inputs) (nodeCount15 I inputs) (inputs.sideCount155) (inputs.sideCount155)

private theorem weights235 : ∀ p : Port, nodeWeight 235 p = nodeWeight 234 (swap p) := by decide +kernel
theorem nodeCount235 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd235 I).sets p) (nodeWeight 235 p) := by
  rw [weights235]
  exact nodeCount234 I inputs (swap p)

private theorem weights236 : ∀ p : Port, nodeWeight 236 p = buildWeight (nodeWeight 4) (nodeWeight 4) (nodeWeight 15) (ownSize 4) (ownSize 4) p := by decide +kernel
theorem nodeCount236 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd236 I).sets p) (nodeWeight 236 p) := by
  rw [weights236]
  unfold nd236
  apply binary_count _ _ _ _ _ _ (nodeWeight 4) (nodeWeight 4) (nodeWeight 15) (ownSize 4) (ownSize 4) (nodeCount4 I inputs) (nodeCount4 I inputs) (nodeCount15 I inputs) (own_count (nd4 I) (nodeWeight 4) (nodeCount4 I inputs)) (own_count (nd4 I) (nodeWeight 4) (nodeCount4 I inputs))

private theorem weights237 : ∀ p : Port, nodeWeight 237 p = buildWeight (nodeWeight 236) (nodeWeight 236) (nodeWeight 18) (ownSize 236) (ownSize 236) p := by decide +kernel
theorem nodeCount237 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd237 I).sets p) (nodeWeight 237 p) := by
  rw [weights237]
  unfold nd237
  apply binary_count _ _ _ _ _ _ (nodeWeight 236) (nodeWeight 236) (nodeWeight 18) (ownSize 236) (ownSize 236) (nodeCount236 I inputs) (nodeCount236 I inputs) (nodeCount18 I inputs) (own_count (nd236 I) (nodeWeight 236) (nodeCount236 I inputs)) (own_count (nd236 I) (nodeWeight 236) (nodeCount236 I inputs))

private theorem weights238 : ∀ p : Port, nodeWeight 238 p = buildWeight (nodeWeight 4) (nodeWeight 144) (nodeWeight 15) (ownSize 4) (ownSize 4) p := by decide +kernel
theorem nodeCount238 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd238 I).sets p) (nodeWeight 238 p) := by
  rw [weights238]
  unfold nd238
  apply binary_count _ _ _ _ _ _ (nodeWeight 4) (nodeWeight 144) (nodeWeight 15) (ownSize 4) (ownSize 4) (nodeCount4 I inputs) (nodeCount144 I inputs) (nodeCount15 I inputs) (own_count (nd4 I) (nodeWeight 4) (nodeCount4 I inputs)) (own_count (nd4 I) (nodeWeight 4) (nodeCount4 I inputs))

private theorem weights239 : ∀ p : Port, nodeWeight 239 p = buildWeight (nodeWeight 236) (nodeWeight 238) (nodeWeight 18) (ownSize 236) (ownSize 236) p := by decide +kernel
theorem nodeCount239 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd239 I).sets p) (nodeWeight 239 p) := by
  rw [weights239]
  unfold nd239
  apply binary_count _ _ _ _ _ _ (nodeWeight 236) (nodeWeight 238) (nodeWeight 18) (ownSize 236) (ownSize 236) (nodeCount236 I inputs) (nodeCount238 I inputs) (nodeCount18 I inputs) (own_count (nd236 I) (nodeWeight 236) (nodeCount236 I inputs)) (own_count (nd236 I) (nodeWeight 236) (nodeCount236 I inputs))

private theorem weights240 : ∀ p : Port, nodeWeight 240 p = buildWeight (nodeWeight 237) (nodeWeight 239) (nodeWeight 27) (ownSize 237) (ownSize 237) p := by decide +kernel
theorem nodeCount240 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd240 I).sets p) (nodeWeight 240 p) := by
  rw [weights240]
  unfold nd240
  apply binary_count _ _ _ _ _ _ (nodeWeight 237) (nodeWeight 239) (nodeWeight 27) (ownSize 237) (ownSize 237) (nodeCount237 I inputs) (nodeCount239 I inputs) (nodeCount27 I inputs) (own_count (nd237 I) (nodeWeight 237) (nodeCount237 I inputs)) (own_count (nd237 I) (nodeWeight 237) (nodeCount237 I inputs))

private theorem weights241 : ∀ p : Port, nodeWeight 241 p = nodeWeight 240 (swap p) := by decide +kernel
theorem nodeCount241 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd241 I).sets p) (nodeWeight 241 p) := by
  rw [weights241]
  exact nodeCount240 I inputs (swap p)

private theorem weights242 : ∀ p : Port, nodeWeight 242 p = buildWeight (nodeWeight 237) (nodeWeight 239) (nodeWeight 27) (ownSize 237) (flatPartSize 9) p := by decide +kernel
theorem nodeCount242 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd242 I).sets p) (nodeWeight 242 p) := by
  rw [weights242]
  unfold nd242
  apply binary_count _ _ _ _ _ _ (nodeWeight 237) (nodeWeight 239) (nodeWeight 27) (ownSize 237) (flatPartSize 9) (nodeCount237 I inputs) (nodeCount239 I inputs) (nodeCount27 I inputs) (own_count (nd237 I) (nodeWeight 237) (nodeCount237 I inputs)) (inputs.sideCount237)

private theorem weights243 : ∀ p : Port, nodeWeight 243 p = nodeWeight 242 (swap p) := by decide +kernel
theorem nodeCount243 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd243 I).sets p) (nodeWeight 243 p) := by
  rw [weights243]
  exact nodeCount242 I inputs (swap p)

private theorem weights244 : ∀ p : Port, nodeWeight 244 p = buildWeight (nodeWeight 4) (nodeWeight 183) (nodeWeight 15) (ownSize 4) (flatPartSize 4) p := by decide +kernel
theorem nodeCount244 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd244 I).sets p) (nodeWeight 244 p) := by
  rw [weights244]
  unfold nd244
  apply binary_count _ _ _ _ _ _ (nodeWeight 4) (nodeWeight 183) (nodeWeight 15) (ownSize 4) (flatPartSize 4) (nodeCount4 I inputs) (nodeCount183 I inputs) (nodeCount15 I inputs) (own_count (nd4 I) (nodeWeight 4) (nodeCount4 I inputs)) (inputs.sideCount4)

private theorem weights245 : ∀ p : Port, nodeWeight 245 p = buildWeight (nodeWeight 236) (nodeWeight 244) (nodeWeight 18) (ownSize 236) (flatPartSize 6) p := by decide +kernel
theorem nodeCount245 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd245 I).sets p) (nodeWeight 245 p) := by
  rw [weights245]
  unfold nd245
  apply binary_count _ _ _ _ _ _ (nodeWeight 236) (nodeWeight 244) (nodeWeight 18) (ownSize 236) (flatPartSize 6) (nodeCount236 I inputs) (nodeCount244 I inputs) (nodeCount18 I inputs) (own_count (nd236 I) (nodeWeight 236) (nodeCount236 I inputs)) (inputs.sideCount236)

private theorem weights246 : ∀ p : Port, nodeWeight 246 p = buildWeight (nodeWeight 237) (nodeWeight 245) (nodeWeight 27) (ownSize 237) (flatPartSize 9) p := by decide +kernel
theorem nodeCount246 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd246 I).sets p) (nodeWeight 246 p) := by
  rw [weights246]
  unfold nd246
  apply binary_count _ _ _ _ _ _ (nodeWeight 237) (nodeWeight 245) (nodeWeight 27) (ownSize 237) (flatPartSize 9) (nodeCount237 I inputs) (nodeCount245 I inputs) (nodeCount27 I inputs) (own_count (nd237 I) (nodeWeight 237) (nodeCount237 I inputs)) (inputs.sideCount237)

private theorem weights247 : ∀ p : Port, nodeWeight 247 p = nodeWeight 246 (swap p) := by decide +kernel
theorem nodeCount247 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd247 I).sets p) (nodeWeight 247 p) := by
  rw [weights247]
  exact nodeCount246 I inputs (swap p)

private theorem weights248 : ∀ p : Port, nodeWeight 248 p = buildWeight (nodeWeight 4) (nodeWeight 168) (nodeWeight 15) (flatPartSize 4) (ownSize 4) p := by decide +kernel
theorem nodeCount248 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd248 I).sets p) (nodeWeight 248 p) := by
  rw [weights248]
  unfold nd248
  apply binary_count _ _ _ _ _ _ (nodeWeight 4) (nodeWeight 168) (nodeWeight 15) (flatPartSize 4) (ownSize 4) (nodeCount4 I inputs) (nodeCount168 I inputs) (nodeCount15 I inputs) (inputs.sideCount4) (own_count (nd4 I) (nodeWeight 4) (nodeCount4 I inputs))

private theorem weights249 : ∀ p : Port, nodeWeight 249 p = buildWeight (nodeWeight 236) (nodeWeight 248) (nodeWeight 18) (flatPartSize 6) (ownSize 236) p := by decide +kernel
theorem nodeCount249 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd249 I).sets p) (nodeWeight 249 p) := by
  rw [weights249]
  unfold nd249
  apply binary_count _ _ _ _ _ _ (nodeWeight 236) (nodeWeight 248) (nodeWeight 18) (flatPartSize 6) (ownSize 236) (nodeCount236 I inputs) (nodeCount248 I inputs) (nodeCount18 I inputs) (inputs.sideCount236) (own_count (nd236 I) (nodeWeight 236) (nodeCount236 I inputs))

private theorem weights250 : ∀ p : Port, nodeWeight 250 p = buildWeight (nodeWeight 237) (nodeWeight 249) (nodeWeight 27) (flatPartSize 9) (ownSize 237) p := by decide +kernel
theorem nodeCount250 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd250 I).sets p) (nodeWeight 250 p) := by
  rw [weights250]
  unfold nd250
  apply binary_count _ _ _ _ _ _ (nodeWeight 237) (nodeWeight 249) (nodeWeight 27) (flatPartSize 9) (ownSize 237) (nodeCount237 I inputs) (nodeCount249 I inputs) (nodeCount27 I inputs) (inputs.sideCount237) (own_count (nd237 I) (nodeWeight 237) (nodeCount237 I inputs))

private theorem weights251 : ∀ p : Port, nodeWeight 251 p = nodeWeight 250 (swap p) := by decide +kernel
theorem nodeCount251 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd251 I).sets p) (nodeWeight 251 p) := by
  rw [weights251]
  exact nodeCount250 I inputs (swap p)

end C7Rec
