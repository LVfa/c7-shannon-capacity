import NodeCard06

/- Generated from the public rectangle program; SPDX-License-Identifier: MIT -/
namespace C7Rec
open C7
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem weights196 : ∀ p : Port, nodeWeight 196 p = buildWeight (nodeWeight 21) (nodeWeight 160) (nodeWeight 0) (ownSize 21) (flatPartSize 6) p := by decide +kernel
theorem nodeCount196 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd196 I).sets p) (nodeWeight 196 p) := by
  rw [weights196]
  unfold nd196
  apply binary_count _ _ _ _ _ _ (nodeWeight 21) (nodeWeight 160) (nodeWeight 0) (ownSize 21) (flatPartSize 6) (nodeCount21 I inputs) (nodeCount160 I inputs) (nodeCount0 I inputs) (own_count (nd21 I) (nodeWeight 21) (nodeCount21 I inputs)) (inputs.sideCount21)

private theorem weights197 : ∀ p : Port, nodeWeight 197 p = buildWeight (nodeWeight 33) (nodeWeight 196) (nodeWeight 0) (ownSize 33) (flatPartSize 7) p := by decide +kernel
theorem nodeCount197 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd197 I).sets p) (nodeWeight 197 p) := by
  rw [weights197]
  unfold nd197
  apply binary_count _ _ _ _ _ _ (nodeWeight 33) (nodeWeight 196) (nodeWeight 0) (ownSize 33) (flatPartSize 7) (nodeCount33 I inputs) (nodeCount196 I inputs) (nodeCount0 I inputs) (own_count (nd33 I) (nodeWeight 33) (nodeCount33 I inputs)) (inputs.sideCount33)

private theorem weights198 : ∀ p : Port, nodeWeight 198 p = buildWeight (nodeWeight 34) (nodeWeight 197) (nodeWeight 0) (ownSize 34) (flatPartSize 8) p := by decide +kernel
theorem nodeCount198 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd198 I).sets p) (nodeWeight 198 p) := by
  rw [weights198]
  unfold nd198
  apply binary_count _ _ _ _ _ _ (nodeWeight 34) (nodeWeight 197) (nodeWeight 0) (ownSize 34) (flatPartSize 8) (nodeCount34 I inputs) (nodeCount197 I inputs) (nodeCount0 I inputs) (own_count (nd34 I) (nodeWeight 34) (nodeCount34 I inputs)) (inputs.sideCount34)

private theorem weights199 : ∀ p : Port, nodeWeight 199 p = buildWeight (nodeWeight 35) (nodeWeight 198) (nodeWeight 15) (ownSize 35) (flatPartSize 9) p := by decide +kernel
theorem nodeCount199 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd199 I).sets p) (nodeWeight 199 p) := by
  rw [weights199]
  unfold nd199
  apply binary_count _ _ _ _ _ _ (nodeWeight 35) (nodeWeight 198) (nodeWeight 15) (ownSize 35) (flatPartSize 9) (nodeCount35 I inputs) (nodeCount198 I inputs) (nodeCount15 I inputs) (own_count (nd35 I) (nodeWeight 35) (nodeCount35 I inputs)) (inputs.sideCount35)

private theorem weights200 : ∀ p : Port, nodeWeight 200 p = nodeWeight 199 (swap p) := by decide +kernel
theorem nodeCount200 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd200 I).sets p) (nodeWeight 200 p) := by
  rw [weights200]
  exact nodeCount199 I inputs (swap p)

private theorem weights201 : ∀ p : Port, nodeWeight 201 p = buildWeight (nodeWeight 21) (nodeWeight 178) (nodeWeight 0) (flatPartSize 6) (ownSize 21) p := by decide +kernel
theorem nodeCount201 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd201 I).sets p) (nodeWeight 201 p) := by
  rw [weights201]
  unfold nd201
  apply binary_count _ _ _ _ _ _ (nodeWeight 21) (nodeWeight 178) (nodeWeight 0) (flatPartSize 6) (ownSize 21) (nodeCount21 I inputs) (nodeCount178 I inputs) (nodeCount0 I inputs) (inputs.sideCount21) (own_count (nd21 I) (nodeWeight 21) (nodeCount21 I inputs))

private theorem weights202 : ∀ p : Port, nodeWeight 202 p = buildWeight (nodeWeight 33) (nodeWeight 201) (nodeWeight 0) (flatPartSize 7) (ownSize 33) p := by decide +kernel
theorem nodeCount202 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd202 I).sets p) (nodeWeight 202 p) := by
  rw [weights202]
  unfold nd202
  apply binary_count _ _ _ _ _ _ (nodeWeight 33) (nodeWeight 201) (nodeWeight 0) (flatPartSize 7) (ownSize 33) (nodeCount33 I inputs) (nodeCount201 I inputs) (nodeCount0 I inputs) (inputs.sideCount33) (own_count (nd33 I) (nodeWeight 33) (nodeCount33 I inputs))

private theorem weights203 : ∀ p : Port, nodeWeight 203 p = buildWeight (nodeWeight 34) (nodeWeight 202) (nodeWeight 0) (flatPartSize 8) (ownSize 34) p := by decide +kernel
theorem nodeCount203 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd203 I).sets p) (nodeWeight 203 p) := by
  rw [weights203]
  unfold nd203
  apply binary_count _ _ _ _ _ _ (nodeWeight 34) (nodeWeight 202) (nodeWeight 0) (flatPartSize 8) (ownSize 34) (nodeCount34 I inputs) (nodeCount202 I inputs) (nodeCount0 I inputs) (inputs.sideCount34) (own_count (nd34 I) (nodeWeight 34) (nodeCount34 I inputs))

private theorem weights204 : ∀ p : Port, nodeWeight 204 p = buildWeight (nodeWeight 35) (nodeWeight 203) (nodeWeight 15) (flatPartSize 9) (ownSize 35) p := by decide +kernel
theorem nodeCount204 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd204 I).sets p) (nodeWeight 204 p) := by
  rw [weights204]
  unfold nd204
  apply binary_count _ _ _ _ _ _ (nodeWeight 35) (nodeWeight 203) (nodeWeight 15) (flatPartSize 9) (ownSize 35) (nodeCount35 I inputs) (nodeCount203 I inputs) (nodeCount15 I inputs) (inputs.sideCount35) (own_count (nd35 I) (nodeWeight 35) (nodeCount35 I inputs))

private theorem weights205 : ∀ p : Port, nodeWeight 205 p = nodeWeight 204 (swap p) := by decide +kernel
theorem nodeCount205 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd205 I).sets p) (nodeWeight 205 p) := by
  rw [weights205]
  exact nodeCount204 I inputs (swap p)

private theorem weights206 : ∀ p : Port, nodeWeight 206 p = buildWeight (nodeWeight 21) (nodeWeight 170) (nodeWeight 0) (flatPartSize 6) (flatPartSize 6) p := by decide +kernel
theorem nodeCount206 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd206 I).sets p) (nodeWeight 206 p) := by
  rw [weights206]
  unfold nd206
  apply binary_count _ _ _ _ _ _ (nodeWeight 21) (nodeWeight 170) (nodeWeight 0) (flatPartSize 6) (flatPartSize 6) (nodeCount21 I inputs) (nodeCount170 I inputs) (nodeCount0 I inputs) (inputs.sideCount21) (inputs.sideCount21)

private theorem weights207 : ∀ p : Port, nodeWeight 207 p = buildWeight (nodeWeight 33) (nodeWeight 206) (nodeWeight 0) (flatPartSize 7) (flatPartSize 7) p := by decide +kernel
theorem nodeCount207 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd207 I).sets p) (nodeWeight 207 p) := by
  rw [weights207]
  unfold nd207
  apply binary_count _ _ _ _ _ _ (nodeWeight 33) (nodeWeight 206) (nodeWeight 0) (flatPartSize 7) (flatPartSize 7) (nodeCount33 I inputs) (nodeCount206 I inputs) (nodeCount0 I inputs) (inputs.sideCount33) (inputs.sideCount33)

private theorem weights208 : ∀ p : Port, nodeWeight 208 p = buildWeight (nodeWeight 34) (nodeWeight 207) (nodeWeight 0) (flatPartSize 8) (flatPartSize 8) p := by decide +kernel
theorem nodeCount208 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd208 I).sets p) (nodeWeight 208 p) := by
  rw [weights208]
  unfold nd208
  apply binary_count _ _ _ _ _ _ (nodeWeight 34) (nodeWeight 207) (nodeWeight 0) (flatPartSize 8) (flatPartSize 8) (nodeCount34 I inputs) (nodeCount207 I inputs) (nodeCount0 I inputs) (inputs.sideCount34) (inputs.sideCount34)

private theorem weights209 : ∀ p : Port, nodeWeight 209 p = buildWeight (nodeWeight 35) (nodeWeight 208) (nodeWeight 15) (flatPartSize 9) (flatPartSize 9) p := by decide +kernel
theorem nodeCount209 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd209 I).sets p) (nodeWeight 209 p) := by
  rw [weights209]
  unfold nd209
  apply binary_count _ _ _ _ _ _ (nodeWeight 35) (nodeWeight 208) (nodeWeight 15) (flatPartSize 9) (flatPartSize 9) (nodeCount35 I inputs) (nodeCount208 I inputs) (nodeCount15 I inputs) (inputs.sideCount35) (inputs.sideCount35)

private theorem weights210 : ∀ p : Port, nodeWeight 210 p = nodeWeight 209 (swap p) := by decide +kernel
theorem nodeCount210 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd210 I).sets p) (nodeWeight 210 p) := by
  rw [weights210]
  exact nodeCount209 I inputs (swap p)

private theorem weights211 : ∀ p : Port, nodeWeight 211 p = buildWeight (nodeWeight 21) (nodeWeight 185) (nodeWeight 0) (ownSize 21) (flatPartSize 6) p := by decide +kernel
theorem nodeCount211 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd211 I).sets p) (nodeWeight 211 p) := by
  rw [weights211]
  unfold nd211
  apply binary_count _ _ _ _ _ _ (nodeWeight 21) (nodeWeight 185) (nodeWeight 0) (ownSize 21) (flatPartSize 6) (nodeCount21 I inputs) (nodeCount185 I inputs) (nodeCount0 I inputs) (own_count (nd21 I) (nodeWeight 21) (nodeCount21 I inputs)) (inputs.sideCount21)

private theorem weights212 : ∀ p : Port, nodeWeight 212 p = buildWeight (nodeWeight 33) (nodeWeight 211) (nodeWeight 0) (ownSize 33) (flatPartSize 7) p := by decide +kernel
theorem nodeCount212 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd212 I).sets p) (nodeWeight 212 p) := by
  rw [weights212]
  unfold nd212
  apply binary_count _ _ _ _ _ _ (nodeWeight 33) (nodeWeight 211) (nodeWeight 0) (ownSize 33) (flatPartSize 7) (nodeCount33 I inputs) (nodeCount211 I inputs) (nodeCount0 I inputs) (own_count (nd33 I) (nodeWeight 33) (nodeCount33 I inputs)) (inputs.sideCount33)

private theorem weights213 : ∀ p : Port, nodeWeight 213 p = buildWeight (nodeWeight 34) (nodeWeight 212) (nodeWeight 0) (ownSize 34) (flatPartSize 8) p := by decide +kernel
theorem nodeCount213 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd213 I).sets p) (nodeWeight 213 p) := by
  rw [weights213]
  unfold nd213
  apply binary_count _ _ _ _ _ _ (nodeWeight 34) (nodeWeight 212) (nodeWeight 0) (ownSize 34) (flatPartSize 8) (nodeCount34 I inputs) (nodeCount212 I inputs) (nodeCount0 I inputs) (own_count (nd34 I) (nodeWeight 34) (nodeCount34 I inputs)) (inputs.sideCount34)

private theorem weights214 : ∀ p : Port, nodeWeight 214 p = buildWeight (nodeWeight 35) (nodeWeight 213) (nodeWeight 15) (ownSize 35) (flatPartSize 9) p := by decide +kernel
theorem nodeCount214 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd214 I).sets p) (nodeWeight 214 p) := by
  rw [weights214]
  unfold nd214
  apply binary_count _ _ _ _ _ _ (nodeWeight 35) (nodeWeight 213) (nodeWeight 15) (ownSize 35) (flatPartSize 9) (nodeCount35 I inputs) (nodeCount213 I inputs) (nodeCount15 I inputs) (own_count (nd35 I) (nodeWeight 35) (nodeCount35 I inputs)) (inputs.sideCount35)

private theorem weights215 : ∀ p : Port, nodeWeight 215 p = nodeWeight 214 (swap p) := by decide +kernel
theorem nodeCount215 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd215 I).sets p) (nodeWeight 215 p) := by
  rw [weights215]
  exact nodeCount214 I inputs (swap p)

private theorem weights216 : ∀ p : Port, nodeWeight 216 p = buildWeight (nodeWeight 21) (nodeWeight 192) (nodeWeight 0) (flatPartSize 6) (flatPartSize 6) p := by decide +kernel
theorem nodeCount216 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd216 I).sets p) (nodeWeight 216 p) := by
  rw [weights216]
  unfold nd216
  apply binary_count _ _ _ _ _ _ (nodeWeight 21) (nodeWeight 192) (nodeWeight 0) (flatPartSize 6) (flatPartSize 6) (nodeCount21 I inputs) (nodeCount192 I inputs) (nodeCount0 I inputs) (inputs.sideCount21) (inputs.sideCount21)

private theorem weights217 : ∀ p : Port, nodeWeight 217 p = buildWeight (nodeWeight 33) (nodeWeight 216) (nodeWeight 0) (flatPartSize 7) (flatPartSize 7) p := by decide +kernel
theorem nodeCount217 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd217 I).sets p) (nodeWeight 217 p) := by
  rw [weights217]
  unfold nd217
  apply binary_count _ _ _ _ _ _ (nodeWeight 33) (nodeWeight 216) (nodeWeight 0) (flatPartSize 7) (flatPartSize 7) (nodeCount33 I inputs) (nodeCount216 I inputs) (nodeCount0 I inputs) (inputs.sideCount33) (inputs.sideCount33)

private theorem weights218 : ∀ p : Port, nodeWeight 218 p = buildWeight (nodeWeight 34) (nodeWeight 217) (nodeWeight 0) (flatPartSize 8) (flatPartSize 8) p := by decide +kernel
theorem nodeCount218 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd218 I).sets p) (nodeWeight 218 p) := by
  rw [weights218]
  unfold nd218
  apply binary_count _ _ _ _ _ _ (nodeWeight 34) (nodeWeight 217) (nodeWeight 0) (flatPartSize 8) (flatPartSize 8) (nodeCount34 I inputs) (nodeCount217 I inputs) (nodeCount0 I inputs) (inputs.sideCount34) (inputs.sideCount34)

private theorem weights219 : ∀ p : Port, nodeWeight 219 p = buildWeight (nodeWeight 35) (nodeWeight 218) (nodeWeight 15) (flatPartSize 9) (flatPartSize 9) p := by decide +kernel
theorem nodeCount219 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd219 I).sets p) (nodeWeight 219 p) := by
  rw [weights219]
  unfold nd219
  apply binary_count _ _ _ _ _ _ (nodeWeight 35) (nodeWeight 218) (nodeWeight 15) (flatPartSize 9) (flatPartSize 9) (nodeCount35 I inputs) (nodeCount218 I inputs) (nodeCount15 I inputs) (inputs.sideCount35) (inputs.sideCount35)

private theorem weights220 : ∀ p : Port, nodeWeight 220 p = nodeWeight 219 (swap p) := by decide +kernel
theorem nodeCount220 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd220 I).sets p) (nodeWeight 220 p) := by
  rw [weights220]
  exact nodeCount219 I inputs (swap p)

private theorem weights221 : ∀ p : Port, nodeWeight 221 p = buildWeight (nodeWeight 33) (nodeWeight 196) (nodeWeight 15) (ownSize 33) (flatPartSize 7) p := by decide +kernel
theorem nodeCount221 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd221 I).sets p) (nodeWeight 221 p) := by
  rw [weights221]
  unfold nd221
  apply binary_count _ _ _ _ _ _ (nodeWeight 33) (nodeWeight 196) (nodeWeight 15) (ownSize 33) (flatPartSize 7) (nodeCount33 I inputs) (nodeCount196 I inputs) (nodeCount15 I inputs) (own_count (nd33 I) (nodeWeight 33) (nodeCount33 I inputs)) (inputs.sideCount33)

private theorem weights222 : ∀ p : Port, nodeWeight 222 p = buildWeight (nodeWeight 155) (nodeWeight 221) (nodeWeight 15) (ownSize 155) (flatPartSize 9) p := by decide +kernel
theorem nodeCount222 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd222 I).sets p) (nodeWeight 222 p) := by
  rw [weights222]
  unfold nd222
  apply binary_count _ _ _ _ _ _ (nodeWeight 155) (nodeWeight 221) (nodeWeight 15) (ownSize 155) (flatPartSize 9) (nodeCount155 I inputs) (nodeCount221 I inputs) (nodeCount15 I inputs) (own_count (nd155 I) (nodeWeight 155) (nodeCount155 I inputs)) (inputs.sideCount155)

private theorem weights223 : ∀ p : Port, nodeWeight 223 p = nodeWeight 222 (swap p) := by decide +kernel
theorem nodeCount223 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd223 I).sets p) (nodeWeight 223 p) := by
  rw [weights223]
  exact nodeCount222 I inputs (swap p)

end C7Rec
