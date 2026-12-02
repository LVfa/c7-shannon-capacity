import NodeCard05

/- Generated from the public rectangle program; SPDX-License-Identifier: MIT -/
namespace C7Rec
open C7
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem weights168 : ∀ p : Port, nodeWeight 168 p = buildWeight (nodeWeight 3) (nodeWeight 167) (nodeWeight 0) (flatPartSize 3) (ownSize 3) p := by decide +kernel
theorem nodeCount168 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd168 I).sets p) (nodeWeight 168 p) := by
  rw [weights168]
  unfold nd168
  apply binary_count _ _ _ _ _ _ (nodeWeight 3) (nodeWeight 167) (nodeWeight 0) (flatPartSize 3) (ownSize 3) (nodeCount3 I inputs) (nodeCount167 I inputs) (nodeCount0 I inputs) (inputs.sideCount3) (own_count (nd3 I) (nodeWeight 3) (nodeCount3 I inputs))

private theorem weights169 : ∀ p : Port, nodeWeight 169 p = buildWeight (nodeWeight 4) (nodeWeight 168) (nodeWeight 0) (flatPartSize 4) (flatPartSize 4) p := by decide +kernel
theorem nodeCount169 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd169 I).sets p) (nodeWeight 169 p) := by
  rw [weights169]
  unfold nd169
  apply binary_count _ _ _ _ _ _ (nodeWeight 4) (nodeWeight 168) (nodeWeight 0) (flatPartSize 4) (flatPartSize 4) (nodeCount4 I inputs) (nodeCount168 I inputs) (nodeCount0 I inputs) (inputs.sideCount4) (inputs.sideCount4)

private theorem weights170 : ∀ p : Port, nodeWeight 170 p = buildWeight (nodeWeight 20) (nodeWeight 169) (nodeWeight 0) (flatPartSize 5) (flatPartSize 5) p := by decide +kernel
theorem nodeCount170 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd170 I).sets p) (nodeWeight 170 p) := by
  rw [weights170]
  unfold nd170
  apply binary_count _ _ _ _ _ _ (nodeWeight 20) (nodeWeight 169) (nodeWeight 0) (flatPartSize 5) (flatPartSize 5) (nodeCount20 I inputs) (nodeCount169 I inputs) (nodeCount0 I inputs) (inputs.sideCount20) (inputs.sideCount20)

private theorem weights171 : ∀ p : Port, nodeWeight 171 p = buildWeight (nodeWeight 21) (nodeWeight 170) (nodeWeight 1) (flatPartSize 6) (flatPartSize 6) p := by decide +kernel
theorem nodeCount171 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd171 I).sets p) (nodeWeight 171 p) := by
  rw [weights171]
  unfold nd171
  apply binary_count _ _ _ _ _ _ (nodeWeight 21) (nodeWeight 170) (nodeWeight 1) (flatPartSize 6) (flatPartSize 6) (nodeCount21 I inputs) (nodeCount170 I inputs) (nodeCount1 I inputs) (inputs.sideCount21) (inputs.sideCount21)

private theorem weights172 : ∀ p : Port, nodeWeight 172 p = buildWeight (nodeWeight 141) (nodeWeight 171) (nodeWeight 1) (flatPartSize 7) (flatPartSize 7) p := by decide +kernel
theorem nodeCount172 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd172 I).sets p) (nodeWeight 172 p) := by
  rw [weights172]
  unfold nd172
  apply binary_count _ _ _ _ _ _ (nodeWeight 141) (nodeWeight 171) (nodeWeight 1) (flatPartSize 7) (flatPartSize 7) (nodeCount141 I inputs) (nodeCount171 I inputs) (nodeCount1 I inputs) (inputs.sideCount141) (inputs.sideCount141)

private theorem weights173 : ∀ p : Port, nodeWeight 173 p = nodeWeight 172 (swap p) := by decide +kernel
theorem nodeCount173 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd173 I).sets p) (nodeWeight 173 p) := by
  rw [weights173]
  exact nodeCount172 I inputs (swap p)

private theorem weights174 : ∀ p : Port, nodeWeight 174 p = buildWeight (nodeWeight 21) (nodeWeight 146) (nodeWeight 1) (flatPartSize 6) (ownSize 21) p := by decide +kernel
theorem nodeCount174 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd174 I).sets p) (nodeWeight 174 p) := by
  rw [weights174]
  unfold nd174
  apply binary_count _ _ _ _ _ _ (nodeWeight 21) (nodeWeight 146) (nodeWeight 1) (flatPartSize 6) (ownSize 21) (nodeCount21 I inputs) (nodeCount146 I inputs) (nodeCount1 I inputs) (inputs.sideCount21) (own_count (nd21 I) (nodeWeight 21) (nodeCount21 I inputs))

private theorem weights175 : ∀ p : Port, nodeWeight 175 p = buildWeight (nodeWeight 141) (nodeWeight 174) (nodeWeight 1) (flatPartSize 7) (ownSize 141) p := by decide +kernel
theorem nodeCount175 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd175 I).sets p) (nodeWeight 175 p) := by
  rw [weights175]
  unfold nd175
  apply binary_count _ _ _ _ _ _ (nodeWeight 141) (nodeWeight 174) (nodeWeight 1) (flatPartSize 7) (ownSize 141) (nodeCount141 I inputs) (nodeCount174 I inputs) (nodeCount1 I inputs) (inputs.sideCount141) (own_count (nd141 I) (nodeWeight 141) (nodeCount141 I inputs))

private theorem weights176 : ∀ p : Port, nodeWeight 176 p = nodeWeight 175 (swap p) := by decide +kernel
theorem nodeCount176 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd176 I).sets p) (nodeWeight 176 p) := by
  rw [weights176]
  exact nodeCount175 I inputs (swap p)

private theorem weights177 : ∀ p : Port, nodeWeight 177 p = buildWeight (nodeWeight 4) (nodeWeight 168) (nodeWeight 0) (flatPartSize 4) (ownSize 4) p := by decide +kernel
theorem nodeCount177 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd177 I).sets p) (nodeWeight 177 p) := by
  rw [weights177]
  unfold nd177
  apply binary_count _ _ _ _ _ _ (nodeWeight 4) (nodeWeight 168) (nodeWeight 0) (flatPartSize 4) (ownSize 4) (nodeCount4 I inputs) (nodeCount168 I inputs) (nodeCount0 I inputs) (inputs.sideCount4) (own_count (nd4 I) (nodeWeight 4) (nodeCount4 I inputs))

private theorem weights178 : ∀ p : Port, nodeWeight 178 p = buildWeight (nodeWeight 20) (nodeWeight 177) (nodeWeight 0) (flatPartSize 5) (ownSize 20) p := by decide +kernel
theorem nodeCount178 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd178 I).sets p) (nodeWeight 178 p) := by
  rw [weights178]
  unfold nd178
  apply binary_count _ _ _ _ _ _ (nodeWeight 20) (nodeWeight 177) (nodeWeight 0) (flatPartSize 5) (ownSize 20) (nodeCount20 I inputs) (nodeCount177 I inputs) (nodeCount0 I inputs) (inputs.sideCount20) (own_count (nd20 I) (nodeWeight 20) (nodeCount20 I inputs))

private theorem weights179 : ∀ p : Port, nodeWeight 179 p = buildWeight (nodeWeight 21) (nodeWeight 178) (nodeWeight 1) (flatPartSize 6) (ownSize 21) p := by decide +kernel
theorem nodeCount179 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd179 I).sets p) (nodeWeight 179 p) := by
  rw [weights179]
  unfold nd179
  apply binary_count _ _ _ _ _ _ (nodeWeight 21) (nodeWeight 178) (nodeWeight 1) (flatPartSize 6) (ownSize 21) (nodeCount21 I inputs) (nodeCount178 I inputs) (nodeCount1 I inputs) (inputs.sideCount21) (own_count (nd21 I) (nodeWeight 21) (nodeCount21 I inputs))

private theorem weights180 : ∀ p : Port, nodeWeight 180 p = buildWeight (nodeWeight 141) (nodeWeight 179) (nodeWeight 1) (flatPartSize 7) (ownSize 141) p := by decide +kernel
theorem nodeCount180 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd180 I).sets p) (nodeWeight 180 p) := by
  rw [weights180]
  unfold nd180
  apply binary_count _ _ _ _ _ _ (nodeWeight 141) (nodeWeight 179) (nodeWeight 1) (flatPartSize 7) (ownSize 141) (nodeCount141 I inputs) (nodeCount179 I inputs) (nodeCount1 I inputs) (inputs.sideCount141) (own_count (nd141 I) (nodeWeight 141) (nodeCount141 I inputs))

private theorem weights181 : ∀ p : Port, nodeWeight 181 p = nodeWeight 180 (swap p) := by decide +kernel
theorem nodeCount181 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd181 I).sets p) (nodeWeight 181 p) := by
  rw [weights181]
  exact nodeCount180 I inputs (swap p)

private theorem weights182 : ∀ p : Port, nodeWeight 182 p = buildWeight (nodeWeight 2) (nodeWeight 142) (nodeWeight 0) (ownSize 2) (flatPartSize 2) p := by decide +kernel
theorem nodeCount182 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd182 I).sets p) (nodeWeight 182 p) := by
  rw [weights182]
  unfold nd182
  apply binary_count _ _ _ _ _ _ (nodeWeight 2) (nodeWeight 142) (nodeWeight 0) (ownSize 2) (flatPartSize 2) (nodeCount2 I inputs) (nodeCount142 I inputs) (nodeCount0 I inputs) (own_count (nd2 I) (nodeWeight 2) (nodeCount2 I inputs)) (inputs.sideCount2)

private theorem weights183 : ∀ p : Port, nodeWeight 183 p = buildWeight (nodeWeight 3) (nodeWeight 182) (nodeWeight 0) (ownSize 3) (flatPartSize 3) p := by decide +kernel
theorem nodeCount183 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd183 I).sets p) (nodeWeight 183 p) := by
  rw [weights183]
  unfold nd183
  apply binary_count _ _ _ _ _ _ (nodeWeight 3) (nodeWeight 182) (nodeWeight 0) (ownSize 3) (flatPartSize 3) (nodeCount3 I inputs) (nodeCount182 I inputs) (nodeCount0 I inputs) (own_count (nd3 I) (nodeWeight 3) (nodeCount3 I inputs)) (inputs.sideCount3)

private theorem weights184 : ∀ p : Port, nodeWeight 184 p = buildWeight (nodeWeight 4) (nodeWeight 183) (nodeWeight 0) (ownSize 4) (flatPartSize 4) p := by decide +kernel
theorem nodeCount184 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd184 I).sets p) (nodeWeight 184 p) := by
  rw [weights184]
  unfold nd184
  apply binary_count _ _ _ _ _ _ (nodeWeight 4) (nodeWeight 183) (nodeWeight 0) (ownSize 4) (flatPartSize 4) (nodeCount4 I inputs) (nodeCount183 I inputs) (nodeCount0 I inputs) (own_count (nd4 I) (nodeWeight 4) (nodeCount4 I inputs)) (inputs.sideCount4)

private theorem weights185 : ∀ p : Port, nodeWeight 185 p = buildWeight (nodeWeight 20) (nodeWeight 184) (nodeWeight 0) (ownSize 20) (flatPartSize 5) p := by decide +kernel
theorem nodeCount185 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd185 I).sets p) (nodeWeight 185 p) := by
  rw [weights185]
  unfold nd185
  apply binary_count _ _ _ _ _ _ (nodeWeight 20) (nodeWeight 184) (nodeWeight 0) (ownSize 20) (flatPartSize 5) (nodeCount20 I inputs) (nodeCount184 I inputs) (nodeCount0 I inputs) (own_count (nd20 I) (nodeWeight 20) (nodeCount20 I inputs)) (inputs.sideCount20)

private theorem weights186 : ∀ p : Port, nodeWeight 186 p = buildWeight (nodeWeight 21) (nodeWeight 185) (nodeWeight 1) (ownSize 21) (flatPartSize 6) p := by decide +kernel
theorem nodeCount186 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd186 I).sets p) (nodeWeight 186 p) := by
  rw [weights186]
  unfold nd186
  apply binary_count _ _ _ _ _ _ (nodeWeight 21) (nodeWeight 185) (nodeWeight 1) (ownSize 21) (flatPartSize 6) (nodeCount21 I inputs) (nodeCount185 I inputs) (nodeCount1 I inputs) (own_count (nd21 I) (nodeWeight 21) (nodeCount21 I inputs)) (inputs.sideCount21)

private theorem weights187 : ∀ p : Port, nodeWeight 187 p = buildWeight (nodeWeight 141) (nodeWeight 186) (nodeWeight 1) (ownSize 141) (flatPartSize 7) p := by decide +kernel
theorem nodeCount187 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd187 I).sets p) (nodeWeight 187 p) := by
  rw [weights187]
  unfold nd187
  apply binary_count _ _ _ _ _ _ (nodeWeight 141) (nodeWeight 186) (nodeWeight 1) (ownSize 141) (flatPartSize 7) (nodeCount141 I inputs) (nodeCount186 I inputs) (nodeCount1 I inputs) (own_count (nd141 I) (nodeWeight 141) (nodeCount141 I inputs)) (inputs.sideCount141)

private theorem weights188 : ∀ p : Port, nodeWeight 188 p = nodeWeight 187 (swap p) := by decide +kernel
theorem nodeCount188 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd188 I).sets p) (nodeWeight 188 p) := by
  rw [weights188]
  exact nodeCount187 I inputs (swap p)

private theorem weights189 : ∀ p : Port, nodeWeight 189 p = buildWeight (nodeWeight 2) (nodeWeight 142) (nodeWeight 0) (flatPartSize 2) (flatPartSize 2) p := by decide +kernel
theorem nodeCount189 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd189 I).sets p) (nodeWeight 189 p) := by
  rw [weights189]
  unfold nd189
  apply binary_count _ _ _ _ _ _ (nodeWeight 2) (nodeWeight 142) (nodeWeight 0) (flatPartSize 2) (flatPartSize 2) (nodeCount2 I inputs) (nodeCount142 I inputs) (nodeCount0 I inputs) (inputs.sideCount2) (inputs.sideCount2)

private theorem weights190 : ∀ p : Port, nodeWeight 190 p = buildWeight (nodeWeight 3) (nodeWeight 189) (nodeWeight 0) (flatPartSize 3) (flatPartSize 3) p := by decide +kernel
theorem nodeCount190 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd190 I).sets p) (nodeWeight 190 p) := by
  rw [weights190]
  unfold nd190
  apply binary_count _ _ _ _ _ _ (nodeWeight 3) (nodeWeight 189) (nodeWeight 0) (flatPartSize 3) (flatPartSize 3) (nodeCount3 I inputs) (nodeCount189 I inputs) (nodeCount0 I inputs) (inputs.sideCount3) (inputs.sideCount3)

private theorem weights191 : ∀ p : Port, nodeWeight 191 p = buildWeight (nodeWeight 4) (nodeWeight 190) (nodeWeight 0) (flatPartSize 4) (flatPartSize 4) p := by decide +kernel
theorem nodeCount191 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd191 I).sets p) (nodeWeight 191 p) := by
  rw [weights191]
  unfold nd191
  apply binary_count _ _ _ _ _ _ (nodeWeight 4) (nodeWeight 190) (nodeWeight 0) (flatPartSize 4) (flatPartSize 4) (nodeCount4 I inputs) (nodeCount190 I inputs) (nodeCount0 I inputs) (inputs.sideCount4) (inputs.sideCount4)

private theorem weights192 : ∀ p : Port, nodeWeight 192 p = buildWeight (nodeWeight 20) (nodeWeight 191) (nodeWeight 0) (flatPartSize 5) (flatPartSize 5) p := by decide +kernel
theorem nodeCount192 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd192 I).sets p) (nodeWeight 192 p) := by
  rw [weights192]
  unfold nd192
  apply binary_count _ _ _ _ _ _ (nodeWeight 20) (nodeWeight 191) (nodeWeight 0) (flatPartSize 5) (flatPartSize 5) (nodeCount20 I inputs) (nodeCount191 I inputs) (nodeCount0 I inputs) (inputs.sideCount20) (inputs.sideCount20)

private theorem weights193 : ∀ p : Port, nodeWeight 193 p = buildWeight (nodeWeight 21) (nodeWeight 192) (nodeWeight 1) (flatPartSize 6) (flatPartSize 6) p := by decide +kernel
theorem nodeCount193 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd193 I).sets p) (nodeWeight 193 p) := by
  rw [weights193]
  unfold nd193
  apply binary_count _ _ _ _ _ _ (nodeWeight 21) (nodeWeight 192) (nodeWeight 1) (flatPartSize 6) (flatPartSize 6) (nodeCount21 I inputs) (nodeCount192 I inputs) (nodeCount1 I inputs) (inputs.sideCount21) (inputs.sideCount21)

private theorem weights194 : ∀ p : Port, nodeWeight 194 p = buildWeight (nodeWeight 141) (nodeWeight 193) (nodeWeight 1) (flatPartSize 7) (flatPartSize 7) p := by decide +kernel
theorem nodeCount194 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd194 I).sets p) (nodeWeight 194 p) := by
  rw [weights194]
  unfold nd194
  apply binary_count _ _ _ _ _ _ (nodeWeight 141) (nodeWeight 193) (nodeWeight 1) (flatPartSize 7) (flatPartSize 7) (nodeCount141 I inputs) (nodeCount193 I inputs) (nodeCount1 I inputs) (inputs.sideCount141) (inputs.sideCount141)

private theorem weights195 : ∀ p : Port, nodeWeight 195 p = nodeWeight 194 (swap p) := by decide +kernel
theorem nodeCount195 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd195 I).sets p) (nodeWeight 195 p) := by
  rw [weights195]
  exact nodeCount194 I inputs (swap p)

end C7Rec
