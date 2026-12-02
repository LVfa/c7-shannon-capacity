import NodeCard04

/- Generated from the public rectangle program; SPDX-License-Identifier: MIT -/
namespace C7Rec
open C7
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem weights140 : ∀ p : Port, nodeWeight 140 p = buildWeight (nodeWeight 64) (nodeWeight 139) (nodeWeight 68) (ownSize 64) (ownSize 64) p := by decide +kernel
theorem nodeCount140 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd140 I).sets p) (nodeWeight 140 p) := by
  rw [weights140]
  unfold nd140
  apply binary_count _ _ _ _ _ _ (nodeWeight 64) (nodeWeight 139) (nodeWeight 68) (ownSize 64) (ownSize 64) (nodeCount64 I inputs) (nodeCount139 I inputs) (nodeCount68 I inputs) (own_count (nd64 I) (nodeWeight 64) (nodeCount64 I inputs)) (own_count (nd64 I) (nodeWeight 64) (nodeCount64 I inputs))

private theorem weights141 : ∀ p : Port, nodeWeight 141 p = buildWeight (nodeWeight 21) (nodeWeight 21) (nodeWeight 1) (ownSize 21) (ownSize 21) p := by decide +kernel
theorem nodeCount141 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd141 I).sets p) (nodeWeight 141 p) := by
  rw [weights141]
  unfold nd141
  apply binary_count _ _ _ _ _ _ (nodeWeight 21) (nodeWeight 21) (nodeWeight 1) (ownSize 21) (ownSize 21) (nodeCount21 I inputs) (nodeCount21 I inputs) (nodeCount1 I inputs) (own_count (nd21 I) (nodeWeight 21) (nodeCount21 I inputs)) (own_count (nd21 I) (nodeWeight 21) (nodeCount21 I inputs))

private theorem weights142 : ∀ p : Port, nodeWeight 142 p = buildWeight (nodeWeight 1) (nodeWeight 1) (nodeWeight 0) (ownSize 1) (ownSize 1) p := by decide +kernel
theorem nodeCount142 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd142 I).sets p) (nodeWeight 142 p) := by
  rw [weights142]
  unfold nd142
  apply binary_count _ _ _ _ _ _ (nodeWeight 1) (nodeWeight 1) (nodeWeight 0) (ownSize 1) (ownSize 1) (nodeCount1 I inputs) (nodeCount1 I inputs) (nodeCount0 I inputs) (own_count (nd1 I) (nodeWeight 1) (nodeCount1 I inputs)) (own_count (nd1 I) (nodeWeight 1) (nodeCount1 I inputs))

private theorem weights143 : ∀ p : Port, nodeWeight 143 p = buildWeight (nodeWeight 2) (nodeWeight 142) (nodeWeight 0) (ownSize 2) (ownSize 2) p := by decide +kernel
theorem nodeCount143 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd143 I).sets p) (nodeWeight 143 p) := by
  rw [weights143]
  unfold nd143
  apply binary_count _ _ _ _ _ _ (nodeWeight 2) (nodeWeight 142) (nodeWeight 0) (ownSize 2) (ownSize 2) (nodeCount2 I inputs) (nodeCount142 I inputs) (nodeCount0 I inputs) (own_count (nd2 I) (nodeWeight 2) (nodeCount2 I inputs)) (own_count (nd2 I) (nodeWeight 2) (nodeCount2 I inputs))

private theorem weights144 : ∀ p : Port, nodeWeight 144 p = buildWeight (nodeWeight 3) (nodeWeight 143) (nodeWeight 0) (ownSize 3) (ownSize 3) p := by decide +kernel
theorem nodeCount144 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd144 I).sets p) (nodeWeight 144 p) := by
  rw [weights144]
  unfold nd144
  apply binary_count _ _ _ _ _ _ (nodeWeight 3) (nodeWeight 143) (nodeWeight 0) (ownSize 3) (ownSize 3) (nodeCount3 I inputs) (nodeCount143 I inputs) (nodeCount0 I inputs) (own_count (nd3 I) (nodeWeight 3) (nodeCount3 I inputs)) (own_count (nd3 I) (nodeWeight 3) (nodeCount3 I inputs))

private theorem weights145 : ∀ p : Port, nodeWeight 145 p = buildWeight (nodeWeight 4) (nodeWeight 144) (nodeWeight 0) (ownSize 4) (ownSize 4) p := by decide +kernel
theorem nodeCount145 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd145 I).sets p) (nodeWeight 145 p) := by
  rw [weights145]
  unfold nd145
  apply binary_count _ _ _ _ _ _ (nodeWeight 4) (nodeWeight 144) (nodeWeight 0) (ownSize 4) (ownSize 4) (nodeCount4 I inputs) (nodeCount144 I inputs) (nodeCount0 I inputs) (own_count (nd4 I) (nodeWeight 4) (nodeCount4 I inputs)) (own_count (nd4 I) (nodeWeight 4) (nodeCount4 I inputs))

private theorem weights146 : ∀ p : Port, nodeWeight 146 p = buildWeight (nodeWeight 20) (nodeWeight 145) (nodeWeight 0) (ownSize 20) (ownSize 20) p := by decide +kernel
theorem nodeCount146 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd146 I).sets p) (nodeWeight 146 p) := by
  rw [weights146]
  unfold nd146
  apply binary_count _ _ _ _ _ _ (nodeWeight 20) (nodeWeight 145) (nodeWeight 0) (ownSize 20) (ownSize 20) (nodeCount20 I inputs) (nodeCount145 I inputs) (nodeCount0 I inputs) (own_count (nd20 I) (nodeWeight 20) (nodeCount20 I inputs)) (own_count (nd20 I) (nodeWeight 20) (nodeCount20 I inputs))

private theorem weights147 : ∀ p : Port, nodeWeight 147 p = buildWeight (nodeWeight 21) (nodeWeight 146) (nodeWeight 1) (ownSize 21) (ownSize 21) p := by decide +kernel
theorem nodeCount147 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd147 I).sets p) (nodeWeight 147 p) := by
  rw [weights147]
  unfold nd147
  apply binary_count _ _ _ _ _ _ (nodeWeight 21) (nodeWeight 146) (nodeWeight 1) (ownSize 21) (ownSize 21) (nodeCount21 I inputs) (nodeCount146 I inputs) (nodeCount1 I inputs) (own_count (nd21 I) (nodeWeight 21) (nodeCount21 I inputs)) (own_count (nd21 I) (nodeWeight 21) (nodeCount21 I inputs))

private theorem weights148 : ∀ p : Port, nodeWeight 148 p = buildWeight (nodeWeight 141) (nodeWeight 147) (nodeWeight 1) (ownSize 141) (ownSize 141) p := by decide +kernel
theorem nodeCount148 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd148 I).sets p) (nodeWeight 148 p) := by
  rw [weights148]
  unfold nd148
  apply binary_count _ _ _ _ _ _ (nodeWeight 141) (nodeWeight 147) (nodeWeight 1) (ownSize 141) (ownSize 141) (nodeCount141 I inputs) (nodeCount147 I inputs) (nodeCount1 I inputs) (own_count (nd141 I) (nodeWeight 141) (nodeCount141 I inputs)) (own_count (nd141 I) (nodeWeight 141) (nodeCount141 I inputs))

private theorem weights149 : ∀ p : Port, nodeWeight 149 p = nodeWeight 148 (swap p) := by decide +kernel
theorem nodeCount149 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd149 I).sets p) (nodeWeight 149 p) := by
  rw [weights149]
  exact nodeCount148 I inputs (swap p)

private theorem weights150 : ∀ p : Port, nodeWeight 150 p = buildWeight (nodeWeight 21) (nodeWeight 146) (nodeWeight 0) (ownSize 21) (ownSize 21) p := by decide +kernel
theorem nodeCount150 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd150 I).sets p) (nodeWeight 150 p) := by
  rw [weights150]
  unfold nd150
  apply binary_count _ _ _ _ _ _ (nodeWeight 21) (nodeWeight 146) (nodeWeight 0) (ownSize 21) (ownSize 21) (nodeCount21 I inputs) (nodeCount146 I inputs) (nodeCount0 I inputs) (own_count (nd21 I) (nodeWeight 21) (nodeCount21 I inputs)) (own_count (nd21 I) (nodeWeight 21) (nodeCount21 I inputs))

private theorem weights151 : ∀ p : Port, nodeWeight 151 p = buildWeight (nodeWeight 33) (nodeWeight 150) (nodeWeight 0) (ownSize 33) (ownSize 33) p := by decide +kernel
theorem nodeCount151 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd151 I).sets p) (nodeWeight 151 p) := by
  rw [weights151]
  unfold nd151
  apply binary_count _ _ _ _ _ _ (nodeWeight 33) (nodeWeight 150) (nodeWeight 0) (ownSize 33) (ownSize 33) (nodeCount33 I inputs) (nodeCount150 I inputs) (nodeCount0 I inputs) (own_count (nd33 I) (nodeWeight 33) (nodeCount33 I inputs)) (own_count (nd33 I) (nodeWeight 33) (nodeCount33 I inputs))

private theorem weights152 : ∀ p : Port, nodeWeight 152 p = buildWeight (nodeWeight 34) (nodeWeight 151) (nodeWeight 0) (ownSize 34) (ownSize 34) p := by decide +kernel
theorem nodeCount152 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd152 I).sets p) (nodeWeight 152 p) := by
  rw [weights152]
  unfold nd152
  apply binary_count _ _ _ _ _ _ (nodeWeight 34) (nodeWeight 151) (nodeWeight 0) (ownSize 34) (ownSize 34) (nodeCount34 I inputs) (nodeCount151 I inputs) (nodeCount0 I inputs) (own_count (nd34 I) (nodeWeight 34) (nodeCount34 I inputs)) (own_count (nd34 I) (nodeWeight 34) (nodeCount34 I inputs))

private theorem weights153 : ∀ p : Port, nodeWeight 153 p = buildWeight (nodeWeight 35) (nodeWeight 152) (nodeWeight 15) (ownSize 35) (ownSize 35) p := by decide +kernel
theorem nodeCount153 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd153 I).sets p) (nodeWeight 153 p) := by
  rw [weights153]
  unfold nd153
  apply binary_count _ _ _ _ _ _ (nodeWeight 35) (nodeWeight 152) (nodeWeight 15) (ownSize 35) (ownSize 35) (nodeCount35 I inputs) (nodeCount152 I inputs) (nodeCount15 I inputs) (own_count (nd35 I) (nodeWeight 35) (nodeCount35 I inputs)) (own_count (nd35 I) (nodeWeight 35) (nodeCount35 I inputs))

private theorem weights154 : ∀ p : Port, nodeWeight 154 p = nodeWeight 153 (swap p) := by decide +kernel
theorem nodeCount154 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd154 I).sets p) (nodeWeight 154 p) := by
  rw [weights154]
  exact nodeCount153 I inputs (swap p)

private theorem weights155 : ∀ p : Port, nodeWeight 155 p = buildWeight (nodeWeight 33) (nodeWeight 33) (nodeWeight 15) (ownSize 33) (ownSize 33) p := by decide +kernel
theorem nodeCount155 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd155 I).sets p) (nodeWeight 155 p) := by
  rw [weights155]
  unfold nd155
  apply binary_count _ _ _ _ _ _ (nodeWeight 33) (nodeWeight 33) (nodeWeight 15) (ownSize 33) (ownSize 33) (nodeCount33 I inputs) (nodeCount33 I inputs) (nodeCount15 I inputs) (own_count (nd33 I) (nodeWeight 33) (nodeCount33 I inputs)) (own_count (nd33 I) (nodeWeight 33) (nodeCount33 I inputs))

private theorem weights156 : ∀ p : Port, nodeWeight 156 p = buildWeight (nodeWeight 33) (nodeWeight 150) (nodeWeight 15) (ownSize 33) (ownSize 33) p := by decide +kernel
theorem nodeCount156 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd156 I).sets p) (nodeWeight 156 p) := by
  rw [weights156]
  unfold nd156
  apply binary_count _ _ _ _ _ _ (nodeWeight 33) (nodeWeight 150) (nodeWeight 15) (ownSize 33) (ownSize 33) (nodeCount33 I inputs) (nodeCount150 I inputs) (nodeCount15 I inputs) (own_count (nd33 I) (nodeWeight 33) (nodeCount33 I inputs)) (own_count (nd33 I) (nodeWeight 33) (nodeCount33 I inputs))

private theorem weights157 : ∀ p : Port, nodeWeight 157 p = buildWeight (nodeWeight 155) (nodeWeight 156) (nodeWeight 15) (ownSize 155) (ownSize 155) p := by decide +kernel
theorem nodeCount157 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd157 I).sets p) (nodeWeight 157 p) := by
  rw [weights157]
  unfold nd157
  apply binary_count _ _ _ _ _ _ (nodeWeight 155) (nodeWeight 156) (nodeWeight 15) (ownSize 155) (ownSize 155) (nodeCount155 I inputs) (nodeCount156 I inputs) (nodeCount15 I inputs) (own_count (nd155 I) (nodeWeight 155) (nodeCount155 I inputs)) (own_count (nd155 I) (nodeWeight 155) (nodeCount155 I inputs))

private theorem weights158 : ∀ p : Port, nodeWeight 158 p = nodeWeight 157 (swap p) := by decide +kernel
theorem nodeCount158 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd158 I).sets p) (nodeWeight 158 p) := by
  rw [weights158]
  exact nodeCount157 I inputs (swap p)

private theorem weights159 : ∀ p : Port, nodeWeight 159 p = buildWeight (nodeWeight 4) (nodeWeight 144) (nodeWeight 0) (ownSize 4) (flatPartSize 4) p := by decide +kernel
theorem nodeCount159 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd159 I).sets p) (nodeWeight 159 p) := by
  rw [weights159]
  unfold nd159
  apply binary_count _ _ _ _ _ _ (nodeWeight 4) (nodeWeight 144) (nodeWeight 0) (ownSize 4) (flatPartSize 4) (nodeCount4 I inputs) (nodeCount144 I inputs) (nodeCount0 I inputs) (own_count (nd4 I) (nodeWeight 4) (nodeCount4 I inputs)) (inputs.sideCount4)

private theorem weights160 : ∀ p : Port, nodeWeight 160 p = buildWeight (nodeWeight 20) (nodeWeight 159) (nodeWeight 0) (ownSize 20) (flatPartSize 5) p := by decide +kernel
theorem nodeCount160 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd160 I).sets p) (nodeWeight 160 p) := by
  rw [weights160]
  unfold nd160
  apply binary_count _ _ _ _ _ _ (nodeWeight 20) (nodeWeight 159) (nodeWeight 0) (ownSize 20) (flatPartSize 5) (nodeCount20 I inputs) (nodeCount159 I inputs) (nodeCount0 I inputs) (own_count (nd20 I) (nodeWeight 20) (nodeCount20 I inputs)) (inputs.sideCount20)

private theorem weights161 : ∀ p : Port, nodeWeight 161 p = buildWeight (nodeWeight 21) (nodeWeight 160) (nodeWeight 1) (ownSize 21) (flatPartSize 6) p := by decide +kernel
theorem nodeCount161 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd161 I).sets p) (nodeWeight 161 p) := by
  rw [weights161]
  unfold nd161
  apply binary_count _ _ _ _ _ _ (nodeWeight 21) (nodeWeight 160) (nodeWeight 1) (ownSize 21) (flatPartSize 6) (nodeCount21 I inputs) (nodeCount160 I inputs) (nodeCount1 I inputs) (own_count (nd21 I) (nodeWeight 21) (nodeCount21 I inputs)) (inputs.sideCount21)

private theorem weights162 : ∀ p : Port, nodeWeight 162 p = buildWeight (nodeWeight 141) (nodeWeight 161) (nodeWeight 1) (ownSize 141) (flatPartSize 7) p := by decide +kernel
theorem nodeCount162 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd162 I).sets p) (nodeWeight 162 p) := by
  rw [weights162]
  unfold nd162
  apply binary_count _ _ _ _ _ _ (nodeWeight 141) (nodeWeight 161) (nodeWeight 1) (ownSize 141) (flatPartSize 7) (nodeCount141 I inputs) (nodeCount161 I inputs) (nodeCount1 I inputs) (own_count (nd141 I) (nodeWeight 141) (nodeCount141 I inputs)) (inputs.sideCount141)

private theorem weights163 : ∀ p : Port, nodeWeight 163 p = nodeWeight 162 (swap p) := by decide +kernel
theorem nodeCount163 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd163 I).sets p) (nodeWeight 163 p) := by
  rw [weights163]
  exact nodeCount162 I inputs (swap p)

private theorem weights164 : ∀ p : Port, nodeWeight 164 p = buildWeight (nodeWeight 21) (nodeWeight 160) (nodeWeight 1) (flatPartSize 6) (flatPartSize 6) p := by decide +kernel
theorem nodeCount164 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd164 I).sets p) (nodeWeight 164 p) := by
  rw [weights164]
  unfold nd164
  apply binary_count _ _ _ _ _ _ (nodeWeight 21) (nodeWeight 160) (nodeWeight 1) (flatPartSize 6) (flatPartSize 6) (nodeCount21 I inputs) (nodeCount160 I inputs) (nodeCount1 I inputs) (inputs.sideCount21) (inputs.sideCount21)

private theorem weights165 : ∀ p : Port, nodeWeight 165 p = buildWeight (nodeWeight 141) (nodeWeight 164) (nodeWeight 1) (flatPartSize 7) (flatPartSize 7) p := by decide +kernel
theorem nodeCount165 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd165 I).sets p) (nodeWeight 165 p) := by
  rw [weights165]
  unfold nd165
  apply binary_count _ _ _ _ _ _ (nodeWeight 141) (nodeWeight 164) (nodeWeight 1) (flatPartSize 7) (flatPartSize 7) (nodeCount141 I inputs) (nodeCount164 I inputs) (nodeCount1 I inputs) (inputs.sideCount141) (inputs.sideCount141)

private theorem weights166 : ∀ p : Port, nodeWeight 166 p = nodeWeight 165 (swap p) := by decide +kernel
theorem nodeCount166 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd166 I).sets p) (nodeWeight 166 p) := by
  rw [weights166]
  exact nodeCount165 I inputs (swap p)

private theorem weights167 : ∀ p : Port, nodeWeight 167 p = buildWeight (nodeWeight 2) (nodeWeight 142) (nodeWeight 0) (flatPartSize 2) (ownSize 2) p := by decide +kernel
theorem nodeCount167 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd167 I).sets p) (nodeWeight 167 p) := by
  rw [weights167]
  unfold nd167
  apply binary_count _ _ _ _ _ _ (nodeWeight 2) (nodeWeight 142) (nodeWeight 0) (flatPartSize 2) (ownSize 2) (nodeCount2 I inputs) (nodeCount142 I inputs) (nodeCount0 I inputs) (inputs.sideCount2) (own_count (nd2 I) (nodeWeight 2) (nodeCount2 I inputs))

end C7Rec
