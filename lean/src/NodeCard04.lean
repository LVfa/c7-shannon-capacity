import NodeCard03

/- Generated from the public rectangle program; SPDX-License-Identifier: MIT -/
namespace C7Rec
open C7
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem weights112 : ∀ p : Port, nodeWeight 112 p = buildWeight (nodeWeight 35) (nodeWeight 111) (nodeWeight 15) (ownSize 35) (flatPartSize 9) p := by decide +kernel
theorem nodeCount112 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd112 I).sets p) (nodeWeight 112 p) := by
  rw [weights112]
  unfold nd112
  apply binary_count _ _ _ _ _ _ (nodeWeight 35) (nodeWeight 111) (nodeWeight 15) (ownSize 35) (flatPartSize 9) (nodeCount35 I inputs) (nodeCount111 I inputs) (nodeCount15 I inputs) (own_count (nd35 I) (nodeWeight 35) (nodeCount35 I inputs)) (inputs.sideCount35)

private theorem weights113 : ∀ p : Port, nodeWeight 113 p = nodeWeight 112 (swap p) := by decide +kernel
theorem nodeCount113 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd113 I).sets p) (nodeWeight 113 p) := by
  rw [weights113]
  exact nodeCount112 I inputs (swap p)

private theorem weights114 : ∀ p : Port, nodeWeight 114 p = buildWeight (nodeWeight 4) (nodeWeight 53) (nodeWeight 0) (flatPartSize 4) (ownSize 4) p := by decide +kernel
theorem nodeCount114 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd114 I).sets p) (nodeWeight 114 p) := by
  rw [weights114]
  unfold nd114
  apply binary_count _ _ _ _ _ _ (nodeWeight 4) (nodeWeight 53) (nodeWeight 0) (flatPartSize 4) (ownSize 4) (nodeCount4 I inputs) (nodeCount53 I inputs) (nodeCount0 I inputs) (inputs.sideCount4) (own_count (nd4 I) (nodeWeight 4) (nodeCount4 I inputs))

private theorem weights115 : ∀ p : Port, nodeWeight 115 p = buildWeight (nodeWeight 20) (nodeWeight 114) (nodeWeight 0) (flatPartSize 5) (ownSize 20) p := by decide +kernel
theorem nodeCount115 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd115 I).sets p) (nodeWeight 115 p) := by
  rw [weights115]
  unfold nd115
  apply binary_count _ _ _ _ _ _ (nodeWeight 20) (nodeWeight 114) (nodeWeight 0) (flatPartSize 5) (ownSize 20) (nodeCount20 I inputs) (nodeCount114 I inputs) (nodeCount0 I inputs) (inputs.sideCount20) (own_count (nd20 I) (nodeWeight 20) (nodeCount20 I inputs))

private theorem weights116 : ∀ p : Port, nodeWeight 116 p = buildWeight (nodeWeight 21) (nodeWeight 115) (nodeWeight 0) (flatPartSize 6) (ownSize 21) p := by decide +kernel
theorem nodeCount116 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd116 I).sets p) (nodeWeight 116 p) := by
  rw [weights116]
  unfold nd116
  apply binary_count _ _ _ _ _ _ (nodeWeight 21) (nodeWeight 115) (nodeWeight 0) (flatPartSize 6) (ownSize 21) (nodeCount21 I inputs) (nodeCount115 I inputs) (nodeCount0 I inputs) (inputs.sideCount21) (own_count (nd21 I) (nodeWeight 21) (nodeCount21 I inputs))

private theorem weights117 : ∀ p : Port, nodeWeight 117 p = buildWeight (nodeWeight 33) (nodeWeight 116) (nodeWeight 0) (flatPartSize 7) (ownSize 33) p := by decide +kernel
theorem nodeCount117 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd117 I).sets p) (nodeWeight 117 p) := by
  rw [weights117]
  unfold nd117
  apply binary_count _ _ _ _ _ _ (nodeWeight 33) (nodeWeight 116) (nodeWeight 0) (flatPartSize 7) (ownSize 33) (nodeCount33 I inputs) (nodeCount116 I inputs) (nodeCount0 I inputs) (inputs.sideCount33) (own_count (nd33 I) (nodeWeight 33) (nodeCount33 I inputs))

private theorem weights118 : ∀ p : Port, nodeWeight 118 p = buildWeight (nodeWeight 34) (nodeWeight 117) (nodeWeight 0) (flatPartSize 8) (ownSize 34) p := by decide +kernel
theorem nodeCount118 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd118 I).sets p) (nodeWeight 118 p) := by
  rw [weights118]
  unfold nd118
  apply binary_count _ _ _ _ _ _ (nodeWeight 34) (nodeWeight 117) (nodeWeight 0) (flatPartSize 8) (ownSize 34) (nodeCount34 I inputs) (nodeCount117 I inputs) (nodeCount0 I inputs) (inputs.sideCount34) (own_count (nd34 I) (nodeWeight 34) (nodeCount34 I inputs))

private theorem weights119 : ∀ p : Port, nodeWeight 119 p = buildWeight (nodeWeight 35) (nodeWeight 118) (nodeWeight 15) (flatPartSize 9) (ownSize 35) p := by decide +kernel
theorem nodeCount119 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd119 I).sets p) (nodeWeight 119 p) := by
  rw [weights119]
  unfold nd119
  apply binary_count _ _ _ _ _ _ (nodeWeight 35) (nodeWeight 118) (nodeWeight 15) (flatPartSize 9) (ownSize 35) (nodeCount35 I inputs) (nodeCount118 I inputs) (nodeCount15 I inputs) (inputs.sideCount35) (own_count (nd35 I) (nodeWeight 35) (nodeCount35 I inputs))

private theorem weights120 : ∀ p : Port, nodeWeight 120 p = nodeWeight 119 (swap p) := by decide +kernel
theorem nodeCount120 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd120 I).sets p) (nodeWeight 120 p) := by
  rw [weights120]
  exact nodeCount119 I inputs (swap p)

private theorem weights121 : ∀ p : Port, nodeWeight 121 p = buildWeight (nodeWeight 2) (nodeWeight 2) (nodeWeight 0) (ownSize 2) (flatPartSize 2) p := by decide +kernel
theorem nodeCount121 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd121 I).sets p) (nodeWeight 121 p) := by
  rw [weights121]
  unfold nd121
  apply binary_count _ _ _ _ _ _ (nodeWeight 2) (nodeWeight 2) (nodeWeight 0) (ownSize 2) (flatPartSize 2) (nodeCount2 I inputs) (nodeCount2 I inputs) (nodeCount0 I inputs) (own_count (nd2 I) (nodeWeight 2) (nodeCount2 I inputs)) (inputs.sideCount2)

private theorem weights122 : ∀ p : Port, nodeWeight 122 p = buildWeight (nodeWeight 3) (nodeWeight 121) (nodeWeight 0) (ownSize 3) (flatPartSize 3) p := by decide +kernel
theorem nodeCount122 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd122 I).sets p) (nodeWeight 122 p) := by
  rw [weights122]
  unfold nd122
  apply binary_count _ _ _ _ _ _ (nodeWeight 3) (nodeWeight 121) (nodeWeight 0) (ownSize 3) (flatPartSize 3) (nodeCount3 I inputs) (nodeCount121 I inputs) (nodeCount0 I inputs) (own_count (nd3 I) (nodeWeight 3) (nodeCount3 I inputs)) (inputs.sideCount3)

private theorem weights123 : ∀ p : Port, nodeWeight 123 p = buildWeight (nodeWeight 4) (nodeWeight 122) (nodeWeight 0) (ownSize 4) (flatPartSize 4) p := by decide +kernel
theorem nodeCount123 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd123 I).sets p) (nodeWeight 123 p) := by
  rw [weights123]
  unfold nd123
  apply binary_count _ _ _ _ _ _ (nodeWeight 4) (nodeWeight 122) (nodeWeight 0) (ownSize 4) (flatPartSize 4) (nodeCount4 I inputs) (nodeCount122 I inputs) (nodeCount0 I inputs) (own_count (nd4 I) (nodeWeight 4) (nodeCount4 I inputs)) (inputs.sideCount4)

private theorem weights124 : ∀ p : Port, nodeWeight 124 p = buildWeight (nodeWeight 20) (nodeWeight 123) (nodeWeight 0) (ownSize 20) (flatPartSize 5) p := by decide +kernel
theorem nodeCount124 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd124 I).sets p) (nodeWeight 124 p) := by
  rw [weights124]
  unfold nd124
  apply binary_count _ _ _ _ _ _ (nodeWeight 20) (nodeWeight 123) (nodeWeight 0) (ownSize 20) (flatPartSize 5) (nodeCount20 I inputs) (nodeCount123 I inputs) (nodeCount0 I inputs) (own_count (nd20 I) (nodeWeight 20) (nodeCount20 I inputs)) (inputs.sideCount20)

private theorem weights125 : ∀ p : Port, nodeWeight 125 p = buildWeight (nodeWeight 21) (nodeWeight 124) (nodeWeight 0) (ownSize 21) (flatPartSize 6) p := by decide +kernel
theorem nodeCount125 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd125 I).sets p) (nodeWeight 125 p) := by
  rw [weights125]
  unfold nd125
  apply binary_count _ _ _ _ _ _ (nodeWeight 21) (nodeWeight 124) (nodeWeight 0) (ownSize 21) (flatPartSize 6) (nodeCount21 I inputs) (nodeCount124 I inputs) (nodeCount0 I inputs) (own_count (nd21 I) (nodeWeight 21) (nodeCount21 I inputs)) (inputs.sideCount21)

private theorem weights126 : ∀ p : Port, nodeWeight 126 p = buildWeight (nodeWeight 33) (nodeWeight 125) (nodeWeight 0) (ownSize 33) (flatPartSize 7) p := by decide +kernel
theorem nodeCount126 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd126 I).sets p) (nodeWeight 126 p) := by
  rw [weights126]
  unfold nd126
  apply binary_count _ _ _ _ _ _ (nodeWeight 33) (nodeWeight 125) (nodeWeight 0) (ownSize 33) (flatPartSize 7) (nodeCount33 I inputs) (nodeCount125 I inputs) (nodeCount0 I inputs) (own_count (nd33 I) (nodeWeight 33) (nodeCount33 I inputs)) (inputs.sideCount33)

private theorem weights127 : ∀ p : Port, nodeWeight 127 p = buildWeight (nodeWeight 34) (nodeWeight 126) (nodeWeight 0) (ownSize 34) (flatPartSize 8) p := by decide +kernel
theorem nodeCount127 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd127 I).sets p) (nodeWeight 127 p) := by
  rw [weights127]
  unfold nd127
  apply binary_count _ _ _ _ _ _ (nodeWeight 34) (nodeWeight 126) (nodeWeight 0) (ownSize 34) (flatPartSize 8) (nodeCount34 I inputs) (nodeCount126 I inputs) (nodeCount0 I inputs) (own_count (nd34 I) (nodeWeight 34) (nodeCount34 I inputs)) (inputs.sideCount34)

private theorem weights128 : ∀ p : Port, nodeWeight 128 p = buildWeight (nodeWeight 35) (nodeWeight 127) (nodeWeight 15) (ownSize 35) (flatPartSize 9) p := by decide +kernel
theorem nodeCount128 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd128 I).sets p) (nodeWeight 128 p) := by
  rw [weights128]
  unfold nd128
  apply binary_count _ _ _ _ _ _ (nodeWeight 35) (nodeWeight 127) (nodeWeight 15) (ownSize 35) (flatPartSize 9) (nodeCount35 I inputs) (nodeCount127 I inputs) (nodeCount15 I inputs) (own_count (nd35 I) (nodeWeight 35) (nodeCount35 I inputs)) (inputs.sideCount35)

private theorem weights129 : ∀ p : Port, nodeWeight 129 p = nodeWeight 128 (swap p) := by decide +kernel
theorem nodeCount129 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd129 I).sets p) (nodeWeight 129 p) := by
  rw [weights129]
  exact nodeCount128 I inputs (swap p)

private theorem weights130 : ∀ p : Port, nodeWeight 130 p = buildWeight (nodeWeight 0) (nodeWeight 0) (nodeWeight 0) (ownSize 0) (ownSize 0) p := by decide +kernel
theorem nodeCount130 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd130 I).sets p) (nodeWeight 130 p) := by
  rw [weights130]
  unfold nd130
  apply binary_count _ _ _ _ _ _ (nodeWeight 0) (nodeWeight 0) (nodeWeight 0) (ownSize 0) (ownSize 0) (nodeCount0 I inputs) (nodeCount0 I inputs) (nodeCount0 I inputs) (own_count (nd0 I) (nodeWeight 0) (nodeCount0 I inputs)) (own_count (nd0 I) (nodeWeight 0) (nodeCount0 I inputs))

private theorem weights131 : ∀ p : Port, nodeWeight 131 p = buildWeight (nodeWeight 65) (nodeWeight 130) (nodeWeight 0) (ownSize 65) (ownSize 65) p := by decide +kernel
theorem nodeCount131 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd131 I).sets p) (nodeWeight 131 p) := by
  rw [weights131]
  unfold nd131
  apply binary_count _ _ _ _ _ _ (nodeWeight 65) (nodeWeight 130) (nodeWeight 0) (ownSize 65) (ownSize 65) (nodeCount65 I inputs) (nodeCount130 I inputs) (nodeCount0 I inputs) (own_count (nd65 I) (nodeWeight 65) (nodeCount65 I inputs)) (own_count (nd65 I) (nodeWeight 65) (nodeCount65 I inputs))

private theorem weights132 : ∀ p : Port, nodeWeight 132 p = buildWeight (nodeWeight 66) (nodeWeight 131) (nodeWeight 0) (ownSize 66) (ownSize 66) p := by decide +kernel
theorem nodeCount132 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd132 I).sets p) (nodeWeight 132 p) := by
  rw [weights132]
  unfold nd132
  apply binary_count _ _ _ _ _ _ (nodeWeight 66) (nodeWeight 131) (nodeWeight 0) (ownSize 66) (ownSize 66) (nodeCount66 I inputs) (nodeCount131 I inputs) (nodeCount0 I inputs) (own_count (nd66 I) (nodeWeight 66) (nodeCount66 I inputs)) (own_count (nd66 I) (nodeWeight 66) (nodeCount66 I inputs))

private theorem weights133 : ∀ p : Port, nodeWeight 133 p = buildWeight (nodeWeight 71) (nodeWeight 132) (nodeWeight 0) (ownSize 71) (ownSize 71) p := by decide +kernel
theorem nodeCount133 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd133 I).sets p) (nodeWeight 133 p) := by
  rw [weights133]
  unfold nd133
  apply binary_count _ _ _ _ _ _ (nodeWeight 71) (nodeWeight 132) (nodeWeight 0) (ownSize 71) (ownSize 71) (nodeCount71 I inputs) (nodeCount132 I inputs) (nodeCount0 I inputs) (own_count (nd71 I) (nodeWeight 71) (nodeCount71 I inputs)) (own_count (nd71 I) (nodeWeight 71) (nodeCount71 I inputs))

private theorem weights134 : ∀ p : Port, nodeWeight 134 p = buildWeight (nodeWeight 72) (nodeWeight 133) (nodeWeight 0) (ownSize 72) (ownSize 72) p := by decide +kernel
theorem nodeCount134 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd134 I).sets p) (nodeWeight 134 p) := by
  rw [weights134]
  unfold nd134
  apply binary_count _ _ _ _ _ _ (nodeWeight 72) (nodeWeight 133) (nodeWeight 0) (ownSize 72) (ownSize 72) (nodeCount72 I inputs) (nodeCount133 I inputs) (nodeCount0 I inputs) (own_count (nd72 I) (nodeWeight 72) (nodeCount72 I inputs)) (own_count (nd72 I) (nodeWeight 72) (nodeCount72 I inputs))

private theorem weights135 : ∀ p : Port, nodeWeight 135 p = buildWeight (nodeWeight 73) (nodeWeight 134) (nodeWeight 2) (ownSize 73) (ownSize 73) p := by decide +kernel
theorem nodeCount135 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd135 I).sets p) (nodeWeight 135 p) := by
  rw [weights135]
  unfold nd135
  apply binary_count _ _ _ _ _ _ (nodeWeight 73) (nodeWeight 134) (nodeWeight 2) (ownSize 73) (ownSize 73) (nodeCount73 I inputs) (nodeCount134 I inputs) (nodeCount2 I inputs) (own_count (nd73 I) (nodeWeight 73) (nodeCount73 I inputs)) (own_count (nd73 I) (nodeWeight 73) (nodeCount73 I inputs))

private theorem weights136 : ∀ p : Port, nodeWeight 136 p = buildWeight (nodeWeight 76) (nodeWeight 135) (nodeWeight 76) (ownSize 76) (ownSize 76) p := by decide +kernel
theorem nodeCount136 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd136 I).sets p) (nodeWeight 136 p) := by
  rw [weights136]
  unfold nd136
  apply binary_count _ _ _ _ _ _ (nodeWeight 76) (nodeWeight 135) (nodeWeight 76) (ownSize 76) (ownSize 76) (nodeCount76 I inputs) (nodeCount135 I inputs) (nodeCount76 I inputs) (own_count (nd76 I) (nodeWeight 76) (nodeCount76 I inputs)) (own_count (nd76 I) (nodeWeight 76) (nodeCount76 I inputs))

private theorem weights137 : ∀ p : Port, nodeWeight 137 p = buildWeight (nodeWeight 0) (nodeWeight 0) (nodeWeight 1) (ownSize 0) (ownSize 0) p := by decide +kernel
theorem nodeCount137 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd137 I).sets p) (nodeWeight 137 p) := by
  rw [weights137]
  unfold nd137
  apply binary_count _ _ _ _ _ _ (nodeWeight 0) (nodeWeight 0) (nodeWeight 1) (ownSize 0) (ownSize 0) (nodeCount0 I inputs) (nodeCount0 I inputs) (nodeCount1 I inputs) (own_count (nd0 I) (nodeWeight 0) (nodeCount0 I inputs)) (own_count (nd0 I) (nodeWeight 0) (nodeCount0 I inputs))

private theorem weights138 : ∀ p : Port, nodeWeight 138 p = buildWeight (nodeWeight 61) (nodeWeight 137) (nodeWeight 1) (ownSize 61) (ownSize 61) p := by decide +kernel
theorem nodeCount138 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd138 I).sets p) (nodeWeight 138 p) := by
  rw [weights138]
  unfold nd138
  apply binary_count _ _ _ _ _ _ (nodeWeight 61) (nodeWeight 137) (nodeWeight 1) (ownSize 61) (ownSize 61) (nodeCount61 I inputs) (nodeCount137 I inputs) (nodeCount1 I inputs) (own_count (nd61 I) (nodeWeight 61) (nodeCount61 I inputs)) (own_count (nd61 I) (nodeWeight 61) (nodeCount61 I inputs))

private theorem weights139 : ∀ p : Port, nodeWeight 139 p = buildWeight (nodeWeight 62) (nodeWeight 138) (nodeWeight 1) (ownSize 62) (ownSize 62) p := by decide +kernel
theorem nodeCount139 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd139 I).sets p) (nodeWeight 139 p) := by
  rw [weights139]
  unfold nd139
  apply binary_count _ _ _ _ _ _ (nodeWeight 62) (nodeWeight 138) (nodeWeight 1) (ownSize 62) (ownSize 62) (nodeCount62 I inputs) (nodeCount138 I inputs) (nodeCount1 I inputs) (own_count (nd62 I) (nodeWeight 62) (nodeCount62 I inputs)) (own_count (nd62 I) (nodeWeight 62) (nodeCount62 I inputs))

end C7Rec
