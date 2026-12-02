import NodeCard02

/- Generated from the public rectangle program; SPDX-License-Identifier: MIT -/
namespace C7Rec
open C7
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem weights84 : ∀ p : Port, nodeWeight 84 p = buildWeight (nodeWeight 19) (nodeWeight 81) (nodeWeight 27) (ownSize 19) (flatPartSize 9) p := by decide +kernel
theorem nodeCount84 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd84 I).sets p) (nodeWeight 84 p) := by
  rw [weights84]
  unfold nd84
  apply binary_count _ _ _ _ _ _ (nodeWeight 19) (nodeWeight 81) (nodeWeight 27) (ownSize 19) (flatPartSize 9) (nodeCount19 I inputs) (nodeCount81 I inputs) (nodeCount27 I inputs) (own_count (nd19 I) (nodeWeight 19) (nodeCount19 I inputs)) (inputs.sideCount19)

private theorem weights85 : ∀ p : Port, nodeWeight 85 p = nodeWeight 84 (swap p) := by decide +kernel
theorem nodeCount85 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd85 I).sets p) (nodeWeight 85 p) := by
  rw [weights85]
  exact nodeCount84 I inputs (swap p)

private theorem weights86 : ∀ p : Port, nodeWeight 86 p = buildWeight (nodeWeight 2) (nodeWeight 2) (nodeWeight 15) (ownSize 2) (flatPartSize 2) p := by decide +kernel
theorem nodeCount86 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd86 I).sets p) (nodeWeight 86 p) := by
  rw [weights86]
  unfold nd86
  apply binary_count _ _ _ _ _ _ (nodeWeight 2) (nodeWeight 2) (nodeWeight 15) (ownSize 2) (flatPartSize 2) (nodeCount2 I inputs) (nodeCount2 I inputs) (nodeCount15 I inputs) (own_count (nd2 I) (nodeWeight 2) (nodeCount2 I inputs)) (inputs.sideCount2)

private theorem weights87 : ∀ p : Port, nodeWeight 87 p = buildWeight (nodeWeight 16) (nodeWeight 86) (nodeWeight 15) (ownSize 16) (flatPartSize 4) p := by decide +kernel
theorem nodeCount87 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd87 I).sets p) (nodeWeight 87 p) := by
  rw [weights87]
  unfold nd87
  apply binary_count _ _ _ _ _ _ (nodeWeight 16) (nodeWeight 86) (nodeWeight 15) (ownSize 16) (flatPartSize 4) (nodeCount16 I inputs) (nodeCount86 I inputs) (nodeCount15 I inputs) (own_count (nd16 I) (nodeWeight 16) (nodeCount16 I inputs)) (inputs.sideCount16)

private theorem weights88 : ∀ p : Port, nodeWeight 88 p = buildWeight (nodeWeight 17) (nodeWeight 87) (nodeWeight 18) (ownSize 17) (flatPartSize 6) p := by decide +kernel
theorem nodeCount88 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd88 I).sets p) (nodeWeight 88 p) := by
  rw [weights88]
  unfold nd88
  apply binary_count _ _ _ _ _ _ (nodeWeight 17) (nodeWeight 87) (nodeWeight 18) (ownSize 17) (flatPartSize 6) (nodeCount17 I inputs) (nodeCount87 I inputs) (nodeCount18 I inputs) (own_count (nd17 I) (nodeWeight 17) (nodeCount17 I inputs)) (inputs.sideCount17)

private theorem weights89 : ∀ p : Port, nodeWeight 89 p = buildWeight (nodeWeight 19) (nodeWeight 88) (nodeWeight 27) (ownSize 19) (flatPartSize 9) p := by decide +kernel
theorem nodeCount89 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd89 I).sets p) (nodeWeight 89 p) := by
  rw [weights89]
  unfold nd89
  apply binary_count _ _ _ _ _ _ (nodeWeight 19) (nodeWeight 88) (nodeWeight 27) (ownSize 19) (flatPartSize 9) (nodeCount19 I inputs) (nodeCount88 I inputs) (nodeCount27 I inputs) (own_count (nd19 I) (nodeWeight 19) (nodeCount19 I inputs)) (inputs.sideCount19)

private theorem weights90 : ∀ p : Port, nodeWeight 90 p = nodeWeight 89 (swap p) := by decide +kernel
theorem nodeCount90 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd90 I).sets p) (nodeWeight 90 p) := by
  rw [weights90]
  exact nodeCount89 I inputs (swap p)

private theorem weights91 : ∀ p : Port, nodeWeight 91 p = buildWeight (nodeWeight 19) (nodeWeight 46) (nodeWeight 27) (flatPartSize 9) (ownSize 19) p := by decide +kernel
theorem nodeCount91 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd91 I).sets p) (nodeWeight 91 p) := by
  rw [weights91]
  unfold nd91
  apply binary_count _ _ _ _ _ _ (nodeWeight 19) (nodeWeight 46) (nodeWeight 27) (flatPartSize 9) (ownSize 19) (nodeCount19 I inputs) (nodeCount46 I inputs) (nodeCount27 I inputs) (inputs.sideCount19) (own_count (nd19 I) (nodeWeight 19) (nodeCount19 I inputs))

private theorem weights92 : ∀ p : Port, nodeWeight 92 p = nodeWeight 91 (swap p) := by decide +kernel
theorem nodeCount92 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd92 I).sets p) (nodeWeight 92 p) := by
  rw [weights92]
  exact nodeCount91 I inputs (swap p)

private theorem weights93 : ∀ p : Port, nodeWeight 93 p = buildWeight (nodeWeight 2) (nodeWeight 2) (nodeWeight 15) (flatPartSize 2) (flatPartSize 2) p := by decide +kernel
theorem nodeCount93 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd93 I).sets p) (nodeWeight 93 p) := by
  rw [weights93]
  unfold nd93
  apply binary_count _ _ _ _ _ _ (nodeWeight 2) (nodeWeight 2) (nodeWeight 15) (flatPartSize 2) (flatPartSize 2) (nodeCount2 I inputs) (nodeCount2 I inputs) (nodeCount15 I inputs) (inputs.sideCount2) (inputs.sideCount2)

private theorem weights94 : ∀ p : Port, nodeWeight 94 p = buildWeight (nodeWeight 16) (nodeWeight 93) (nodeWeight 15) (flatPartSize 4) (flatPartSize 4) p := by decide +kernel
theorem nodeCount94 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd94 I).sets p) (nodeWeight 94 p) := by
  rw [weights94]
  unfold nd94
  apply binary_count _ _ _ _ _ _ (nodeWeight 16) (nodeWeight 93) (nodeWeight 15) (flatPartSize 4) (flatPartSize 4) (nodeCount16 I inputs) (nodeCount93 I inputs) (nodeCount15 I inputs) (inputs.sideCount16) (inputs.sideCount16)

private theorem weights95 : ∀ p : Port, nodeWeight 95 p = buildWeight (nodeWeight 17) (nodeWeight 94) (nodeWeight 18) (flatPartSize 6) (flatPartSize 6) p := by decide +kernel
theorem nodeCount95 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd95 I).sets p) (nodeWeight 95 p) := by
  rw [weights95]
  unfold nd95
  apply binary_count _ _ _ _ _ _ (nodeWeight 17) (nodeWeight 94) (nodeWeight 18) (flatPartSize 6) (flatPartSize 6) (nodeCount17 I inputs) (nodeCount94 I inputs) (nodeCount18 I inputs) (inputs.sideCount17) (inputs.sideCount17)

private theorem weights96 : ∀ p : Port, nodeWeight 96 p = buildWeight (nodeWeight 19) (nodeWeight 95) (nodeWeight 27) (flatPartSize 9) (flatPartSize 9) p := by decide +kernel
theorem nodeCount96 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd96 I).sets p) (nodeWeight 96 p) := by
  rw [weights96]
  unfold nd96
  apply binary_count _ _ _ _ _ _ (nodeWeight 19) (nodeWeight 95) (nodeWeight 27) (flatPartSize 9) (flatPartSize 9) (nodeCount19 I inputs) (nodeCount95 I inputs) (nodeCount27 I inputs) (inputs.sideCount19) (inputs.sideCount19)

private theorem weights97 : ∀ p : Port, nodeWeight 97 p = nodeWeight 96 (swap p) := by decide +kernel
theorem nodeCount97 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd97 I).sets p) (nodeWeight 97 p) := by
  rw [weights97]
  exact nodeCount96 I inputs (swap p)

private theorem weights98 : ∀ p : Port, nodeWeight 98 p = buildWeight (nodeWeight 2) (nodeWeight 2) (nodeWeight 0) (ownSize 2) (ownSize 2) p := by decide +kernel
theorem nodeCount98 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd98 I).sets p) (nodeWeight 98 p) := by
  rw [weights98]
  unfold nd98
  apply binary_count _ _ _ _ _ _ (nodeWeight 2) (nodeWeight 2) (nodeWeight 0) (ownSize 2) (ownSize 2) (nodeCount2 I inputs) (nodeCount2 I inputs) (nodeCount0 I inputs) (own_count (nd2 I) (nodeWeight 2) (nodeCount2 I inputs)) (own_count (nd2 I) (nodeWeight 2) (nodeCount2 I inputs))

private theorem weights99 : ∀ p : Port, nodeWeight 99 p = buildWeight (nodeWeight 3) (nodeWeight 98) (nodeWeight 0) (ownSize 3) (ownSize 3) p := by decide +kernel
theorem nodeCount99 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd99 I).sets p) (nodeWeight 99 p) := by
  rw [weights99]
  unfold nd99
  apply binary_count _ _ _ _ _ _ (nodeWeight 3) (nodeWeight 98) (nodeWeight 0) (ownSize 3) (ownSize 3) (nodeCount3 I inputs) (nodeCount98 I inputs) (nodeCount0 I inputs) (own_count (nd3 I) (nodeWeight 3) (nodeCount3 I inputs)) (own_count (nd3 I) (nodeWeight 3) (nodeCount3 I inputs))

private theorem weights100 : ∀ p : Port, nodeWeight 100 p = buildWeight (nodeWeight 4) (nodeWeight 99) (nodeWeight 0) (ownSize 4) (ownSize 4) p := by decide +kernel
theorem nodeCount100 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd100 I).sets p) (nodeWeight 100 p) := by
  rw [weights100]
  unfold nd100
  apply binary_count _ _ _ _ _ _ (nodeWeight 4) (nodeWeight 99) (nodeWeight 0) (ownSize 4) (ownSize 4) (nodeCount4 I inputs) (nodeCount99 I inputs) (nodeCount0 I inputs) (own_count (nd4 I) (nodeWeight 4) (nodeCount4 I inputs)) (own_count (nd4 I) (nodeWeight 4) (nodeCount4 I inputs))

private theorem weights101 : ∀ p : Port, nodeWeight 101 p = buildWeight (nodeWeight 20) (nodeWeight 100) (nodeWeight 0) (ownSize 20) (ownSize 20) p := by decide +kernel
theorem nodeCount101 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd101 I).sets p) (nodeWeight 101 p) := by
  rw [weights101]
  unfold nd101
  apply binary_count _ _ _ _ _ _ (nodeWeight 20) (nodeWeight 100) (nodeWeight 0) (ownSize 20) (ownSize 20) (nodeCount20 I inputs) (nodeCount100 I inputs) (nodeCount0 I inputs) (own_count (nd20 I) (nodeWeight 20) (nodeCount20 I inputs)) (own_count (nd20 I) (nodeWeight 20) (nodeCount20 I inputs))

private theorem weights102 : ∀ p : Port, nodeWeight 102 p = buildWeight (nodeWeight 21) (nodeWeight 101) (nodeWeight 0) (ownSize 21) (ownSize 21) p := by decide +kernel
theorem nodeCount102 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd102 I).sets p) (nodeWeight 102 p) := by
  rw [weights102]
  unfold nd102
  apply binary_count _ _ _ _ _ _ (nodeWeight 21) (nodeWeight 101) (nodeWeight 0) (ownSize 21) (ownSize 21) (nodeCount21 I inputs) (nodeCount101 I inputs) (nodeCount0 I inputs) (own_count (nd21 I) (nodeWeight 21) (nodeCount21 I inputs)) (own_count (nd21 I) (nodeWeight 21) (nodeCount21 I inputs))

private theorem weights103 : ∀ p : Port, nodeWeight 103 p = buildWeight (nodeWeight 33) (nodeWeight 102) (nodeWeight 0) (ownSize 33) (ownSize 33) p := by decide +kernel
theorem nodeCount103 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd103 I).sets p) (nodeWeight 103 p) := by
  rw [weights103]
  unfold nd103
  apply binary_count _ _ _ _ _ _ (nodeWeight 33) (nodeWeight 102) (nodeWeight 0) (ownSize 33) (ownSize 33) (nodeCount33 I inputs) (nodeCount102 I inputs) (nodeCount0 I inputs) (own_count (nd33 I) (nodeWeight 33) (nodeCount33 I inputs)) (own_count (nd33 I) (nodeWeight 33) (nodeCount33 I inputs))

private theorem weights104 : ∀ p : Port, nodeWeight 104 p = buildWeight (nodeWeight 34) (nodeWeight 103) (nodeWeight 0) (ownSize 34) (ownSize 34) p := by decide +kernel
theorem nodeCount104 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd104 I).sets p) (nodeWeight 104 p) := by
  rw [weights104]
  unfold nd104
  apply binary_count _ _ _ _ _ _ (nodeWeight 34) (nodeWeight 103) (nodeWeight 0) (ownSize 34) (ownSize 34) (nodeCount34 I inputs) (nodeCount103 I inputs) (nodeCount0 I inputs) (own_count (nd34 I) (nodeWeight 34) (nodeCount34 I inputs)) (own_count (nd34 I) (nodeWeight 34) (nodeCount34 I inputs))

private theorem weights105 : ∀ p : Port, nodeWeight 105 p = buildWeight (nodeWeight 35) (nodeWeight 104) (nodeWeight 15) (ownSize 35) (ownSize 35) p := by decide +kernel
theorem nodeCount105 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd105 I).sets p) (nodeWeight 105 p) := by
  rw [weights105]
  unfold nd105
  apply binary_count _ _ _ _ _ _ (nodeWeight 35) (nodeWeight 104) (nodeWeight 15) (ownSize 35) (ownSize 35) (nodeCount35 I inputs) (nodeCount104 I inputs) (nodeCount15 I inputs) (own_count (nd35 I) (nodeWeight 35) (nodeCount35 I inputs)) (own_count (nd35 I) (nodeWeight 35) (nodeCount35 I inputs))

private theorem weights106 : ∀ p : Port, nodeWeight 106 p = nodeWeight 105 (swap p) := by decide +kernel
theorem nodeCount106 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd106 I).sets p) (nodeWeight 106 p) := by
  rw [weights106]
  exact nodeCount105 I inputs (swap p)

private theorem weights107 : ∀ p : Port, nodeWeight 107 p = buildWeight (nodeWeight 4) (nodeWeight 99) (nodeWeight 0) (ownSize 4) (flatPartSize 4) p := by decide +kernel
theorem nodeCount107 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd107 I).sets p) (nodeWeight 107 p) := by
  rw [weights107]
  unfold nd107
  apply binary_count _ _ _ _ _ _ (nodeWeight 4) (nodeWeight 99) (nodeWeight 0) (ownSize 4) (flatPartSize 4) (nodeCount4 I inputs) (nodeCount99 I inputs) (nodeCount0 I inputs) (own_count (nd4 I) (nodeWeight 4) (nodeCount4 I inputs)) (inputs.sideCount4)

private theorem weights108 : ∀ p : Port, nodeWeight 108 p = buildWeight (nodeWeight 20) (nodeWeight 107) (nodeWeight 0) (ownSize 20) (flatPartSize 5) p := by decide +kernel
theorem nodeCount108 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd108 I).sets p) (nodeWeight 108 p) := by
  rw [weights108]
  unfold nd108
  apply binary_count _ _ _ _ _ _ (nodeWeight 20) (nodeWeight 107) (nodeWeight 0) (ownSize 20) (flatPartSize 5) (nodeCount20 I inputs) (nodeCount107 I inputs) (nodeCount0 I inputs) (own_count (nd20 I) (nodeWeight 20) (nodeCount20 I inputs)) (inputs.sideCount20)

private theorem weights109 : ∀ p : Port, nodeWeight 109 p = buildWeight (nodeWeight 21) (nodeWeight 108) (nodeWeight 0) (ownSize 21) (flatPartSize 6) p := by decide +kernel
theorem nodeCount109 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd109 I).sets p) (nodeWeight 109 p) := by
  rw [weights109]
  unfold nd109
  apply binary_count _ _ _ _ _ _ (nodeWeight 21) (nodeWeight 108) (nodeWeight 0) (ownSize 21) (flatPartSize 6) (nodeCount21 I inputs) (nodeCount108 I inputs) (nodeCount0 I inputs) (own_count (nd21 I) (nodeWeight 21) (nodeCount21 I inputs)) (inputs.sideCount21)

private theorem weights110 : ∀ p : Port, nodeWeight 110 p = buildWeight (nodeWeight 33) (nodeWeight 109) (nodeWeight 0) (ownSize 33) (flatPartSize 7) p := by decide +kernel
theorem nodeCount110 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd110 I).sets p) (nodeWeight 110 p) := by
  rw [weights110]
  unfold nd110
  apply binary_count _ _ _ _ _ _ (nodeWeight 33) (nodeWeight 109) (nodeWeight 0) (ownSize 33) (flatPartSize 7) (nodeCount33 I inputs) (nodeCount109 I inputs) (nodeCount0 I inputs) (own_count (nd33 I) (nodeWeight 33) (nodeCount33 I inputs)) (inputs.sideCount33)

private theorem weights111 : ∀ p : Port, nodeWeight 111 p = buildWeight (nodeWeight 34) (nodeWeight 110) (nodeWeight 0) (ownSize 34) (flatPartSize 8) p := by decide +kernel
theorem nodeCount111 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd111 I).sets p) (nodeWeight 111 p) := by
  rw [weights111]
  unfold nd111
  apply binary_count _ _ _ _ _ _ (nodeWeight 34) (nodeWeight 110) (nodeWeight 0) (ownSize 34) (flatPartSize 8) (nodeCount34 I inputs) (nodeCount110 I inputs) (nodeCount0 I inputs) (own_count (nd34 I) (nodeWeight 34) (nodeCount34 I inputs)) (inputs.sideCount34)

end C7Rec
