import CardInputs

/- Generated from the public rectangle program; SPDX-License-Identifier: MIT -/
namespace C7Rec
open C7
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem nodeCount0 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd0 I).sets p) (nodeWeight 0 p) := by
  exact inputs.seedCount p

private theorem weights1 : ∀ p : Port, nodeWeight 1 p = nodeWeight 0 (swap p) := by decide +kernel
theorem nodeCount1 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd1 I).sets p) (nodeWeight 1 p) := by
  rw [weights1]
  exact nodeCount0 I inputs (swap p)

private theorem weights2 : ∀ p : Port, nodeWeight 2 p = buildWeight (nodeWeight 1) (nodeWeight 1) (nodeWeight 0) (ownSize 1) (ownSize 1) p := by decide +kernel
theorem nodeCount2 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd2 I).sets p) (nodeWeight 2 p) := by
  rw [weights2]
  unfold nd2
  apply binary_count _ _ _ _ _ _ (nodeWeight 1) (nodeWeight 1) (nodeWeight 0) (ownSize 1) (ownSize 1) (nodeCount1 I inputs) (nodeCount1 I inputs) (nodeCount0 I inputs) (own_count (nd1 I) (nodeWeight 1) (nodeCount1 I inputs)) (own_count (nd1 I) (nodeWeight 1) (nodeCount1 I inputs))

private theorem weights3 : ∀ p : Port, nodeWeight 3 p = buildWeight (nodeWeight 2) (nodeWeight 2) (nodeWeight 0) (ownSize 2) (ownSize 2) p := by decide +kernel
theorem nodeCount3 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd3 I).sets p) (nodeWeight 3 p) := by
  rw [weights3]
  unfold nd3
  apply binary_count _ _ _ _ _ _ (nodeWeight 2) (nodeWeight 2) (nodeWeight 0) (ownSize 2) (ownSize 2) (nodeCount2 I inputs) (nodeCount2 I inputs) (nodeCount0 I inputs) (own_count (nd2 I) (nodeWeight 2) (nodeCount2 I inputs)) (own_count (nd2 I) (nodeWeight 2) (nodeCount2 I inputs))

private theorem weights4 : ∀ p : Port, nodeWeight 4 p = buildWeight (nodeWeight 3) (nodeWeight 3) (nodeWeight 0) (ownSize 3) (ownSize 3) p := by decide +kernel
theorem nodeCount4 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd4 I).sets p) (nodeWeight 4 p) := by
  rw [weights4]
  unfold nd4
  apply binary_count _ _ _ _ _ _ (nodeWeight 3) (nodeWeight 3) (nodeWeight 0) (ownSize 3) (ownSize 3) (nodeCount3 I inputs) (nodeCount3 I inputs) (nodeCount0 I inputs) (own_count (nd3 I) (nodeWeight 3) (nodeCount3 I inputs)) (own_count (nd3 I) (nodeWeight 3) (nodeCount3 I inputs))

private theorem weights5 : ∀ p : Port, nodeWeight 5 p = buildWeight (nodeWeight 4) (nodeWeight 4) (nodeWeight 1) (ownSize 4) (ownSize 4) p := by decide +kernel
theorem nodeCount5 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd5 I).sets p) (nodeWeight 5 p) := by
  rw [weights5]
  unfold nd5
  apply binary_count _ _ _ _ _ _ (nodeWeight 4) (nodeWeight 4) (nodeWeight 1) (ownSize 4) (ownSize 4) (nodeCount4 I inputs) (nodeCount4 I inputs) (nodeCount1 I inputs) (own_count (nd4 I) (nodeWeight 4) (nodeCount4 I inputs)) (own_count (nd4 I) (nodeWeight 4) (nodeCount4 I inputs))

private theorem weights6 : ∀ p : Port, nodeWeight 6 p = buildWeight (nodeWeight 5) (nodeWeight 5) (nodeWeight 0) (ownSize 5) (ownSize 5) p := by decide +kernel
theorem nodeCount6 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd6 I).sets p) (nodeWeight 6 p) := by
  rw [weights6]
  unfold nd6
  apply binary_count _ _ _ _ _ _ (nodeWeight 5) (nodeWeight 5) (nodeWeight 0) (ownSize 5) (ownSize 5) (nodeCount5 I inputs) (nodeCount5 I inputs) (nodeCount0 I inputs) (own_count (nd5 I) (nodeWeight 5) (nodeCount5 I inputs)) (own_count (nd5 I) (nodeWeight 5) (nodeCount5 I inputs))

private theorem weights7 : ∀ p : Port, nodeWeight 7 p = buildWeight (nodeWeight 6) (nodeWeight 6) (nodeWeight 1) (ownSize 6) (ownSize 6) p := by decide +kernel
theorem nodeCount7 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd7 I).sets p) (nodeWeight 7 p) := by
  rw [weights7]
  unfold nd7
  apply binary_count _ _ _ _ _ _ (nodeWeight 6) (nodeWeight 6) (nodeWeight 1) (ownSize 6) (ownSize 6) (nodeCount6 I inputs) (nodeCount6 I inputs) (nodeCount1 I inputs) (own_count (nd6 I) (nodeWeight 6) (nodeCount6 I inputs)) (own_count (nd6 I) (nodeWeight 6) (nodeCount6 I inputs))

private theorem weights8 : ∀ p : Port, nodeWeight 8 p = buildWeight (nodeWeight 2) (nodeWeight 2) (nodeWeight 0) (flatPartSize 2) (flatPartSize 2) p := by decide +kernel
theorem nodeCount8 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd8 I).sets p) (nodeWeight 8 p) := by
  rw [weights8]
  unfold nd8
  apply binary_count _ _ _ _ _ _ (nodeWeight 2) (nodeWeight 2) (nodeWeight 0) (flatPartSize 2) (flatPartSize 2) (nodeCount2 I inputs) (nodeCount2 I inputs) (nodeCount0 I inputs) (inputs.sideCount2) (inputs.sideCount2)

private theorem weights9 : ∀ p : Port, nodeWeight 9 p = buildWeight (nodeWeight 3) (nodeWeight 8) (nodeWeight 0) (flatPartSize 3) (flatPartSize 3) p := by decide +kernel
theorem nodeCount9 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd9 I).sets p) (nodeWeight 9 p) := by
  rw [weights9]
  unfold nd9
  apply binary_count _ _ _ _ _ _ (nodeWeight 3) (nodeWeight 8) (nodeWeight 0) (flatPartSize 3) (flatPartSize 3) (nodeCount3 I inputs) (nodeCount8 I inputs) (nodeCount0 I inputs) (inputs.sideCount3) (inputs.sideCount3)

private theorem weights10 : ∀ p : Port, nodeWeight 10 p = buildWeight (nodeWeight 4) (nodeWeight 9) (nodeWeight 1) (flatPartSize 4) (flatPartSize 4) p := by decide +kernel
theorem nodeCount10 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd10 I).sets p) (nodeWeight 10 p) := by
  rw [weights10]
  unfold nd10
  apply binary_count _ _ _ _ _ _ (nodeWeight 4) (nodeWeight 9) (nodeWeight 1) (flatPartSize 4) (flatPartSize 4) (nodeCount4 I inputs) (nodeCount9 I inputs) (nodeCount1 I inputs) (inputs.sideCount4) (inputs.sideCount4)

private theorem weights11 : ∀ p : Port, nodeWeight 11 p = buildWeight (nodeWeight 5) (nodeWeight 10) (nodeWeight 0) (flatPartSize 5) (flatPartSize 5) p := by decide +kernel
theorem nodeCount11 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd11 I).sets p) (nodeWeight 11 p) := by
  rw [weights11]
  unfold nd11
  apply binary_count _ _ _ _ _ _ (nodeWeight 5) (nodeWeight 10) (nodeWeight 0) (flatPartSize 5) (flatPartSize 5) (nodeCount5 I inputs) (nodeCount10 I inputs) (nodeCount0 I inputs) (inputs.sideCount5) (inputs.sideCount5)

private theorem weights12 : ∀ p : Port, nodeWeight 12 p = buildWeight (nodeWeight 6) (nodeWeight 11) (nodeWeight 1) (flatPartSize 6) (flatPartSize 6) p := by decide +kernel
theorem nodeCount12 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd12 I).sets p) (nodeWeight 12 p) := by
  rw [weights12]
  unfold nd12
  apply binary_count _ _ _ _ _ _ (nodeWeight 6) (nodeWeight 11) (nodeWeight 1) (flatPartSize 6) (flatPartSize 6) (nodeCount6 I inputs) (nodeCount11 I inputs) (nodeCount1 I inputs) (inputs.sideCount6) (inputs.sideCount6)

private theorem weights13 : ∀ p : Port, nodeWeight 13 p = buildWeight (nodeWeight 7) (nodeWeight 12) (nodeWeight 1) (flatPartSize 7) (flatPartSize 7) p := by decide +kernel
theorem nodeCount13 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd13 I).sets p) (nodeWeight 13 p) := by
  rw [weights13]
  unfold nd13
  apply binary_count _ _ _ _ _ _ (nodeWeight 7) (nodeWeight 12) (nodeWeight 1) (flatPartSize 7) (flatPartSize 7) (nodeCount7 I inputs) (nodeCount12 I inputs) (nodeCount1 I inputs) (inputs.sideCount7) (inputs.sideCount7)

private theorem weights14 : ∀ p : Port, nodeWeight 14 p = nodeWeight 13 (swap p) := by decide +kernel
theorem nodeCount14 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd14 I).sets p) (nodeWeight 14 p) := by
  rw [weights14]
  exact nodeCount13 I inputs (swap p)

private theorem weights15 : ∀ p : Port, nodeWeight 15 p = nodeWeight 2 (swap p) := by decide +kernel
theorem nodeCount15 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd15 I).sets p) (nodeWeight 15 p) := by
  rw [weights15]
  exact nodeCount2 I inputs (swap p)

private theorem weights16 : ∀ p : Port, nodeWeight 16 p = buildWeight (nodeWeight 2) (nodeWeight 2) (nodeWeight 15) (ownSize 2) (ownSize 2) p := by decide +kernel
theorem nodeCount16 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd16 I).sets p) (nodeWeight 16 p) := by
  rw [weights16]
  unfold nd16
  apply binary_count _ _ _ _ _ _ (nodeWeight 2) (nodeWeight 2) (nodeWeight 15) (ownSize 2) (ownSize 2) (nodeCount2 I inputs) (nodeCount2 I inputs) (nodeCount15 I inputs) (own_count (nd2 I) (nodeWeight 2) (nodeCount2 I inputs)) (own_count (nd2 I) (nodeWeight 2) (nodeCount2 I inputs))

private theorem weights17 : ∀ p : Port, nodeWeight 17 p = buildWeight (nodeWeight 16) (nodeWeight 16) (nodeWeight 15) (ownSize 16) (ownSize 16) p := by decide +kernel
theorem nodeCount17 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd17 I).sets p) (nodeWeight 17 p) := by
  rw [weights17]
  unfold nd17
  apply binary_count _ _ _ _ _ _ (nodeWeight 16) (nodeWeight 16) (nodeWeight 15) (ownSize 16) (ownSize 16) (nodeCount16 I inputs) (nodeCount16 I inputs) (nodeCount15 I inputs) (own_count (nd16 I) (nodeWeight 16) (nodeCount16 I inputs)) (own_count (nd16 I) (nodeWeight 16) (nodeCount16 I inputs))

private theorem weights18 : ∀ p : Port, nodeWeight 18 p = nodeWeight 3 (swap p) := by decide +kernel
theorem nodeCount18 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd18 I).sets p) (nodeWeight 18 p) := by
  rw [weights18]
  exact nodeCount3 I inputs (swap p)

private theorem weights19 : ∀ p : Port, nodeWeight 19 p = buildWeight (nodeWeight 17) (nodeWeight 17) (nodeWeight 18) (ownSize 17) (ownSize 17) p := by decide +kernel
theorem nodeCount19 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd19 I).sets p) (nodeWeight 19 p) := by
  rw [weights19]
  unfold nd19
  apply binary_count _ _ _ _ _ _ (nodeWeight 17) (nodeWeight 17) (nodeWeight 18) (ownSize 17) (ownSize 17) (nodeCount17 I inputs) (nodeCount17 I inputs) (nodeCount18 I inputs) (own_count (nd17 I) (nodeWeight 17) (nodeCount17 I inputs)) (own_count (nd17 I) (nodeWeight 17) (nodeCount17 I inputs))

private theorem weights20 : ∀ p : Port, nodeWeight 20 p = buildWeight (nodeWeight 4) (nodeWeight 4) (nodeWeight 0) (ownSize 4) (ownSize 4) p := by decide +kernel
theorem nodeCount20 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd20 I).sets p) (nodeWeight 20 p) := by
  rw [weights20]
  unfold nd20
  apply binary_count _ _ _ _ _ _ (nodeWeight 4) (nodeWeight 4) (nodeWeight 0) (ownSize 4) (ownSize 4) (nodeCount4 I inputs) (nodeCount4 I inputs) (nodeCount0 I inputs) (own_count (nd4 I) (nodeWeight 4) (nodeCount4 I inputs)) (own_count (nd4 I) (nodeWeight 4) (nodeCount4 I inputs))

private theorem weights21 : ∀ p : Port, nodeWeight 21 p = buildWeight (nodeWeight 20) (nodeWeight 20) (nodeWeight 0) (ownSize 20) (ownSize 20) p := by decide +kernel
theorem nodeCount21 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd21 I).sets p) (nodeWeight 21 p) := by
  rw [weights21]
  unfold nd21
  apply binary_count _ _ _ _ _ _ (nodeWeight 20) (nodeWeight 20) (nodeWeight 0) (ownSize 20) (ownSize 20) (nodeCount20 I inputs) (nodeCount20 I inputs) (nodeCount0 I inputs) (own_count (nd20 I) (nodeWeight 20) (nodeCount20 I inputs)) (own_count (nd20 I) (nodeWeight 20) (nodeCount20 I inputs))

private theorem weights22 : ∀ p : Port, nodeWeight 22 p = buildWeight (nodeWeight 2) (nodeWeight 2) (nodeWeight 0) (flatPartSize 2) (ownSize 2) p := by decide +kernel
theorem nodeCount22 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd22 I).sets p) (nodeWeight 22 p) := by
  rw [weights22]
  unfold nd22
  apply binary_count _ _ _ _ _ _ (nodeWeight 2) (nodeWeight 2) (nodeWeight 0) (flatPartSize 2) (ownSize 2) (nodeCount2 I inputs) (nodeCount2 I inputs) (nodeCount0 I inputs) (inputs.sideCount2) (own_count (nd2 I) (nodeWeight 2) (nodeCount2 I inputs))

private theorem weights23 : ∀ p : Port, nodeWeight 23 p = buildWeight (nodeWeight 3) (nodeWeight 22) (nodeWeight 0) (flatPartSize 3) (flatPartSize 3) p := by decide +kernel
theorem nodeCount23 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd23 I).sets p) (nodeWeight 23 p) := by
  rw [weights23]
  unfold nd23
  apply binary_count _ _ _ _ _ _ (nodeWeight 3) (nodeWeight 22) (nodeWeight 0) (flatPartSize 3) (flatPartSize 3) (nodeCount3 I inputs) (nodeCount22 I inputs) (nodeCount0 I inputs) (inputs.sideCount3) (inputs.sideCount3)

private theorem weights24 : ∀ p : Port, nodeWeight 24 p = buildWeight (nodeWeight 4) (nodeWeight 23) (nodeWeight 0) (flatPartSize 4) (flatPartSize 4) p := by decide +kernel
theorem nodeCount24 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd24 I).sets p) (nodeWeight 24 p) := by
  rw [weights24]
  unfold nd24
  apply binary_count _ _ _ _ _ _ (nodeWeight 4) (nodeWeight 23) (nodeWeight 0) (flatPartSize 4) (flatPartSize 4) (nodeCount4 I inputs) (nodeCount23 I inputs) (nodeCount0 I inputs) (inputs.sideCount4) (inputs.sideCount4)

private theorem weights25 : ∀ p : Port, nodeWeight 25 p = buildWeight (nodeWeight 20) (nodeWeight 24) (nodeWeight 0) (flatPartSize 5) (flatPartSize 5) p := by decide +kernel
theorem nodeCount25 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd25 I).sets p) (nodeWeight 25 p) := by
  rw [weights25]
  unfold nd25
  apply binary_count _ _ _ _ _ _ (nodeWeight 20) (nodeWeight 24) (nodeWeight 0) (flatPartSize 5) (flatPartSize 5) (nodeCount20 I inputs) (nodeCount24 I inputs) (nodeCount0 I inputs) (inputs.sideCount20) (inputs.sideCount20)

private theorem weights26 : ∀ p : Port, nodeWeight 26 p = buildWeight (nodeWeight 21) (nodeWeight 25) (nodeWeight 0) (flatPartSize 6) (flatPartSize 6) p := by decide +kernel
theorem nodeCount26 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd26 I).sets p) (nodeWeight 26 p) := by
  rw [weights26]
  unfold nd26
  apply binary_count _ _ _ _ _ _ (nodeWeight 21) (nodeWeight 25) (nodeWeight 0) (flatPartSize 6) (flatPartSize 6) (nodeCount21 I inputs) (nodeCount25 I inputs) (nodeCount0 I inputs) (inputs.sideCount21) (inputs.sideCount21)

private theorem weights27 : ∀ p : Port, nodeWeight 27 p = nodeWeight 26 (swap p) := by decide +kernel
theorem nodeCount27 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd27 I).sets p) (nodeWeight 27 p) := by
  rw [weights27]
  exact nodeCount26 I inputs (swap p)

end C7Rec
