import NodeCard00

/- Generated from the public rectangle program; SPDX-License-Identifier: MIT -/
namespace C7Rec
open C7
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem weights28 : ∀ p : Port, nodeWeight 28 p = buildWeight (nodeWeight 2) (nodeWeight 2) (nodeWeight 15) (flatPartSize 2) (ownSize 2) p := by decide +kernel
theorem nodeCount28 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd28 I).sets p) (nodeWeight 28 p) := by
  rw [weights28]
  unfold nd28
  apply binary_count _ _ _ _ _ _ (nodeWeight 2) (nodeWeight 2) (nodeWeight 15) (flatPartSize 2) (ownSize 2) (nodeCount2 I inputs) (nodeCount2 I inputs) (nodeCount15 I inputs) (inputs.sideCount2) (own_count (nd2 I) (nodeWeight 2) (nodeCount2 I inputs))

private theorem weights29 : ∀ p : Port, nodeWeight 29 p = buildWeight (nodeWeight 16) (nodeWeight 28) (nodeWeight 15) (flatPartSize 4) (ownSize 16) p := by decide +kernel
theorem nodeCount29 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd29 I).sets p) (nodeWeight 29 p) := by
  rw [weights29]
  unfold nd29
  apply binary_count _ _ _ _ _ _ (nodeWeight 16) (nodeWeight 28) (nodeWeight 15) (flatPartSize 4) (ownSize 16) (nodeCount16 I inputs) (nodeCount28 I inputs) (nodeCount15 I inputs) (inputs.sideCount16) (own_count (nd16 I) (nodeWeight 16) (nodeCount16 I inputs))

private theorem weights30 : ∀ p : Port, nodeWeight 30 p = buildWeight (nodeWeight 17) (nodeWeight 29) (nodeWeight 18) (flatPartSize 6) (flatPartSize 6) p := by decide +kernel
theorem nodeCount30 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd30 I).sets p) (nodeWeight 30 p) := by
  rw [weights30]
  unfold nd30
  apply binary_count _ _ _ _ _ _ (nodeWeight 17) (nodeWeight 29) (nodeWeight 18) (flatPartSize 6) (flatPartSize 6) (nodeCount17 I inputs) (nodeCount29 I inputs) (nodeCount18 I inputs) (inputs.sideCount17) (inputs.sideCount17)

private theorem weights31 : ∀ p : Port, nodeWeight 31 p = buildWeight (nodeWeight 19) (nodeWeight 30) (nodeWeight 27) (flatPartSize 9) (flatPartSize 9) p := by decide +kernel
theorem nodeCount31 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd31 I).sets p) (nodeWeight 31 p) := by
  rw [weights31]
  unfold nd31
  apply binary_count _ _ _ _ _ _ (nodeWeight 19) (nodeWeight 30) (nodeWeight 27) (flatPartSize 9) (flatPartSize 9) (nodeCount19 I inputs) (nodeCount30 I inputs) (nodeCount27 I inputs) (inputs.sideCount19) (inputs.sideCount19)

private theorem weights32 : ∀ p : Port, nodeWeight 32 p = nodeWeight 31 (swap p) := by decide +kernel
theorem nodeCount32 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd32 I).sets p) (nodeWeight 32 p) := by
  rw [weights32]
  exact nodeCount31 I inputs (swap p)

private theorem weights33 : ∀ p : Port, nodeWeight 33 p = buildWeight (nodeWeight 21) (nodeWeight 21) (nodeWeight 0) (ownSize 21) (ownSize 21) p := by decide +kernel
theorem nodeCount33 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd33 I).sets p) (nodeWeight 33 p) := by
  rw [weights33]
  unfold nd33
  apply binary_count _ _ _ _ _ _ (nodeWeight 21) (nodeWeight 21) (nodeWeight 0) (ownSize 21) (ownSize 21) (nodeCount21 I inputs) (nodeCount21 I inputs) (nodeCount0 I inputs) (own_count (nd21 I) (nodeWeight 21) (nodeCount21 I inputs)) (own_count (nd21 I) (nodeWeight 21) (nodeCount21 I inputs))

private theorem weights34 : ∀ p : Port, nodeWeight 34 p = buildWeight (nodeWeight 33) (nodeWeight 33) (nodeWeight 0) (ownSize 33) (ownSize 33) p := by decide +kernel
theorem nodeCount34 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd34 I).sets p) (nodeWeight 34 p) := by
  rw [weights34]
  unfold nd34
  apply binary_count _ _ _ _ _ _ (nodeWeight 33) (nodeWeight 33) (nodeWeight 0) (ownSize 33) (ownSize 33) (nodeCount33 I inputs) (nodeCount33 I inputs) (nodeCount0 I inputs) (own_count (nd33 I) (nodeWeight 33) (nodeCount33 I inputs)) (own_count (nd33 I) (nodeWeight 33) (nodeCount33 I inputs))

private theorem weights35 : ∀ p : Port, nodeWeight 35 p = buildWeight (nodeWeight 34) (nodeWeight 34) (nodeWeight 0) (ownSize 34) (ownSize 34) p := by decide +kernel
theorem nodeCount35 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd35 I).sets p) (nodeWeight 35 p) := by
  rw [weights35]
  unfold nd35
  apply binary_count _ _ _ _ _ _ (nodeWeight 34) (nodeWeight 34) (nodeWeight 0) (ownSize 34) (ownSize 34) (nodeCount34 I inputs) (nodeCount34 I inputs) (nodeCount0 I inputs) (own_count (nd34 I) (nodeWeight 34) (nodeCount34 I inputs)) (own_count (nd34 I) (nodeWeight 34) (nodeCount34 I inputs))

private theorem weights36 : ∀ p : Port, nodeWeight 36 p = buildWeight (nodeWeight 33) (nodeWeight 26) (nodeWeight 0) (flatPartSize 7) (flatPartSize 7) p := by decide +kernel
theorem nodeCount36 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd36 I).sets p) (nodeWeight 36 p) := by
  rw [weights36]
  unfold nd36
  apply binary_count _ _ _ _ _ _ (nodeWeight 33) (nodeWeight 26) (nodeWeight 0) (flatPartSize 7) (flatPartSize 7) (nodeCount33 I inputs) (nodeCount26 I inputs) (nodeCount0 I inputs) (inputs.sideCount33) (inputs.sideCount33)

private theorem weights37 : ∀ p : Port, nodeWeight 37 p = buildWeight (nodeWeight 34) (nodeWeight 36) (nodeWeight 0) (flatPartSize 8) (flatPartSize 8) p := by decide +kernel
theorem nodeCount37 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd37 I).sets p) (nodeWeight 37 p) := by
  rw [weights37]
  unfold nd37
  apply binary_count _ _ _ _ _ _ (nodeWeight 34) (nodeWeight 36) (nodeWeight 0) (flatPartSize 8) (flatPartSize 8) (nodeCount34 I inputs) (nodeCount36 I inputs) (nodeCount0 I inputs) (inputs.sideCount34) (inputs.sideCount34)

private theorem weights38 : ∀ p : Port, nodeWeight 38 p = buildWeight (nodeWeight 35) (nodeWeight 37) (nodeWeight 15) (flatPartSize 9) (flatPartSize 9) p := by decide +kernel
theorem nodeCount38 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd38 I).sets p) (nodeWeight 38 p) := by
  rw [weights38]
  unfold nd38
  apply binary_count _ _ _ _ _ _ (nodeWeight 35) (nodeWeight 37) (nodeWeight 15) (flatPartSize 9) (flatPartSize 9) (nodeCount35 I inputs) (nodeCount37 I inputs) (nodeCount15 I inputs) (inputs.sideCount35) (inputs.sideCount35)

private theorem weights39 : ∀ p : Port, nodeWeight 39 p = nodeWeight 38 (swap p) := by decide +kernel
theorem nodeCount39 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd39 I).sets p) (nodeWeight 39 p) := by
  rw [weights39]
  exact nodeCount38 I inputs (swap p)

private theorem weights40 : ∀ p : Port, nodeWeight 40 p = buildWeight (nodeWeight 4) (nodeWeight 9) (nodeWeight 0) (flatPartSize 4) (flatPartSize 4) p := by decide +kernel
theorem nodeCount40 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd40 I).sets p) (nodeWeight 40 p) := by
  rw [weights40]
  unfold nd40
  apply binary_count _ _ _ _ _ _ (nodeWeight 4) (nodeWeight 9) (nodeWeight 0) (flatPartSize 4) (flatPartSize 4) (nodeCount4 I inputs) (nodeCount9 I inputs) (nodeCount0 I inputs) (inputs.sideCount4) (inputs.sideCount4)

private theorem weights41 : ∀ p : Port, nodeWeight 41 p = buildWeight (nodeWeight 20) (nodeWeight 40) (nodeWeight 0) (flatPartSize 5) (flatPartSize 5) p := by decide +kernel
theorem nodeCount41 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd41 I).sets p) (nodeWeight 41 p) := by
  rw [weights41]
  unfold nd41
  apply binary_count _ _ _ _ _ _ (nodeWeight 20) (nodeWeight 40) (nodeWeight 0) (flatPartSize 5) (flatPartSize 5) (nodeCount20 I inputs) (nodeCount40 I inputs) (nodeCount0 I inputs) (inputs.sideCount20) (inputs.sideCount20)

private theorem weights42 : ∀ p : Port, nodeWeight 42 p = buildWeight (nodeWeight 21) (nodeWeight 41) (nodeWeight 0) (flatPartSize 6) (flatPartSize 6) p := by decide +kernel
theorem nodeCount42 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd42 I).sets p) (nodeWeight 42 p) := by
  rw [weights42]
  unfold nd42
  apply binary_count _ _ _ _ _ _ (nodeWeight 21) (nodeWeight 41) (nodeWeight 0) (flatPartSize 6) (flatPartSize 6) (nodeCount21 I inputs) (nodeCount41 I inputs) (nodeCount0 I inputs) (inputs.sideCount21) (inputs.sideCount21)

private theorem weights43 : ∀ p : Port, nodeWeight 43 p = nodeWeight 42 (swap p) := by decide +kernel
theorem nodeCount43 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd43 I).sets p) (nodeWeight 43 p) := by
  rw [weights43]
  exact nodeCount42 I inputs (swap p)

private theorem weights44 : ∀ p : Port, nodeWeight 44 p = buildWeight (nodeWeight 19) (nodeWeight 30) (nodeWeight 43) (flatPartSize 9) (flatPartSize 9) p := by decide +kernel
theorem nodeCount44 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd44 I).sets p) (nodeWeight 44 p) := by
  rw [weights44]
  unfold nd44
  apply binary_count _ _ _ _ _ _ (nodeWeight 19) (nodeWeight 30) (nodeWeight 43) (flatPartSize 9) (flatPartSize 9) (nodeCount19 I inputs) (nodeCount30 I inputs) (nodeCount43 I inputs) (inputs.sideCount19) (inputs.sideCount19)

private theorem weights45 : ∀ p : Port, nodeWeight 45 p = nodeWeight 44 (swap p) := by decide +kernel
theorem nodeCount45 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd45 I).sets p) (nodeWeight 45 p) := by
  rw [weights45]
  exact nodeCount44 I inputs (swap p)

private theorem weights46 : ∀ p : Port, nodeWeight 46 p = buildWeight (nodeWeight 17) (nodeWeight 29) (nodeWeight 18) (flatPartSize 6) (ownSize 17) p := by decide +kernel
theorem nodeCount46 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd46 I).sets p) (nodeWeight 46 p) := by
  rw [weights46]
  unfold nd46
  apply binary_count _ _ _ _ _ _ (nodeWeight 17) (nodeWeight 29) (nodeWeight 18) (flatPartSize 6) (ownSize 17) (nodeCount17 I inputs) (nodeCount29 I inputs) (nodeCount18 I inputs) (inputs.sideCount17) (own_count (nd17 I) (nodeWeight 17) (nodeCount17 I inputs))

private theorem weights47 : ∀ p : Port, nodeWeight 47 p = buildWeight (nodeWeight 19) (nodeWeight 46) (nodeWeight 27) (flatPartSize 9) (flatPartSize 9) p := by decide +kernel
theorem nodeCount47 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd47 I).sets p) (nodeWeight 47 p) := by
  rw [weights47]
  unfold nd47
  apply binary_count _ _ _ _ _ _ (nodeWeight 19) (nodeWeight 46) (nodeWeight 27) (flatPartSize 9) (flatPartSize 9) (nodeCount19 I inputs) (nodeCount46 I inputs) (nodeCount27 I inputs) (inputs.sideCount19) (inputs.sideCount19)

private theorem weights48 : ∀ p : Port, nodeWeight 48 p = nodeWeight 47 (swap p) := by decide +kernel
theorem nodeCount48 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd48 I).sets p) (nodeWeight 48 p) := by
  rw [weights48]
  exact nodeCount47 I inputs (swap p)

private theorem weights49 : ∀ p : Port, nodeWeight 49 p = buildWeight (nodeWeight 33) (nodeWeight 42) (nodeWeight 0) (flatPartSize 7) (flatPartSize 7) p := by decide +kernel
theorem nodeCount49 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd49 I).sets p) (nodeWeight 49 p) := by
  rw [weights49]
  unfold nd49
  apply binary_count _ _ _ _ _ _ (nodeWeight 33) (nodeWeight 42) (nodeWeight 0) (flatPartSize 7) (flatPartSize 7) (nodeCount33 I inputs) (nodeCount42 I inputs) (nodeCount0 I inputs) (inputs.sideCount33) (inputs.sideCount33)

private theorem weights50 : ∀ p : Port, nodeWeight 50 p = buildWeight (nodeWeight 34) (nodeWeight 49) (nodeWeight 0) (flatPartSize 8) (flatPartSize 8) p := by decide +kernel
theorem nodeCount50 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd50 I).sets p) (nodeWeight 50 p) := by
  rw [weights50]
  unfold nd50
  apply binary_count _ _ _ _ _ _ (nodeWeight 34) (nodeWeight 49) (nodeWeight 0) (flatPartSize 8) (flatPartSize 8) (nodeCount34 I inputs) (nodeCount49 I inputs) (nodeCount0 I inputs) (inputs.sideCount34) (inputs.sideCount34)

private theorem weights51 : ∀ p : Port, nodeWeight 51 p = buildWeight (nodeWeight 35) (nodeWeight 50) (nodeWeight 15) (flatPartSize 9) (flatPartSize 9) p := by decide +kernel
theorem nodeCount51 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd51 I).sets p) (nodeWeight 51 p) := by
  rw [weights51]
  unfold nd51
  apply binary_count _ _ _ _ _ _ (nodeWeight 35) (nodeWeight 50) (nodeWeight 15) (flatPartSize 9) (flatPartSize 9) (nodeCount35 I inputs) (nodeCount50 I inputs) (nodeCount15 I inputs) (inputs.sideCount35) (inputs.sideCount35)

private theorem weights52 : ∀ p : Port, nodeWeight 52 p = nodeWeight 51 (swap p) := by decide +kernel
theorem nodeCount52 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd52 I).sets p) (nodeWeight 52 p) := by
  rw [weights52]
  exact nodeCount51 I inputs (swap p)

private theorem weights53 : ∀ p : Port, nodeWeight 53 p = buildWeight (nodeWeight 3) (nodeWeight 22) (nodeWeight 0) (flatPartSize 3) (ownSize 3) p := by decide +kernel
theorem nodeCount53 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd53 I).sets p) (nodeWeight 53 p) := by
  rw [weights53]
  unfold nd53
  apply binary_count _ _ _ _ _ _ (nodeWeight 3) (nodeWeight 22) (nodeWeight 0) (flatPartSize 3) (ownSize 3) (nodeCount3 I inputs) (nodeCount22 I inputs) (nodeCount0 I inputs) (inputs.sideCount3) (own_count (nd3 I) (nodeWeight 3) (nodeCount3 I inputs))

private theorem weights54 : ∀ p : Port, nodeWeight 54 p = buildWeight (nodeWeight 4) (nodeWeight 53) (nodeWeight 0) (flatPartSize 4) (flatPartSize 4) p := by decide +kernel
theorem nodeCount54 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd54 I).sets p) (nodeWeight 54 p) := by
  rw [weights54]
  unfold nd54
  apply binary_count _ _ _ _ _ _ (nodeWeight 4) (nodeWeight 53) (nodeWeight 0) (flatPartSize 4) (flatPartSize 4) (nodeCount4 I inputs) (nodeCount53 I inputs) (nodeCount0 I inputs) (inputs.sideCount4) (inputs.sideCount4)

private theorem weights55 : ∀ p : Port, nodeWeight 55 p = buildWeight (nodeWeight 20) (nodeWeight 54) (nodeWeight 0) (flatPartSize 5) (flatPartSize 5) p := by decide +kernel
theorem nodeCount55 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd55 I).sets p) (nodeWeight 55 p) := by
  rw [weights55]
  unfold nd55
  apply binary_count _ _ _ _ _ _ (nodeWeight 20) (nodeWeight 54) (nodeWeight 0) (flatPartSize 5) (flatPartSize 5) (nodeCount20 I inputs) (nodeCount54 I inputs) (nodeCount0 I inputs) (inputs.sideCount20) (inputs.sideCount20)

end C7Rec
