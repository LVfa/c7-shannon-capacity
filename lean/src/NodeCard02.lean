import NodeCard01

/- Generated from the public rectangle program; SPDX-License-Identifier: MIT -/
namespace C7Rec
open C7
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem weights56 : ∀ p : Port, nodeWeight 56 p = buildWeight (nodeWeight 21) (nodeWeight 55) (nodeWeight 0) (flatPartSize 6) (flatPartSize 6) p := by decide +kernel
theorem nodeCount56 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd56 I).sets p) (nodeWeight 56 p) := by
  rw [weights56]
  unfold nd56
  apply binary_count _ _ _ _ _ _ (nodeWeight 21) (nodeWeight 55) (nodeWeight 0) (flatPartSize 6) (flatPartSize 6) (nodeCount21 I inputs) (nodeCount55 I inputs) (nodeCount0 I inputs) (inputs.sideCount21) (inputs.sideCount21)

private theorem weights57 : ∀ p : Port, nodeWeight 57 p = buildWeight (nodeWeight 33) (nodeWeight 56) (nodeWeight 0) (flatPartSize 7) (flatPartSize 7) p := by decide +kernel
theorem nodeCount57 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd57 I).sets p) (nodeWeight 57 p) := by
  rw [weights57]
  unfold nd57
  apply binary_count _ _ _ _ _ _ (nodeWeight 33) (nodeWeight 56) (nodeWeight 0) (flatPartSize 7) (flatPartSize 7) (nodeCount33 I inputs) (nodeCount56 I inputs) (nodeCount0 I inputs) (inputs.sideCount33) (inputs.sideCount33)

private theorem weights58 : ∀ p : Port, nodeWeight 58 p = buildWeight (nodeWeight 34) (nodeWeight 57) (nodeWeight 0) (flatPartSize 8) (flatPartSize 8) p := by decide +kernel
theorem nodeCount58 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd58 I).sets p) (nodeWeight 58 p) := by
  rw [weights58]
  unfold nd58
  apply binary_count _ _ _ _ _ _ (nodeWeight 34) (nodeWeight 57) (nodeWeight 0) (flatPartSize 8) (flatPartSize 8) (nodeCount34 I inputs) (nodeCount57 I inputs) (nodeCount0 I inputs) (inputs.sideCount34) (inputs.sideCount34)

private theorem weights59 : ∀ p : Port, nodeWeight 59 p = buildWeight (nodeWeight 35) (nodeWeight 58) (nodeWeight 15) (flatPartSize 9) (flatPartSize 9) p := by decide +kernel
theorem nodeCount59 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd59 I).sets p) (nodeWeight 59 p) := by
  rw [weights59]
  unfold nd59
  apply binary_count _ _ _ _ _ _ (nodeWeight 35) (nodeWeight 58) (nodeWeight 15) (flatPartSize 9) (flatPartSize 9) (nodeCount35 I inputs) (nodeCount58 I inputs) (nodeCount15 I inputs) (inputs.sideCount35) (inputs.sideCount35)

private theorem weights60 : ∀ p : Port, nodeWeight 60 p = nodeWeight 59 (swap p) := by decide +kernel
theorem nodeCount60 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd60 I).sets p) (nodeWeight 60 p) := by
  rw [weights60]
  exact nodeCount59 I inputs (swap p)

private theorem weights61 : ∀ p : Port, nodeWeight 61 p = buildWeight (nodeWeight 0) (nodeWeight 0) (nodeWeight 1) (ownSize 0) (ownSize 0) p := by decide +kernel
theorem nodeCount61 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd61 I).sets p) (nodeWeight 61 p) := by
  rw [weights61]
  unfold nd61
  apply binary_count _ _ _ _ _ _ (nodeWeight 0) (nodeWeight 0) (nodeWeight 1) (ownSize 0) (ownSize 0) (nodeCount0 I inputs) (nodeCount0 I inputs) (nodeCount1 I inputs) (own_count (nd0 I) (nodeWeight 0) (nodeCount0 I inputs)) (own_count (nd0 I) (nodeWeight 0) (nodeCount0 I inputs))

private theorem weights62 : ∀ p : Port, nodeWeight 62 p = buildWeight (nodeWeight 61) (nodeWeight 61) (nodeWeight 1) (ownSize 61) (ownSize 61) p := by decide +kernel
theorem nodeCount62 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd62 I).sets p) (nodeWeight 62 p) := by
  rw [weights62]
  unfold nd62
  apply binary_count _ _ _ _ _ _ (nodeWeight 61) (nodeWeight 61) (nodeWeight 1) (ownSize 61) (ownSize 61) (nodeCount61 I inputs) (nodeCount61 I inputs) (nodeCount1 I inputs) (own_count (nd61 I) (nodeWeight 61) (nodeCount61 I inputs)) (own_count (nd61 I) (nodeWeight 61) (nodeCount61 I inputs))

private theorem weights63 : ∀ p : Port, nodeWeight 63 p = buildWeight (nodeWeight 61) (nodeWeight 61) (nodeWeight 1) (flatPartSize 2) (flatPartSize 2) p := by decide +kernel
theorem nodeCount63 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd63 I).sets p) (nodeWeight 63 p) := by
  rw [weights63]
  unfold nd63
  apply binary_count _ _ _ _ _ _ (nodeWeight 61) (nodeWeight 61) (nodeWeight 1) (flatPartSize 2) (flatPartSize 2) (nodeCount61 I inputs) (nodeCount61 I inputs) (nodeCount1 I inputs) (inputs.sideCount61) (inputs.sideCount61)

private theorem weights64 : ∀ p : Port, nodeWeight 64 p = buildWeight (nodeWeight 62) (nodeWeight 63) (nodeWeight 1) (flatPartSize 3) (flatPartSize 3) p := by decide +kernel
theorem nodeCount64 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd64 I).sets p) (nodeWeight 64 p) := by
  rw [weights64]
  unfold nd64
  apply binary_count _ _ _ _ _ _ (nodeWeight 62) (nodeWeight 63) (nodeWeight 1) (flatPartSize 3) (flatPartSize 3) (nodeCount62 I inputs) (nodeCount63 I inputs) (nodeCount1 I inputs) (inputs.sideCount62) (inputs.sideCount62)

private theorem weights65 : ∀ p : Port, nodeWeight 65 p = buildWeight (nodeWeight 0) (nodeWeight 0) (nodeWeight 0) (ownSize 0) (ownSize 0) p := by decide +kernel
theorem nodeCount65 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd65 I).sets p) (nodeWeight 65 p) := by
  rw [weights65]
  unfold nd65
  apply binary_count _ _ _ _ _ _ (nodeWeight 0) (nodeWeight 0) (nodeWeight 0) (ownSize 0) (ownSize 0) (nodeCount0 I inputs) (nodeCount0 I inputs) (nodeCount0 I inputs) (own_count (nd0 I) (nodeWeight 0) (nodeCount0 I inputs)) (own_count (nd0 I) (nodeWeight 0) (nodeCount0 I inputs))

private theorem weights66 : ∀ p : Port, nodeWeight 66 p = buildWeight (nodeWeight 65) (nodeWeight 65) (nodeWeight 0) (ownSize 65) (ownSize 65) p := by decide +kernel
theorem nodeCount66 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd66 I).sets p) (nodeWeight 66 p) := by
  rw [weights66]
  unfold nd66
  apply binary_count _ _ _ _ _ _ (nodeWeight 65) (nodeWeight 65) (nodeWeight 0) (ownSize 65) (ownSize 65) (nodeCount65 I inputs) (nodeCount65 I inputs) (nodeCount0 I inputs) (own_count (nd65 I) (nodeWeight 65) (nodeCount65 I inputs)) (own_count (nd65 I) (nodeWeight 65) (nodeCount65 I inputs))

private theorem weights67 : ∀ p : Port, nodeWeight 67 p = buildWeight (nodeWeight 65) (nodeWeight 65) (nodeWeight 0) (flatPartSize 2) (flatPartSize 2) p := by decide +kernel
theorem nodeCount67 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd67 I).sets p) (nodeWeight 67 p) := by
  rw [weights67]
  unfold nd67
  apply binary_count _ _ _ _ _ _ (nodeWeight 65) (nodeWeight 65) (nodeWeight 0) (flatPartSize 2) (flatPartSize 2) (nodeCount65 I inputs) (nodeCount65 I inputs) (nodeCount0 I inputs) (inputs.sideCount65) (inputs.sideCount65)

private theorem weights68 : ∀ p : Port, nodeWeight 68 p = buildWeight (nodeWeight 66) (nodeWeight 67) (nodeWeight 0) (flatPartSize 3) (flatPartSize 3) p := by decide +kernel
theorem nodeCount68 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd68 I).sets p) (nodeWeight 68 p) := by
  rw [weights68]
  unfold nd68
  apply binary_count _ _ _ _ _ _ (nodeWeight 66) (nodeWeight 67) (nodeWeight 0) (flatPartSize 3) (flatPartSize 3) (nodeCount66 I inputs) (nodeCount67 I inputs) (nodeCount0 I inputs) (inputs.sideCount66) (inputs.sideCount66)

private theorem weights69 : ∀ p : Port, nodeWeight 69 p = buildWeight (nodeWeight 62) (nodeWeight 62) (nodeWeight 1) (ownSize 62) (ownSize 62) p := by decide +kernel
theorem nodeCount69 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd69 I).sets p) (nodeWeight 69 p) := by
  rw [weights69]
  unfold nd69
  apply binary_count _ _ _ _ _ _ (nodeWeight 62) (nodeWeight 62) (nodeWeight 1) (ownSize 62) (ownSize 62) (nodeCount62 I inputs) (nodeCount62 I inputs) (nodeCount1 I inputs) (own_count (nd62 I) (nodeWeight 62) (nodeCount62 I inputs)) (own_count (nd62 I) (nodeWeight 62) (nodeCount62 I inputs))

private theorem weights70 : ∀ p : Port, nodeWeight 70 p = buildWeight (nodeWeight 64) (nodeWeight 69) (nodeWeight 68) (ownSize 64) (ownSize 64) p := by decide +kernel
theorem nodeCount70 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd70 I).sets p) (nodeWeight 70 p) := by
  rw [weights70]
  unfold nd70
  apply binary_count _ _ _ _ _ _ (nodeWeight 64) (nodeWeight 69) (nodeWeight 68) (ownSize 64) (ownSize 64) (nodeCount64 I inputs) (nodeCount69 I inputs) (nodeCount68 I inputs) (own_count (nd64 I) (nodeWeight 64) (nodeCount64 I inputs)) (own_count (nd64 I) (nodeWeight 64) (nodeCount64 I inputs))

private theorem weights71 : ∀ p : Port, nodeWeight 71 p = buildWeight (nodeWeight 66) (nodeWeight 66) (nodeWeight 0) (ownSize 66) (ownSize 66) p := by decide +kernel
theorem nodeCount71 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd71 I).sets p) (nodeWeight 71 p) := by
  rw [weights71]
  unfold nd71
  apply binary_count _ _ _ _ _ _ (nodeWeight 66) (nodeWeight 66) (nodeWeight 0) (ownSize 66) (ownSize 66) (nodeCount66 I inputs) (nodeCount66 I inputs) (nodeCount0 I inputs) (own_count (nd66 I) (nodeWeight 66) (nodeCount66 I inputs)) (own_count (nd66 I) (nodeWeight 66) (nodeCount66 I inputs))

private theorem weights72 : ∀ p : Port, nodeWeight 72 p = buildWeight (nodeWeight 71) (nodeWeight 71) (nodeWeight 0) (ownSize 71) (ownSize 71) p := by decide +kernel
theorem nodeCount72 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd72 I).sets p) (nodeWeight 72 p) := by
  rw [weights72]
  unfold nd72
  apply binary_count _ _ _ _ _ _ (nodeWeight 71) (nodeWeight 71) (nodeWeight 0) (ownSize 71) (ownSize 71) (nodeCount71 I inputs) (nodeCount71 I inputs) (nodeCount0 I inputs) (own_count (nd71 I) (nodeWeight 71) (nodeCount71 I inputs)) (own_count (nd71 I) (nodeWeight 71) (nodeCount71 I inputs))

private theorem weights73 : ∀ p : Port, nodeWeight 73 p = buildWeight (nodeWeight 72) (nodeWeight 72) (nodeWeight 0) (ownSize 72) (ownSize 72) p := by decide +kernel
theorem nodeCount73 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd73 I).sets p) (nodeWeight 73 p) := by
  rw [weights73]
  unfold nd73
  apply binary_count _ _ _ _ _ _ (nodeWeight 72) (nodeWeight 72) (nodeWeight 0) (ownSize 72) (ownSize 72) (nodeCount72 I inputs) (nodeCount72 I inputs) (nodeCount0 I inputs) (own_count (nd72 I) (nodeWeight 72) (nodeCount72 I inputs)) (own_count (nd72 I) (nodeWeight 72) (nodeCount72 I inputs))

private theorem weights74 : ∀ p : Port, nodeWeight 74 p = buildWeight (nodeWeight 71) (nodeWeight 68) (nodeWeight 0) (flatPartSize 4) (flatPartSize 4) p := by decide +kernel
theorem nodeCount74 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd74 I).sets p) (nodeWeight 74 p) := by
  rw [weights74]
  unfold nd74
  apply binary_count _ _ _ _ _ _ (nodeWeight 71) (nodeWeight 68) (nodeWeight 0) (flatPartSize 4) (flatPartSize 4) (nodeCount71 I inputs) (nodeCount68 I inputs) (nodeCount0 I inputs) (inputs.sideCount71) (inputs.sideCount71)

private theorem weights75 : ∀ p : Port, nodeWeight 75 p = buildWeight (nodeWeight 72) (nodeWeight 74) (nodeWeight 0) (flatPartSize 5) (flatPartSize 5) p := by decide +kernel
theorem nodeCount75 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd75 I).sets p) (nodeWeight 75 p) := by
  rw [weights75]
  unfold nd75
  apply binary_count _ _ _ _ _ _ (nodeWeight 72) (nodeWeight 74) (nodeWeight 0) (flatPartSize 5) (flatPartSize 5) (nodeCount72 I inputs) (nodeCount74 I inputs) (nodeCount0 I inputs) (inputs.sideCount72) (inputs.sideCount72)

private theorem weights76 : ∀ p : Port, nodeWeight 76 p = buildWeight (nodeWeight 73) (nodeWeight 75) (nodeWeight 2) (flatPartSize 6) (flatPartSize 6) p := by decide +kernel
theorem nodeCount76 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd76 I).sets p) (nodeWeight 76 p) := by
  rw [weights76]
  unfold nd76
  apply binary_count _ _ _ _ _ _ (nodeWeight 73) (nodeWeight 75) (nodeWeight 2) (flatPartSize 6) (flatPartSize 6) (nodeCount73 I inputs) (nodeCount75 I inputs) (nodeCount2 I inputs) (inputs.sideCount73) (inputs.sideCount73)

private theorem weights77 : ∀ p : Port, nodeWeight 77 p = buildWeight (nodeWeight 73) (nodeWeight 73) (nodeWeight 2) (ownSize 73) (ownSize 73) p := by decide +kernel
theorem nodeCount77 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd77 I).sets p) (nodeWeight 77 p) := by
  rw [weights77]
  unfold nd77
  apply binary_count _ _ _ _ _ _ (nodeWeight 73) (nodeWeight 73) (nodeWeight 2) (ownSize 73) (ownSize 73) (nodeCount73 I inputs) (nodeCount73 I inputs) (nodeCount2 I inputs) (own_count (nd73 I) (nodeWeight 73) (nodeCount73 I inputs)) (own_count (nd73 I) (nodeWeight 73) (nodeCount73 I inputs))

private theorem weights78 : ∀ p : Port, nodeWeight 78 p = buildWeight (nodeWeight 76) (nodeWeight 77) (nodeWeight 76) (ownSize 76) (ownSize 76) p := by decide +kernel
theorem nodeCount78 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd78 I).sets p) (nodeWeight 78 p) := by
  rw [weights78]
  unfold nd78
  apply binary_count _ _ _ _ _ _ (nodeWeight 76) (nodeWeight 77) (nodeWeight 76) (ownSize 76) (ownSize 76) (nodeCount76 I inputs) (nodeCount77 I inputs) (nodeCount76 I inputs) (own_count (nd76 I) (nodeWeight 76) (nodeCount76 I inputs)) (own_count (nd76 I) (nodeWeight 76) (nodeCount76 I inputs))

private theorem weights79 : ∀ p : Port, nodeWeight 79 p = buildWeight (nodeWeight 2) (nodeWeight 2) (nodeWeight 15) (ownSize 2) (ownSize 2) p := by decide +kernel
theorem nodeCount79 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd79 I).sets p) (nodeWeight 79 p) := by
  rw [weights79]
  unfold nd79
  apply binary_count _ _ _ _ _ _ (nodeWeight 2) (nodeWeight 2) (nodeWeight 15) (ownSize 2) (ownSize 2) (nodeCount2 I inputs) (nodeCount2 I inputs) (nodeCount15 I inputs) (own_count (nd2 I) (nodeWeight 2) (nodeCount2 I inputs)) (own_count (nd2 I) (nodeWeight 2) (nodeCount2 I inputs))

private theorem weights80 : ∀ p : Port, nodeWeight 80 p = buildWeight (nodeWeight 16) (nodeWeight 79) (nodeWeight 15) (ownSize 16) (ownSize 16) p := by decide +kernel
theorem nodeCount80 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd80 I).sets p) (nodeWeight 80 p) := by
  rw [weights80]
  unfold nd80
  apply binary_count _ _ _ _ _ _ (nodeWeight 16) (nodeWeight 79) (nodeWeight 15) (ownSize 16) (ownSize 16) (nodeCount16 I inputs) (nodeCount79 I inputs) (nodeCount15 I inputs) (own_count (nd16 I) (nodeWeight 16) (nodeCount16 I inputs)) (own_count (nd16 I) (nodeWeight 16) (nodeCount16 I inputs))

private theorem weights81 : ∀ p : Port, nodeWeight 81 p = buildWeight (nodeWeight 17) (nodeWeight 80) (nodeWeight 18) (ownSize 17) (ownSize 17) p := by decide +kernel
theorem nodeCount81 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd81 I).sets p) (nodeWeight 81 p) := by
  rw [weights81]
  unfold nd81
  apply binary_count _ _ _ _ _ _ (nodeWeight 17) (nodeWeight 80) (nodeWeight 18) (ownSize 17) (ownSize 17) (nodeCount17 I inputs) (nodeCount80 I inputs) (nodeCount18 I inputs) (own_count (nd17 I) (nodeWeight 17) (nodeCount17 I inputs)) (own_count (nd17 I) (nodeWeight 17) (nodeCount17 I inputs))

private theorem weights82 : ∀ p : Port, nodeWeight 82 p = buildWeight (nodeWeight 19) (nodeWeight 81) (nodeWeight 27) (ownSize 19) (ownSize 19) p := by decide +kernel
theorem nodeCount82 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd82 I).sets p) (nodeWeight 82 p) := by
  rw [weights82]
  unfold nd82
  apply binary_count _ _ _ _ _ _ (nodeWeight 19) (nodeWeight 81) (nodeWeight 27) (ownSize 19) (ownSize 19) (nodeCount19 I inputs) (nodeCount81 I inputs) (nodeCount27 I inputs) (own_count (nd19 I) (nodeWeight 19) (nodeCount19 I inputs)) (own_count (nd19 I) (nodeWeight 19) (nodeCount19 I inputs))

private theorem weights83 : ∀ p : Port, nodeWeight 83 p = nodeWeight 82 (swap p) := by decide +kernel
theorem nodeCount83 (I : Inputs) (inputs : CardinalInputs I) (p : Port) :
    Count ((nd83 I).sets p) (nodeWeight 83 p) := by
  rw [weights83]
  exact nodeCount82 I inputs (swap p)

end C7Rec
