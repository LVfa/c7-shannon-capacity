# Checked theorem statements

Published source revision `49bbfc1cb79f2ab570b1b6644fefd1facd610851`; Lean 4.32.2; mathlib `905b95818eb32af7874a58b427f50c1711a5e96c`.

```lean
C7.publishedCode700 : C7.CodeAt 700 C7.M

C7.actualEncoder :
    ∃ e : Fin C7.M → (Fin 700 → Fin 7), Function.Injective e ∧
      ∀ i j, i ≠ j → ∃ c, C7.Far (e i c) (e j c)

C7.publishedIndependentSet :
    ∃ s : Finset (C7.Word 700), (C7.strongPower 700).IsNIndepSet C7.M s

C7.sevenCycleSupremum :
    (3258840740007218172580904627979 : ℝ) / 10 ^ 30 <
      ⨆ d : ℕ, (((C7.graphStrongPower (SimpleGraph.cycleGraph 7) (d + 1)).indepNum : ℕ) : ℝ) ^
        (((d + 1 : ℕ) : ℝ)⁻¹)

C7.floor30Bracket :
    C7.floor30Numerator ^ 700 < C7.M * (10 ^ 30) ^ 700 ∧
      C7.M * (10 ^ 30) ^ 700 < (C7.floor30Numerator + 1) ^ 700

C7.scaledRoot_floor :
    ⌊C7.rootRate 700 C7.M * (10 : ℝ) ^ 30⌋₊ = C7.floor30Numerator

C7.rootRate_beats_edits : C7.rootRate 700 C7.editsM < C7.rootRate 700 C7.M
```

`C7.CodeAt` is existential. The proof uses classical choice to select finite enumerations already proved to have exactly the indicated cardinalities. It certifies the code, and does not implement efficient random access to its astronomical set of individual words. The source encoding and the original data remain available.

`C7.Far` on representatives 0 to 6 requires their ordinary absolute difference to be between 2 and 5 inclusive. This is exactly cyclic distance at least 2. Thus 0 and 6 are adjacent, while 0 and 5 are distinguishable.

`evidence/lean-full.log` contains the actual output of `#check` and `#print axioms`. `src/FinalAudit.lean` programmatically enforces the transitive axiom lists. `C7.floor30Bracket`, `C7.edits18Bracket`, `C7.sameLengthOrdering`, `C7.decimalGap`, and `C7.exceedsTablePower` all have empty axiom lists. The real and physical existence theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
