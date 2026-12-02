import Certificate
import Lean.Util.CollectAxioms

/- The verifier also fails automatically if the transitive dependencies use
a computation oracle, an unfinished proof, or any additional axiom. -/
open Lean in
run_cmd do
  let standard := #[`propext, `Classical.choice, `Quot.sound]
  for decl in #[``C7.publishedCode700, ``C7.actualEncoder, ``C7.publishedIndependentSet,
       ``C7.publishedLowerBound, ``C7.sevenCycleSupremum, ``C7.publishedBeatsEdits,
       ``C7.publishedBeatsEditsTable, ``C7.scaledRoot_floor, ``C7Ten.exact_update] do
    let axs ← Lean.collectAxioms decl
    unless axs.all standard.contains do
      throwError "unexpected axiom in {decl}: {axs}"
  for decl in #[``C7.floor30Bracket, ``C7.edits18Bracket, ``C7.sameLengthOrdering,
       ``C7.decimalGap, ``C7.exceedsTablePower] do
    unless (← Lean.collectAxioms decl).isEmpty do
      throwError "arithmetic declaration {decl} used an axiom"

#check C7.actualEncoder
#check C7.publishedIndependentSet
#check C7.sevenCycleSupremum
#check C7.rootRate_30_places
#check C7.scaledRoot_floor
#check C7.publishedBeatsEdits
#check C7.publishedBeatsEditsTable
#print axioms C7.publishedCode700
#print axioms C7.sevenCycleSupremum
#print axioms C7.rootRate_beats_edits
#print axioms C7.floor30Bracket
#print axioms C7.edits18Bracket
#print axioms C7.sameLengthOrdering
