import Arithmetic
import TokenCount
import ConcreteEdges
import DAGMassBridge

/-!
Assemble the physically realized token sets indexed by the released parent
and tail IDs. The port test is applied to a single common physical width.
The only inputs to the main theorem are admissible physical seed/side sets
and their cardinality certificates. Each of the 87 token counts and all
required separating edges are derived by the imported circuit proofs.
-/
namespace C7Rec
open C7
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem encoder_exists (p : Packed) (k : Nat) (hc : Count p.points k) :
    ∃ e : Fin k → Word p.width,
      (∀ i, p.points (e i)) ∧ ∀ i j, i ≠ j → Separated (e i) (e j) := by
  obtain ⟨xs, nd, len, mem⟩ := hc
  subst k
  refine ⟨xs.get, fun i => (mem _).1 (xs.get_mem i), ?_⟩
  intro i j hij
  apply p.indep _ _ ((mem _).1 (xs.get_mem i)) ((mem _).1 (xs.get_mem j))
  intro eq
  apply hij
  exact Fin.ext ((List.getElem_inj (h₀ := i.isLt) (h₁ := j.isLt) nd).mp eq)

private noncomputable def fromPacked (p : Packed) (k : Nat) (hc : Count p.points k) :
    Book p.width where
  size := k
  get := (encoder_exists p k hc).choose
  internal := (encoder_exists p k hc).choose_spec.2

private theorem inPacked (p : Packed) (k : Nat) (hc : Count p.points k)
    (i : Fin k) : p.points ((fromPacked p k hc).get i) :=
  (encoder_exists p k hc).choose_spec.1 i

private def relocate {n w : Nat} (eq : n = w) (b : Book n) : Book w := eq ▸ b

private theorem relocate_size {n w : Nat} (eq : n = w) (b : Book n) :
    (relocate eq b).size = b.size := by cases eq; rfl

private theorem aligned_cross {p q : Packed} {k l w : Nat}
    (pc : Count p.points k) (qc : Count q.points l)
    (pw : p.width = w) (qw : q.width = w) (sep : p.Cross q) :
    (relocate pw (fromPacked p k pc)).Apart (relocate qw (fromPacked q l qc)) := by
  rcases p with ⟨a, P, ip⟩
  rcases q with ⟨b, Q, iq⟩
  cases pw
  cases qw
  obtain ⟨eq, hpq⟩ := sep
  intro i j
  exact hpq _ _ (inPacked _ _ pc i) (inPacked _ _ qc j)

/-- An unlisted or misaligned port is assigned an empty code. The proof of
rectangle_slots rules out both branches for every certified row and slot. -/
private noncomputable def alignedBook (I : Inputs) (h : CardinalInputs I)
    (w id : Nat) : Book w :=
  if hi : id < 87 then
    let t : Fin 87 := ⟨id, hi⟩
    if hw : (token I t).width = w then
      relocate hw (fromPacked (token I t) (C7DAG.tokenWeight id) (token_counts I h t))
    else Book.empty w
  else Book.empty w

private theorem alignedBook_size (I : Inputs) (h : CardinalInputs I) (w id : Nat)
    (hi : id < 87) (hw : C7DAG.tokenWidth id = w) :
    (alignedBook I h w id).size = C7DAG.tokenWeight id := by
  let t : Fin 87 := ⟨id, hi⟩
  have eq : (token I t).width = w := (token_width I t).trans hw
  dsimp only [t] at eq
  simp only [alignedBook, dif_pos hi, dif_pos eq, relocate_size, fromPacked]

private theorem alignedBook_apart (I : Inputs) (h : CardinalInputs I) {w i j : Nat}
    (hi : i < 87) (hj : j < 87) (wi : C7DAG.tokenWidth i = w) (wj : C7DAG.tokenWidth j = w)
    (edge : C7DAG.apart i j = true) : (alignedBook I h w i).Apart (alignedBook I h w j) := by
  let s : Fin 87 := ⟨i, hi⟩
  let t : Fin 87 := ⟨j, hj⟩
  have ei : (token I s).width = w := (token_width I s).trans wi
  have ej : (token I t).width = w := (token_width I t).trans wj
  dsimp only [s] at ei
  dsimp only [t] at ej
  simp only [alignedBook, dif_pos hi, dif_pos hj, dif_pos ei, dif_pos ej]
  exact aligned_cross (token_counts I h s) (token_counts I h t) ei ej (all_token_edges I s t edge)

private noncomputable def actualColumn (I : Inputs) (h : CardinalInputs I) (c : Nat) :
    Column (Nat × Nat) where
  width := C7DAG.widths.getD c 0
  book r := alignedBook I h (C7DAG.widths.getD c 0) (C7DAG.wordPort r.1 r.2 c)

private theorem width_map {R : Type} (f : Nat → Column R) (cs : List Nat) :
    Column.widthSum (cs.map f) = (cs.map (fun c => (f c).width)).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact congrArg ((f c).width + ·) ih

private theorem volume_map {R : Type} (f : Nat → Column R) (cs : List Nat) (r : R) :
    Column.volume (cs.map f) r = (cs.map (fun c => ((f c).book r).size)).prod := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact congrArg (((f c).book r).size * ·) ih

private theorem mass_map {R : Type} (f : R → Nat) (rs : List R) :
    Assembly.mass f rs = (rs.map f).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact congrArg (f r + ·) ih

private theorem slotData {r : Nat × Nat} (hr : r ∈ C7DAG.publicRows) {c : Nat} (hc : c < 10) :
    C7DAG.wordPort r.1 r.2 c < 87 ∧
    C7DAG.tokenWidth (C7DAG.wordPort r.1 r.2 c) = C7DAG.widths.getD c 0 := by
  obtain ⟨hi, hs⟩ := C7DAG.mem_publicRows.mp hr
  exact C7DAG.rectangle_slots hi hs hc

private theorem row_volume (I : Inputs) (h : CardinalInputs I) (r : Nat × Nat)
    (hr : r ∈ C7DAG.publicRows) :
    Column.volume ((List.range 10).map (actualColumn I h)) r = C7DAG.rectangleWeight r := by
  rw [volume_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro c hc
  have hv := slotData hr (List.mem_range.mp hc)
  exact alignedBook_size I h _ _ hv.1 hv.2

/-- All actual word rectangles form a physical code of the published size.
One separator in the same coordinate group is used for each different pair. -/
theorem certificateCodeFromInputs (I : Inputs) (h : CardinalInputs I) : CodeAt 700 M := by
  let cs := (List.range 10).map (actualColumn I h)
  have allSep : C7DAG.publicRows.Pairwise
      (fun r s => ∃ c ∈ cs, (c.book r).Apart (c.book s)) := by
    refine C7DAG.publicRows_nodup.imp_of_mem ?_
    intro r s hr hs hne
    obtain ⟨hi, ht⟩ := C7DAG.mem_publicRows.mp hr
    obtain ⟨hj, hu⟩ := C7DAG.mem_publicRows.mp hs
    have diff : r.1 ≠ s.1 ∨ r.2 ≠ s.2 := by
      by_cases hfst : r.1 = s.1
      · exact Or.inr (fun snd => hne (Prod.ext hfst snd))
      · exact Or.inl hfst
    obtain ⟨c, hc, he⟩ := C7DAG.rectanglesSeparated hi hj ht hu diff
    refine ⟨actualColumn I h c, List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩, ?_⟩
    have a := slotData hr hc
    have b := slotData hs hc
    exact alignedBook_apart I h a.1 b.1 a.2 b.2 he
  have code := Assembly.rectanglesToCode cs C7DAG.publicRows allSep
  have dim : Column.widthSum cs = 700 := (width_map _ _).trans C7DAG.total_width
  have size : Assembly.mass (Column.volume cs) C7DAG.publicRows = M := by
    rw [mass_map]
    have eq := List.map_congr_left (row_volume I h)
    rw [eq]
    exact C7DAG.publicRows_mass
  rwa [dim, size] at code

end C7Rec

#print axioms C7Rec.certificateCodeFromInputs
