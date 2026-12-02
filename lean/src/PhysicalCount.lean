import PhysicalAssembly
import OrdinaryPhysical
/-! Exact finite cardinalities on the physical word sets. All enumerations in
this file are mathematical witnesses. They need never be materialized. -/
namespace C7Rec
open C7

def Count {n : Nat} (P : Family n) (k : Nat) : Prop :=
  ∃ xs : List (Word n), xs.Nodup ∧ xs.length = k ∧ ∀ w, w ∈ xs ↔ P w

theorem Count.congr {P Q : Family n} {k : Nat} (h : Count P k)
    (e : ∀ x, P x ↔ Q x) : Count Q k := by
  obtain ⟨xs, nd, len, mem⟩ := h
  exact ⟨xs, nd, len, fun x => (mem x).trans (e x)⟩

theorem count_empty (n : Nat) : Count (fun _ : Word n => False) 0 :=
  ⟨[], by simp, rfl, by simp⟩

theorem count_union {P Q : Family n} {a b : Nat} (hp : Count P a) (hq : Count Q b)
    (dis : ∀ w, P w → Q w → False) : Count (fun w => P w ∨ Q w) (a+b) := by
  obtain ⟨xs, nx, lx, mx⟩ := hp
  obtain ⟨ys, ny, ly, my⟩ := hq
  refine ⟨xs ++ ys, List.pairwise_append.mpr ⟨nx, ny, ?_⟩, by simp [lx, ly], ?_⟩
  · intro x hx y hy e
    subst y
    exact dis x ((mx x).mp hx) ((my x).mp hy)
  · intro w
    simp [mx, my]

theorem left_append (x : Word n) (y : Word m) : left (Book.append x y) = x := by
  funext i
  simp [left, Book.append]

theorem right_append (x : Word n) (y : Word m) : right (Book.append x y) = y := by
  funext i
  simp [right, Book.append]

theorem append_parts (w : Word (n+m)) : Book.append (left w : Word n) (right w : Word m) = w :=
  split_ext (left_append _ _) (right_append _ _)

def rectPred (P : Family n) (Q : Family m) : Family (n+m) :=
  fun w => P (left w) ∧ Q (right w)

theorem count_product {P : Family n} {Q : Family m} {a b : Nat}
    (hp : Count P a) (hq : Count Q b) : Count (rectPred P Q) (a*b) := by
  obtain ⟨xs, nx, lx, mx⟩ := hp
  obtain ⟨ys, ny, ly, my⟩ := hq
  let f := fun x : Word n => ys.map (Book.append x)
  refine ⟨xs.flatMap f, List.pairwise_flatMap.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x _
    apply List.pairwise_map.mpr
    exact ny.imp fun {y z} ne e => ne (by simpa only [right_append] using congrArg (right (l:=n) (r:=m)) e)
  · apply nx.imp
    intro x y ne w hw z hz eq
    obtain ⟨u, _, hu⟩ := List.mem_map.mp hw
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hz
    rw [← hu, ← hv] at eq
    exact ne (by simpa only [left_append] using congrArg (left (l:=n) (r:=m)) eq)
  · have len (xs' : List (Word n)) : (xs'.flatMap f).length = xs'.length * ys.length := by
      induction xs' with
      | nil => simp
      | cons u us ih => simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, f] at *; rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [len, lx, ly]
  · intro w
    constructor
    · intro mem
      obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp mem
      obtain ⟨y, hy, eq⟩ := List.mem_map.mp hm
      subst w
      simpa only [rectPred, left_append, right_append] using And.intro ((mx x).mp hx) ((my y).mp hy)
    · rintro ⟨hw, hz⟩
      exact List.mem_flatMap.mpr ⟨left w, (mx _).mpr hw,
        List.mem_map.mpr ⟨right w, (my _).mpr hz, append_parts w⟩⟩

theorem apart_disjoint {P Q : Family n} (h : Apart P Q) (w : Word n) (x : P w) (y : Q w) : False :=
  separated_irrefl w (h w w x y)

theorem count_many {ι : Type} (xs : List ι) (P : ι → Family n) (k : ι → Nat)
    (counts : ∀ i ∈ xs, Count (P i) (k i))
    (apart : xs.Pairwise (fun i j => Apart (P i) (P j))) :
    Count (fun w => ∃ i ∈ xs, P i w) ((xs.map k).sum) := by
  induction xs with
  | nil => exact (count_empty n).congr (by simp)
  | cons i xs ih =>
    obtain ⟨across, other⟩ := List.pairwise_cons.mp apart
    have a := counts i List.mem_cons_self
    have b := ih (fun j hj => counts j (List.mem_cons_of_mem i hj)) other
    have c := count_union a b (fun w h ⟨j, hj, h'⟩ => apart_disjoint (across j hj) w h h')
    exact c.congr (by intro w; simp)

theorem indexed_apart {ι : Type} (xs : List ι) (P : ι → Family n) (nd : xs.Nodup)
    (across : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → Apart (P i) (P j)) :
    xs.Pairwise (fun i j => Apart (P i) (P j)) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨h₁, h₂⟩ := List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    constructor
    · intro j hj
      exact across i List.mem_cons_self j (List.mem_cons_of_mem i hj) (fun e => h₁ (e ▸ hj))
    · exact ih h₂ (fun a ha b hb => across a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

def leftWeight (lc sc : Port → Nat) (hc vc : Bool → Nat) : Place → Nat
  | .input p => lc p
  | .source p => sc p
  | .hside f => hc f
  | .vside f => vc f

def buildWeight (lc sc rc : Port → Nat) (hc vc : Bool → Nat) (p : Port) : Nat :=
  ((terms p).map (fun t => leftWeight lc sc hc vc t.1 * rc t.2)).sum

theorem build_card {L S : Gadget n} {R : Gadget m} {h v : Side n}
    (gl : Good L) (gs : Good S) (gr : Good R) (sh : Shared L S)
    (lc sc rc : Port → Nat) (hc vc : Bool → Nat)
    (hl : ∀ p, Count (L p) (lc p)) (hs : ∀ p, Count (S p) (sc p))
    (hr : ∀ p, Count (R p) (rc p)) (hh : ∀ f, Count (part h (L 1) f) (hc f))
    (hv : ∀ f, Count (part v (L 1) f) (vc f)) (p : Port) :
    Count (build L S R h v p) (buildWeight lc sc rc hc vc p) := by
  unfold build buildWeight
  apply count_many
  · rintro ⟨pos,q⟩ _
    apply count_product _ (hr q)
    cases pos with
    | input a => exact hl a
    | source a => exact hs a
    | hside f => exact hh f
    | vside f => exact hv f
  · apply indexed_apart
    · exact (show ∀ p : Port, (terms p).Nodup by decide +kernel) p
    · intro i hi j hj ne
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp (all_within p) i hi) j hj) with e | e
      · exact False.elim (ne (of_decide_eq_true e))
      · exact term_sound gl gs gr sh h v i j e

theorem own_count (L : Valid n) (f : Port → Nat) (h : ∀ p, Count (L.sets p) (f p))
    (b : Bool) : Count (part (own L) (L.sets 1) b) (if b then f 2 + f 3 else f 1) := by
  cases b with
  | false => exact (h 1).congr (fun w => (own_near L w).symm)
  | true =>
    exact (count_union (h 2) (h 3) (apart_disjoint (L.good.across 2 3 (by decide)))).congr
      (fun w => (own_far L w).symm)

def triWeight (lc mc nc : Port → Nat) (p : Port) : Nat :=
  ((triTerms p).map (fun t => lc (digitPort t 0) * (mc (digitPort t 1) * nc (digitPort t 2)))).sum

theorem tri_card (L : Valid l) (M : Valid m) (N : Valid n) (lc mc nc : Port → Nat)
    (hl : ∀ p, Count (L.sets p) (lc p)) (hm : ∀ p, Count (M.sets p) (mc p))
    (hn : ∀ p, Count (N.sets p) (nc p)) (p : Port) :
    Count (triSets L M N p) (triWeight lc mc nc p) := by
  apply count_many
  · intro t _
    exact count_product (hl _) (count_product (hm _) (hn _))
  · apply indexed_apart
    · exact (show ∀ p : Port, (triTerms p).Nodup by decide +kernel) p
    · intro i hi j hj ne
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp (tri_within p) i hi) j hj) with e | e
      · exact False.elim (ne (of_decide_eq_true e))
      · exact triApart L M N i j e

theorem binary_count (L S : Valid n) (R : Valid m) (h v : Side n) (sh : Shared L.sets S.sets)
    (lc sc rc : Port → Nat) (hc vc : Bool → Nat)
    (hl : ∀ p, Count (L.sets p) (lc p)) (hs : ∀ p, Count (S.sets p) (sc p))
    (hr : ∀ p, Count (R.sets p) (rc p)) (hh : ∀ f, Count (part h (L.sets 1) f) (hc f))
    (hv : ∀ f, Count (part v (L.sets 1) f) (vc f)) (p : Port) :
    Count ((mkBinary L S R h v sh).sets p) (buildWeight lc sc rc hc vc p) :=
  build_card L.good S.good R.good sh lc sc rc hc vc hl hs hr hh hv p

#print axioms build_card
#print axioms tri_card
end C7Rec
