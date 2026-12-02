/-
Mask-count semantics of all physical flat side codebooks. Products are over
an ordered list of actual five-coordinate factors. SPDX-License-Identifier: MIT
-/
import SideCore
import GeoSeed
import ParityBase

namespace C7Parity
open C7Sides

set_option autoImplicit false
set_option maxHeartbeats 3000000

def baseNat (t : Tag) (x : Nat) : Prop :=
  x ∈ C7Geo.row (match t with | .n => .N | .a => .A | .d => .D)

def nearNat (x y : Nat) : Prop := C7Geo.nearB x y = true

def maskNat (x : Nat) : Mask :=
  Mask.ofBits (C7Geo.sees .N x) (C7Geo.sees .A x || C7Geo.sees .D x)

theorem maskNat_val (x : Nat) : (maskNat x).val = C7Geo.mask x := by
  unfold maskNat C7Geo.mask
  cases C7Geo.sees .N x <;> cases C7Geo.sees .A x <;> cases C7Geo.sees .D x <;> rfl

theorem maskNat_single (x : Nat) (b : Bool) : (maskNat x).has b = true ↔
    ∃ y, atLabelBit baseNat y b ∧ nearNat x y := by
  have e : (maskNat x).has false = C7Geo.sees .N x := by
    unfold maskNat; cases C7Geo.sees .N x <;> cases (C7Geo.sees .A x || C7Geo.sees .D x) <;> rfl
  have o : (maskNat x).has true = (C7Geo.sees .A x || C7Geo.sees .D x) := by
    unfold maskNat; cases C7Geo.sees .N x <;> cases (C7Geo.sees .A x || C7Geo.sees .D x) <;> rfl
  cases b with
  | false =>
    rw [e,C7Geo.sees_iff]
    constructor
    · rintro ⟨y,hy,hn⟩; exact ⟨y,⟨.n,hy,rfl⟩,hn⟩
    · rintro ⟨y,⟨t,hy,ht⟩,hn⟩
      cases t <;> first | exact ⟨y,hy,hn⟩ | contradiction
  | true =>
    rw [o,Bool.or_eq_true_iff,C7Geo.sees_iff,C7Geo.sees_iff]
    constructor
    · rintro (⟨y,hy,hn⟩|⟨y,hy,hn⟩)
      · exact ⟨y,⟨.a,hy,rfl⟩,hn⟩
      · exact ⟨y,⟨.d,hy,rfl⟩,hn⟩
    · rintro ⟨y,⟨t,hy,ht⟩,hn⟩
      cases t with
      | n => contradiction
      | a => exact Or.inl ⟨y,hy,hn⟩
      | d => exact Or.inr ⟨y,hy,hn⟩

theorem mask_hits_neutral (t : Tree) {xs : List Nat} (h : xs.length = t.blocks) :
    (whole maskNat xs).has false = true ↔
    ∃ ys, t.mem baseNat .n ys ∧ Aligned nearNat xs ys :=
  meets_neutral _ _ _ maskNat_single _ _ h

/-- Both possible neutral patterns for an explicit length-ten physical word.
This statement applies after the 272 exchanges, to its actual physical coordinates. -/
theorem ten_mask (x y : Nat) :
    ((C7Geo.mask x &&& C7Geo.mask y) != 0) =
      (whole maskNat [x,y]).has false := by
  rw [← maskNat_val, ← maskNat_val]
  change ((Mask.val _ &&& Mask.val _) != 0) = ((maskNat x).mul ((maskNat y).mul .even)).has false
  cases maskNat x <;> cases maskNat y <;> rfl

def zeroH : Hist := ⟨0,0,0,0⟩
def oneH : Mask → Hist
  | .empty => ⟨1,0,0,0⟩ | .even => ⟨0,1,0,0⟩ | .odd => ⟨0,0,1,0⟩ | .both => ⟨0,0,0,1⟩

def tally {α : Type} (f : α → Mask) : List α → Hist
  | [] => zeroH
  | x :: xs => (oneH (f x)).add (tally f xs)

theorem add_assocH (x y z : Hist) : (x.add y).add z = x.add (y.add z) := by
  cases x; cases y; cases z; simp [Hist.add,Nat.add_assoc]

@[simp] theorem zero_addH (x : Hist) : zeroH.add x = x := by cases x; simp [zeroH,Hist.add]
@[simp] theorem add_zeroH (x : Hist) : x.add zeroH = x := by cases x; simp [zeroH,Hist.add]
@[simp] theorem mul_zeroH (x : Hist) : x.mul zeroH = zeroH := by cases x; simp [zeroH,Hist.mul,Hist.total]
@[simp] theorem zero_mulH (x : Hist) : zeroH.mul x = zeroH := by cases x; simp [zeroH,Hist.mul]

theorem mul_addH (x y z : Hist) : x.mul (y.add z) = (x.mul y).add (x.mul z) := by
  cases x; cases y; cases z
  simp only [Hist.add,Hist.mul,Hist.total,Nat.mul_add,Nat.add_mul]
  congr 1 <;> ac_rfl

theorem add_mulH (x y z : Hist) : (x.add y).mul z = (x.mul z).add (y.mul z) := by
  cases x; cases y; cases z
  simp only [Hist.add,Hist.mul,Hist.total,Nat.mul_add,Nat.add_mul]
  congr 1 <;> ac_rfl

theorem single_mul (x y : Mask) : oneH (x.mul y) = (oneH x).mul (oneH y) := by
  cases x <;> cases y <;> rfl

theorem tally_map {α β : Type} (f : β → Mask) (g : α → β) (xs : List α) :
    tally f (xs.map g) = tally (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [tally,ih]

theorem tally_append {α : Type} (f : α → Mask) (xs ys : List α) :
    tally f (xs ++ ys) = (tally f xs).add (tally f ys) := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih => simp [tally,ih,add_assocH]

theorem tally_times {α : Type} (m : Mask) (f : α → Mask) (xs : List α) :
    tally (fun x => m.mul (f x)) xs = (oneH m).mul (tally f xs) := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih => simp [tally,ih,single_mul,mul_addH]

theorem tally_rect {α : Type} (f : α → Mask) (as : List α) (bs : List (List α)) :
    tally (whole f) (as.flatMap (fun a => bs.map (a :: ·))) =
      (tally f as).mul (tally (whole f) bs) := by
  induction as with
  | nil => simp [tally]
  | cons x xs ih =>
    simp only [List.flatMap_cons,tally,tally_append,tally_map,whole,tally_times,ih,add_mulH]

theorem tally_total {α : Type} (f : α → Mask) (as : List α) : (tally f as).total = as.length := by
  induction as with
  | nil => rfl
  | cons x xs ih =>
    have add (h t : Hist) : (h.add t).total = h.total + t.total := by
      cases h; cases t; simp [Hist.total,Hist.add]; omega
    simp only [tally,add,ih,List.length_cons]
    cases f x <;> simp [oneH,Hist.total,Nat.add_comm]

theorem tally_avoid {α : Type} (f : α → Mask) (as : List α) :
    (tally f as).avoid = (as.filter (fun x => (f x).away)).length := by
  induction as with
  | nil => rfl
  | cons x xs ih =>
    have add (h t : Hist) : (h.add t).avoid = h.avoid + t.avoid := by
      cases h; cases t; simp [Hist.avoid,Hist.add]; omega
    simp only [tally,add,ih,List.filter_cons]
    cases f x <;> simp [oneH,Mask.away,Mask.has,Hist.avoid,Nat.add_comm]

def labelOf (a : Letter) : C7Geo.Label :=
  match a.val with
  | 0 => .B | 1 => .N | 2 => .A | 3 => .D | 4 => .O | 5 => .H | 6 => .V | _ => .Z

def atoms (a : Letter) : List Nat := (C7Geo.row (labelOf a)).map C7Geo.imageStar

/-- A histogram records the multiplicities of actual leaf masks. The equality
below is zipped directly to the finite, physical GeoSeed histogram theorem. -/
theorem tally_fields {α : Type} (f : α → Mask) (xs : List α) :
    tally f xs = ⟨xs.countP (fun a => (f a).val == 0),xs.countP (fun a => (f a).val == 1),
      xs.countP (fun a => (f a).val == 2),xs.countP (fun a => (f a).val == 3)⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [tally,ih,List.countP_cons]
    cases f x <;> simp [Mask.val,oneH,Hist.add,Nat.add_comm]

theorem atoms_tally (a : Letter) : tally maskNat (atoms a) = starProfile a := by
  rw [atoms,tally_map,tally_fields]
  simp only [maskNat_val]
  have h (i : Fin 4) := C7Geo.hist_correct (labelOf a) i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  change (C7Geo.row (labelOf a)).countP (fun x => C7Geo.mask (C7Geo.imageStar x) == 0) = _ at h0
  change (C7Geo.row (labelOf a)).countP (fun x => C7Geo.mask (C7Geo.imageStar x) == 1) = _ at h1
  change (C7Geo.row (labelOf a)).countP (fun x => C7Geo.mask (C7Geo.imageStar x) == 2) = _ at h2
  change (C7Geo.row (labelOf a)).countP (fun x => C7Geo.mask (C7Geo.imageStar x) == 3) = _ at h3
  rw [h0,h1,h2,h3]
  have tab : ∀ a : Letter,
      Hist.mk (C7Geo.hist (labelOf a) 0) (C7Geo.hist (labelOf a) 1)
        (C7Geo.hist (labelOf a) 2) (C7Geo.hist (labelOf a) 3) = starProfile a := by decide +kernel
  exact tab a

def points : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, w => (atoms (headLetter w)).flatMap fun x => (points k (w/8)).map (x :: ·)

theorem points_tally (k w : Nat) : tally (whole maskNat) (points k w) = wordHist k w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => simp only [points,wordHist,tally_rect,atoms_tally,ih]

def entries : Book → List Nat
  | .leaf ws => ws
  | .merge l r => entries l ++ entries r

theorem entries_length (b : Book) : (entries b).length = b.size := by
  induction b <;> simp [entries, Book.size, *]

theorem entries_at (b : Book) (i : Nat) (hi : i < b.size) :
    (entries b)[i]?.getD 0 = b.wordAt i := by
  induction b generalizing i with
  | leaf => rfl
  | merge l r il ir =>
    by_cases hl : i < l.size
    · rw [entries, List.getElem?_append_left (by rwa [entries_length]),il i hl]
      simp [Book.wordAt,hl]
    · rw [entries, List.getElem?_append_right (by rw [entries_length]; omega), entries_length]
      rw [ir (i-l.size) (by change i < l.size + r.size at hi; omega)]
      simp [Book.wordAt,hl]

def allPoints (k : Nat) (b : Book) := (entries b).flatMap (points k)

theorem tally_all (k : Nat) (b : Book) : tally (whole maskNat) (allPoints k b) = b.count k := by
  have hl (ws : List Nat) : tally (whole maskNat) (ws.flatMap (points k)) = countList k ws := by
    induction ws with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons,tally_append,points_tally,ih,countList]
  induction b with
  | leaf ws => exact hl ws
  | merge l r il ir =>
    simp only [allPoints,entries,List.flatMap_append,tally_append,Book.count]
    change (tally (whole maskNat) (allPoints k l)).add (tally (whole maskNat) (allPoints k r)) = _
    rw [il,ir]

theorem all_count (k : Nat) (b : Book) :
    (allPoints k b).length = (b.count k).total ∧
    ((allPoints k b).filter (fun xs => (whole maskNat xs).away)).length = (b.count k).avoid := by
  rw [← tally_all]
  exact ⟨(tally_total _ _).symm,(tally_avoid _ _).symm⟩

end C7Parity
#print axioms C7Parity.mask_hits_neutral
#print axioms C7Parity.all_count
