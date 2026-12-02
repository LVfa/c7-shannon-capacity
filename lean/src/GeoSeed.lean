/-
Finite geometric foundations for the LVfa 700-coordinate certificate.
SPDX-License-Identifier: MIT
-/
import GeoSeedData

namespace C7Geo
set_option maxRecDepth 15000
set_option maxHeartbeats 2000000

/-- The base-seven digit at position k, least significant first. -/
def dAt : Nat → Nat → Nat
  | 0, x => x % 7
  | k+1, x => dAt k (x / 7)

theorem dAt_lt (k x : Nat) : dAt k x < 7 := by
  induction k generalizing x with
  | zero => exact Nat.mod_lt _ (by decide)
  | succ k ih => exact ih (x / 7)

def digit (x : Nat) (i : Fin 5) : Fin 7 := ⟨dAt i.val x, dAt_lt _ _⟩

/-- Equal or adjacent on the seven-cycle, including the wraparound edge. -/
def closeDigit (a b : Fin 7) : Bool :=
  a.val == b.val || (a.val + 1) % 7 == b.val || (b.val + 1) % 7 == a.val

theorem closeDigit_comm (a b : Fin 7) : closeDigit a b = closeDigit b a := by
  have h : ∀ a b : Fin 7, closeDigit a b = closeDigit b a := by decide +kernel
  exact h _ _

theorem farDigit_iff (a b : Fin 7) :
    closeDigit a b = false ↔ 2 ≤ (a.val + 7 - b.val) % 7 ∧ (a.val + 7 - b.val) % 7 ≤ 5 := by
  have h : ∀ a b : Fin 7, closeDigit a b = false ↔
      2 ≤ (a.val + 7 - b.val) % 7 ∧ (a.val + 7 - b.val) % 7 ≤ 5 := by decide +kernel
  exact h _ _

def nearAt (x y : Nat) (i : Fin 5) : Bool := closeDigit (digit x i) (digit y i)

def nearB (x y : Nat) : Bool :=
  nearAt x y 0 && (nearAt x y 1 && (nearAt x y 2 && (nearAt x y 3 && nearAt x y 4)))

def apartB (x y : Nat) : Bool := !nearB x y

theorem nearB_iff (x y : Nat) : nearB x y = true ↔ ∀ i, nearAt x y i = true := by
  simp only [nearB, Bool.and_eq_true]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4⟩ ⟨i, hi⟩
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hi' with rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4⟩

/-- Every separation has a physical coordinate with cyclic difference 2,3,4,5. -/
theorem apartB_iff (x y : Nat) : apartB x y = true ↔ ∃ i : Fin 5,
    2 ≤ ((digit x i).val + 7 - (digit y i).val) % 7 ∧
    ((digit x i).val + 7 - (digit y i).val) % 7 ≤ 5 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have hall : ∀ i, nearAt x y i = true := by
      intro i
      cases e : closeDigit (digit x i) (digit y i) with
      | true => exact e
      | false => exact False.elim (hn ⟨i, (farDigit_iff _ _).mp e⟩)
    have e := (nearB_iff x y).mpr hall
    simp [apartB, e] at h
  · rintro ⟨i, hi⟩
    have nope := (farDigit_iff _ _).mpr hi
    cases h : nearB x y with
    | false => simp [apartB, h]
    | true =>
      have yes := (nearB_iff x y).mp h i
      simp [nearAt, nope] at yes

theorem apartB_comm (x y : Nat) : apartB x y = apartB y x := by
  simp only [apartB, nearB, nearAt, closeDigit_comm (digit x _) (digit y _)]

theorem apartB_self (x : Nat) : apartB x x = false := by
  simp [apartB, nearB, nearAt, closeDigit]

/-- Raw indices are reconstructed from the pinned lists by physical proximity. -/
def touches (xs : List Nat) (x : Nat) : Bool := xs.any fun y => nearB x y

def fromSource : Label → List Nat
  | .B => sourceI.filter fun x => !(sourcePairs.any fun p => p.1 == x)
  | .N => sourceX.filter fun x => !(touches sourceH x || touches sourceV x)
  | .A => sourceX.filter (touches sourceV)
  | .D => sourceX.filter (touches sourceH)
  | .O => sourcePairs.map Prod.fst
  | .H => sourceH
  | .V => sourceV
  | .Z => (sourceX.filter fun x => !(touches sourceH x || touches sourceV x) &&
                    x != 4092 && x != 15643) ++ [6494, 15685]

theorem row_from_source (a : Label) : row a = fromSource a := by
  cases a <;> decide +kernel

def rowSize : Label → Nat
  | .B => 359 | .N | .Z => 322 | .A => 19 | .D => 26 | .O | .H | .V => 8

theorem row_length (a : Label) : (row a).length = rowSize a := by
  cases a <;> decide +kernel

theorem row_bounded (a : Label) {x : Nat} (hx : x ∈ row a) : x < 7^5 := by
  have raw (a : Label) : (row a).all (fun x => decide (x < 7^5)) = true := by
    cases a <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (raw a) _ hx)

/-- Encode a list of Booleans as a little-endian integer. -/
def pack {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (p x).toNat + 2 * pack p xs

theorem pack_testBit {α : Type} (p : α → Bool) (xs : List α) (j : Nat) :
    (pack p xs).testBit j = xs[j]?.any p := by
  induction xs generalizing j with
  | nil => simp [pack]
  | cons y ys ih =>
    cases j with
    | zero =>
      simp only [pack, Nat.testBit_zero, List.getElem?_cons_zero, Option.any_some]
      cases p y <;> simp [Bool.toNat] <;> omega
    | succ j =>
      rw [pack, Nat.testBit_succ]
      have div : ((p y).toNat + 2 * pack p ys) / 2 = pack p ys := by
        cases p y <;> simp [Bool.toNat] <;> omega
      rw [div, ih]
      rfl

/-- Column i, digit d: all row indices with i-th digit within cyclic distance one of d. -/
def colMask (a : Label) (i : Fin 5) (d : Fin 7) : Nat :=
  ((colTable a).getD i.val []).getD d.val 0

theorem colMask_correct (a : Label) (i : Fin 5) (d : Fin 7) :
   colMask a i d = pack (fun y => closeDigit d (digit y i)) (row a) := by
  have raw (a : Label) : ∀ (i : Fin 5) (d : Fin 7),
      colMask a i d = pack (fun y => closeDigit d (digit y i)) (row a) := by
    cases a <;> decide +kernel
  exact raw a i d

/-- Exact index set of words in row a confusable with x. -/
def hits (a : Label) (x : Nat) : Nat :=
  let col := fun i => colMask a i (digit x i)
  col 0 &&& (col 1 &&& (col 2 &&& (col 3 &&& col 4)))

theorem hits_testBit (a : Label) (x j : Nat) :
    (hits a x).testBit j = (row a)[j]?.any (fun y => nearB x y) := by
  simp only [hits, Nat.testBit_and, colMask_correct, pack_testBit]
  cases e : (row a)[j]? with
  | none => rfl
  | some y => rfl

theorem hits_ne_zero_iff (a : Label) (x : Nat) :
    hits a x ≠ 0 ↔ ∃ y ∈ row a, nearB x y = true := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero h
    rw [hits_testBit] at hj
    cases e : (row a)[j]? with
    | none => simp [e] at hj
    | some y =>
      exact ⟨y, List.mem_of_getElem? e, by simpa [e] using hj⟩
  · rintro ⟨y, hy, h⟩ hz
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hy
    have he : (row a)[j]? = some y := by rw [List.getElem?_eq_getElem hj, eq]
    have hx := hits_testBit a x j
    simp [hz, he, h] at hx

/-- The complete cross-separation graph of the eight physical rows. -/
def edges : Label → Label → Bool
  | .B, .O | .B, .H | .B, .V | .O, .B | .H, .B | .V, .B => true
  | .N, .A | .N, .D | .N, .O | .N, .H | .N, .V => true
  | .A, .N | .D, .N | .O, .N | .H, .N | .V, .N => true
  | .A, .D | .D, .A | .A, .H | .H, .A | .D, .V | .V, .D => true
  | .Z, .A | .A, .Z | .Z, .D | .D, .Z | .Z, .H | .H, .Z => true
  | _, _ => false

theorem self_hits (a : Label) (i : Fin (row a).length) : hits a (row a)[i.val] = 2^i.val := by
  have raw (a : Label) : ∀ i : Fin (row a).length, hits a (row a)[i.val] = 2^i.val := by
    cases a <;> decide +kernel
  exact raw a i

theorem apart_indices (a : Label) (i j : Fin (row a).length) (hij : i ≠ j) :
    apartB (row a)[i.val] (row a)[j.val] = true := by
  have hu := hits_testBit a (row a)[i.val] j.val
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hf : nearB (row a)[i.val] (row a)[j.val] = false := by
    simpa [self_hits a i, Nat.testBit_two_pow, hne,
           List.getElem?_eq_getElem j.isLt] using hu.symm
  simp [apartB, hf]

theorem independent (a : Label) : (row a).Pairwise (fun x y => apartB x y = true) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  exact apart_indices a ⟨i,hi⟩ ⟨j,hj⟩ (fun e => (Nat.ne_of_lt hij) (congrArg Fin.val e))

theorem row_nodup (a : Label) : (row a).Nodup := by
  apply (independent a).imp
  intro x y h eq
  subst y
  simp [apartB_self] at h

theorem edge_table_exact (a b : Label) :
    edges a b = (row a).all (fun x => hits b x == 0) := by
  cases a <;> cases b <;> decide +kernel

theorem cross (a b : Label) (hab : edges a b = true) {x y : Nat}
    (hx : x ∈ row a) (hy : y ∈ row b) : apartB x y = true := by
  rw [edge_table_exact] at hab
  have hz : hits b x = 0 := by simpa using List.all_eq_true.mp hab _ hx
  cases e : nearB x y with
  | false => simp [apartB, e]
  | true => exact False.elim (((hits_ne_zero_iff b x).mpr ⟨y,hy,e⟩) hz)

def cons7 (a : Fin 7) (tail : Nat) : Nat := 7 * tail + a.val

@[simp] theorem dAt_cons_zero (a : Fin 7) (t : Nat) : dAt 0 (cons7 a t) = a.val := by
  simp only [dAt, cons7]; omega

@[simp] theorem dAt_cons_succ (a : Fin 7) (t k : Nat) : dAt (k+1) (cons7 a t) = dAt k t := by
  have h : cons7 a t / 7 = t := by simp only [cons7]; omega
  simp [dAt, h]

def enc5 (a b c d e : Fin 7) : Nat := cons7 a (cons7 b (cons7 c (cons7 d (cons7 e 0))))

def reflect (a : Fin 7) : Fin 7 := ⟨(9 - a.val) % 7, Nat.mod_lt _ (by decide)⟩

theorem close_reflect (a b : Fin 7) : closeDigit (reflect a) (reflect b) = closeDigit a b := by
  have h : ∀ a b : Fin 7, closeDigit (reflect a) (reflect b) = closeDigit a b := by decide +kernel
  exact h a b

def imageT (x : Nat) : Nat :=
  enc5 (reflect (digit x 1)) (digit x 3) (digit x 0) (reflect (digit x 2)) (digit x 4)

def imageStar (x : Nat) : Nat :=
  enc5 (digit x 0) (reflect (digit x 2)) (digit x 4) (digit x 1) (reflect (digit x 3))

theorem digits_enc5 (a b c d e : Fin 7) : digit (enc5 a b c d e) 0 = a ∧
    digit (enc5 a b c d e) 1 = b ∧ digit (enc5 a b c d e) 2 = c ∧
    digit (enc5 a b c d e) 3 = d ∧ digit (enc5 a b c d e) 4 = e := by
  repeat' first | apply And.intro | apply Fin.ext
  all_goals simp [digit, enc5, show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl]

theorem imageT_apart (x y : Nat) : apartB (imageT x) (imageT y) = apartB x y := by
  obtain ⟨a,b,c,d,e⟩ := digits_enc5 (reflect (digit x 1)) (digit x 3) (digit x 0) (reflect (digit x 2)) (digit x 4)
  obtain ⟨f,g,h,i,j⟩ := digits_enc5 (reflect (digit y 1)) (digit y 3) (digit y 0) (reflect (digit y 2)) (digit y 4)
  simp only [apartB,nearB,nearAt,imageT,a,b,c,d,e,f,g,h,i,j,close_reflect]
  ac_rfl

theorem imageStar_apart (x y : Nat) : apartB (imageStar x) (imageStar y) = apartB x y := by
  obtain ⟨a,b,c,d,e⟩ := digits_enc5 (digit x 0) (reflect (digit x 2)) (digit x 4) (digit x 1) (reflect (digit x 3))
  obtain ⟨f,g,h,i,j⟩ := digits_enc5 (digit y 0) (reflect (digit y 2)) (digit y 4) (digit y 1) (reflect (digit y 3))
  simp only [apartB,nearB,nearAt,imageStar,a,b,c,d,e,f,g,h,i,j,close_reflect]
  ac_rfl

def sees (a : Label) (x : Nat) : Bool := hits a x != 0

theorem sees_iff (a : Label) (x : Nat) :
    sees a x = true ↔ ∃ y ∈ row a, nearB x y = true := by
  simpa [sees] using hits_ne_zero_iff a x

/-- Parity neighbourhood mask of a physical point. Bit 0 is N, bit 1 is A or D. -/
def mask (x : Nat) : Nat := (sees .N x).toNat + 2 * (sees .A x || sees .D x).toNat

theorem mask_lt_four (x : Nat) : mask x < 4 := by
  unfold mask
  cases sees .N x <;> cases sees .A x <;> cases sees .D x <;> decide

def hist (a : Label) (m : Nat) : Nat :=
  (match a with
   | .B => [0,320,39,0] | .N => [0,206,0,116] | .A => [0,4,0,15]
   | .D => [0,0,0,26] | .O | .H | .V => [0,2,6,0] | .Z => [0,206,2,114]).getD m 0

theorem hist_correct (a : Label) (m : Fin 4) :
    (row a).countP (fun x => mask (imageStar x) == m.val) = hist a m.val := by
  have raw (a : Label) : ∀ m : Fin 4,
      (row a).countP (fun x => mask (imageStar x) == m.val) = hist a m.val := by
    cases a <;> decide +kernel
  exact raw a m

end C7Geo
