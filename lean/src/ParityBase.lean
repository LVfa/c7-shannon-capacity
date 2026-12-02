/-
Ordinary Gao neutral parity on an ordered sequence of five-coordinate blocks.
Copyright (c) 2026 LVfa. SPDX-License-Identifier: MIT
-/
import Std

namespace C7Parity

set_option autoImplicit false

/-- The only labels in Gao's auxiliary family. -/
inductive Tag where | n | a | d deriving DecidableEq, Repr

def Tag.bit : Tag → Bool | .n => false | .a | .d => true
def Tag.rev : Tag → Tag | .n => .n | .a => .d | .d => .a

/-- Ordinary Gao's exact routing: NN,AA,AD,DA,DD to N; AN,ND to A; DN,NA to D. -/
def Tag.join : Tag → Tag → Tag
  | .n, r => r.rev
  | l, .n => l
  | _, _ => .n

@[simp] theorem Tag.rev_rev (t : Tag) : t.rev.rev = t := by cases t <;> rfl
@[simp] theorem Tag.bit_rev (t : Tag) : t.rev.bit = t.bit := by cases t <;> rfl
@[simp] theorem Tag.bit_join (s t : Tag) : (s.join t).bit = (s.bit ^^ t.bit) := by
  cases s <;> cases t <;> rfl

inductive Tree where | leaf | flip (t : Tree) | prod (l r : Tree) deriving Repr

def Tree.blocks : Tree → Nat
  | .leaf => 1
  | .flip t => t.blocks
  | .prod l r => l.blocks + r.blocks

/-- Physical realization on a list in *coordinate order*. The left operand always
occupies the prefix. The leaf predicate is the selected set of five-tuples. -/
def Tree.mem {α : Type} (base : Tag → α → Prop) : Tree → Tag → List α → Prop
  | .leaf, a, w => ∃ x, w = [x] ∧ base a x
  | .flip t, a, w => t.mem base a.rev w
  | .prod l r, a, w => ∃ s t u v, w = u ++ v ∧ s.join t = a ∧
      l.mem base s u ∧ r.mem base t v

/-- A possible sum of local parity bits modulo 2. Leverages no uniqueness
of the physical representatives or of a feasible choice of local bits. -/
def Possible {α : Type} (atBit : α → Bool → Prop) : List α → Bool → Prop
  | [], b => b = false
  | x::xs, b => ∃ h t, atBit x h ∧ Possible atBit xs t ∧ (h ^^ t) = b

def atLabelBit {α : Type} (base : Tag → α → Prop) (x : α) (b : Bool) : Prop :=
  ∃ t, base t x ∧ t.bit = b

theorem possible_append {α : Type} (p : α → Bool → Prop) (xs ys : List α) (b : Bool) :
    Possible p (xs ++ ys) b ↔ ∃ l r, Possible p xs l ∧ Possible p ys r ∧ (l ^^ r) = b := by
  induction xs generalizing b with
  | nil =>
    constructor
    · intro hy
      exact ⟨false,b,rfl,hy,by simp⟩
    · rintro ⟨l,r,(hl : l = false),hr,e⟩
      subst l
      simpa using (show Possible p ys (false ^^ r) from by simpa using hr) |> fun H => e ▸ H
  | cons x xs ih =>
    constructor
    · rintro ⟨h,t,hx,ht,e⟩
      obtain ⟨l,r,hl,hr,hxor⟩ := (ih t).1 ht
      refine ⟨h ^^ l,r,⟨h,l,hx,hl,rfl⟩,hr,?_⟩
      simpa [Bool.xor_assoc, hxor] using e
    · rintro ⟨l,r,⟨h,t,hx,ht,hxor⟩,hr,e⟩
      refine ⟨h,t ^^ r,hx,(ih _).2 ⟨t,r,ht,hr,rfl⟩,?_⟩
      rw [← Bool.xor_assoc, hxor, e]

/-- Exact equality, in both directions, of the concrete oriented ordinary rows
and the parity language for *every* tree shape on the very same blocks. -/
theorem ordinary_parity {α : Type} (base : Tag → α → Prop) (t : Tree)
    (w : List α) (b : Bool) :
    (∃ a, t.mem base a w ∧ a.bit = b) ↔
      w.length = t.blocks ∧ Possible (atLabelBit base) w b := by
  induction t generalizing w b with
  | leaf =>
    constructor
    · rintro ⟨a,⟨x,rfl,hx⟩,rfl⟩
      exact ⟨rfl,a.bit,false,⟨a,hx,rfl⟩,rfl,by simp⟩
    · rintro ⟨hl,h⟩
      cases w with
      | nil => contradiction
      | cons x xs =>
        cases xs with
        | nil =>
          obtain ⟨s,t,⟨a,ha,hs⟩,(ht : t = false),hxor⟩ := h
          subst t
          exact ⟨a,⟨x,rfl,ha⟩,by simpa [← hs] using hxor⟩
        | cons y ys =>
          change (x :: y :: ys).length = 1 at hl
          simp at hl
  | flip t ih =>
    constructor
    · rintro ⟨a,ha,e⟩
      exact (ih w b).1 ⟨a.rev,ha,by simpa using e⟩
    · intro h
      obtain ⟨a,ha,e⟩ := (ih w b).2 h
      exact ⟨a.rev,by simpa [Tree.mem] using ha,by simpa using e⟩
  | prod l r il ir =>
    constructor
    · rintro ⟨_,⟨s,t,u,v,rfl,rfl,hs,ht⟩,rfl⟩
      obtain ⟨hu,hp⟩ := (il u s.bit).1 ⟨s,hs,rfl⟩
      obtain ⟨hv,hq⟩ := (ir v t.bit).1 ⟨t,ht,rfl⟩
      exact ⟨by simp [Tree.blocks,hu,hv],
        (possible_append _ u v _).2 ⟨s.bit,t.bit,hp,hq,(s.bit_join t).symm⟩⟩
    · rintro ⟨hlen,hbit⟩
      let u := w.take l.blocks
      let v := w.drop l.blocks
      have eq : u ++ v = w := List.take_append_drop _ _
      have hlr : w.length = l.blocks + r.blocks := hlen
      have hu : u.length = l.blocks := by simp [u,hlr]
      have hv : v.length = r.blocks := by simp [v,hlr]
      rw [← eq] at hbit
      obtain ⟨a,b,ha,hb,e⟩ := (possible_append _ u v _).1 hbit
      obtain ⟨s,hs,rfl⟩ := (il u a).2 ⟨hu,ha⟩
      obtain ⟨t,ht,rfl⟩ := (ir v b).2 ⟨hv,hb⟩
      exact ⟨s.join t,⟨s,t,u,v,eq.symm,rfl,hs,ht⟩,by simpa using e⟩

theorem neutral_iff {α : Type} (base : Tag → α → Prop) (t : Tree) (w : List α) :
    t.mem base .n w ↔ w.length = t.blocks ∧ Possible (atLabelBit base) w false := by
  rw [← ordinary_parity]
  constructor
  · exact fun h => ⟨.n,h,rfl⟩
  · rintro ⟨a,h,e⟩
    cases a <;> first | exact h | contradiction

theorem odd_iff {α : Type} (base : Tag → α → Prop) (t : Tree) (w : List α) :
    t.mem base .a w ∨ t.mem base .d w ↔
      w.length = t.blocks ∧ Possible (atLabelBit base) w true := by
  rw [← ordinary_parity]
  constructor
  · rintro (h|h)
    · exact ⟨.a,h,rfl⟩
    · exact ⟨.d,h,rfl⟩
  · rintro ⟨a,h,e⟩
    cases a with
    | n => contradiction
    | a => exact Or.inl h
    | d => exact Or.inr h

/-- The four possible sets of parity bits. -/
inductive Mask where | empty | even | odd | both deriving BEq, DecidableEq, Repr

def Mask.has : Mask → Bool → Bool
  | .empty, _ => false
  | .both, _ => true
  | .even, b => !b
  | .odd, b => b

def Mask.ofBits : Bool → Bool → Mask
  | false,false => .empty | true,false => .even | false,true => .odd | true,true => .both

def Mask.val : Mask → Nat | .empty => 0 | .even => 1 | .odd => 2 | .both => 3

def Mask.mul (x y : Mask) : Mask :=
  .ofBits ((x.has false && y.has false) || (x.has true && y.has true))
          ((x.has false && y.has true) || (x.has true && y.has false))

def Mask.away (x : Mask) := !(x.has false)

theorem Mask.mul_has (x y : Mask) (b : Bool) : (x.mul y).has b = true ↔
    ∃ h t : Bool, x.has h = true ∧ y.has t = true ∧ (h ^^ t) = b := by
  cases x <;> cases y <;> cases b <;> decide

def whole {α : Type} (mask : α → Mask) : List α → Mask
  | [] => .even
  | x::xs => (mask x).mul (whole mask xs)

/-- Pointwise closed confusability in coordinate order; different lengths cannot be close. -/
def Aligned {α : Type} (near : α → α → Prop) : List α → List α → Prop
  | [], [] => True
  | x::xs, y::ys => near x y ∧ Aligned near xs ys
  | _, _ => False

theorem aligned_length {α : Type} {near : α → α → Prop} {xs ys : List α}
    (h : Aligned near xs ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys => exact congrArg Nat.succ (ih h.2)

theorem whole_has {α : Type} (base : Tag → α → Prop) (near : α → α → Prop)
    (mask : α → Mask)
    (single : ∀ x b, (mask x).has b = true ↔
        ∃ y, atLabelBit base y b ∧ near x y)
    (xs : List α) (b : Bool) :
    (whole mask xs).has b = true ↔
      ∃ ys, Possible (atLabelBit base) ys b ∧ Aligned near xs ys := by
  induction xs generalizing b with
  | nil =>
    constructor
    · intro h
      cases b <;> first | exact ⟨[],rfl,True.intro⟩ | contradiction
    · rintro ⟨ys,hp,hn⟩
      cases ys with
      | nil => change b = false at hp; subst b; rfl
      | cons => contradiction
  | cons x xs ih =>
    rw [whole,Mask.mul_has]
    constructor
    · rintro ⟨h,t,hh,ht,e⟩
      obtain ⟨y,hy,hn⟩ := (single x h).1 hh
      obtain ⟨ys,hp,hs⟩ := (ih t).1 ht
      exact ⟨y::ys,⟨h,t,hy,hp,e⟩,hn,hs⟩
    · rintro ⟨ys,hp,hn⟩
      cases ys with
      | nil => contradiction
      | cons y ys =>
        obtain ⟨h,t,hy,ht,e⟩ := hp
        exact ⟨h,t,(single x h).2 ⟨y,hy,hn.1⟩,(ih t).2 ⟨ys,ht,hn.2⟩,e⟩

theorem meets_neutral {α : Type} (base : Tag → α → Prop) (near : α → α → Prop)
    (mask : α → Mask)
    (single : ∀ x b, (mask x).has b = true ↔ ∃ y, atLabelBit base y b ∧ near x y)
    (t : Tree) (xs : List α) (hlen : xs.length = t.blocks) :
    (whole mask xs).has false = true ↔ ∃ ys, t.mem base .n ys ∧ Aligned near xs ys := by
  rw [whole_has base near mask single]
  constructor
  · rintro ⟨ys,hp,hn⟩
    exact ⟨ys,(neutral_iff base t ys).2 ⟨(aligned_length hn).symm.trans hlen,hp⟩,hn⟩
  · rintro ⟨ys,ht,hn⟩
    exact ⟨ys,((neutral_iff base t ys).1 ht).2,hn⟩

end C7Parity

#print axioms C7Parity.ordinary_parity
#print axioms C7Parity.meets_neutral
