/- Heterogeneous binary substitution on physical words for LVfa's C7 certificate.
   SPDX-License-Identifier: MIT -/
import CapacityCore

namespace C7Rec
open C7
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev Port := Fin 7
abbrev Family (n : Nat) := Word n → Prop
abbrev Gadget (n : Nat) := Port → Family n

def Indep {n : Nat} (P : Family n) : Prop :=
  ∀ x y, P x → P y → x ≠ y → Separated x y

def Apart {n : Nat} (P Q : Family n) : Prop :=
  ∀ x y, P x → Q y → Separated x y

theorem apart_symm {n : Nat} {P Q : Family n} (h : Apart P Q) : Apart Q P :=
  fun x y hx hy => separated_symm (h y x hy hx)

/-- B,N,A,D,O,H,V, in the order of the released certificate. -/
def rel (a b : Port) : Bool :=
  ([112,124,42,70,3,7,11] : List Nat)[a.val]!.testBit b.val

def protectedPort (a : Port) : Bool := a == 0 || decide (4 ≤ a.val)

structure Good {n : Nat} (g : Gadget n) : Prop where
  inside : ∀ a, Indep (g a)
  across : ∀ a b, rel a b = true → Apart (g a) (g b)

def Shared {n : Nat} (g h : Gadget n) : Prop :=
  ∀ p, protectedPort p = true → g p = h p

theorem shared_refl {n : Nat} (g : Gadget n) : Shared g g := fun _ _ => rfl

theorem protected_cross {n : Nat} {g h : Gadget n} (hg : Good g) (hh : Good h)
    (shared : Shared g h) (p q : Port) (edge : rel p q = true)
    (prot : (protectedPort p || protectedPort q) = true) : Apart (g p) (h q) := by
  rcases Bool.or_eq_true_iff.mp prot with l | r
  · rw [shared p l]
    exact hh.across p q edge
  · rw [← shared q r]
    exact hg.across p q edge

structure Side (n : Nat) where
  points : Family n
  indep : Indep points

def avoids {n : Nat} (neutral : Family n) (x : Word n) : Prop :=
  ∀ y, neutral y → Separated x y

def farPart {n : Nat} (s : Side n) (neutral : Family n) (x : Word n) : Prop :=
  s.points x ∧ avoids neutral x

def nearPart {n : Nat} (s : Side n) (neutral : Family n) (x : Word n) : Prop :=
  s.points x ∧ ¬ avoids neutral x

def part {n : Nat} (s : Side n) (neutral : Family n) (far : Bool) : Family n :=
  if far then farPart s neutral else nearPart s neutral

theorem part_sub {n : Nat} {s : Side n} {P : Family n} {f : Bool} {x : Word n} :
    part s P f x → s.points x := by
  cases f <;> exact fun h => h.1

theorem part_indep {n : Nat} (s : Side n) (P : Family n) (f : Bool) :
    Indep (part s P f) :=
  fun x y hx hy hne => s.indep x y (part_sub hx) (part_sub hy) hne

theorem opposite_parts {n : Nat} (s : Side n) (P : Family n) (f g : Bool) (hfg : f ≠ g) :
    Apart (part s P f) (part s P g) := by
  intro x y hx hy
  apply s.indep x y (part_sub hx) (part_sub hy)
  rintro rfl
  cases f <;> cases g <;> simp_all [part, nearPart, farPart]

theorem far_apart {n : Nat} (s : Side n) (P : Family n) : Apart (part s P true) P :=
  fun _ y hx hy => hx.2 y hy

def left {l r : Nat} (w : Word (l+r)) : Word l := fun i => w (Fin.castAdd r i)

def right {l r : Nat} (w : Word (l+r)) : Word r := fun i => w (Fin.natAdd l i)

theorem apart_left {l r : Nat} {x y : Word (l+r)}
    (h : Separated (left x : Word l) (left y : Word l)) : Separated x y := by
  obtain ⟨i,hi⟩ := h
  exact ⟨Fin.castAdd r i, hi⟩

theorem apart_right {l r : Nat} {x y : Word (l+r)}
    (h : Separated (right x : Word r) (right y : Word r)) : Separated x y := by
  obtain ⟨i,hi⟩ := h
  exact ⟨Fin.natAdd l i, hi⟩

theorem split_ext {l r : Nat} {x y : Word (l+r)}
    (hl : (left x : Word l) = left y) (hr : (right x : Word r) = right y) : x=y := by
  funext i
  by_cases hi : i.val < l
  · let j : Fin l := ⟨i.val,hi⟩
    have e : j.castAdd r = i := Fin.ext rfl
    simpa only [left,e] using congrFun hl j
  · let j : Fin r := ⟨i.val-l, by have := i.isLt; omega⟩
    have e : Fin.natAdd l j = i := Fin.ext (by change l + (i.val-l) = i.val; omega)
    simpa only [right,e] using congrFun hr j

/-- Distinguishes the actual left operand, the chosen source, and two physical sides. -/
inductive Place
  | input (p : Port) | source (p : Port)
  | hside (far : Bool) | vside (far : Bool)
  deriving DecidableEq, BEq, Repr

abbrev Term := Place × Port

/-- Product fibres over actual right labels. The protected rows are Gao's ordinary ones. -/
def terms (p : Port) : List Term :=
  match p.val with
  | 0 => [(.input 0,0),(.input 5,3),(.input 6,2),(.input 3,6),(.input 2,5)]
  | 1 => [(.source 1,1),(.hside true,3),(.vside true,2)]
  | 2 => [(.source 2,1),(.hside false,3)]
  | 3 => [(.source 3,1),(.vside false,2)]
  | 4 => [(.input 4,1),(.input 1,4)]
  | 5 => [(.input 5,1),(.input 1,6)]
  | _ => [(.input 6,1),(.input 1,5)]

def leftMeaning {n : Nat} (L S : Gadget n) (h v : Side n) : Place → Family n
  | .input a => L a
  | .source a => S a
  | .hside f => part h (L 1) f
  | .vside f => part v (L 1) f

def fiber {n m : Nat} (L S : Gadget n) (R : Gadget m) (h v : Side n)
    (t : Term) (w : Word (n+m)) : Prop :=
  leftMeaning L S h v t.1 (left w) ∧ R t.2 (right w)

def build {n m : Nat} (L S : Gadget n) (R : Gadget m) (h v : Side n) : Gadget (n+m) :=
  fun a w => ∃ t ∈ terms a, fiber L S R h v t w

def tagEdge : Place → Place → Bool
  | .input a, .input b | .source a, .source b => rel a b
  | .input a, .source b | .source a, .input b => rel a b && (protectedPort a || protectedPort b)
  | .input a, .hside f | .input a, .vside f | .hside f, .input a | .vside f, .input a => a == 1 && f
  | .hside f, .hside g | .vside f, .vside g => f != g
  | _,_ => false

def termEdge (a b : Term) : Bool := tagEdge a.1 b.1 || rel a.2 b.2

theorem tag_sound {n : Nat} {L S : Gadget n} (lGood : Good L) (sGood : Good S)
    (shared : Shared L S) (h v : Side n) (a b : Place)
    (hab : tagEdge a b = true) : Apart (leftMeaning L S h v a) (leftMeaning L S h v b) := by
  cases a with
  | input i =>
    cases b with
    | input j => exact lGood.across i j hab
    | source j =>
      obtain ⟨edge,prot⟩ := Bool.and_eq_true_iff.mp hab
      exact protected_cross lGood sGood shared i j edge prot
    | hside g | vside g =>
      obtain ⟨eq,yes⟩ := Bool.and_eq_true_iff.mp hab
      have e : i = 1 := eq_of_beq eq
      subst i
      subst g
      apply apart_symm
      apply far_apart
  | source i =>
    cases b with
    | source j => exact sGood.across i j hab
    | input j =>
      obtain ⟨edge,prot⟩ := Bool.and_eq_true_iff.mp hab
      exact protected_cross sGood lGood (fun p hp => (shared p hp).symm) i j edge prot
    | hside _ | vside _ => contradiction
  | hside f | vside f =>
    cases b with
    | input j =>
      obtain ⟨eq,yes⟩ := Bool.and_eq_true_iff.mp hab
      have e : j = 1 := eq_of_beq eq
      subst j
      subst f
      apply far_apart
    | source _ => contradiction
    | hside g | vside g =>
      first | contradiction | apply opposite_parts; exact bne_iff_ne.mp hab

theorem tag_indep {n : Nat} {L S : Gadget n} (lGood : Good L) (sGood : Good S)
    (h v : Side n) (a : Place) : Indep (leftMeaning L S h v a) := by
  cases a with
  | input i => exact lGood.inside i
  | source i => exact sGood.inside i
  | hside f | vside f => exact part_indep _ _ _

theorem term_sound {n m : Nat} {L S : Gadget n} {R : Gadget m} (lGood : Good L)
    (sGood : Good S) (rGood : Good R) (shared : Shared L S) (h v : Side n)
    (a b : Term) (hab : termEdge a b = true) :
    Apart (fiber L S R h v a) (fiber L S R h v b) := by
  intro x y hx hy
  rcases Bool.or_eq_true_iff.mp hab with hl | hr
  · exact apart_left (tag_sound lGood sGood shared h v a.1 b.1 hl _ _ hx.1 hy.1)
  · exact apart_right (rGood.across a.2 b.2 hr _ _ hx.2 hy.2)

theorem fiber_indep {n m : Nat} {L S : Gadget n} {R : Gadget m} (lGood : Good L)
    (sGood : Good S) (rGood : Good R) (h v : Side n) (a : Term) :
    Indep (fiber L S R h v a) := by
  intro x y hx hy ne
  by_cases hl : (left x : Word n) = left y
  · have hr : (right x : Word m) ≠ right y := fun e => ne (split_ext hl e)
    exact apart_right (rGood.inside a.2 _ _ hx.2 hy.2 hr)
  · exact apart_left (tag_indep lGood sGood h v a.1 _ _ hx.1 hy.1 hl)

theorem all_within : ∀ p : Port,
    (terms p).all (fun t => (terms p).all (fun u => decide (t=u) || termEdge t u)) = true := by
  decide +kernel

theorem all_across : ∀ p q : Port, rel p q = true →
    (terms p).all (fun t => (terms q).all (fun u => termEdge t u)) = true := by
  decide +kernel

/-- Single-realization independence and all eleven required port pairs, on actual coordinates.
    No geometric condition beyond homogeneous port goodness, protected agreement and
    side-code independence is required: the near/far split is made on physical points. -/
theorem build_good {n m : Nat} {L S : Gadget n} {R : Gadget m}
    (lGood : Good L) (sGood : Good S) (rGood : Good R) (shared : Shared L S) (h v : Side n) :
    Good (build L S R h v) := by
  constructor
  · intro p x y hx hy ne
    obtain ⟨t,ht,fx⟩ := hx
    obtain ⟨u,hu,fy⟩ := hy
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp (all_within p) t ht) u hu) with e | he
    · have eq : t=u := of_decide_eq_true e
      subst u
      exact fiber_indep lGood sGood rGood h v t x y fx fy ne
    · exact term_sound lGood sGood rGood shared h v t u he x y fx fy
  · intro p q hpq x y hx hy
    obtain ⟨t,ht,fx⟩ := hx
    obtain ⟨u,hu,fy⟩ := hy
    exact term_sound lGood sGood rGood shared h v t u
      (List.all_eq_true.mp (List.all_eq_true.mp (all_across p q hpq) t ht) u hu) x y fx fy

theorem protected_uses_input : ∀ p : Port, protectedPort p = true →
    (terms p).all (fun t => match t.1 with | .input _ => true | _ => false) = true := by
  decide +kernel

/-- With the same ordered operands, the four protected sets agree point-for-point,
    even when both the neutral source and the two auxiliary sides are changed. -/
theorem build_shared {n m : Nat} (L S T : Gadget n) (R : Gadget m) (h v h' v' : Side n) :
    Shared (build L S R h v) (build L T R h' v') := by
  intro p hp
  have keeper (t : Term) (ht : t ∈ terms p) :
      leftMeaning L S h v t.1 = leftMeaning L T h' v' t.1 := by
    have keep := List.all_eq_true.mp (protected_uses_input p hp) t ht
    cases e : t.1 <;> simp [e] at keep ⊢ <;> rfl
  funext x
  apply propext
  constructor <;> rintro ⟨t,ht,hl,hr⟩
  · exact ⟨t,ht,keeper t ht ▸ hl,hr⟩
  · exact ⟨t,ht,(keeper t ht).symm ▸ hl,hr⟩

def pairNA (a b : Port) : Bool := (a == 1 && b == 2) || (a == 2 && b == 1)
def pairND (a b : Port) : Bool := (a == 1 && b == 3) || (a == 3 && b == 1)
def isAux (a : Port) : Bool := decide (0 < a.val ∧ a.val ≤ 3)

def crossTag (a b : Port) : Place → Place → Bool
  | .source p,.source q => (p == a) && (q == b)
  | .hside f,.hside g => pairNA a b && (f != g)
  | .vside f,.vside g => pairND a b && (f != g)
  | _,_ => false

theorem aux_cases : ∀ a b : Port, isAux a = true → isAux b = true → rel a b = true →
    (terms a).all (fun t => (terms b).all (fun u => rel t.2 u.2 || crossTag a b t.1 u.1)) = true := by
  decide +kernel

/-- Two different heterogeneous products on the same ordered operands.
    On a common right N fibre, the actual sources must separate.
    Horizontal or vertical equality is required only for N:A or N:D, respectively. -/
theorem build_cross_aux {n m : Nat} {L S T : Gadget n} {R : Gadget m} (rGood : Good R)
    (h v h' v' : Side n) (a b : Port) (aa : isAux a = true) (ab : isAux b = true)
    (edge : rel a b = true) (src : Apart (S a) (T b))
    (eqH : pairNA a b = true → h = h') (eqV : pairND a b = true → v = v') :
    Apart (build L S R h v a) (build L T R h' v' b) := by
  intro x y hx hy
  obtain ⟨t,ht,fx⟩ := hx
  obtain ⟨u,hu,fy⟩ := hy
  rcases Bool.or_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (aux_cases a b aa ab edge) t ht) u hu) with rr | ll
  · exact apart_right (rGood.across t.2 u.2 rr _ _ fx.2 fy.2)
  · apply apart_left (l := n) (r := m)
    have xt := fx.1
    have yu := fy.1
    cases te : t.1 <;> cases ue : u.1 <;> simp [te,ue,crossTag] at ll xt yu
    case source.source p q =>
      rcases ll with ⟨rfl,rfl⟩
      exact src _ _ xt yu
    case hside.hside f g =>
      obtain ⟨w,d⟩ := ll
      cases eqH w
      exact opposite_parts h (L 1) f g d _ _ xt yu
    case vside.vside f g =>
      obtain ⟨w,d⟩ := ll
      cases eqV w
      exact opposite_parts v (L 1) f g d _ _ xt yu

def swap (a : Port) : Port :=
  match a.val with
  | 2 => 3 | 3 => 2 | 5 => 6 | 6 => 5 | _ => a

def flip {n : Nat} (g : Gadget n) : Gadget n := fun a => g (swap a)

theorem swap_rel : ∀ a b : Port, rel (swap a) (swap b) = rel a b := by decide +kernel

theorem swap_protected : ∀ a : Port, protectedPort (swap a) = protectedPort a := by decide +kernel

theorem swap_swap : ∀ p : Port, swap (swap p) = p := by decide +kernel

theorem flip_good {n : Nat} {g : Gadget n} (hg : Good g) : Good (flip g) :=
  ⟨fun p => hg.inside (swap p), fun a b e => hg.across _ _ ((swap_rel a b).trans e)⟩

theorem flip_shared {n : Nat} {g h : Gadget n} (sh : Shared g h) : Shared (flip g) (flip h) :=
  fun a hp => sh (swap a) ((swap_protected a).trans hp)

theorem flip_twice {n : Nat} (g : Gadget n) : flip (flip g) = g := by
  funext a
  simp only [flip,swap_swap]

theorem flip_cross {n : Nat} (g h : Gadget n) (a b : Port)
    (e : Apart (g (swap a)) (h (swap b))) : Apart (flip g a) (flip h b) := e

#print axioms build_good
#print axioms build_shared
#print axioms build_cross_aux

end C7Rec
