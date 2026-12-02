/-
Original finite checker and soundness lemmas for the C7 side-code arrays.
The numeric label order is B,N,A,D,O,H,V,Z.
-/
import Std

namespace C7Sides

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

abbrev Letter := Fin 8

def headLetter (w : Nat) : Letter := ⟨w % 8, Nat.mod_lt _ (by decide)⟩

-- Rows are bitmasks for the *physically separated* symbols in BNADOHVZ order.
def edgeRow (a : Letter) : Nat :=
  match a.val with
  | 0 => 112  -- O,H,V
  | 1 => 124  -- A,D,O,H,V
  | 2 => 170  -- N,D,H,Z
  | 3 => 198  -- N,A,V,Z
  | 4 => 3    -- B,N
  | 5 => 135  -- B,N,A,Z
  | 6 => 11   -- B,N,D
  | _ => 44   -- A,D,H

def edge (a b : Letter) := (edgeRow a).testBit b.val

def WordSep : Nat → Nat → Nat → Prop
  | 0, _, _ => False
  | k + 1, w, v => edge (headLetter w) (headLetter v) = true ∨ WordSep k (w / 8) (v / 8)

structure Column where
  occur : Letter → Nat
  missing : Letter → Nat

def Column.Good (c : Column) : Prop := ∀ a b : Letter, edge a b = false →
  c.occur b &&& c.missing a = c.occur b

instance (c : Column) : Decidable c.Good := inferInstanceAs (Decidable (∀ a b : Letter, _))

theorem Column.missing_of_occur {c : Column} (hc : c.Good) {a b : Letter} (h : edge a b = false)
    {j : Nat} (hj : (c.occur b).testBit j = true) : (c.missing a).testBit j = true := by
  have ht := congrArg (fun n : Nat => n.testBit j) (hc a b h)
  simpa [Nat.testBit_and, hj] using ht

def occurs (j w : Nat) : List Column → Bool
  | [] => true
  | c :: cs => (c.occur (headLetter w)).testBit j && occurs j (w / 8) cs

def danger (w u : Nat) : List Column → Nat
  | [] => u
  | c :: cs => danger (w / 8) (u &&& c.missing (headLetter w)) cs

theorem danger_complete {cs : List Column} {w u j v : Nat}
    (hgood : ∀ c ∈ cs, c.Good) (hu : u.testBit j = true) (hv : occurs j v cs = true)
    (hn : ¬ WordSep cs.length w v) : (danger w u cs).testBit j = true := by
  induction cs generalizing w v u with
  | nil => exact hu
  | cons c cs ih =>
    rcases Bool.and_eq_true_iff.mp hv with ⟨hv₀, hv₁⟩
    have hne : edge (headLetter w) (headLetter v) = false := by
      cases hh : edge (headLetter w) (headLetter v) with
      | false => rfl
      | true => exact False.elim (hn (Or.inl hh))
    apply ih (fun d h => hgood d (List.mem_cons_of_mem c h)) _ hv₁ (fun h => hn (Or.inr h))
    rw [Nat.testBit_and, hu, Column.missing_of_occur (hgood c (by simp)) hne hv₀]
    rfl

def rowCheck (cs : List Column) (u i w : Nat) :=
  (u.testBit i && occurs i w cs) && (danger w u cs == (1 <<< i))

theorem check_separates {cs : List Column} (hcs : ∀ c ∈ cs, c.Good) {i j w v u : Nat}
    (hw : rowCheck cs u i w = true) (hv : rowCheck cs u j v = true)
    (hne : i ≠ j) : WordSep cs.length w v := by
  apply Classical.byContradiction
  intro h
  rcases Bool.and_eq_true_iff.mp hw with ⟨_, eq⟩
  rcases Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).1 with ⟨hj, hocc⟩
  have hb := danger_complete hcs hj hocc h
  have heq : danger w u cs = 1 <<< i := beq_iff_eq.mp eq
  rw [heq, Nat.one_shiftLeft] at hb
  simpa [Nat.testBit_two_pow, hne, Ne.symm hne] using hb

inductive Book where
  | leaf (ws : List Nat)
  | merge (l r : Book)

def Book.size : Book → Nat
  | .leaf ws => ws.length
  | .merge l r => l.size + r.size

def Book.wordAt : Book → Nat → Nat
  | .leaf ws, i => ws[i]?.getD 0
  | .merge l r, i => if i < l.size then l.wordAt i else r.wordAt (i - l.size)

def checkList (cs : List Column) (u i : Nat) : List Nat → Bool
  | [] => true
  | w :: ws => rowCheck cs u i w && checkList cs u (i+1) ws

def Book.checked (cs : List Column) (u i : Nat) : Book → Bool
  | .leaf ws => checkList cs u i ws
  | .merge l r => l.checked cs u i && r.checked cs u (i + l.size)

theorem checkList_at {cs : List Column} {u start i : Nat} {ws : List Nat}
    (hc : checkList cs u start ws = true) (hi : i < ws.length) :
    rowCheck cs u (start+i) (ws[i]?.getD 0) = true := by
  induction ws generalizing start i with
  | nil => simp at hi
  | cons w ws ih =>
    rcases Bool.and_eq_true_iff.mp hc with ⟨hw, hws⟩
    cases i with
    | zero => simpa using hw
    | succ i =>
      have h := ih hws (show i < ws.length by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem Book.row_at {cs : List Column} {u start i : Nat} {b : Book}
    (hc : b.checked cs u start = true) (hi : i < b.size) :
    rowCheck cs u (start+i) (b.wordAt i) = true := by
  induction b generalizing start i with
  | leaf ws => exact checkList_at hc hi
  | merge l r ihl ihr =>
    rcases Bool.and_eq_true_iff.mp hc with ⟨hl, hr⟩
    by_cases hj : i < l.size
    · simpa [wordAt, hj] using ihl hl hj
    · have hh : i - l.size < r.size := by change i < l.size + r.size at hi; omega
      have ha : start + l.size + (i - l.size) = start + i := by omega
      simpa [wordAt, hj, ha] using ihr hr hh

theorem book_separated {cs : List Column} {b : Book} {u : Nat}
    (hcs : ∀ c ∈ cs, c.Good) (hc : b.checked cs u 0 = true)
    (i j : Fin b.size) (hne : i ≠ j) : WordSep cs.length (b.wordAt i) (b.wordAt j) := by
  apply check_separates hcs (u := u)
  · simpa using Book.row_at hc i.isLt
  · simpa using Book.row_at hc j.isLt
  · exact fun h => hne (Fin.ext h)

structure Hist where
  empty : Nat
  even : Nat
  odd : Nat
  both : Nat
  deriving DecidableEq, Repr

def Hist.total (h : Hist) := h.empty + h.even + h.odd + h.both
def Hist.avoid (h : Hist) := h.empty + h.odd

def Hist.add (x y : Hist) : Hist :=
  ⟨x.empty+y.empty, x.even+y.even, x.odd+y.odd, x.both+y.both⟩

def Hist.mul (x y : Hist) : Hist :=
  ⟨x.empty * y.total + (x.even+x.odd+x.both) * y.empty,
   x.even * y.even + x.odd * y.odd,
   x.even * y.odd + x.odd * y.even,
   x.both * (y.even+y.odd+y.both) + (x.even + x.odd) * y.both⟩

-- Histograms of the actual star-transformed five-dimensional points.
def starProfile (a : Letter) : Hist :=
  match a.val with
  | 0 => ⟨0,320,39,0⟩
  | 1 => ⟨0,206,0,116⟩
  | 2 => ⟨0,4,0,15⟩
  | 3 => ⟨0,0,0,26⟩
  | 4 | 5 | 6 => ⟨0,2,6,0⟩
  | _ => ⟨0,206,2,114⟩

def wordHist : Nat → Nat → Hist
  | 0, _ => ⟨0,1,0,0⟩
  | k + 1, w => (starProfile (headLetter w)).mul (wordHist k (w/8))

def countList (k : Nat) : List Nat → Hist
  | [] => ⟨0,0,0,0⟩
  | x::xs => (wordHist k x).add (countList k xs)

def Book.count (k : Nat) : Book → Hist
  | .leaf ws => countList k ws
  | .merge l r => (l.count k).add (r.count k)

def sideJ : Nat → Nat
  | 2 => 134753
  | 3 => 49496015
  | 4 => 18185380033
  | 5 => 6682859200815
  | 6 => 2456189457170401
  | 7 => 902811969467537039
  | 8 => 331856002501885176641
  | 9 => 121990569825869329058799
  | _ => 0

def sideQ : Nat → Nat
  | 2 => 27512
  | 3 => 12845591
  | 4 => 5419732352
  | 5 => 2169998393375
  | 6 => 842098072687136
  | 7 => 320078883384751271
  | 8 => 119951089236350818536
  | 9 => 44483816296595156742055
  | _ => 0

end C7Sides
