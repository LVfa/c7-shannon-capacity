import CapacityCore
/-! Indexed physical codes. Product uses quotient and remainder; union uses ordinal sum.
Neither operation enumerates its codewords or postulates a cardinality. -/
namespace C7

structure Book (n : Nat) where
  size : Nat
  get : Fin size → Word n
  internal : ∀ i j, i ≠ j → Separated (get i) (get j)

namespace Book
theorem realizes (b : Book n) : CodeAt n b.size := ⟨b.get, b.internal⟩

def Apart (b d : Book n) : Prop :=
  ∀ i j, Separated (b.get i) (d.get j)

theorem apart_symm {b d : Book n} (h : b.Apart d) : d.Apart b :=
  fun i j => separated_symm (h j i)

def empty (n : Nat) : Book n where
  size := 0
  get := Fin.elim0
  internal i := i.elim0

def unit : Book 0 where
  size := 1
  get _ := Fin.elim0
  internal i j hij := (hij (Subsingleton.elim i j)).elim

def append (x : Word n) (y : Word m) : Word (n+m) :=
  Fin.addCases (motive := fun _ => Fin 7) x y

theorem apart_left {x x' : Word n} {y y' : Word m}
    (h : Separated x x') : Separated (append x y) (append x' y') := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i.castAdd m, by simpa [append] using hi⟩

theorem apart_right {x x' : Word n} {y y' : Word m}
    (h : Separated y y') : Separated (append x y) (append x' y') := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i.natAdd n, by simpa [append] using hi⟩

private theorem pos_right {a b : Nat} (i : Fin (a*b)) : b > 0 := by
  cases b with
  | zero => simpa using i.isLt
  | succ b => omega

def firstIndex {a b : Nat} (i : Fin (a*b)) : Fin a :=
  ⟨i.val/b, (Nat.div_lt_iff_lt_mul (pos_right i)).2 i.isLt⟩

def lastIndex {a b : Nat} (i : Fin (a*b)) : Fin b :=
  ⟨i.val%b, Nat.mod_lt _ (pos_right i)⟩

theorem indices_determine {a b : Nat} {i j : Fin (a*b)}
    (h : firstIndex i = firstIndex j) (k : lastIndex i = lastIndex j) : i = j := by
  have h₁ : i.val / b = j.val / b := congrArg Fin.val h
  have h₂ : i.val % b = j.val % b := congrArg Fin.val k
  apply Fin.ext
  calc
    i.val = b * (i.val / b) + i.val % b := (Nat.div_add_mod _ _).symm
    _ = b * (j.val / b) + j.val % b := by rw [h₁, h₂]
    _ = j.val := Nat.div_add_mod _ _

def product (b : Book n) (d : Book m) : Book (n+m) where
  size := b.size * d.size
  get i := append (b.get (firstIndex i)) (d.get (lastIndex i))
  internal i j hij := by
    by_cases h : firstIndex i = firstIndex j
    · exact apart_right (d.internal _ _ (fun h' => hij (indices_determine h h')))
    · exact apart_left (b.internal _ _ h)

theorem product_apart_left {a b : Book n} (h : a.Apart b) (c d : Book m) :
    (a.product c).Apart (b.product d) :=
  fun i j => apart_left (h (firstIndex i) (firstIndex j))

theorem product_apart_right (a b : Book n) {c d : Book m} (h : c.Apart d) :
    (a.product c).Apart (b.product d) :=
  fun i j => apart_right (h (lastIndex i) (lastIndex j))

def combine (b d : Book n) (hd : b.Apart d) : Book n where
  size := b.size + d.size
  get := Fin.addCases (motive := fun _ => Word n) b.get d.get
  internal := by
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases
    case left.left i j =>
      intro h
      simpa using b.internal i j (fun eq => h (congrArg (Fin.castAdd _) eq))
    case left.right i j =>
      intro _
      simpa using hd i j
    case right.left i j =>
      intro _
      simpa using separated_symm (hd j i)
    case right.right i j =>
      intro h
      simpa using d.internal i j (fun eq => h (congrArg (Fin.natAdd _) eq))

theorem apart_combine {b d e : Book n} (hbd : b.Apart d) (hbe : b.Apart e)
    (hde : d.Apart e) : b.Apart (combine d e hde) := by
  intro i j
  induction j using Fin.addCases with
  | left j => simpa [combine] using hbd i j
  | right j => simpa [combine] using hbe i j

end Book

/-- A column assigns a code on the same physical coordinates to each row. -/
structure Column (R : Type) where
  width : Nat
  book : R → Book width

namespace Column
def widthSum : List (Column R) → Nat
  | [] => 0
  | c :: cs => c.width + widthSum cs

def rectangle : (cs : List (Column R)) → R → Book (widthSum cs)
  | [], _ => Book.unit
  | c :: cs, r => (c.book r).product (rectangle cs r)

def volume : List (Column R) → R → Nat
  | [], _ => 1
  | c :: cs, r => (c.book r).size * volume cs r

theorem volume_eq (cs : List (Column R)) (r : R) :
    (rectangle cs r).size = volume cs r := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact congrArg ((c.book r).size * ·) ih

theorem rectangle_apart {cs : List (Column R)} {r s : R}
    (h : ∃ c ∈ cs, (c.book r).Apart (c.book s)) :
    (rectangle cs r).Apart (rectangle cs s) := by
  induction cs with
  | nil => simp at h
  | cons c cs ih =>
    obtain ⟨d, hd, hp⟩ := h
    rcases List.mem_cons.mp hd with e | e
    · subst d
      exact Book.product_apart_left hp _ _
    · exact Book.product_apart_right _ _ (ih ⟨d, e, hp⟩)
end Column

namespace Assembly

def mass (f : R → Nat) : List R → Nat
  | [] => 0
  | x :: xs => f x + mass f xs

/-- Simultaneously keep a membership witness for every output word, so the
next disjoint union can use exactly the cross-row separation hypothesis. -/
private theorem assemble (f : R → Book n) (rs : List R)
    (ok : rs.Pairwise (fun x y => (f x).Apart (f y))) :
    ∃ b : Book n, b.size = mass (fun r => (f r).size) rs ∧
      ∀ i, ∃ r ∈ rs, ∃ j, b.get i = (f r).get j := by
  induction rs with
  | nil =>
    exact ⟨Book.empty _, rfl, fun i => i.elim0⟩
  | cons r rs ih =>
    obtain ⟨hr, htail⟩ := List.pairwise_cons.mp ok
    obtain ⟨d, hsize, hmem⟩ := ih htail
    have hd : (f r).Apart d := by
      intro i j
      obtain ⟨s, hs, k, e⟩ := hmem j
      rw [e]
      exact hr s hs i k
    refine ⟨(f r).combine d hd, by change (f r).size + d.size = _; rw [hsize]; rfl, ?_⟩
    intro i
    induction i using Fin.addCases with
    | left j => exact ⟨r, List.mem_cons_self, j, by simp [Book.combine]⟩
    | right j =>
      obtain ⟨s, hs, k, e⟩ := hmem j
      exact ⟨s, List.mem_cons_of_mem _ hs, k, by simpa [Book.combine] using e⟩

/-- A finite family of rectangles certified by one aligned separating factor
for each pair is a genuine code of size the sum of its individual volumes. -/
theorem rectanglesToCode (cs : List (Column R)) (rows : List R)
    (h : rows.Pairwise (fun r s => ∃ c ∈ cs, (c.book r).Apart (c.book s))) :
    CodeAt (Column.widthSum cs) (mass (Column.volume cs) rows) := by
  have h' := h.imp (fun H => Column.rectangle_apart H)
  obtain ⟨b, hb, _⟩ := assemble (Column.rectangle cs) rows h'
  have : (fun r => (Column.rectangle cs r).size) = Column.volume cs :=
    funext (Column.volume_eq cs)
  rw [this] at hb
  rw [← hb]
  exact b.realizes

end Assembly
end C7

#print axioms C7.Assembly.rectanglesToCode
