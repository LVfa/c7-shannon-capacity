import DAGCheck
namespace C7DAG

/-- Split the reflected checker before reduction; offsets remain the original indices. -/
theorem allRows_append (f : Nat → Nat → Bool) (k : Nat) (xs ys : List Nat) :
    allRows f k (xs++ys) = (allRows f k xs && allRows f (k+xs.length) ys) := by
  induction xs generalizing k with
  | nil => simp [allRows]
  | cons x xs ih =>
    simp [allRows, ih, Bool.and_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem allRows_join {f k xs ys} (h : allRows f k xs = true)
    (g : allRows f (k+xs.length) ys = true) : allRows f k (xs++ys) = true := by
  rw [allRows_append,h,g]
  rfl

def numChildren (p : Nat) : Nat := (templateChildren (field p 7)).length

theorem sum_join {f : Nat → Nat} {xs ys : List Nat} {a b : Nat}
    (h : (xs.map f).sum = a) (g : (ys.map f).sum = b) :
    ((xs++ys).map f).sum = a+b := by
  simpa only [List.map_append,List.sum_append,h,g]

end C7DAG
