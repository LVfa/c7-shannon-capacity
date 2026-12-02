/-
A physical realization view; each product binds its original left and right
coordinates using exact quotient-remainder identities. SPDX-License-Identifier: MIT
-/
import ParitySideCount
import GeoPhysical

namespace C7Parity
open C7Rec
set_option autoImplicit false
set_option maxHeartbeats 5000000

def Tag.port : Tag → Port | .n => 1 | .a => 2 | .d => 3

theorem member_length {t : Tree} {s : Tag} {xs : List Nat} (h : t.mem baseNat s xs) :
    xs.length = t.blocks := ((ordinary_parity baseNat t xs s.bit).1 ⟨s,h,rfl⟩).1

theorem pack_single (x : Nat) : pack 5 [x] = C7Geo.digit x := by
  funext i
  have hd : i.val / 5 = 0 := by have := i.isLt; omega
  have hm : (⟨i.val%5,Nat.mod_lt _ (by decide)⟩ : Fin 5) = i := by
    apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
  simp [pack,hd,hm]

theorem pack_prefix (xs ys : List Nat) (n m : Nat) (h : 5*xs.length = n) :
    (left (pack (n+m) (xs++ys)) : C7.Word n) = pack n xs := by
  funext i
  have hj : i.val / 5 < xs.length := by have := i.isLt; omega
  change C7Geo.digit ((xs++ys).getD (i.val / 5) 0) _ = C7Geo.digit (xs.getD (i.val / 5) 0) _
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left hj,Fin.val_castAdd]

theorem pack_suffix (xs ys : List Nat) (n m : Nat) (h : 5*xs.length = n) :
    (right (pack (n+m) (xs++ys)) : C7.Word m) = pack m ys := by
  funext i
  have hj : xs.length ≤ (n+i.val)/5 := by omega
  have hd : (n+i.val)/5 - xs.length = i.val/5 := by omega
  have hm : (⟨(n+i.val)%5,Nat.mod_lt _ (by decide)⟩ : Fin 5) =
      ⟨i.val%5,Nat.mod_lt _ (by decide)⟩ := by apply Fin.ext; change (n+i.val)%5=i.val%5; omega
  change C7Geo.digit ((xs++ys).getD ((n+i.val)/5) 0) ⟨(n+i.val)%5,_⟩ = _
  simp only [pack,List.getD_eq_getElem?_getD,List.getElem?_append_right hj,hd,hm]

theorem rowAt_product (l r : Tree) {n m : Nat} (hl : 5*l.blocks = n)
    (s : Tag) (w : C7.Word (n+m)) :
    physRowAt (n+m) (.prod l r) s w ↔ ∃ u v : Tag, u.join v = s ∧
      physRowAt n l u (left w) ∧ physRowAt m r v (right w) := by
  constructor
  · rintro ⟨_,⟨u,v,xs,ys,rfl,e,hx,hy⟩,rfl⟩
    have hxlen := (congrArg (5*·) (member_length hx)).trans hl
    exact ⟨u,v,e,⟨xs,hx,(pack_prefix _ _ _ _ hxlen).symm⟩,
       ⟨ys,hy,(pack_suffix _ _ _ _ hxlen).symm⟩⟩
  · rintro ⟨u,v,e,⟨xs,hx,h₁⟩,⟨ys,hy,h₂⟩⟩
    have hxlen := (congrArg (5*·) (member_length hx)).trans hl
    exact ⟨xs++ys,⟨u,v,xs,ys,rfl,e,hx,hy⟩,
      split_ext ((pack_prefix _ _ _ _ hxlen).trans h₁) ((pack_suffix _ _ _ _ hxlen).trans h₂)⟩

theorem ex_tag (p : Tag → Prop) : (∃ t,p t) ↔ p .n ∨ p .a ∨ p .d := by
  constructor
  · rintro ⟨t,h⟩
    cases t with
    | n => exact Or.inl h
    | a => exact Or.inr (Or.inl h)
    | d => exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact ⟨.n,h⟩
    · exact ⟨.a,h⟩
    · exact ⟨.d,h⟩

theorem ordinary_tags {n m : Nat} (l : Valid n) (r : Valid m) (s : Tag) (w : C7.Word (n+m)) :
    ordinary l r s.port w ↔ ∃ u v : Tag, u.join v = s ∧
        l.sets u.port (left w) ∧ r.sets v.port (right w) := by
  cases s <;> simp [Tag.port,ordinary_N,ordinary_A,ordinary_D,ex_tag,Tag.join,Tag.rev] <;> grind

/-- Witness for the exact algorithmic meaning of one of the published ordinary DAG nodes. -/
structure View {n : Nat} (g : Valid n) (t : Tree) : Prop where
  width : 5*t.blocks = n
  rows : ∀ s w, g.sets s.port w ↔ physRowAt n t s w

theorem view_seed : View C7Geo.seed .leaf := by
  refine ⟨rfl,?_⟩
  intro s w
  have e : (fun x => x ∈ C7Geo.row (C7Geo.ofPort s.port)) = baseNat s := by cases s <;> rfl
  change (∃ x, x ∈ C7Geo.row (C7Geo.ofPort s.port) ∧ C7Geo.digit x = w) ↔ _
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨[x],⟨x,rfl,show baseNat s x from e ▸ hx⟩,(pack_single x).trans he⟩
  · rintro ⟨_,⟨x,rfl,hx⟩,h⟩
    exact ⟨x,Eq.mpr (congrFun e x) hx,(pack_single x).symm.trans h⟩

theorem view_flip {n : Nat} {t : Tree} {g : Valid n} (h : View g t) :
    View (mkFlip g) (.flip t) := by
  refine ⟨h.width,?_⟩
  intro s w
  have e : swap s.port = s.rev.port := by cases s <;> rfl
  change g.sets (swap s.port) w ↔ physRowAt n t s.rev w
  rw [e]
  exact h.rows s.rev w

theorem view_product {n m : Nat} {lt rt : Tree} {l : Valid n} {r : Valid m}
    (hl : View l lt) (hr : View r rt) :
    View (mkBinary l l r (own l) (own l) (shared_refl _)) (.prod lt rt) := by
  refine ⟨by simp [Tree.blocks,Nat.mul_add,hl.width,hr.width],?_⟩
  intro s w
  change ordinary l r s.port w ↔ _
  rw [ordinary_tags,rowAt_product lt rt hl.width]
  exact exists_congr (fun u => exists_congr (fun v =>
    and_congr Iff.rfl (and_congr (hl.rows u _) (hr.rows v _))))

theorem View.neutral {n : Nat} {t : Tree} {g : Valid n} (h : View g t) :
    g.sets 1 = physRowAt n t .n := funext (fun x => propext (h.rows .n x))

end C7Parity

#print axioms C7Parity.view_product
#print axioms C7Parity.view_seed
