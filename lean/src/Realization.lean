/- A proof-producing realization of each released DAG instruction. -/
import OrdinaryPhysical
import DAGCheck

namespace C7Rec
open C7
set_option autoImplicit false

/-- An admissible seed and a chosen actual independent flat code at each physical length. -/
structure Inputs where
  seed : Valid 5
  flat : (n : Nat) → Side n

def pick {n : Nat} (I : Inputs) (L : Valid n) (flat : Bool) : Side n :=
  if flat then I.flat n else own L

/-- A derivation follows the parsed instruction array. The only possible binary
    constructor uses the ordered children and physically splits its chosen sides. -/
inductive Derives (I : Inputs) : Nat → (n : Nat) → Valid n → Prop
  | seed {i : Nat} (op : C7DAG.opAt i = .base) : Derives I i 5 I.seed
  | flip {i c n : Nat} {G : Valid n} (op : C7DAG.opAt i = .flip c)
      (g : Derives I c n G) : Derives I i n (mkFlip G)
  | ordinary {i l r n m : Nat} {L : Valid n} {R : Valid m}
      (op : C7DAG.opAt i = .product l r) (dl : Derives I l n L) (dr : Derives I r m R) :
      Derives I i (n+m) (mkBinary L L R (own L) (own L) (shared_refl _))
  | hetero {i l r s n m : Nat} {L S : Valid n} {R : Valid m} {h v : Bool}
      (op : C7DAG.opAt i = .hetero l r s h v) (dl : Derives I l n L)
      (dr : Derives I r m R) (ds : Derives I s n S) (sh : Shared L.sets S.sets) :
      Derives I i (n+m) (mkBinary L S R (pick I L h) (pick I L v) sh)

/-- Single gadget or the actual three-output S3b construction. -/
inductive RepMeaning (I : Inputs) : List Nat → (n : Nat) → Valid n → Prop
  | single {i n : Nat} {G : Valid n} (one : Derives I i n G) : RepMeaning I [i] n G
  | triple {i j k l m n : Nat} {L : Valid l} {M : Valid m} {N : Valid n}
      (d1 : Derives I i l L) (d2 : Derives I j m M) (d3 : Derives I k n N) :
      RepMeaning I [i,j,k] (l+(m+n)) (mkTri L M N)

structure Packed where
  width : Nat
  points : Family width
  indep : Indep points

def Packed.mkPort {n : Nat} (G : Valid n) (p : Port) : Packed :=
  ⟨n,G.sets p,G.good.inside p⟩

def Packed.Cross (p q : Packed) : Prop :=
  ∃ e : p.width = q.width, Apart p.points (e.symm ▸ q.points)

theorem packed_symm {p q : Packed} (hw : p.Cross q) : q.Cross p := by
  rcases p with ⟨n,p,ip⟩
  rcases q with ⟨m,q,iq⟩
  obtain ⟨e,h⟩ := hw
  cases e
  exact ⟨rfl,apart_symm h⟩

inductive TokenMeaning (I : Inputs) (t : Nat) : Packed → Prop
  | mk {rep n : Nat} {ids : List Nat} {G : Valid n} (a : Port)
      (row : C7DAG.tokens[t]? = some (rep,a.val))
      (repr : C7DAG.representations[rep]? = some ids)
      (dr : RepMeaning I ids n G) : TokenMeaning I t (Packed.mkPort G a)

structure CheckedToken (I : Inputs) (t : Nat) where
  port : Packed
  meaning : TokenMeaning I t port
  width_ok : port.width = C7DAG.tokenWidth t

end C7Rec
