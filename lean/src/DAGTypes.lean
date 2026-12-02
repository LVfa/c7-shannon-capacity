import Std

namespace C7DAG

/-- Raw indices refer only to earlier nodes of the published straight-line program. -/
inductive Op where
  | base
  | flip (child : Nat)
  | product (left right : Nat)
  | hetero (left right source : Nat) (hFlat vFlat : Bool)
  deriving BEq, DecidableEq, Inhabited, Repr

/-- A redundant, locally checkable annotation of one operation. -/
structure Info where
  width : Nat
  frame : Nat
  ordinary : Bool
  sizes : Array Nat
  deriving BEq, DecidableEq, Inhabited, Repr

/-- A column entry stores parents of this type and the union of compatible types. -/
structure Cell where
  token : Nat
  mask : Nat
  hits : Nat
  deriving Inhabited, Repr

structure Col where
  slot : Nat
  cells : List Cell
  deriving Inhabited, Repr

/-- Seven-bit fields, first physical coordinate block in the low bits. -/
def field (row slot : Nat) : Nat := (row >>> (7 * slot)) % 128

def related (a b : Nat) : Bool :=
  (#[112,124,42,70,3,7,11].getD a 0).testBit b

def isProtected (a : Nat) : Bool := a == 0 || a == 4 || a == 5 || a == 6

def swapLabel (a : Nat) : Nat := #[0,1,3,2,4,6,5].getD a a

def aux : Op → Option (Nat × Nat × Nat × Bool × Bool)
  | .product l r => some (l,r,l,false,false)
  | .hetero l r s h v => some (l,r,s,h,v)
  | _ => none

end C7DAG
