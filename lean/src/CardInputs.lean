import PhysicalCount
import ConcreteNodes

/- Generated from the public rectangle program; SPDX-License-Identifier: MIT -/
namespace C7Rec
open C7
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def nodeWeight (i : Nat) (p : Port) := C7DAG.value i p.val
def flatPartSize (blocks : Nat) (f : Bool) : Nat :=
  let jq := C7DAG.flatSides.getD blocks (0,0)
  if f then jq.2 else jq.1-jq.2
def ownSize (i : Nat) (f : Bool) : Nat :=
  if f then nodeWeight i 2 + nodeWeight i 3 else nodeWeight i 1

/-- Only the physically used side splits are required by this particular program. -/
structure CardinalInputs (I : Inputs) : Prop where
  seedCount (p : Port) : Count (I.seed.sets p) (nodeWeight 0 p)
  sideCount2 (f : Bool) : Count (part (I.flat 10) ((nd2 I).sets 1) f) (flatPartSize 2 f)
  sideCount3 (f : Bool) : Count (part (I.flat 15) ((nd3 I).sets 1) f) (flatPartSize 3 f)
  sideCount4 (f : Bool) : Count (part (I.flat 20) ((nd4 I).sets 1) f) (flatPartSize 4 f)
  sideCount5 (f : Bool) : Count (part (I.flat 25) ((nd5 I).sets 1) f) (flatPartSize 5 f)
  sideCount6 (f : Bool) : Count (part (I.flat 30) ((nd6 I).sets 1) f) (flatPartSize 6 f)
  sideCount7 (f : Bool) : Count (part (I.flat 35) ((nd7 I).sets 1) f) (flatPartSize 7 f)
  sideCount16 (f : Bool) : Count (part (I.flat 20) ((nd16 I).sets 1) f) (flatPartSize 4 f)
  sideCount17 (f : Bool) : Count (part (I.flat 30) ((nd17 I).sets 1) f) (flatPartSize 6 f)
  sideCount19 (f : Bool) : Count (part (I.flat 45) ((nd19 I).sets 1) f) (flatPartSize 9 f)
  sideCount20 (f : Bool) : Count (part (I.flat 25) ((nd20 I).sets 1) f) (flatPartSize 5 f)
  sideCount21 (f : Bool) : Count (part (I.flat 30) ((nd21 I).sets 1) f) (flatPartSize 6 f)
  sideCount33 (f : Bool) : Count (part (I.flat 35) ((nd33 I).sets 1) f) (flatPartSize 7 f)
  sideCount34 (f : Bool) : Count (part (I.flat 40) ((nd34 I).sets 1) f) (flatPartSize 8 f)
  sideCount35 (f : Bool) : Count (part (I.flat 45) ((nd35 I).sets 1) f) (flatPartSize 9 f)
  sideCount61 (f : Bool) : Count (part (I.flat 10) ((nd61 I).sets 1) f) (flatPartSize 2 f)
  sideCount62 (f : Bool) : Count (part (I.flat 15) ((nd62 I).sets 1) f) (flatPartSize 3 f)
  sideCount65 (f : Bool) : Count (part (I.flat 10) ((nd65 I).sets 1) f) (flatPartSize 2 f)
  sideCount66 (f : Bool) : Count (part (I.flat 15) ((nd66 I).sets 1) f) (flatPartSize 3 f)
  sideCount71 (f : Bool) : Count (part (I.flat 20) ((nd71 I).sets 1) f) (flatPartSize 4 f)
  sideCount72 (f : Bool) : Count (part (I.flat 25) ((nd72 I).sets 1) f) (flatPartSize 5 f)
  sideCount73 (f : Bool) : Count (part (I.flat 30) ((nd73 I).sets 1) f) (flatPartSize 6 f)
  sideCount141 (f : Bool) : Count (part (I.flat 35) ((nd141 I).sets 1) f) (flatPartSize 7 f)
  sideCount155 (f : Bool) : Count (part (I.flat 45) ((nd155 I).sets 1) f) (flatPartSize 9 f)
  sideCount236 (f : Bool) : Count (part (I.flat 30) ((nd236 I).sets 1) f) (flatPartSize 6 f)
  sideCount237 (f : Bool) : Count (part (I.flat 45) ((nd237 I).sets 1) f) (flatPartSize 9 f)
end C7Rec
