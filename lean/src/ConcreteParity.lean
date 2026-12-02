/- Concrete private verification of the public flat-side program. SPDX-License-Identifier: MIT -/
import FlatInputs
import GeoTen
namespace C7Parity
open C7Rec
set_option autoImplicit false
set_option maxRecDepth 16000

def concreteInputs : Inputs := inputsWith C7Geo.tenSide

theorem tenCorrect : TenCorrect C7Geo.tenSide := fun t ht f => C7Geo.ten_count t ht f

theorem sideCount2 (f : Bool) :
    Count (part (concreteInputs.flat 10) ((nd2 concreteInputs).sets 1) f) (flatPartSize 2 f) :=
  operand2 C7Geo.tenSide tenCorrect f

theorem sideCount3 (f : Bool) :
    Count (part (concreteInputs.flat 15) ((nd3 concreteInputs).sets 1) f) (flatPartSize 3 f) :=
  operand3 C7Geo.tenSide f

theorem sideCount4 (f : Bool) :
    Count (part (concreteInputs.flat 20) ((nd4 concreteInputs).sets 1) f) (flatPartSize 4 f) :=
  operand4 C7Geo.tenSide f

theorem sideCount5 (f : Bool) :
    Count (part (concreteInputs.flat 25) ((nd5 concreteInputs).sets 1) f) (flatPartSize 5 f) :=
  operand5 C7Geo.tenSide f

theorem sideCount6 (f : Bool) :
    Count (part (concreteInputs.flat 30) ((nd6 concreteInputs).sets 1) f) (flatPartSize 6 f) :=
  operand6 C7Geo.tenSide f

theorem sideCount7 (f : Bool) :
    Count (part (concreteInputs.flat 35) ((nd7 concreteInputs).sets 1) f) (flatPartSize 7 f) :=
  operand7 C7Geo.tenSide f

theorem sideCount16 (f : Bool) :
    Count (part (concreteInputs.flat 20) ((nd16 concreteInputs).sets 1) f) (flatPartSize 4 f) :=
  operand16 C7Geo.tenSide f

theorem sideCount17 (f : Bool) :
    Count (part (concreteInputs.flat 30) ((nd17 concreteInputs).sets 1) f) (flatPartSize 6 f) :=
  operand17 C7Geo.tenSide f

theorem sideCount19 (f : Bool) :
    Count (part (concreteInputs.flat 45) ((nd19 concreteInputs).sets 1) f) (flatPartSize 9 f) :=
  operand19 C7Geo.tenSide f

theorem sideCount20 (f : Bool) :
    Count (part (concreteInputs.flat 25) ((nd20 concreteInputs).sets 1) f) (flatPartSize 5 f) :=
  operand20 C7Geo.tenSide f

theorem sideCount21 (f : Bool) :
    Count (part (concreteInputs.flat 30) ((nd21 concreteInputs).sets 1) f) (flatPartSize 6 f) :=
  operand21 C7Geo.tenSide f

theorem sideCount33 (f : Bool) :
    Count (part (concreteInputs.flat 35) ((nd33 concreteInputs).sets 1) f) (flatPartSize 7 f) :=
  operand33 C7Geo.tenSide f

theorem sideCount34 (f : Bool) :
    Count (part (concreteInputs.flat 40) ((nd34 concreteInputs).sets 1) f) (flatPartSize 8 f) :=
  operand34 C7Geo.tenSide f

theorem sideCount35 (f : Bool) :
    Count (part (concreteInputs.flat 45) ((nd35 concreteInputs).sets 1) f) (flatPartSize 9 f) :=
  operand35 C7Geo.tenSide f

theorem sideCount61 (f : Bool) :
    Count (part (concreteInputs.flat 10) ((nd61 concreteInputs).sets 1) f) (flatPartSize 2 f) :=
  operand61 C7Geo.tenSide tenCorrect f

theorem sideCount62 (f : Bool) :
    Count (part (concreteInputs.flat 15) ((nd62 concreteInputs).sets 1) f) (flatPartSize 3 f) :=
  operand62 C7Geo.tenSide f

theorem sideCount65 (f : Bool) :
    Count (part (concreteInputs.flat 10) ((nd65 concreteInputs).sets 1) f) (flatPartSize 2 f) :=
  operand65 C7Geo.tenSide tenCorrect f

theorem sideCount66 (f : Bool) :
    Count (part (concreteInputs.flat 15) ((nd66 concreteInputs).sets 1) f) (flatPartSize 3 f) :=
  operand66 C7Geo.tenSide f

theorem sideCount71 (f : Bool) :
    Count (part (concreteInputs.flat 20) ((nd71 concreteInputs).sets 1) f) (flatPartSize 4 f) :=
  operand71 C7Geo.tenSide f

theorem sideCount72 (f : Bool) :
    Count (part (concreteInputs.flat 25) ((nd72 concreteInputs).sets 1) f) (flatPartSize 5 f) :=
  operand72 C7Geo.tenSide f

theorem sideCount73 (f : Bool) :
    Count (part (concreteInputs.flat 30) ((nd73 concreteInputs).sets 1) f) (flatPartSize 6 f) :=
  operand73 C7Geo.tenSide f

theorem sideCount141 (f : Bool) :
    Count (part (concreteInputs.flat 35) ((nd141 concreteInputs).sets 1) f) (flatPartSize 7 f) :=
  operand141 C7Geo.tenSide f

theorem sideCount155 (f : Bool) :
    Count (part (concreteInputs.flat 45) ((nd155 concreteInputs).sets 1) f) (flatPartSize 9 f) :=
  operand155 C7Geo.tenSide f

theorem sideCount236 (f : Bool) :
    Count (part (concreteInputs.flat 30) ((nd236 concreteInputs).sets 1) f) (flatPartSize 6 f) :=
  operand236 C7Geo.tenSide f

theorem sideCount237 (f : Bool) :
    Count (part (concreteInputs.flat 45) ((nd237 concreteInputs).sets 1) f) (flatPartSize 9 f) :=
  operand237 C7Geo.tenSide f

end C7Parity
#print axioms C7Parity.sideCount2
#print axioms C7Parity.sideCount35
