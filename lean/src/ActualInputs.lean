import ConcreteParity
import CardInputs

namespace C7Rec
set_option maxRecDepth 100000

/-- The physical inputs have been instantiated at every flat-side occurrence. -/
theorem actualInputCounts : CardinalInputs C7Parity.concreteInputs where
  seedCount p := C7Geo.seed_count p
  sideCount2 := C7Parity.sideCount2
  sideCount3 := C7Parity.sideCount3
  sideCount4 := C7Parity.sideCount4
  sideCount5 := C7Parity.sideCount5
  sideCount6 := C7Parity.sideCount6
  sideCount7 := C7Parity.sideCount7
  sideCount16 := C7Parity.sideCount16
  sideCount17 := C7Parity.sideCount17
  sideCount19 := C7Parity.sideCount19
  sideCount20 := C7Parity.sideCount20
  sideCount21 := C7Parity.sideCount21
  sideCount33 := C7Parity.sideCount33
  sideCount34 := C7Parity.sideCount34
  sideCount35 := C7Parity.sideCount35
  sideCount61 := C7Parity.sideCount61
  sideCount62 := C7Parity.sideCount62
  sideCount65 := C7Parity.sideCount65
  sideCount66 := C7Parity.sideCount66
  sideCount71 := C7Parity.sideCount71
  sideCount72 := C7Parity.sideCount72
  sideCount73 := C7Parity.sideCount73
  sideCount141 := C7Parity.sideCount141
  sideCount155 := C7Parity.sideCount155
  sideCount236 := C7Parity.sideCount236
  sideCount237 := C7Parity.sideCount237

#print axioms actualInputCounts

end C7Rec
