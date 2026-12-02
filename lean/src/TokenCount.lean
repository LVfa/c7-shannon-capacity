import NodeCard09

/- Generated from the public rectangle program; SPDX-License-Identifier: MIT -/
namespace C7Rec
open C7
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem token_counts (I : Inputs) (inputs : CardinalInputs I) : (t : Fin 87) → Count (token I t).points (C7DAG.tokenWeight t.val)
  | 0 => by
    have e : C7DAG.tokenWeight 0 = nodeWeight 14 0 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (0 : Fin 87)) = nodeWeight 14 0 from e]
    exact nodeCount14 I inputs 0
  | 1 => by
    have e : C7DAG.tokenWeight 1 = nodeWeight 32 0 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (1 : Fin 87)) = nodeWeight 32 0 from e]
    exact nodeCount32 I inputs 0
  | 2 => by
    have e : C7DAG.tokenWeight 2 = nodeWeight 39 0 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (2 : Fin 87)) = nodeWeight 39 0 from e]
    exact nodeCount39 I inputs 0
  | 3 => by
    have e : C7DAG.tokenWeight 3 = nodeWeight 83 0 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (3 : Fin 87)) = nodeWeight 83 0 from e]
    exact nodeCount83 I inputs 0
  | 4 => by
    have e : C7DAG.tokenWeight 4 = nodeWeight 106 0 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (4 : Fin 87)) = nodeWeight 106 0 from e]
    exact nodeCount106 I inputs 0
  | 5 => by
    have e : C7DAG.tokenWeight 5 = triWeight (nodeWeight 14) (nodeWeight 32) (nodeWeight 39) 0 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (5 : Fin 87)) = triWeight (nodeWeight 14) (nodeWeight 32) (nodeWeight 39) 0 from e]
    exact tri_card (nd14 I) (nd32 I) (nd39 I) (nodeWeight 14) (nodeWeight 32) (nodeWeight 39) (nodeCount14 I inputs) (nodeCount32 I inputs) (nodeCount39 I inputs) 0
  | 6 => by
    have e : C7DAG.tokenWeight 6 = nodeWeight 241 0 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (6 : Fin 87)) = nodeWeight 241 0 from e]
    exact nodeCount241 I inputs 0
  | 7 => by
    have e : C7DAG.tokenWeight 7 = nodeWeight 154 0 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (7 : Fin 87)) = nodeWeight 154 0 from e]
    exact nodeCount154 I inputs 0
  | 8 => by
    have e : C7DAG.tokenWeight 8 = nodeWeight 241 5 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (8 : Fin 87)) = nodeWeight 241 5 from e]
    exact nodeCount241 I inputs 5
  | 9 => by
    have e : C7DAG.tokenWeight 9 = nodeWeight 200 2 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (9 : Fin 87)) = nodeWeight 200 2 from e]
    exact nodeCount200 I inputs 2
  | 10 => by
    have e : C7DAG.tokenWeight 10 = nodeWeight 14 1 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (10 : Fin 87)) = nodeWeight 14 1 from e]
    exact nodeCount14 I inputs 1
  | 11 => by
    have e : C7DAG.tokenWeight 11 = nodeWeight 247 2 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (11 : Fin 87)) = nodeWeight 247 2 from e]
    exact nodeCount247 I inputs 2
  | 12 => by
    have e : C7DAG.tokenWeight 12 = nodeWeight 154 6 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (12 : Fin 87)) = nodeWeight 154 6 from e]
    exact nodeCount154 I inputs 6
  | 13 => by
    have e : C7DAG.tokenWeight 13 = nodeWeight 251 3 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (13 : Fin 87)) = nodeWeight 251 3 from e]
    exact nodeCount251 I inputs 3
  | 14 => by
    have e : C7DAG.tokenWeight 14 = nodeWeight 154 5 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (14 : Fin 87)) = nodeWeight 154 5 from e]
    exact nodeCount154 I inputs 5
  | 15 => by
    have e : C7DAG.tokenWeight 15 = nodeWeight 241 6 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (15 : Fin 87)) = nodeWeight 241 6 from e]
    exact nodeCount241 I inputs 6
  | 16 => by
    have e : C7DAG.tokenWeight 16 = nodeWeight 205 3 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (16 : Fin 87)) = nodeWeight 205 3 from e]
    exact nodeCount205 I inputs 3
  | 17 => by
    have e : C7DAG.tokenWeight 17 = nodeWeight 14 2 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (17 : Fin 87)) = nodeWeight 14 2 from e]
    exact nodeCount14 I inputs 2
  | 18 => by
    have e : C7DAG.tokenWeight 18 = nodeWeight 210 1 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (18 : Fin 87)) = nodeWeight 210 1 from e]
    exact nodeCount210 I inputs 1
  | 19 => by
    have e : C7DAG.tokenWeight 19 = nodeWeight 14 3 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (19 : Fin 87)) = nodeWeight 14 3 from e]
    exact nodeCount14 I inputs 3
  | 20 => by
    have e : C7DAG.tokenWeight 20 = nodeWeight 14 5 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (20 : Fin 87)) = nodeWeight 14 5 from e]
    exact nodeCount14 I inputs 5
  | 21 => by
    have e : C7DAG.tokenWeight 21 = nodeWeight 253 1 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (21 : Fin 87)) = nodeWeight 253 1 from e]
    exact nodeCount253 I inputs 1
  | 22 => by
    have e : C7DAG.tokenWeight 22 = nodeWeight 14 6 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (22 : Fin 87)) = nodeWeight 14 6 from e]
    exact nodeCount14 I inputs 6
  | 23 => by
    have e : C7DAG.tokenWeight 23 = nodeWeight 215 2 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (23 : Fin 87)) = nodeWeight 215 2 from e]
    exact nodeCount215 I inputs 2
  | 24 => by
    have e : C7DAG.tokenWeight 24 = nodeWeight 243 2 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (24 : Fin 87)) = nodeWeight 243 2 from e]
    exact nodeCount243 I inputs 2
  | 25 => by
    have e : C7DAG.tokenWeight 25 = nodeWeight 83 5 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (25 : Fin 87)) = nodeWeight 83 5 from e]
    exact nodeCount83 I inputs 5
  | 26 => by
    have e : C7DAG.tokenWeight 26 = nodeWeight 113 2 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (26 : Fin 87)) = nodeWeight 113 2 from e]
    exact nodeCount113 I inputs 2
  | 27 => by
    have e : C7DAG.tokenWeight 27 = nodeWeight 90 2 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (27 : Fin 87)) = nodeWeight 90 2 from e]
    exact nodeCount90 I inputs 2
  | 28 => by
    have e : C7DAG.tokenWeight 28 = nodeWeight 106 6 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (28 : Fin 87)) = nodeWeight 106 6 from e]
    exact nodeCount106 I inputs 6
  | 29 => by
    have e : C7DAG.tokenWeight 29 = nodeWeight 92 3 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (29 : Fin 87)) = nodeWeight 92 3 from e]
    exact nodeCount92 I inputs 3
  | 30 => by
    have e : C7DAG.tokenWeight 30 = nodeWeight 106 5 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (30 : Fin 87)) = nodeWeight 106 5 from e]
    exact nodeCount106 I inputs 5
  | 31 => by
    have e : C7DAG.tokenWeight 31 = nodeWeight 83 6 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (31 : Fin 87)) = nodeWeight 83 6 from e]
    exact nodeCount83 I inputs 6
  | 32 => by
    have e : C7DAG.tokenWeight 32 = nodeWeight 120 3 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (32 : Fin 87)) = nodeWeight 120 3 from e]
    exact nodeCount120 I inputs 3
  | 33 => by
    have e : C7DAG.tokenWeight 33 = nodeWeight 60 1 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (33 : Fin 87)) = nodeWeight 60 1 from e]
    exact nodeCount60 I inputs 1
  | 34 => by
    have e : C7DAG.tokenWeight 34 = nodeWeight 48 1 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (34 : Fin 87)) = nodeWeight 48 1 from e]
    exact nodeCount48 I inputs 1
  | 35 => by
    have e : C7DAG.tokenWeight 35 = nodeWeight 129 2 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (35 : Fin 87)) = nodeWeight 129 2 from e]
    exact nodeCount129 I inputs 2
  | 36 => by
    have e : C7DAG.tokenWeight 36 = nodeWeight 85 2 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (36 : Fin 87)) = nodeWeight 85 2 from e]
    exact nodeCount85 I inputs 2
  | 37 => by
    have e : C7DAG.tokenWeight 37 = nodeWeight 32 5 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (37 : Fin 87)) = nodeWeight 32 5 from e]
    exact nodeCount32 I inputs 5
  | 38 => by
    have e : C7DAG.tokenWeight 38 = nodeWeight 39 2 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (38 : Fin 87)) = nodeWeight 39 2 from e]
    exact nodeCount39 I inputs 2
  | 39 => by
    have e : C7DAG.tokenWeight 39 = nodeWeight 97 2 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (39 : Fin 87)) = nodeWeight 97 2 from e]
    exact nodeCount97 I inputs 2
  | 40 => by
    have e : C7DAG.tokenWeight 40 = nodeWeight 39 6 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (40 : Fin 87)) = nodeWeight 39 6 from e]
    exact nodeCount39 I inputs 6
  | 41 => by
    have e : C7DAG.tokenWeight 41 = nodeWeight 97 3 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (41 : Fin 87)) = nodeWeight 97 3 from e]
    exact nodeCount97 I inputs 3
  | 42 => by
    have e : C7DAG.tokenWeight 42 = nodeWeight 39 5 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (42 : Fin 87)) = nodeWeight 39 5 from e]
    exact nodeCount39 I inputs 5
  | 43 => by
    have e : C7DAG.tokenWeight 43 = nodeWeight 32 6 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (43 : Fin 87)) = nodeWeight 32 6 from e]
    exact nodeCount32 I inputs 6
  | 44 => by
    have e : C7DAG.tokenWeight 44 = nodeWeight 39 3 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (44 : Fin 87)) = nodeWeight 39 3 from e]
    exact nodeCount39 I inputs 3
  | 45 => by
    have e : C7DAG.tokenWeight 45 = nodeWeight 39 1 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (45 : Fin 87)) = nodeWeight 39 1 from e]
    exact nodeCount39 I inputs 1
  | 46 => by
    have e : C7DAG.tokenWeight 46 = nodeWeight 149 0 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (46 : Fin 87)) = nodeWeight 149 0 from e]
    exact nodeCount149 I inputs 0
  | 47 => by
    have e : C7DAG.tokenWeight 47 = nodeWeight 158 0 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (47 : Fin 87)) = nodeWeight 158 0 from e]
    exact nodeCount158 I inputs 0
  | 48 => by
    have e : C7DAG.tokenWeight 48 = nodeWeight 223 2 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (48 : Fin 87)) = nodeWeight 223 2 from e]
    exact nodeCount223 I inputs 2
  | 49 => by
    have e : C7DAG.tokenWeight 49 = nodeWeight 166 1 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (49 : Fin 87)) = nodeWeight 166 1 from e]
    exact nodeCount166 I inputs 1
  | 50 => by
    have e : C7DAG.tokenWeight 50 = nodeWeight 158 6 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (50 : Fin 87)) = nodeWeight 158 6 from e]
    exact nodeCount158 I inputs 6
  | 51 => by
    have e : C7DAG.tokenWeight 51 = nodeWeight 158 5 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (51 : Fin 87)) = nodeWeight 158 5 from e]
    exact nodeCount158 I inputs 5
  | 52 => by
    have e : C7DAG.tokenWeight 52 = nodeWeight 173 1 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (52 : Fin 87)) = nodeWeight 173 1 from e]
    exact nodeCount173 I inputs 1
  | 53 => by
    have e : C7DAG.tokenWeight 53 = nodeWeight 226 3 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (53 : Fin 87)) = nodeWeight 226 3 from e]
    exact nodeCount226 I inputs 3
  | 54 => by
    have e : C7DAG.tokenWeight 54 = nodeWeight 163 2 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (54 : Fin 87)) = nodeWeight 163 2 from e]
    exact nodeCount163 I inputs 2
  | 55 => by
    have e : C7DAG.tokenWeight 55 = nodeWeight 188 2 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (55 : Fin 87)) = nodeWeight 188 2 from e]
    exact nodeCount188 I inputs 2
  | 56 => by
    have e : C7DAG.tokenWeight 56 = nodeWeight 229 1 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (56 : Fin 87)) = nodeWeight 229 1 from e]
    exact nodeCount229 I inputs 1
  | 57 => by
    have e : C7DAG.tokenWeight 57 = nodeWeight 176 3 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (57 : Fin 87)) = nodeWeight 176 3 from e]
    exact nodeCount176 I inputs 3
  | 58 => by
    have e : C7DAG.tokenWeight 58 = nodeWeight 181 3 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (58 : Fin 87)) = nodeWeight 181 3 from e]
    exact nodeCount181 I inputs 3
  | 59 => by
    have e : C7DAG.tokenWeight 59 = nodeWeight 149 5 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (59 : Fin 87)) = nodeWeight 149 5 from e]
    exact nodeCount149 I inputs 5
  | 60 => by
    have e : C7DAG.tokenWeight 60 = nodeWeight 260 1 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (60 : Fin 87)) = nodeWeight 260 1 from e]
    exact nodeCount260 I inputs 1
  | 61 => by
    have e : C7DAG.tokenWeight 61 = nodeWeight 149 6 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (61 : Fin 87)) = nodeWeight 149 6 from e]
    exact nodeCount149 I inputs 6
  | 62 => by
    have e : C7DAG.tokenWeight 62 = nodeWeight 232 2 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (62 : Fin 87)) = nodeWeight 232 2 from e]
    exact nodeCount232 I inputs 2
  | 63 => by
    have e : C7DAG.tokenWeight 63 = nodeWeight 263 2 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (63 : Fin 87)) = nodeWeight 263 2 from e]
    exact nodeCount263 I inputs 2
  | 64 => by
    have e : C7DAG.tokenWeight 64 = nodeWeight 48 3 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (64 : Fin 87)) = nodeWeight 48 3 from e]
    exact nodeCount48 I inputs 3
  | 65 => by
    have e : C7DAG.tokenWeight 65 = nodeWeight 48 2 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (65 : Fin 87)) = nodeWeight 48 2 from e]
    exact nodeCount48 I inputs 2
  | 66 => by
    have e : C7DAG.tokenWeight 66 = nodeWeight 70 0 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (66 : Fin 87)) = nodeWeight 70 0 from e]
    exact nodeCount70 I inputs 0
  | 67 => by
    have e : C7DAG.tokenWeight 67 = triWeight (nodeWeight 14) (nodeWeight 32) (nodeWeight 39) 6 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (67 : Fin 87)) = triWeight (nodeWeight 14) (nodeWeight 32) (nodeWeight 39) 6 from e]
    exact tri_card (nd14 I) (nd32 I) (nd39 I) (nodeWeight 14) (nodeWeight 32) (nodeWeight 39) (nodeCount14 I inputs) (nodeCount32 I inputs) (nodeCount39 I inputs) 6
  | 68 => by
    have e : C7DAG.tokenWeight 68 = nodeWeight 97 1 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (68 : Fin 87)) = nodeWeight 97 1 from e]
    exact nodeCount97 I inputs 1
  | 69 => by
    have e : C7DAG.tokenWeight 69 = nodeWeight 52 1 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (69 : Fin 87)) = nodeWeight 52 1 from e]
    exact nodeCount52 I inputs 1
  | 70 => by
    have e : C7DAG.tokenWeight 70 = nodeWeight 70 5 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (70 : Fin 87)) = nodeWeight 70 5 from e]
    exact nodeCount70 I inputs 5
  | 71 => by
    have e : C7DAG.tokenWeight 71 = triWeight (nodeWeight 14) (nodeWeight 32) (nodeWeight 39) 5 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (71 : Fin 87)) = triWeight (nodeWeight 14) (nodeWeight 32) (nodeWeight 39) 5 from e]
    exact tri_card (nd14 I) (nd32 I) (nd39 I) (nodeWeight 14) (nodeWeight 32) (nodeWeight 39) (nodeCount14 I inputs) (nodeCount32 I inputs) (nodeCount39 I inputs) 5
  | 72 => by
    have e : C7DAG.tokenWeight 72 = triWeight (nodeWeight 14) (nodeWeight 32) (nodeWeight 39) 1 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (72 : Fin 87)) = triWeight (nodeWeight 14) (nodeWeight 32) (nodeWeight 39) 1 from e]
    exact tri_card (nd14 I) (nd32 I) (nd39 I) (nodeWeight 14) (nodeWeight 32) (nodeWeight 39) (nodeCount14 I inputs) (nodeCount32 I inputs) (nodeCount39 I inputs) 1
  | 73 => by
    have e : C7DAG.tokenWeight 73 = triWeight (nodeWeight 14) (nodeWeight 32) (nodeWeight 39) 3 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (73 : Fin 87)) = triWeight (nodeWeight 14) (nodeWeight 32) (nodeWeight 39) 3 from e]
    exact tri_card (nd14 I) (nd32 I) (nd39 I) (nodeWeight 14) (nodeWeight 32) (nodeWeight 39) (nodeCount14 I inputs) (nodeCount32 I inputs) (nodeCount39 I inputs) 3
  | 74 => by
    have e : C7DAG.tokenWeight 74 = triWeight (nodeWeight 14) (nodeWeight 32) (nodeWeight 39) 2 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (74 : Fin 87)) = triWeight (nodeWeight 14) (nodeWeight 32) (nodeWeight 39) 2 from e]
    exact tri_card (nd14 I) (nd32 I) (nd39 I) (nodeWeight 14) (nodeWeight 32) (nodeWeight 39) (nodeCount14 I inputs) (nodeCount32 I inputs) (nodeCount39 I inputs) 2
  | 75 => by
    have e : C7DAG.tokenWeight 75 = nodeWeight 257 1 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (75 : Fin 87)) = nodeWeight 257 1 from e]
    exact nodeCount257 I inputs 1
  | 76 => by
    have e : C7DAG.tokenWeight 76 = nodeWeight 220 1 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (76 : Fin 87)) = nodeWeight 220 1 from e]
    exact nodeCount220 I inputs 1
  | 77 => by
    have e : C7DAG.tokenWeight 77 = nodeWeight 45 6 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (77 : Fin 87)) = nodeWeight 45 6 from e]
    exact nodeCount45 I inputs 6
  | 78 => by
    have e : C7DAG.tokenWeight 78 = nodeWeight 195 1 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (78 : Fin 87)) = nodeWeight 195 1 from e]
    exact nodeCount195 I inputs 1
  | 79 => by
    have e : C7DAG.tokenWeight 79 = nodeWeight 235 1 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (79 : Fin 87)) = nodeWeight 235 1 from e]
    exact nodeCount235 I inputs 1
  | 80 => by
    have e : C7DAG.tokenWeight 80 = nodeWeight 78 6 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (80 : Fin 87)) = nodeWeight 78 6 from e]
    exact nodeCount78 I inputs 6
  | 81 => by
    have e : C7DAG.tokenWeight 81 = nodeWeight 78 0 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (81 : Fin 87)) = nodeWeight 78 0 from e]
    exact nodeCount78 I inputs 0
  | 82 => by
    have e : C7DAG.tokenWeight 82 = nodeWeight 45 0 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (82 : Fin 87)) = nodeWeight 45 0 from e]
    exact nodeCount45 I inputs 0
  | 83 => by
    have e : C7DAG.tokenWeight 83 = nodeWeight 140 0 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (83 : Fin 87)) = nodeWeight 140 0 from e]
    exact nodeCount140 I inputs 0
  | 84 => by
    have e : C7DAG.tokenWeight 84 = nodeWeight 140 5 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (84 : Fin 87)) = nodeWeight 140 5 from e]
    exact nodeCount140 I inputs 5
  | 85 => by
    have e : C7DAG.tokenWeight 85 = nodeWeight 136 6 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (85 : Fin 87)) = nodeWeight 136 6 from e]
    exact nodeCount136 I inputs 6
  | 86 => by
    have e : C7DAG.tokenWeight 86 = nodeWeight 136 0 := by decide +kernel
    rw [show C7DAG.tokenWeight (Fin.val (86 : Fin 87)) = nodeWeight 136 0 from e]
    exact nodeCount136 I inputs 0
  | ⟨x+87,h⟩ => False.elim (by omega)

#print axioms token_counts
end C7Rec
