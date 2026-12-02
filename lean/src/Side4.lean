/- CC BY 4.0 data from Emirhan Inan, adapted by LVfa. The Python transcription
   changes representation only; supplied separation tables and counts are rechecked. -/
import SideCore
namespace C7Sides
namespace F4
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
def hit0 (a : Letter) : Nat :=
  match a.val with
  | 0 => 0x1c0060
  | 1 => 0x3fe00708
  | 2 => 0xf80001880
  | 3 => 0x7f00001e010
  | 4 => 0x0
  | 5 => 0x3f80000000002
  | 6 => 0x7fc000000020000
  | _ => 0x40000005
def miss0 (a : Letter) : Nat :=
  match a.val with
  | 0 => 0x7fffffdfffd
  | 1 => 0x7ffc076d
  | 2 => 0x7fc000f801e18e0
  | 3 => 0x3fff0001de072
  | 4 => 0x7ffffffc003f897
  | 5 => 0x7fffff00003e012
  | 6 => 0x7fff80fc0021887
  | _ => 0x7fc00007ffe076d
def c0 : Column := ⟨hit0,miss0⟩
def hit1 (a : Letter) : Nat :=
  match a.val with
  | 0 => 0xc0000000c0000
  | 1 => 0x2019f180e00904
  | 2 => 0xc0600000120060
  | 3 => 0x10186020700729a
  | 4 => 0x0
  | 5 => 0x408000401
  | 6 => 0x602000870018000
  | _ => 0x10000000000000
def miss1 (a : Letter) : Nat :=
  match a.val with
  | 0 => 0x1fdfff387fe7bfe
  | 1 => 0x3c19f180ec0904
  | 2 => 0x6ce6008701f8060
  | 3 => 0x10d86060f0c769b
  | 4 => 0x7d3e60e7f13f6fb
  | 5 => 0x703860e7f01f69b
  | 6 => 0x6d2600c78138461
  | _ => 0x63e19f9f0ed8904
def c1 : Column := ⟨hit1,miss1⟩
def hit2 (a : Letter) : Nat :=
  match a.val with
  | 0 => 0x4000488a0
  | 1 => 0x2d18a1019000001
  | 2 => 0x8202022002004
  | 3 => 0x54400002050a
  | 4 => 0x0
  | 5 => 0x120000380191040
  | 6 => 0x402018844c04210
  | _ => 0x4000000200000
def miss2 (a : Letter) : Nat :=
  match a.val with
  | 0 => 0x2ddfe743b26adaf
  | 1 => 0x2d58a14192488a1
  | 2 => 0x40a21ac66c4eab4
  | 3 => 0x1205447801f9dea
  | 4 => 0x52e75ebe6fb775e
  | 5 => 0x52255cbc4db575a
  | 6 => 0x52e21abe6f97254
  | _ => 0x6d78b9c5de4cab1
def c2 : Column := ⟨hit2,miss2⟩
def hit3 (a : Letter) : Nat :=
  match a.val with
  | 0 => 0x8100420068402
  | 1 => 0x450808080501211
  | 2 => 0x4000810090000
  | 3 => 0x8309030c804040
  | 4 => 0x0
  | 5 => 0x4440000009a8
  | 6 => 0x320223043202004
  | _ => 0x0
def miss3 (a : Letter) : Nat :=
  match a.val with
  | 0 => 0x4df998fbcdfd653
  | 1 => 0x4589084a0569613
  | 2 => 0x32c323c732fa406
  | 3 => 0x8b5d472c86cdea
  | 4 => 0x3a76f7b5fa969ec
  | 5 => 0x3a36f734fa069ec
  | 6 => 0x3246678532929ac
  | _ => 0x778b2b4e376b617
def c3 : Column := ⟨hit3,miss3⟩
def cols : List Column := [c0,c1,c2,c3]
def u : Nat := 0x7ffffffffffffff
theorem good : ∀ c ∈ cols, c.Good := by
  have h : cols.all (fun c => decide c.Good) = true := by decide +kernel
  intro c hc
  exact of_decide_eq_true (List.all_eq_true.mp h c hc)
def b0 : Book := .leaf [623,221,3215,2777,923,2576,1872,2586,2761,921,233,2570,858,3227,1947,51,1395,214,0,1344,848,3529,905,1929,3161,3225,1945,1641,1137,177,3511,842,1866,1882,42,1458,3147,3211,2763,907,1931,3163,2779,1613,205,3221,2773,605,1629,1973,1478,134,638,3406,598,1622,3422,3190,950]
theorem b0_rows : b0.checked cols u 0 = true := by decide +kernel
theorem b0_hist : b0.count 4 = ⟨0,11504210657,5419732352,1261437024⟩ := by decide +kernel
abbrev rows := b0
theorem size_eq : rows.size = 59 := by decide +kernel
theorem separated (i j : Fin rows.size) (hne : i ≠ j) :
    WordSep 4 (rows.wordAt i) (rows.wordAt j) := book_separated good b0_rows i j hne
theorem counts : (rows.count 4).total = sideJ 4 ∧ (rows.count 4).avoid = sideQ 4 := by
  rw [b0_hist]
  decide +kernel
end F4
end C7Sides
