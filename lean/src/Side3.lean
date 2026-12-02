/- CC BY 4.0 data from Emirhan Inan, adapted by LVfa. The Python transcription
   changes representation only; supplied separation tables and counts are rechecked. -/
import SideCore
namespace C7Sides
namespace F3
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
def hit0 (a : Letter) : Nat :=
  match a.val with
  | 0 => 0x7
  | 1 => 0x70
  | 2 => 0x180
  | 3 => 0x1e00
  | 4 => 0x0
  | 5 => 0xe000
  | 6 => 0x1f0000
  | _ => 0x8
def miss0 (a : Letter) : Nat :=
  match a.val with
  | 0 => 0x1fff
  | 1 => 0x7f
  | 2 => 0x1f0187
  | 3 => 0xfe07
  | 4 => 0x1fff88
  | 5 => 0x1ffe00
  | 6 => 0x1fe188
  | _ => 0x1f007f
def c0 : Column := ⟨hit0,miss0⟩
def hit1 (a : Letter) : Nat :=
  match a.val with
  | 0 => 0x10001
  | 1 => 0x2208
  | 2 => 0xc0002
  | 3 => 0xc004
  | 4 => 0x0
  | 5 => 0x100510
  | 6 => 0x1860
  | _ => 0x20080
def miss1 (a : Letter) : Nat :=
  match a.val with
  | 0 => 0xfe28f
  | 1 => 0x32289
  | 2 => 0xd1863
  | 3 => 0x11c515
  | 4 => 0x1eddf6
  | 5 => 0x10dd74
  | 6 => 0x1e1df2
  | _ => 0x33ae9
def c1 : Column := ⟨hit1,miss1⟩
def hit2 (a : Letter) : Nat :=
  match a.val with
  | 0 => 0x101
  | 1 => 0x4820
  | 2 => 0x10410
  | 3 => 0x8b040
  | 4 => 0x0
  | 5 => 0x8c
  | 6 => 0x100202
  | _ => 0x60000
def miss2 (a : Letter) : Nat :=
  match a.val with
  | 0 => 0xffd71
  | 1 => 0x64921
  | 2 => 0x110713
  | 3 => 0x8b1cd
  | 4 => 0x1fb6de
  | 5 => 0x18b2ce
  | 6 => 0x17069e
  | _ => 0x164b23
def c2 : Column := ⟨hit2,miss2⟩
def cols : List Column := [c0,c1,c2]
def u : Nat := 0x1fffff
theorem good : ∀ c ∈ cols, c.Good := by
  have h : cols.all (fun c => decide c.Good) = true := by decide +kernel
  intro c hc
  exact of_decide_eq_true (List.all_eq_true.mp h c hc)
def b0 : Book := .leaf [0,400,344,335,169,113,241,378,42,395,171,115,243,205,93,221,134,510,470,214,430]
theorem b0_rows : b0.checked cols u 0 = true := by decide +kernel
theorem b0_hist : b0.count 3 = ⟨0,34505952,12845591,2144472⟩ := by decide +kernel
abbrev rows := b0
theorem size_eq : rows.size = 21 := by decide +kernel
theorem separated (i j : Fin rows.size) (hne : i ≠ j) :
    WordSep 3 (rows.wordAt i) (rows.wordAt j) := book_separated good b0_rows i j hne
theorem counts : (rows.count 3).total = sideJ 3 ∧ (rows.count 3).avoid = sideQ 3 := by
  rw [b0_hist]
  decide +kernel
end F3
end C7Sides
