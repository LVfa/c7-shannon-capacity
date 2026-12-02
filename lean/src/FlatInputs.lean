/- Generated from the released rectangle program; kernel-checked. SPDX-License-Identifier: MIT -/
import OrdinaryView
import CardInputs
import Side3
import Side4
import Side5
import Side6
import Side7
import Side8
import Side9
namespace C7Parity
open C7Rec C7Sides
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

def flatWith (ten : Side 10) : (n : Nat) → Side n
  | 10 => ten
  | 15 => mkSide 3 F3.rows (entries_pw 3 F3.rows F3.separated)
  | 20 => mkSide 4 F4.rows (entries_pw 4 F4.rows F4.separated)
  | 25 => mkSide 5 F5.rows (entries_pw 5 F5.rows F5.separated)
  | 30 => mkSide 6 F6.rows (entries_pw 6 F6.rows F6.separated)
  | 35 => mkSide 7 F7.rows (entries_pw 7 F7.rows F7.separated)
  | 40 => mkSide 8 F8.rows (entries_pw 8 F8.rows F8.separated)
  | 45 => mkSide 9 F9.rows (entries_pw 9 F9.rows F9.separated)
  | _ => ⟨fun _ => False,fun _ _ h => h.elim⟩
def inputsWith (ten : Side 10) : Inputs := ⟨C7Geo.seed,flatWith ten⟩

def TenCorrect (ten : Side 10) : Prop := ∀ (t : Tree), t.blocks = 2 → ∀ f : Bool,
  Count (part ten (physRowAt 10 t .n) f) (flatPartSize 2 f)

theorem count3 (ten : Side 10) (t : Tree) (h : t.blocks = 3) (f : Bool) :
    Count (part (flatWith ten 15) (physRowAt 15 t .n) f) (flatPartSize 3 f) := by
  exact bookPartCount_of_counts t 3 h F3.rows (entries_pw 3 F3.rows F3.separated) f F3.counts

theorem count4 (ten : Side 10) (t : Tree) (h : t.blocks = 4) (f : Bool) :
    Count (part (flatWith ten 20) (physRowAt 20 t .n) f) (flatPartSize 4 f) := by
  exact bookPartCount_of_counts t 4 h F4.rows (entries_pw 4 F4.rows F4.separated) f F4.counts

theorem count5 (ten : Side 10) (t : Tree) (h : t.blocks = 5) (f : Bool) :
    Count (part (flatWith ten 25) (physRowAt 25 t .n) f) (flatPartSize 5 f) := by
  exact bookPartCount_of_counts t 5 h F5.rows (entries_pw 5 F5.rows F5.separated) f F5.counts

theorem count6 (ten : Side 10) (t : Tree) (h : t.blocks = 6) (f : Bool) :
    Count (part (flatWith ten 30) (physRowAt 30 t .n) f) (flatPartSize 6 f) := by
  exact bookPartCount_of_counts t 6 h F6.rows (entries_pw 6 F6.rows F6.separated) f F6.counts

theorem count7 (ten : Side 10) (t : Tree) (h : t.blocks = 7) (f : Bool) :
    Count (part (flatWith ten 35) (physRowAt 35 t .n) f) (flatPartSize 7 f) := by
  exact bookPartCount_of_counts t 7 h F7.rows (entries_pw 7 F7.rows F7.separated) f F7.counts

theorem count8 (ten : Side 10) (t : Tree) (h : t.blocks = 8) (f : Bool) :
    Count (part (flatWith ten 40) (physRowAt 40 t .n) f) (flatPartSize 8 f) := by
  exact bookPartCount_of_counts t 8 h F8.rows (entries_pw 8 F8.rows F8.separated) f F8.counts

theorem count9 (ten : Side 10) (t : Tree) (h : t.blocks = 9) (f : Bool) :
    Count (part (flatWith ten 45) (physRowAt 45 t .n) f) (flatPartSize 9 f) := by
  exact bookPartCount_of_counts t 9 h F9.rows (entries_pw 9 F9.rows F9.separated) f F9.counts

def tree0 : Tree := .leaf
theorem v0 (ten : Side 10) : View (nd0 (inputsWith ten)) tree0 :=
  view_seed

def tree1 : Tree := .flip tree0
theorem v1 (ten : Side 10) : View (nd1 (inputsWith ten)) tree1 :=
  view_flip (v0 ten)

def tree2 : Tree := .prod tree1 tree0
theorem v2 (ten : Side 10) : View (nd2 (inputsWith ten)) tree2 :=
  view_product (v1 ten) (v0 ten)

def tree3 : Tree := .prod tree2 tree0
theorem v3 (ten : Side 10) : View (nd3 (inputsWith ten)) tree3 :=
  view_product (v2 ten) (v0 ten)

def tree4 : Tree := .prod tree3 tree0
theorem v4 (ten : Side 10) : View (nd4 (inputsWith ten)) tree4 :=
  view_product (v3 ten) (v0 ten)

def tree5 : Tree := .prod tree4 tree1
theorem v5 (ten : Side 10) : View (nd5 (inputsWith ten)) tree5 :=
  view_product (v4 ten) (v1 ten)

def tree6 : Tree := .prod tree5 tree0
theorem v6 (ten : Side 10) : View (nd6 (inputsWith ten)) tree6 :=
  view_product (v5 ten) (v0 ten)

def tree7 : Tree := .prod tree6 tree1
theorem v7 (ten : Side 10) : View (nd7 (inputsWith ten)) tree7 :=
  view_product (v6 ten) (v1 ten)

def tree15 : Tree := .flip tree2
theorem v15 (ten : Side 10) : View (nd15 (inputsWith ten)) tree15 :=
  view_flip (v2 ten)

def tree16 : Tree := .prod tree2 tree15
theorem v16 (ten : Side 10) : View (nd16 (inputsWith ten)) tree16 :=
  view_product (v2 ten) (v15 ten)

def tree17 : Tree := .prod tree16 tree15
theorem v17 (ten : Side 10) : View (nd17 (inputsWith ten)) tree17 :=
  view_product (v16 ten) (v15 ten)

def tree18 : Tree := .flip tree3
theorem v18 (ten : Side 10) : View (nd18 (inputsWith ten)) tree18 :=
  view_flip (v3 ten)

def tree19 : Tree := .prod tree17 tree18
theorem v19 (ten : Side 10) : View (nd19 (inputsWith ten)) tree19 :=
  view_product (v17 ten) (v18 ten)

def tree20 : Tree := .prod tree4 tree0
theorem v20 (ten : Side 10) : View (nd20 (inputsWith ten)) tree20 :=
  view_product (v4 ten) (v0 ten)

def tree21 : Tree := .prod tree20 tree0
theorem v21 (ten : Side 10) : View (nd21 (inputsWith ten)) tree21 :=
  view_product (v20 ten) (v0 ten)

def tree33 : Tree := .prod tree21 tree0
theorem v33 (ten : Side 10) : View (nd33 (inputsWith ten)) tree33 :=
  view_product (v21 ten) (v0 ten)

def tree34 : Tree := .prod tree33 tree0
theorem v34 (ten : Side 10) : View (nd34 (inputsWith ten)) tree34 :=
  view_product (v33 ten) (v0 ten)

def tree35 : Tree := .prod tree34 tree0
theorem v35 (ten : Side 10) : View (nd35 (inputsWith ten)) tree35 :=
  view_product (v34 ten) (v0 ten)

def tree61 : Tree := .prod tree0 tree1
theorem v61 (ten : Side 10) : View (nd61 (inputsWith ten)) tree61 :=
  view_product (v0 ten) (v1 ten)

def tree62 : Tree := .prod tree61 tree1
theorem v62 (ten : Side 10) : View (nd62 (inputsWith ten)) tree62 :=
  view_product (v61 ten) (v1 ten)

def tree65 : Tree := .prod tree0 tree0
theorem v65 (ten : Side 10) : View (nd65 (inputsWith ten)) tree65 :=
  view_product (v0 ten) (v0 ten)

def tree66 : Tree := .prod tree65 tree0
theorem v66 (ten : Side 10) : View (nd66 (inputsWith ten)) tree66 :=
  view_product (v65 ten) (v0 ten)

def tree71 : Tree := .prod tree66 tree0
theorem v71 (ten : Side 10) : View (nd71 (inputsWith ten)) tree71 :=
  view_product (v66 ten) (v0 ten)

def tree72 : Tree := .prod tree71 tree0
theorem v72 (ten : Side 10) : View (nd72 (inputsWith ten)) tree72 :=
  view_product (v71 ten) (v0 ten)

def tree73 : Tree := .prod tree72 tree0
theorem v73 (ten : Side 10) : View (nd73 (inputsWith ten)) tree73 :=
  view_product (v72 ten) (v0 ten)

def tree141 : Tree := .prod tree21 tree1
theorem v141 (ten : Side 10) : View (nd141 (inputsWith ten)) tree141 :=
  view_product (v21 ten) (v1 ten)

def tree155 : Tree := .prod tree33 tree15
theorem v155 (ten : Side 10) : View (nd155 (inputsWith ten)) tree155 :=
  view_product (v33 ten) (v15 ten)

def tree236 : Tree := .prod tree4 tree15
theorem v236 (ten : Side 10) : View (nd236 (inputsWith ten)) tree236 :=
  view_product (v4 ten) (v15 ten)

def tree237 : Tree := .prod tree236 tree18
theorem v237 (ten : Side 10) : View (nd237 (inputsWith ten)) tree237 :=
  view_product (v236 ten) (v18 ten)

theorem operand2 (ten : Side 10) (ht : TenCorrect ten) (f : Bool) :
    Count (part ((inputsWith ten).flat 10) ((nd2 (inputsWith ten)).sets 1) f) (flatPartSize 2 f) := by
  rw [(v2 ten).neutral]
  exact ht tree2 rfl f

theorem operand3 (ten : Side 10) (f : Bool) :
    Count (part ((inputsWith ten).flat 15) ((nd3 (inputsWith ten)).sets 1) f) (flatPartSize 3 f) := by
  rw [(v3 ten).neutral]
  exact count3 ten tree3 rfl f

theorem operand4 (ten : Side 10) (f : Bool) :
    Count (part ((inputsWith ten).flat 20) ((nd4 (inputsWith ten)).sets 1) f) (flatPartSize 4 f) := by
  rw [(v4 ten).neutral]
  exact count4 ten tree4 rfl f

theorem operand5 (ten : Side 10) (f : Bool) :
    Count (part ((inputsWith ten).flat 25) ((nd5 (inputsWith ten)).sets 1) f) (flatPartSize 5 f) := by
  rw [(v5 ten).neutral]
  exact count5 ten tree5 rfl f

theorem operand6 (ten : Side 10) (f : Bool) :
    Count (part ((inputsWith ten).flat 30) ((nd6 (inputsWith ten)).sets 1) f) (flatPartSize 6 f) := by
  rw [(v6 ten).neutral]
  exact count6 ten tree6 rfl f

theorem operand7 (ten : Side 10) (f : Bool) :
    Count (part ((inputsWith ten).flat 35) ((nd7 (inputsWith ten)).sets 1) f) (flatPartSize 7 f) := by
  rw [(v7 ten).neutral]
  exact count7 ten tree7 rfl f

theorem operand16 (ten : Side 10) (f : Bool) :
    Count (part ((inputsWith ten).flat 20) ((nd16 (inputsWith ten)).sets 1) f) (flatPartSize 4 f) := by
  rw [(v16 ten).neutral]
  exact count4 ten tree16 rfl f

theorem operand17 (ten : Side 10) (f : Bool) :
    Count (part ((inputsWith ten).flat 30) ((nd17 (inputsWith ten)).sets 1) f) (flatPartSize 6 f) := by
  rw [(v17 ten).neutral]
  exact count6 ten tree17 rfl f

theorem operand19 (ten : Side 10) (f : Bool) :
    Count (part ((inputsWith ten).flat 45) ((nd19 (inputsWith ten)).sets 1) f) (flatPartSize 9 f) := by
  rw [(v19 ten).neutral]
  exact count9 ten tree19 rfl f

theorem operand20 (ten : Side 10) (f : Bool) :
    Count (part ((inputsWith ten).flat 25) ((nd20 (inputsWith ten)).sets 1) f) (flatPartSize 5 f) := by
  rw [(v20 ten).neutral]
  exact count5 ten tree20 rfl f

theorem operand21 (ten : Side 10) (f : Bool) :
    Count (part ((inputsWith ten).flat 30) ((nd21 (inputsWith ten)).sets 1) f) (flatPartSize 6 f) := by
  rw [(v21 ten).neutral]
  exact count6 ten tree21 rfl f

theorem operand33 (ten : Side 10) (f : Bool) :
    Count (part ((inputsWith ten).flat 35) ((nd33 (inputsWith ten)).sets 1) f) (flatPartSize 7 f) := by
  rw [(v33 ten).neutral]
  exact count7 ten tree33 rfl f

theorem operand34 (ten : Side 10) (f : Bool) :
    Count (part ((inputsWith ten).flat 40) ((nd34 (inputsWith ten)).sets 1) f) (flatPartSize 8 f) := by
  rw [(v34 ten).neutral]
  exact count8 ten tree34 rfl f

theorem operand35 (ten : Side 10) (f : Bool) :
    Count (part ((inputsWith ten).flat 45) ((nd35 (inputsWith ten)).sets 1) f) (flatPartSize 9 f) := by
  rw [(v35 ten).neutral]
  exact count9 ten tree35 rfl f

theorem operand61 (ten : Side 10) (ht : TenCorrect ten) (f : Bool) :
    Count (part ((inputsWith ten).flat 10) ((nd61 (inputsWith ten)).sets 1) f) (flatPartSize 2 f) := by
  rw [(v61 ten).neutral]
  exact ht tree61 rfl f

theorem operand62 (ten : Side 10) (f : Bool) :
    Count (part ((inputsWith ten).flat 15) ((nd62 (inputsWith ten)).sets 1) f) (flatPartSize 3 f) := by
  rw [(v62 ten).neutral]
  exact count3 ten tree62 rfl f

theorem operand65 (ten : Side 10) (ht : TenCorrect ten) (f : Bool) :
    Count (part ((inputsWith ten).flat 10) ((nd65 (inputsWith ten)).sets 1) f) (flatPartSize 2 f) := by
  rw [(v65 ten).neutral]
  exact ht tree65 rfl f

theorem operand66 (ten : Side 10) (f : Bool) :
    Count (part ((inputsWith ten).flat 15) ((nd66 (inputsWith ten)).sets 1) f) (flatPartSize 3 f) := by
  rw [(v66 ten).neutral]
  exact count3 ten tree66 rfl f

theorem operand71 (ten : Side 10) (f : Bool) :
    Count (part ((inputsWith ten).flat 20) ((nd71 (inputsWith ten)).sets 1) f) (flatPartSize 4 f) := by
  rw [(v71 ten).neutral]
  exact count4 ten tree71 rfl f

theorem operand72 (ten : Side 10) (f : Bool) :
    Count (part ((inputsWith ten).flat 25) ((nd72 (inputsWith ten)).sets 1) f) (flatPartSize 5 f) := by
  rw [(v72 ten).neutral]
  exact count5 ten tree72 rfl f

theorem operand73 (ten : Side 10) (f : Bool) :
    Count (part ((inputsWith ten).flat 30) ((nd73 (inputsWith ten)).sets 1) f) (flatPartSize 6 f) := by
  rw [(v73 ten).neutral]
  exact count6 ten tree73 rfl f

theorem operand141 (ten : Side 10) (f : Bool) :
    Count (part ((inputsWith ten).flat 35) ((nd141 (inputsWith ten)).sets 1) f) (flatPartSize 7 f) := by
  rw [(v141 ten).neutral]
  exact count7 ten tree141 rfl f

theorem operand155 (ten : Side 10) (f : Bool) :
    Count (part ((inputsWith ten).flat 45) ((nd155 (inputsWith ten)).sets 1) f) (flatPartSize 9 f) := by
  rw [(v155 ten).neutral]
  exact count9 ten tree155 rfl f

theorem operand236 (ten : Side 10) (f : Bool) :
    Count (part ((inputsWith ten).flat 30) ((nd236 (inputsWith ten)).sets 1) f) (flatPartSize 6 f) := by
  rw [(v236 ten).neutral]
  exact count6 ten tree236 rfl f

theorem operand237 (ten : Side 10) (f : Bool) :
    Count (part ((inputsWith ten).flat 45) ((nd237 (inputsWith ten)).sets 1) f) (flatPartSize 9 f) := by
  rw [(v237 ten).neutral]
  exact count9 ten tree237 rfl f

end C7Parity
#print axioms C7Parity.operand35
#print axioms C7Parity.operand61
