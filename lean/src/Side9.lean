/- CC BY 4.0 data from Emirhan Inan, adapted by LVfa. The Python transcription
   changes representation only; supplied separation tables and counts are rechecked. -/
import Side9Leaf00
import Side9Leaf01
import Side9Leaf02
import Side9Leaf03
import Side9Leaf04
import Side9Leaf05
import Side9Leaf06
import Side9Leaf07
import Side9Leaf08
import Side9Leaf09
import Side9Leaf10
import Side9Leaf11
import Side9Leaf12
import Side9Leaf13
import Side9Leaf14
import Side9Leaf15
import Side9Leaf16
import Side9Leaf17
import Side9Leaf18
import Side9Leaf19
import Side9Leaf20
import Side9Leaf21
import Side9Leaf22
import Side9Leaf23
import Side9Leaf24
namespace C7Sides
namespace F9
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
def g0_0 : Book := .merge b0 b1
theorem g0_0_rows : g0_0.checked cols u 0 = true :=
  Bool.and_eq_true_iff.mpr ⟨b0_rows, b1_rows⟩
theorem g0_0_hist : g0_0.count 9 = ⟨0,55028824302117566633464,44115293083978845861455,1048858166752871794104⟩ := by
  change (b0.count 9).add (b1.count 9) = _
  rw [b0_hist, b1_hist]
  rfl
def g0_1 : Book := .merge b2 b3
theorem g0_1_rows : g0_1.checked cols u 192 = true :=
  Bool.and_eq_true_iff.mpr ⟨b2_rows, b3_rows⟩
theorem g0_1_hist : g0_1.count 9 = ⟨0,296970158030848,296902369001472,2234867851646798000⟩ := by
  change (b2.count 9).add (b3.count 9) = _
  rw [b2_hist, b3_hist]
  rfl
def g0_2 : Book := .merge b4 b5
theorem g0_2_rows : g0_2.checked cols u 384 = true :=
  Bool.and_eq_true_iff.mpr ⟨b4_rows, b5_rows⟩
theorem g0_2_hist : g0_2.count 9 = ⟨0,131072,393216,100826518393886221352⟩ := by
  change (b4.count 9).add (b5.count 9) = _
  rw [b4_hist, b5_hist]
  rfl
def g0_3 : Book := .merge b6 b7
theorem g0_3_rows : g0_3.checked cols u 576 = true :=
  Bool.and_eq_true_iff.mpr ⟨b6_rows, b7_rows⟩
theorem g0_3_hist : g0_3.count 9 = ⟨0,3985532977152,11168687652864,22326529030732143904⟩ := by
  change (b6.count 9).add (b7.count 9) = _
  rw [b6_hist, b7_hist]
  rfl
def g0_4 : Book := .merge b8 b9
theorem g0_4_rows : g0_4.checked cols u 768 = true :=
  Bool.and_eq_true_iff.mpr ⟨b8_rows, b9_rows⟩
theorem g0_4_hist : g0_4.count 9 = ⟨0,17833043295782912,22579394802890752,34549736814367998592⟩ := by
  change (b8.count 9).add (b9.count 9) = _
  rw [b8_hist, b9_hist]
  rfl
def g0_5 : Book := .merge b10 b11
theorem g0_5_rows : g0_5.checked cols u 960 = true :=
  Bool.and_eq_true_iff.mpr ⟨b10_rows, b11_rows⟩
theorem g0_5_hist : g0_5.count 9 = ⟨0,1941972597675041024,2796818144210263808,99432465599975682272⟩ := by
  change (b10.count 9).add (b11.count 9) = _
  rw [b10_hist, b11_hist]
  rfl
def g0_6 : Book := .merge b12 b13
theorem g0_6_rows : g0_6.checked cols u 1152 = true :=
  Bool.and_eq_true_iff.mpr ⟨b12_rows, b13_rows⟩
theorem g0_6_hist : g0_6.count 9 = ⟨0,18188135963493566912,24145418786639919680,560203401116918121664⟩ := by
  change (b12.count 9).add (b13.count 9) = _
  rw [b12_hist, b13_hist]
  rfl
def g0_7 : Book := .merge b14 b15
theorem g0_7_rows : g0_7.checked cols u 1344 = true :=
  Bool.and_eq_true_iff.mpr ⟨b14_rows, b15_rows⟩
theorem g0_7_hist : g0_7.count 9 = ⟨0,133660349850039296,388077737774951424,193761066890624467968⟩ := by
  change (b14.count 9).add (b15.count 9) = _
  rw [b14_hist, b15_hist]
  rfl
def g0_8 : Book := .merge b16 b17
theorem g0_8_rows : g0_8.checked cols u 1536 = true :=
  Bool.and_eq_true_iff.mpr ⟨b16_rows, b17_rows⟩
theorem g0_8_hist : g0_8.count 9 = ⟨0,51230205788160,146171256913920,27421905256730597760⟩ := by
  change (b16.count 9).add (b17.count 9) = _
  rw [b16_hist, b17_hist]
  rfl
def g0_9 : Book := .merge b18 b19
theorem g0_9_rows : g0_9.checked cols u 1728 = true :=
  Bool.and_eq_true_iff.mpr ⟨b18_rows, b19_rows⟩
theorem g0_9_hist : g0_9.count 9 = ⟨0,1859427169399808,1810765813877760,2954584854290590368⟩ := by
  change (b18.count 9).add (b19.count 9) = _
  rw [b18_hist, b19_hist]
  rfl
def g0_10 : Book := .merge b20 b21
theorem g0_10_rows : g0_10.checked cols u 1920 = true :=
  Bool.and_eq_true_iff.mpr ⟨b20_rows, b21_rows⟩
theorem g0_10_hist : g0_10.count 9 = ⟨0,1201959959296334080,2067315708377531136,147762102170764786656⟩ := by
  change (b20.count 9).add (b21.count 9) = _
  rw [b20_hist, b21_hist]
  rfl
def g0_11 : Book := .merge b22 b23
theorem g0_11_rows : g0_11.checked cols u 2112 = true :=
  Bool.and_eq_true_iff.mpr ⟨b22_rows, b23_rows⟩
theorem g0_11_hist : g0_11.count 9 = ⟨0,1948213054659027840,2802447852534560896,167054876115426062304⟩ := by
  change (b22.count 9).add (b23.count 9) = _
  rw [b22_hist, b23_hist]
  rfl
def g0_12 : Book := .merge b24 b25
theorem g0_12_rows : g0_12.checked cols u 2304 = true :=
  Bool.and_eq_true_iff.mpr ⟨b24_rows, b25_rows⟩
theorem g0_12_hist : g0_12.count 9 = ⟨0,3350428079616000,8367616914427904,274064353110909084304⟩ := by
  change (b24.count 9).add (b25.count 9) = _
  rw [b24_hist, b25_hist]
  rfl
def g0_13 : Book := .merge b26 b27
theorem g0_13_rows : g0_13.checked cols u 2496 = true :=
  Bool.and_eq_true_iff.mpr ⟨b26_rows, b27_rows⟩
theorem g0_13_hist : g0_13.count 9 = ⟨0,4037125010317097792,5683121646972882112,212036669963039187264⟩ := by
  change (b26.count 9).add (b27.count 9) = _
  rw [b26_hist, b27_hist]
  rfl
def g0_14 : Book := .merge b28 b29
theorem g0_14_rows : g0_14.checked cols u 2688 = true :=
  Bool.and_eq_true_iff.mpr ⟨b28_rows, b29_rows⟩
theorem g0_14_hist : g0_14.count 9 = ⟨0,892416938415623936,1700006280382040320,482561382549438598240⟩ := by
  change (b28.count 9).add (b29.count 9) = _
  rw [b28_hist, b29_hist]
  rfl
def g0_15 : Book := .merge b30 b31
theorem g0_15_rows : g0_15.checked cols u 2880 = true :=
  Bool.and_eq_true_iff.mpr ⟨b30_rows, b31_rows⟩
theorem g0_15_hist : g0_15.count 9 = ⟨0,130528601061381120,379689944454827008,131339512508896742368⟩ := by
  change (b30.count 9).add (b31.count 9) = _
  rw [b30_hist, b31_hist]
  rfl
def g0_16 : Book := .merge b32 b33
theorem g0_16_rows : g0_16.checked cols u 3072 = true :=
  Bool.and_eq_true_iff.mpr ⟨b32_rows, b33_rows⟩
theorem g0_16_hist : g0_16.count 9 = ⟨0,576700458727092736,1051634513623838208,110583720376036571472⟩ := by
  change (b32.count 9).add (b33.count 9) = _
  rw [b32_hist, b33_hist]
  rfl
def g0_17 : Book := .merge b34 b35
theorem g0_17_rows : g0_17.checked cols u 3264 = true :=
  Bool.and_eq_true_iff.mpr ⟨b34_rows, b35_rows⟩
theorem g0_17_hist : g0_17.count 9 = ⟨0,3549937995258804672,4747743440047657536,129070880909183997056⟩ := by
  change (b34.count 9).add (b35.count 9) = _
  rw [b34_hist, b35_hist]
  rfl
def g0_18 : Book := .merge b36 b37
theorem g0_18_rows : g0_18.checked cols u 3456 = true :=
  Bool.and_eq_true_iff.mpr ⟨b36_rows, b37_rows⟩
theorem g0_18_hist : g0_18.count 9 = ⟨0,8297038411309696,12107519435078016,138183986906571254720⟩ := by
  change (b36.count 9).add (b37.count 9) = _
  rw [b36_hist, b37_hist]
  rfl
def g0_19 : Book := .merge b38 b39
theorem g0_19_rows : g0_19.checked cols u 3648 = true :=
  Bool.and_eq_true_iff.mpr ⟨b38_rows, b39_rows⟩
theorem g0_19_hist : g0_19.count 9 = ⟨0,1905927698803368384,2782548411837625664,140952569787166753904⟩ := by
  change (b38.count 9).add (b39.count 9) = _
  rw [b38_hist, b39_hist]
  rfl
def g0_20 : Book := .merge b40 b41
theorem g0_20_rows : g0_20.checked cols u 3840 = true :=
  Bool.and_eq_true_iff.mpr ⟨b40_rows, b41_rows⟩
theorem g0_20_hist : g0_20.count 9 = ⟨0,4077541018653437696,6195121265722837248,507787003863784538960⟩ := by
  change (b40.count 9).add (b41.count 9) = _
  rw [b40_hist, b41_hist]
  rfl
def g0_21 : Book := .merge b42 b43
theorem g0_21_rows : g0_21.checked cols u 4032 = true :=
  Bool.and_eq_true_iff.mpr ⟨b42_rows, b43_rows⟩
theorem g0_21_hist : g0_21.count 9 = ⟨0,64120131995738624,77419365799493120,129817211739041868208⟩ := by
  change (b42.count 9).add (b43.count 9) = _
  rw [b42_hist, b43_hist]
  rfl
def g0_22 : Book := .merge b44 b45
theorem g0_22_rows : g0_22.checked cols u 4224 = true :=
  Bool.and_eq_true_iff.mpr ⟨b44_rows, b45_rows⟩
theorem g0_22_hist : g0_22.count 9 = ⟨0,8974845364369536,12651725058401152,104197133578174702400⟩ := by
  change (b44.count 9).add (b45.count 9) = _
  rw [b44_hist, b45_hist]
  rfl
def g0_23 : Book := .merge b46 b47
theorem g0_23_rows : g0_23.checked cols u 4416 = true :=
  Bool.and_eq_true_iff.mpr ⟨b46_rows, b47_rows⟩
theorem g0_23_hist : g0_23.count 9 = ⟨0,21533698488893440,31126266470760448,282134956295373886880⟩ := by
  change (b46.count 9).add (b47.count 9) = _
  rw [b46_hist, b47_hist]
  rfl
def g0_24 : Book := .merge b48 b49
theorem g0_24_rows : g0_24.checked cols u 4608 = true :=
  Bool.and_eq_true_iff.mpr ⟨b48_rows, b49_rows⟩
theorem g0_24_hist : g0_24.count 9 = ⟨0,5453658083298974016,7509050269339271872,462833067855486650272⟩ := by
  change (b48.count 9).add (b49.count 9) = _
  rw [b48_hist, b49_hist]
  rfl
def g0_25 : Book := .merge b50 b51
theorem g0_25_rows : g0_25.checked cols u 4800 = true :=
  Bool.and_eq_true_iff.mpr ⟨b50_rows, b51_rows⟩
theorem g0_25_hist : g0_25.count 9 = ⟨0,20400863953397248,24680202089110016,19825746383714365440⟩ := by
  change (b50.count 9).add (b51.count 9) = _
  rw [b50_hist, b51_hist]
  rfl
def g0_26 : Book := .merge b52 b53
theorem g0_26_rows : g0_26.checked cols u 4992 = true :=
  Bool.and_eq_true_iff.mpr ⟨b52_rows, b53_rows⟩
theorem g0_26_hist : g0_26.count 9 = ⟨0,149088237142907904,403036613764015104,592631230544767675488⟩ := by
  change (b52.count 9).add (b53.count 9) = _
  rw [b52_hist, b53_hist]
  rfl
def g0_27 : Book := .merge b54 b55
theorem g0_27_rows : g0_27.checked cols u 5184 = true :=
  Bool.and_eq_true_iff.mpr ⟨b54_rows, b55_rows⟩
theorem g0_27_hist : g0_27.count 9 = ⟨0,25287619597351552,29400511433580928,91638644642197598272⟩ := by
  change (b54.count 9).add (b55.count 9) = _
  rw [b54_hist, b55_hist]
  rfl
def g0_28 : Book := .merge b56 b57
theorem g0_28_rows : g0_28.checked cols u 5376 = true :=
  Bool.and_eq_true_iff.mpr ⟨b56_rows, b57_rows⟩
theorem g0_28_hist : g0_28.count 9 = ⟨0,6087388211900416,10216327616958464,269822020496041594912⟩ := by
  change (b56.count 9).add (b57.count 9) = _
  rw [b56_hist, b57_hist]
  rfl
def g0_29 : Book := .merge b58 b59
theorem g0_29_rows : g0_29.checked cols u 5568 = true :=
  Bool.and_eq_true_iff.mpr ⟨b58_rows, b59_rows⟩
theorem g0_29_hist : g0_29.count 9 = ⟨0,317121303016820992,363558277678849792,31522044811399535200⟩ := by
  change (b58.count 9).add (b59.count 9) = _
  rw [b58_hist, b59_hist]
  rfl
def g0_30 : Book := .merge b60 b61
theorem g0_30_rows : g0_30.checked cols u 5760 = true :=
  Bool.and_eq_true_iff.mpr ⟨b60_rows, b61_rows⟩
theorem g0_30_hist : g0_30.count 9 = ⟨0,553414009239009792,1012301353793897984,225784346147625956752⟩ := by
  change (b60.count 9).add (b61.count 9) = _
  rw [b60_hist, b61_hist]
  rfl
def g0_31 : Book := .merge b62 b63
theorem g0_31_rows : g0_31.checked cols u 5952 = true :=
  Bool.and_eq_true_iff.mpr ⟨b62_rows, b63_rows⟩
theorem g0_31_hist : g0_31.count 9 = ⟨0,11294032303124623528,13518920453920620088,100551467730787824104⟩ := by
  change (b62.count 9).add (b63.count 9) = _
  rw [b62_hist, b63_hist]
  rfl
def g0_32 : Book := .merge b64 b65
theorem g0_32_rows : g0_32.checked cols u 6144 = true :=
  Bool.and_eq_true_iff.mpr ⟨b64_rows, b65_rows⟩
theorem g0_32_hist : g0_32.count 9 = ⟨0,1932421768256414336,2800512041073509760,85816511201050549984⟩ := by
  change (b64.count 9).add (b65.count 9) = _
  rw [b64_hist, b65_hist]
  rfl
def g0_33 : Book := .merge b66 b67
theorem g0_33_rows : g0_33.checked cols u 6336 = true :=
  Bool.and_eq_true_iff.mpr ⟨b66_rows, b67_rows⟩
theorem g0_33_hist : g0_33.count 9 = ⟨0,8914262515656694272,23290076409804793344,1482039708655923270624⟩ := by
  change (b66.count 9).add (b67.count 9) = _
  rw [b66_hist, b67_hist]
  rfl
def g0_34 : Book := .merge b68 b69
theorem g0_34_rows : g0_34.checked cols u 6528 = true :=
  Bool.and_eq_true_iff.mpr ⟨b68_rows, b69_rows⟩
theorem g0_34_hist : g0_34.count 9 = ⟨0,242648326820959488,501991265765341952,172685443485886470368⟩ := by
  change (b68.count 9).add (b69.count 9) = _
  rw [b68_hist, b69_hist]
  rfl
def g0_35 : Book := .merge b70 b71
theorem g0_35_rows : g0_35.checked cols u 6720 = true :=
  Bool.and_eq_true_iff.mpr ⟨b70_rows, b71_rows⟩
theorem g0_35_hist : g0_35.count 9 = ⟨0,18027795622098944,22608427137435648,58140734670766215872⟩ := by
  change (b70.count 9).add (b71.count 9) = _
  rw [b70_hist, b71_hist]
  rfl
def g0_36 : Book := .merge b72 b73
theorem g0_36_rows : g0_36.checked cols u 6912 = true :=
  Bool.and_eq_true_iff.mpr ⟨b72_rows, b73_rows⟩
theorem g0_36_hist : g0_36.count 9 = ⟨0,401109471764480,274104762195968,19650255034315379168⟩ := by
  change (b72.count 9).add (b73.count 9) = _
  rw [b72_hist, b73_hist]
  rfl
def g0_37 : Book := .merge b74 b75
theorem g0_37_rows : g0_37.checked cols u 7104 = true :=
  Bool.and_eq_true_iff.mpr ⟨b74_rows, b75_rows⟩
theorem g0_37_hist : g0_37.count 9 = ⟨0,7128878970195811840,19751857994298302976,1170890127146905493600⟩ := by
  change (b74.count 9).add (b75.count 9) = _
  rw [b74_hist, b75_hist]
  rfl
def g0_38 : Book := .merge b76 b77
theorem g0_38_rows : g0_38.checked cols u 7296 = true :=
  Bool.and_eq_true_iff.mpr ⟨b76_rows, b77_rows⟩
theorem g0_38_hist : g0_38.count 9 = ⟨0,3568991471846016,3432032830904704,150112660163669034112⟩ := by
  change (b76.count 9).add (b77.count 9) = _
  rw [b76_hist, b77_hist]
  rfl
def g0_39 : Book := .merge b78 b79
theorem g0_39_rows : g0_39.checked cols u 7488 = true :=
  Bool.and_eq_true_iff.mpr ⟨b78_rows, b79_rows⟩
theorem g0_39_hist : g0_39.count 9 = ⟨0,1395088364244177920,2670123780265323520,271661723192460119792⟩ := by
  change (b78.count 9).add (b79.count 9) = _
  rw [b78_hist, b79_hist]
  rfl
def g0_40 : Book := .merge b80 b81
theorem g0_40_rows : g0_40.checked cols u 7680 = true :=
  Bool.and_eq_true_iff.mpr ⟨b80_rows, b81_rows⟩
theorem g0_40_hist : g0_40.count 9 = ⟨0,37794577986510848,46752846953644032,31469303058411626272⟩ := by
  change (b80.count 9).add (b81.count 9) = _
  rw [b80_hist, b81_hist]
  rfl
def g0_41 : Book := .merge b82 b83
theorem g0_41_rows : g0_41.checked cols u 7872 = true :=
  Bool.and_eq_true_iff.mpr ⟨b82_rows, b83_rows⟩
theorem g0_41_hist : g0_41.count 9 = ⟨0,339070760276227072,688797770374458368,283250931042906887680⟩ := by
  change (b82.count 9).add (b83.count 9) = _
  rw [b82_hist, b83_hist]
  rfl
def g0_42 : Book := .merge b84 b85
theorem g0_42_rows : g0_42.checked cols u 8064 = true :=
  Bool.and_eq_true_iff.mpr ⟨b84_rows, b85_rows⟩
theorem g0_42_hist : g0_42.count 9 = ⟨0,4185207429500416,3638673586786816,219692952734032740528⟩ := by
  change (b84.count 9).add (b85.count 9) = _
  rw [b84_hist, b85_hist]
  rfl
def g0_43 : Book := .merge b86 b87
theorem g0_43_rows : g0_43.checked cols u 8256 = true :=
  Bool.and_eq_true_iff.mpr ⟨b86_rows, b87_rows⟩
theorem g0_43_hist : g0_43.count 9 = ⟨0,60492670710166528,67219099221920768,17758445566147469312⟩ := by
  change (b86.count 9).add (b87.count 9) = _
  rw [b86_hist, b87_hist]
  rfl
def g0_44 : Book := .merge b88 b89
theorem g0_44_rows : g0_44.checked cols u 8448 = true :=
  Bool.and_eq_true_iff.mpr ⟨b88_rows, b89_rows⟩
theorem g0_44_hist : g0_44.count 9 = ⟨0,6367829064714240,10238151036008448,11423889469857769344⟩ := by
  change (b88.count 9).add (b89.count 9) = _
  rw [b88_hist, b89_hist]
  rfl
def g0_45 : Book := .merge b90 b91
theorem g0_45_rows : g0_45.checked cols u 8640 = true :=
  Bool.and_eq_true_iff.mpr ⟨b90_rows, b91_rows⟩
theorem g0_45_hist : g0_45.count 9 = ⟨0,0,0,103903727333113232096⟩ := by
  change (b90.count 9).add (b91.count 9) = _
  rw [b90_hist, b91_hist]
  rfl
def g0_46 : Book := .merge b92 b93
theorem g0_46_rows : g0_46.checked cols u 8832 = true :=
  Bool.and_eq_true_iff.mpr ⟨b92_rows, b93_rows⟩
theorem g0_46_hist : g0_46.count 9 = ⟨0,669319066083328,459661909237760,203905115395899309888⟩ := by
  change (b92.count 9).add (b93.count 9) = _
  rw [b92_hist, b93_hist]
  rfl
def g0_47 : Book := .merge b94 b95
theorem g0_47_rows : g0_47.checked cols u 9024 = true :=
  Bool.and_eq_true_iff.mpr ⟨b94_rows, b95_rows⟩
theorem g0_47_hist : g0_47.count 9 = ⟨0,4853933866776980096,6926993285425390976,412832237730141606720⟩ := by
  change (b94.count 9).add (b95.count 9) = _
  rw [b94_hist, b95_hist]
  rfl
def g0_48 : Book := .merge b96 b97
theorem g0_48_rows : g0_48.checked cols u 9216 = true :=
  Bool.and_eq_true_iff.mpr ⟨b96_rows, b97_rows⟩
theorem g0_48_hist : g0_48.count 9 = ⟨0,2757046285339648,2180441935148032,24962534229680795552⟩ := by
  change (b96.count 9).add (b97.count 9) = _
  rw [b96_hist, b97_hist]
  rfl
def g0_49 : Book := .merge b98 b99
theorem g0_49_rows : g0_49.checked cols u 9408 = true :=
  Bool.and_eq_true_iff.mpr ⟨b98_rows, b99_rows⟩
theorem g0_49_hist : g0_49.count 9 = ⟨0,25885302032353345936,31489172180310062128,292708700093259414416⟩ := by
  change (b98.count 9).add (b99.count 9) = _
  rw [b98_hist, b99_hist]
  rfl
def g0_50 : Book := .merge b100 b101
theorem g0_50_rows : g0_50.checked cols u 9600 = true :=
  Bool.and_eq_true_iff.mpr ⟨b100_rows, b101_rows⟩
theorem g0_50_hist : g0_50.count 9 = ⟨0,11531377649884113408,26327954761435723264,1150548200230877319872⟩ := by
  change (b100.count 9).add (b101.count 9) = _
  rw [b100_hist, b101_hist]
  rfl
def g0_51 : Book := .merge b102 b103
theorem g0_51_rows : g0_51.checked cols u 9792 = true :=
  Bool.and_eq_true_iff.mpr ⟨b102_rows, b103_rows⟩
theorem g0_51_hist : g0_51.count 9 = ⟨0,18073565649188720168,33012750659361309880,1096053690621862167496⟩ := by
  change (b102.count 9).add (b103.count 9) = _
  rw [b102_hist, b103_hist]
  rfl
def g0_52 : Book := .merge b104 b105
theorem g0_52_rows : g0_52.checked cols u 9984 = true :=
  Bool.and_eq_true_iff.mpr ⟨b104_rows, b105_rows⟩
theorem g0_52_hist : g0_52.count 9 = ⟨0,3505822306759318336,4682914088115516608,104179956987069422160⟩ := by
  change (b104.count 9).add (b105.count 9) = _
  rw [b104_hist, b105_hist]
  rfl
def g0_53 : Book := .merge b106 b107
theorem g0_53_rows : g0_53.checked cols u 10176 = true :=
  Bool.and_eq_true_iff.mpr ⟨b106_rows, b107_rows⟩
theorem g0_53_hist : g0_53.count 9 = ⟨0,7090480047623647232,19697496303731068928,928068341003782169216⟩ := by
  change (b106.count 9).add (b107.count 9) = _
  rw [b106_hist, b107_hist]
  rfl
def g0_54 : Book := .merge b108 b109
theorem g0_54_rows : g0_54.checked cols u 10368 = true :=
  Bool.and_eq_true_iff.mpr ⟨b108_rows, b109_rows⟩
theorem g0_54_hist : g0_54.count 9 = ⟨0,2647570067179520,2251997541529600,311951406679210006208⟩ := by
  change (b108.count 9).add (b109.count 9) = _
  rw [b108_hist, b109_hist]
  rfl
def g0_55 : Book := .merge b110 b111
theorem g0_55_rows : g0_55.checked cols u 10560 = true :=
  Bool.and_eq_true_iff.mpr ⟨b110_rows, b111_rows⟩
theorem g0_55_hist : g0_55.count 9 = ⟨0,7753736484176896,17029181242620928,27466766415797043648⟩ := by
  change (b110.count 9).add (b111.count 9) = _
  rw [b110_hist, b111_hist]
  rfl
def g0_56 : Book := .merge b112 b113
theorem g0_56_rows : g0_56.checked cols u 10752 = true :=
  Bool.and_eq_true_iff.mpr ⟨b112_rows, b113_rows⟩
theorem g0_56_hist : g0_56.count 9 = ⟨0,17546920995053568,22343287592460288,120035078278908949600⟩ := by
  change (b112.count 9).add (b113.count 9) = _
  rw [b112_hist, b113_hist]
  rfl
def g0_57 : Book := .merge b114 b115
theorem g0_57_rows : g0_57.checked cols u 10944 = true :=
  Bool.and_eq_true_iff.mpr ⟨b114_rows, b115_rows⟩
theorem g0_57_hist : g0_57.count 9 = ⟨0,13422854471680,16990086299648,17933505496914993424⟩ := by
  change (b114.count 9).add (b115.count 9) = _
  rw [b114_hist, b115_hist]
  rfl
def g0_58 : Book := .merge b116 b117
theorem g0_58_rows : g0_58.checked cols u 11136 = true :=
  Bool.and_eq_true_iff.mpr ⟨b116_rows, b117_rows⟩
theorem g0_58_hist : g0_58.count 9 = ⟨0,399303041294336,490081375936512,15387936527414291760⟩ := by
  change (b116.count 9).add (b117.count 9) = _
  rw [b116_hist, b117_hist]
  rfl
def g0_59 : Book := .merge b118 b119
theorem g0_59_rows : g0_59.checked cols u 11328 = true :=
  Bool.and_eq_true_iff.mpr ⟨b118_rows, b119_rows⟩
theorem g0_59_hist : g0_59.count 9 = ⟨0,579767071461408768,955010023694534656,171235748502607096000⟩ := by
  change (b118.count 9).add (b119.count 9) = _
  rw [b118_hist, b119_hist]
  rfl
def g0_60 : Book := .merge b120 b121
theorem g0_60_rows : g0_60.checked cols u 11520 = true :=
  Bool.and_eq_true_iff.mpr ⟨b120_rows, b121_rows⟩
theorem g0_60_hist : g0_60.count 9 = ⟨0,3405578413894656,2464376456614912,8317994115805015456⟩ := by
  change (b120.count 9).add (b121.count 9) = _
  rw [b120_hist, b121_hist]
  rfl
def g0_61 : Book := .merge b122 b123
theorem g0_61_rows : g0_61.checked cols u 11712 = true :=
  Bool.and_eq_true_iff.mpr ⟨b122_rows, b123_rows⟩
theorem g0_61_hist : g0_61.count 9 = ⟨0,193917312394405376,215360085137578496,11747945555454634208⟩ := by
  change (b122.count 9).add (b123.count 9) = _
  rw [b122_hist, b123_hist]
  rfl
def g0_62 : Book := .merge b124 b125
theorem g0_62_rows : g0_62.checked cols u 11904 = true :=
  Bool.and_eq_true_iff.mpr ⟨b124_rows, b125_rows⟩
theorem g0_62_hist : g0_62.count 9 = ⟨0,19251006775120896,23854271648246784,15760026805972372256⟩ := by
  change (b124.count 9).add (b125.count 9) = _
  rw [b124_hist, b125_hist]
  rfl
def g0_63 : Book := .merge b126 b127
theorem g0_63_rows : g0_63.checked cols u 12096 = true :=
  Bool.and_eq_true_iff.mpr ⟨b126_rows, b127_rows⟩
theorem g0_63_hist : g0_63.count 9 = ⟨0,4555278041187169728,6380784676216368704,356030613075956458032⟩ := by
  change (b126.count 9).add (b127.count 9) = _
  rw [b126_hist, b127_hist]
  rfl
def g0_64 : Book := .merge b128 b129
theorem g0_64_rows : g0_64.checked cols u 12288 = true :=
  Bool.and_eq_true_iff.mpr ⟨b128_rows, b129_rows⟩
theorem g0_64_hist : g0_64.count 9 = ⟨0,51176324917114880,62296284224800768,123677608572407481888⟩ := by
  change (b128.count 9).add (b129.count 9) = _
  rw [b128_hist, b129_hist]
  rfl
def g0_65 : Book := .merge b130 b131
theorem g0_65_rows : g0_65.checked cols u 12480 = true :=
  Bool.and_eq_true_iff.mpr ⟨b130_rows, b131_rows⟩
theorem g0_65_hist : g0_65.count 9 = ⟨0,1915197651165635200,2778794096067609984,172749692886497624000⟩ := by
  change (b130.count 9).add (b131.count 9) = _
  rw [b130_hist, b131_hist]
  rfl
def g0_66 : Book := .merge b132 b133
theorem g0_66_rows : g0_66.checked cols u 12672 = true :=
  Bool.and_eq_true_iff.mpr ⟨b132_rows, b133_rows⟩
theorem g0_66_hist : g0_66.count 9 = ⟨0,546310582010420352,1009246232400535424,170705322128701194688⟩ := by
  change (b132.count 9).add (b133.count 9) = _
  rw [b132_hist, b133_hist]
  rfl
def g0_67 : Book := .merge b134 b135
theorem g0_67_rows : g0_67.checked cols u 12864 = true :=
  Bool.and_eq_true_iff.mpr ⟨b134_rows, b135_rows⟩
theorem g0_67_hist : g0_67.count 9 = ⟨0,18758103314486231592,34393706299574227128,1307593702040067173880⟩ := by
  change (b134.count 9).add (b135.count 9) = _
  rw [b134_hist, b135_hist]
  rfl
def g0_68 : Book := .merge b136 b137
theorem g0_68_rows : g0_68.checked cols u 13056 = true :=
  Bool.and_eq_true_iff.mpr ⟨b136_rows, b137_rows⟩
theorem g0_68_hist : g0_68.count 9 = ⟨0,3524099994445312,2759787553544704,25929114080430398816⟩ := by
  change (b136.count 9).add (b137.count 9) = _
  rw [b136_hist, b137_hist]
  rfl
def g0_69 : Book := .merge b138 b139
theorem g0_69_rows : g0_69.checked cols u 13248 = true :=
  Bool.and_eq_true_iff.mpr ⟨b138_rows, b139_rows⟩
theorem g0_69_hist : g0_69.count 9 = ⟨0,20861707951619291776,60367578284914624896,3262749920177091323968⟩ := by
  change (b138.count 9).add (b139.count 9) = _
  rw [b138_hist, b139_hist]
  rfl
def g0_70 : Book := .merge b140 b141
theorem g0_70_rows : g0_70.checked cols u 13440 = true :=
  Bool.and_eq_true_iff.mpr ⟨b140_rows, b141_rows⟩
theorem g0_70_hist : g0_70.count 9 = ⟨0,1224842620983450624,1873157075645457408,218059597008709938336⟩ := by
  change (b140.count 9).add (b141.count 9) = _
  rw [b140_hist, b141_hist]
  rfl
def g0_71 : Book := .merge b142 b143
theorem g0_71_rows : g0_71.checked cols u 13632 = true :=
  Bool.and_eq_true_iff.mpr ⟨b142_rows, b143_rows⟩
theorem g0_71_hist : g0_71.count 9 = ⟨0,7199019347330641472,9799811890150999488,250251617451264189568⟩ := by
  change (b142.count 9).add (b143.count 9) = _
  rw [b142_hist, b143_hist]
  rfl
def g0_72 : Book := .merge b144 b145
theorem g0_72_rows : g0_72.checked cols u 13824 = true :=
  Bool.and_eq_true_iff.mpr ⟨b144_rows, b145_rows⟩
theorem g0_72_hist : g0_72.count 9 = ⟨0,173774089220188288,422405000877896576,176841388551390327712⟩ := by
  change (b144.count 9).add (b145.count 9) = _
  rw [b144_hist, b145_hist]
  rfl
def g0_73 : Book := .merge b146 b147
theorem g0_73_rows : g0_73.checked cols u 14016 = true :=
  Bool.and_eq_true_iff.mpr ⟨b146_rows, b147_rows⟩
theorem g0_73_hist : g0_73.count 9 = ⟨0,165053747862815744,418784075750779904,373189545959206371200⟩ := by
  change (b146.count 9).add (b147.count 9) = _
  rw [b146_hist, b147_hist]
  rfl
def g1_0 : Book := .merge g0_0 g0_1
theorem g1_0_rows : g1_0.checked cols u 0 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_0_rows, g0_1_rows⟩
theorem g1_0_hist : g1_0.count 9 = ⟨0,55028824599087724664312,44115293380881214862927,1051093034604518592104⟩ := by
  change (g0_0.count 9).add (g0_1.count 9) = _
  rw [g0_0_hist, g0_1_hist]
  rfl
def g1_1 : Book := .merge g0_2 g0_3
theorem g1_1_rows : g1_1.checked cols u 384 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_2_rows, g0_3_rows⟩
theorem g1_1_hist : g1_1.count 9 = ⟨0,3985533108224,11168688046080,123153047424618365256⟩ := by
  change (g0_2.count 9).add (g0_3.count 9) = _
  rw [g0_2_hist, g0_3_hist]
  rfl
def g1_2 : Book := .merge g0_4 g0_5
theorem g1_2_rows : g1_2.checked cols u 768 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_4_rows, g0_5_rows⟩
theorem g1_2_hist : g1_2.count 9 = ⟨0,1959805640970823936,2819397539013154560,133982202414343680864⟩ := by
  change (g0_4.count 9).add (g0_5.count 9) = _
  rw [g0_4_hist, g0_5_hist]
  rfl
def g1_3 : Book := .merge g0_6 g0_7
theorem g1_3_rows : g1_3.checked cols u 1152 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_6_rows, g0_7_rows⟩
theorem g1_3_hist : g1_3.count 9 = ⟨0,18321796313343606208,24533496524414871104,753964468007542589632⟩ := by
  change (g0_6.count 9).add (g0_7.count 9) = _
  rw [g0_6_hist, g0_7_hist]
  rfl
def g1_4 : Book := .merge g0_8 g0_9
theorem g1_4_rows : g1_4.checked cols u 1536 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_8_rows, g0_9_rows⟩
theorem g1_4_hist : g1_4.count 9 = ⟨0,1910657375187968,1956937070791680,30376490111021188128⟩ := by
  change (g0_8.count 9).add (g0_9.count 9) = _
  rw [g0_8_hist, g0_9_hist]
  rfl
def g1_5 : Book := .merge g0_10 g0_11
theorem g1_5_rows : g1_5.checked cols u 1920 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_10_rows, g0_11_rows⟩
theorem g1_5_hist : g1_5.count 9 = ⟨0,3150173013955361920,4869763560912092032,314816978286190848960⟩ := by
  change (g0_10.count 9).add (g0_11.count 9) = _
  rw [g0_10_hist, g0_11_hist]
  rfl
def g1_6 : Book := .merge g0_12 g0_13
theorem g1_6_rows : g1_6.checked cols u 2304 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_12_rows, g0_13_rows⟩
theorem g1_6_hist : g1_6.count 9 = ⟨0,4040475438396713792,5691489263887310016,486101023073948271568⟩ := by
  change (g0_12.count 9).add (g0_13.count 9) = _
  rw [g0_12_hist, g0_13_hist]
  rfl
def g1_7 : Book := .merge g0_14 g0_15
theorem g1_7_rows : g1_7.checked cols u 2688 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_14_rows, g0_15_rows⟩
theorem g1_7_hist : g1_7.count 9 = ⟨0,1022945539477005056,2079696224836867328,613900895058335340608⟩ := by
  change (g0_14.count 9).add (g0_15.count 9) = _
  rw [g0_14_hist, g0_15_hist]
  rfl
def g1_8 : Book := .merge g0_16 g0_17
theorem g1_8_rows : g1_8.checked cols u 3072 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_16_rows, g0_17_rows⟩
theorem g1_8_hist : g1_8.count 9 = ⟨0,4126638453985897408,5799377953671495744,239654601285220568528⟩ := by
  change (g0_16.count 9).add (g0_17.count 9) = _
  rw [g0_16_hist, g0_17_hist]
  rfl
def g1_9 : Book := .merge g0_18 g0_19
theorem g1_9_rows : g1_9.checked cols u 3456 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_18_rows, g0_19_rows⟩
theorem g1_9_hist : g1_9.count 9 = ⟨0,1914224737214678080,2794655931272703680,279136556693738008624⟩ := by
  change (g0_18.count 9).add (g0_19.count 9) = _
  rw [g0_18_hist, g0_19_hist]
  rfl
def g1_10 : Book := .merge g0_20 g0_21
theorem g1_10_rows : g1_10.checked cols u 3840 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_20_rows, g0_21_rows⟩
theorem g1_10_hist : g1_10.count 9 = ⟨0,4141661150649176320,6272540631522330368,637604215602826407168⟩ := by
  change (g0_20.count 9).add (g0_21.count 9) = _
  rw [g0_20_hist, g0_21_hist]
  rfl
def g1_11 : Book := .merge g0_22 g0_23
theorem g1_11_rows : g1_11.checked cols u 4224 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_22_rows, g0_23_rows⟩
theorem g1_11_hist : g1_11.count 9 = ⟨0,30508543853262976,43777991529161600,386332089873548589280⟩ := by
  change (g0_22.count 9).add (g0_23.count 9) = _
  rw [g0_22_hist, g0_23_hist]
  rfl
def g1_12 : Book := .merge g0_24 g0_25
theorem g1_12_rows : g1_12.checked cols u 4608 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_24_rows, g0_25_rows⟩
theorem g1_12_hist : g1_12.count 9 = ⟨0,5474058947252371264,7533730471428381888,482658814239201015712⟩ := by
  change (g0_24.count 9).add (g0_25.count 9) = _
  rw [g0_24_hist, g0_25_hist]
  rfl
def g1_13 : Book := .merge g0_26 g0_27
theorem g1_13_rows : g1_13.checked cols u 4992 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_26_rows, g0_27_rows⟩
theorem g1_13_hist : g1_13.count 9 = ⟨0,174375856740259456,432437125197596032,684269875186965273760⟩ := by
  change (g0_26.count 9).add (g0_27.count 9) = _
  rw [g0_26_hist, g0_27_hist]
  rfl
def g1_14 : Book := .merge g0_28 g0_29
theorem g1_14_rows : g1_14.checked cols u 5376 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_28_rows, g0_29_rows⟩
theorem g1_14_hist : g1_14.count 9 = ⟨0,323208691228721408,373774605295808256,301344065307441130112⟩ := by
  change (g0_28.count 9).add (g0_29.count 9) = _
  rw [g0_28_hist, g0_29_hist]
  rfl
def g1_15 : Book := .merge g0_30 g0_31
theorem g1_15_rows : g1_15.checked cols u 5760 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_30_rows, g0_31_rows⟩
theorem g1_15_hist : g1_15.count 9 = ⟨0,11847446312363633320,14531221807714518072,326335813878413780856⟩ := by
  change (g0_30.count 9).add (g0_31.count 9) = _
  rw [g0_30_hist, g0_31_hist]
  rfl
def g1_16 : Book := .merge g0_32 g0_33
theorem g1_16_rows : g1_16.checked cols u 6144 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_32_rows, g0_33_rows⟩
theorem g1_16_hist : g1_16.count 9 = ⟨0,10846684283913108608,26090588450878303104,1567856219856973820608⟩ := by
  change (g0_32.count 9).add (g0_33.count 9) = _
  rw [g0_32_hist, g0_33_hist]
  rfl
def g1_17 : Book := .merge g0_34 g0_35
theorem g1_17_rows : g1_17.checked cols u 6528 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_34_rows, g0_35_rows⟩
theorem g1_17_hist : g1_17.count 9 = ⟨0,260676122443058432,524599692902777600,230826178156652686240⟩ := by
  change (g0_34.count 9).add (g0_35.count 9) = _
  rw [g0_34_hist, g0_35_hist]
  rfl
def g1_18 : Book := .merge g0_36 g0_37
theorem g1_18_rows : g1_18.checked cols u 6912 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_36_rows, g0_37_rows⟩
theorem g1_18_hist : g1_18.count 9 = ⟨0,7129280079667576320,19752132099060498944,1190540382181220872768⟩ := by
  change (g0_36.count 9).add (g0_37.count 9) = _
  rw [g0_36_hist, g0_37_hist]
  rfl
def g1_19 : Book := .merge g0_38 g0_39
theorem g1_19_rows : g1_19.checked cols u 7296 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_38_rows, g0_39_rows⟩
theorem g1_19_hist : g1_19.count 9 = ⟨0,1398657355716023936,2673555813096228224,421774383356129153904⟩ := by
  change (g0_38.count 9).add (g0_39.count 9) = _
  rw [g0_38_hist, g0_39_hist]
  rfl
def g1_20 : Book := .merge g0_40 g0_41
theorem g1_20_rows : g1_20.checked cols u 7680 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_40_rows, g0_41_rows⟩
theorem g1_20_hist : g1_20.count 9 = ⟨0,376865338262737920,735550617328102400,314720234101318513952⟩ := by
  change (g0_40.count 9).add (g0_41.count 9) = _
  rw [g0_40_hist, g0_41_hist]
  rfl
def g1_21 : Book := .merge g0_42 g0_43
theorem g1_21_rows : g1_21.checked cols u 8064 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_42_rows, g0_43_rows⟩
theorem g1_21_hist : g1_21.count 9 = ⟨0,64677878139666944,70857772808707584,237451398300180209840⟩ := by
  change (g0_42.count 9).add (g0_43.count 9) = _
  rw [g0_42_hist, g0_43_hist]
  rfl
def g1_22 : Book := .merge g0_44 g0_45
theorem g1_22_rows : g1_22.checked cols u 8448 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_44_rows, g0_45_rows⟩
theorem g1_22_hist : g1_22.count 9 = ⟨0,6367829064714240,10238151036008448,115327616802971001440⟩ := by
  change (g0_44.count 9).add (g0_45.count 9) = _
  rw [g0_44_hist, g0_45_hist]
  rfl
def g1_23 : Book := .merge g0_46 g0_47
theorem g1_23_rows : g1_23.checked cols u 8832 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_46_rows, g0_47_rows⟩
theorem g1_23_hist : g1_23.count 9 = ⟨0,4854603185843063424,6927452947334628736,616737353126040916608⟩ := by
  change (g0_46.count 9).add (g0_47.count 9) = _
  rw [g0_46_hist, g0_47_hist]
  rfl
def g1_24 : Book := .merge g0_48 g0_49
theorem g1_24_rows : g1_24.checked cols u 9216 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_48_rows, g0_49_rows⟩
theorem g1_24_hist : g1_24.count 9 = ⟨0,25888059078638685584,31491352622245210160,317671234322940209968⟩ := by
  change (g0_48.count 9).add (g0_49.count 9) = _
  rw [g0_48_hist, g0_49_hist]
  rfl
def g1_25 : Book := .merge g0_50 g0_51
theorem g1_25_rows : g1_25.checked cols u 9600 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_50_rows, g0_51_rows⟩
theorem g1_25_hist : g1_25.count 9 = ⟨0,29604943299072833576,59340705420797033144,2246601890852739487368⟩ := by
  change (g0_50.count 9).add (g0_51.count 9) = _
  rw [g0_50_hist, g0_51_hist]
  rfl
def g1_26 : Book := .merge g0_52 g0_53
theorem g1_26_rows : g1_26.checked cols u 9984 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_52_rows, g0_53_rows⟩
theorem g1_26_hist : g1_26.count 9 = ⟨0,10596302354382965568,24380410391846585536,1032248297990851591376⟩ := by
  change (g0_52.count 9).add (g0_53.count 9) = _
  rw [g0_52_hist, g0_53_hist]
  rfl
def g1_27 : Book := .merge g0_54 g0_55
theorem g1_27_rows : g1_27.checked cols u 10368 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_54_rows, g0_55_rows⟩
theorem g1_27_hist : g1_27.count 9 = ⟨0,10401306551356416,19281178784150528,339418173095007049856⟩ := by
  change (g0_54.count 9).add (g0_55.count 9) = _
  rw [g0_54_hist, g0_55_hist]
  rfl
def g1_28 : Book := .merge g0_56 g0_57
theorem g1_28_rows : g1_28.checked cols u 10752 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_56_rows, g0_57_rows⟩
theorem g1_28_hist : g1_28.count 9 = ⟨0,17560343849525248,22360277678759936,137968583775823943024⟩ := by
  change (g0_56.count 9).add (g0_57.count 9) = _
  rw [g0_56_hist, g0_57_hist]
  rfl
def g1_29 : Book := .merge g0_58 g0_59
theorem g1_29_rows : g1_29.checked cols u 11136 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_58_rows, g0_59_rows⟩
theorem g1_29_hist : g1_29.count 9 = ⟨0,580166374502703104,955500105070471168,186623685030021387760⟩ := by
  change (g0_58.count 9).add (g0_59.count 9) = _
  rw [g0_58_hist, g0_59_hist]
  rfl
def g1_30 : Book := .merge g0_60 g0_61
theorem g1_30_rows : g1_30.checked cols u 11520 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_60_rows, g0_61_rows⟩
theorem g1_30_hist : g1_30.count 9 = ⟨0,197322890808300032,217824461594193408,20065939671259649664⟩ := by
  change (g0_60.count 9).add (g0_61.count 9) = _
  rw [g0_60_hist, g0_61_hist]
  rfl
def g1_31 : Book := .merge g0_62 g0_63
theorem g1_31_rows : g1_31.checked cols u 11904 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_62_rows, g0_63_rows⟩
theorem g1_31_hist : g1_31.count 9 = ⟨0,4574529047962290624,6404638947864615488,371790639881928830288⟩ := by
  change (g0_62.count 9).add (g0_63.count 9) = _
  rw [g0_62_hist, g0_63_hist]
  rfl
def g1_32 : Book := .merge g0_64 g0_65
theorem g1_32_rows : g1_32.checked cols u 12288 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_64_rows, g0_65_rows⟩
theorem g1_32_hist : g1_32.count 9 = ⟨0,1966373976082750080,2841090380292410752,296427301458905105888⟩ := by
  change (g0_64.count 9).add (g0_65.count 9) = _
  rw [g0_64_hist, g0_65_hist]
  rfl
def g1_33 : Book := .merge g0_66 g0_67
theorem g1_33_rows : g1_33.checked cols u 12672 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_66_rows, g0_67_rows⟩
theorem g1_33_hist : g1_33.count 9 = ⟨0,19304413896496651944,35402952531974762552,1478299024168768368568⟩ := by
  change (g0_66.count 9).add (g0_67.count 9) = _
  rw [g0_66_hist, g0_67_hist]
  rfl
def g1_34 : Book := .merge g0_68 g0_69
theorem g1_34_rows : g1_34.checked cols u 13056 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_68_rows, g0_69_rows⟩
theorem g1_34_hist : g1_34.count 9 = ⟨0,20865232051613737088,60370338072468169600,3288679034257521722784⟩ := by
  change (g0_68.count 9).add (g0_69.count 9) = _
  rw [g0_68_hist, g0_69_hist]
  rfl
def g1_35 : Book := .merge g0_70 g0_71
theorem g1_35_rows : g1_35.checked cols u 13440 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_70_rows, g0_71_rows⟩
theorem g1_35_hist : g1_35.count 9 = ⟨0,8423861968314092096,11672968965796456896,468311214459974127904⟩ := by
  change (g0_70.count 9).add (g0_71.count 9) = _
  rw [g0_70_hist, g0_71_hist]
  rfl
def g1_36 : Book := .merge g0_72 g0_73
theorem g1_36_rows : g1_36.checked cols u 13824 = true :=
  Bool.and_eq_true_iff.mpr ⟨g0_72_rows, g0_73_rows⟩
theorem g1_36_hist : g1_36.count 9 = ⟨0,338827837083004032,841189076628676480,550030934510596698912⟩ := by
  change (g0_72.count 9).add (g0_73.count 9) = _
  rw [g0_72_hist, g0_73_hist]
  rfl
def g2_0 : Book := .merge g1_0 g1_1
theorem g2_0_rows : g2_0.checked cols u 0 = true :=
  Bool.and_eq_true_iff.mpr ⟨g1_0_rows, g1_1_rows⟩
theorem g2_0_hist : g2_0.count 9 = ⟨0,55028824603073257772536,44115293392049902909007,1174246082029136957360⟩ := by
  change (g1_0.count 9).add (g1_1.count 9) = _
  rw [g1_0_hist, g1_1_hist]
  rfl
def g2_1 : Book := .merge g1_2 g1_3
theorem g2_1_rows : g2_1.checked cols u 768 = true :=
  Bool.and_eq_true_iff.mpr ⟨g1_2_rows, g1_3_rows⟩
theorem g2_1_hist : g2_1.count 9 = ⟨0,20281601954314430144,27352894063428025664,887946670421886270496⟩ := by
  change (g1_2.count 9).add (g1_3.count 9) = _
  rw [g1_2_hist, g1_3_hist]
  rfl
def g2_2 : Book := .merge g1_4 g1_5
theorem g2_2_rows : g2_2.checked cols u 1536 = true :=
  Bool.and_eq_true_iff.mpr ⟨g1_4_rows, g1_5_rows⟩
theorem g2_2_hist : g2_2.count 9 = ⟨0,3152083671330549888,4871720497982883712,345193468397212037088⟩ := by
  change (g1_4.count 9).add (g1_5.count 9) = _
  rw [g1_4_hist, g1_5_hist]
  rfl
def g2_3 : Book := .merge g1_6 g1_7
theorem g2_3_rows : g2_3.checked cols u 2304 = true :=
  Bool.and_eq_true_iff.mpr ⟨g1_6_rows, g1_7_rows⟩
theorem g2_3_hist : g2_3.count 9 = ⟨0,5063420977873718848,7771185488724177344,1100001918132283612176⟩ := by
  change (g1_6.count 9).add (g1_7.count 9) = _
  rw [g1_6_hist, g1_7_hist]
  rfl
def g2_4 : Book := .merge g1_8 g1_9
theorem g2_4_rows : g2_4.checked cols u 3072 = true :=
  Bool.and_eq_true_iff.mpr ⟨g1_8_rows, g1_9_rows⟩
theorem g2_4_hist : g2_4.count 9 = ⟨0,6040863191200575488,8594033884944199424,518791157978958577152⟩ := by
  change (g1_8.count 9).add (g1_9.count 9) = _
  rw [g1_8_hist, g1_9_hist]
  rfl
def g2_5 : Book := .merge g1_10 g1_11
theorem g2_5_rows : g2_5.checked cols u 3840 = true :=
  Bool.and_eq_true_iff.mpr ⟨g1_10_rows, g1_11_rows⟩
theorem g2_5_hist : g2_5.count 9 = ⟨0,4172169694502439296,6316318623051491968,1023936305476374996448⟩ := by
  change (g1_10.count 9).add (g1_11.count 9) = _
  rw [g1_10_hist, g1_11_hist]
  rfl
def g2_6 : Book := .merge g1_12 g1_13
theorem g2_6_rows : g2_6.checked cols u 4608 = true :=
  Bool.and_eq_true_iff.mpr ⟨g1_12_rows, g1_13_rows⟩
theorem g2_6_hist : g2_6.count 9 = ⟨0,5648434803992630720,7966167596625977920,1166928689426166289472⟩ := by
  change (g1_12.count 9).add (g1_13.count 9) = _
  rw [g1_12_hist, g1_13_hist]
  rfl
def g2_7 : Book := .merge g1_14 g1_15
theorem g2_7_rows : g2_7.checked cols u 5376 = true :=
  Bool.and_eq_true_iff.mpr ⟨g1_14_rows, g1_15_rows⟩
theorem g2_7_hist : g2_7.count 9 = ⟨0,12170655003592354728,14904996413010326328,627679879185854910968⟩ := by
  change (g1_14.count 9).add (g1_15.count 9) = _
  rw [g1_14_hist, g1_15_hist]
  rfl
def g2_8 : Book := .merge g1_16 g1_17
theorem g2_8_rows : g2_8.checked cols u 6144 = true :=
  Bool.and_eq_true_iff.mpr ⟨g1_16_rows, g1_17_rows⟩
theorem g2_8_hist : g2_8.count 9 = ⟨0,11107360406356167040,26615188143781080704,1798682398013626506848⟩ := by
  change (g1_16.count 9).add (g1_17.count 9) = _
  rw [g1_16_hist, g1_17_hist]
  rfl
def g2_9 : Book := .merge g1_18 g1_19
theorem g2_9_rows : g2_9.checked cols u 6912 = true :=
  Bool.and_eq_true_iff.mpr ⟨g1_18_rows, g1_19_rows⟩
theorem g2_9_hist : g2_9.count 9 = ⟨0,8527937435383600256,22425687912156727168,1612314765537350026672⟩ := by
  change (g1_18.count 9).add (g1_19.count 9) = _
  rw [g1_18_hist, g1_19_hist]
  rfl
def g2_10 : Book := .merge g1_20 g1_21
theorem g2_10_rows : g2_10.checked cols u 7680 = true :=
  Bool.and_eq_true_iff.mpr ⟨g1_20_rows, g1_21_rows⟩
theorem g2_10_hist : g2_10.count 9 = ⟨0,441543216402404864,806408390136809984,552171632401498723792⟩ := by
  change (g1_20.count 9).add (g1_21.count 9) = _
  rw [g1_20_hist, g1_21_hist]
  rfl
def g2_11 : Book := .merge g1_22 g1_23
theorem g2_11_rows : g2_11.checked cols u 8448 = true :=
  Bool.and_eq_true_iff.mpr ⟨g1_22_rows, g1_23_rows⟩
theorem g2_11_hist : g2_11.count 9 = ⟨0,4860971014907777664,6937691098370637184,732064969929011918048⟩ := by
  change (g1_22.count 9).add (g1_23.count 9) = _
  rw [g1_22_hist, g1_23_hist]
  rfl
def g2_12 : Book := .merge g1_24 g1_25
theorem g2_12_rows : g2_12.checked cols u 9216 = true :=
  Bool.and_eq_true_iff.mpr ⟨g1_24_rows, g1_25_rows⟩
theorem g2_12_hist : g2_12.count 9 = ⟨0,55493002377711519160,90832058043042243304,2564273125175679697336⟩ := by
  change (g1_24.count 9).add (g1_25.count 9) = _
  rw [g1_24_hist, g1_25_hist]
  rfl
def g2_13 : Book := .merge g1_26 g1_27
theorem g2_13_rows : g2_13.checked cols u 9984 = true :=
  Bool.and_eq_true_iff.mpr ⟨g1_26_rows, g1_27_rows⟩
theorem g2_13_hist : g2_13.count 9 = ⟨0,10606703660934321984,24399691570630736064,1371666471085858641232⟩ := by
  change (g1_26.count 9).add (g1_27.count 9) = _
  rw [g1_26_hist, g1_27_hist]
  rfl
def g2_14 : Book := .merge g1_28 g1_29
theorem g2_14_rows : g2_14.checked cols u 10752 = true :=
  Bool.and_eq_true_iff.mpr ⟨g1_28_rows, g1_29_rows⟩
theorem g2_14_hist : g2_14.count 9 = ⟨0,597726718352228352,977860382749231104,324592268805845330784⟩ := by
  change (g1_28.count 9).add (g1_29.count 9) = _
  rw [g1_28_hist, g1_29_hist]
  rfl
def g2_15 : Book := .merge g1_30 g1_31
theorem g2_15_rows : g2_15.checked cols u 11520 = true :=
  Bool.and_eq_true_iff.mpr ⟨g1_30_rows, g1_31_rows⟩
theorem g2_15_hist : g2_15.count 9 = ⟨0,4771851938770590656,6622463409458808896,391856579553188479952⟩ := by
  change (g1_30.count 9).add (g1_31.count 9) = _
  rw [g1_30_hist, g1_31_hist]
  rfl
def g2_16 : Book := .merge g1_32 g1_33
theorem g2_16_rows : g2_16.checked cols u 12288 = true :=
  Bool.and_eq_true_iff.mpr ⟨g1_32_rows, g1_33_rows⟩
theorem g2_16_hist : g2_16.count 9 = ⟨0,21270787872579402024,38244042912267173304,1774726325627673474456⟩ := by
  change (g1_32.count 9).add (g1_33.count 9) = _
  rw [g1_32_hist, g1_33_hist]
  rfl
def g2_17 : Book := .merge g1_34 g1_35
theorem g2_17_rows : g2_17.checked cols u 13056 = true :=
  Bool.and_eq_true_iff.mpr ⟨g1_34_rows, g1_35_rows⟩
theorem g2_17_hist : g2_17.count 9 = ⟨0,29289094019927829184,72043307038264626496,3756990248717495850688⟩ := by
  change (g1_34.count 9).add (g1_35.count 9) = _
  rw [g1_34_hist, g1_35_hist]
  rfl
def g3_0 : Book := .merge g2_0 g2_1
theorem g3_0_rows : g3_0.checked cols u 0 = true :=
  Bool.and_eq_true_iff.mpr ⟨g2_0_rows, g2_1_rows⟩
theorem g3_0_hist : g3_0.count 9 = ⟨0,55049106205027572202680,44142646286113330934671,2062192752451023227856⟩ := by
  change (g2_0.count 9).add (g2_1.count 9) = _
  rw [g2_0_hist, g2_1_hist]
  rfl
def g3_1 : Book := .merge g2_2 g2_3
theorem g3_1_rows : g3_1.checked cols u 1536 = true :=
  Bool.and_eq_true_iff.mpr ⟨g2_2_rows, g2_3_rows⟩
theorem g3_1_hist : g3_1.count 9 = ⟨0,8215504649204268736,12642905986707061056,1445195386529495649264⟩ := by
  change (g2_2.count 9).add (g2_3.count 9) = _
  rw [g2_2_hist, g2_3_hist]
  rfl
def g3_2 : Book := .merge g2_4 g2_5
theorem g3_2_rows : g3_2.checked cols u 3072 = true :=
  Bool.and_eq_true_iff.mpr ⟨g2_4_rows, g2_5_rows⟩
theorem g3_2_hist : g3_2.count 9 = ⟨0,10213032885703014784,14910352507995691392,1542727463455333573600⟩ := by
  change (g2_4.count 9).add (g2_5.count 9) = _
  rw [g2_4_hist, g2_5_hist]
  rfl
def g3_3 : Book := .merge g2_6 g2_7
theorem g3_3_rows : g3_3.checked cols u 4608 = true :=
  Bool.and_eq_true_iff.mpr ⟨g2_6_rows, g2_7_rows⟩
theorem g3_3_hist : g3_3.count 9 = ⟨0,17819089807584985448,22871164009636304248,1794608568612021200440⟩ := by
  change (g2_6.count 9).add (g2_7.count 9) = _
  rw [g2_6_hist, g2_7_hist]
  rfl
def g3_4 : Book := .merge g2_8 g2_9
theorem g3_4_rows : g3_4.checked cols u 6144 = true :=
  Bool.and_eq_true_iff.mpr ⟨g2_8_rows, g2_9_rows⟩
theorem g3_4_hist : g3_4.count 9 = ⟨0,19635297841739767296,49040876055937807872,3410997163550976533520⟩ := by
  change (g2_8.count 9).add (g2_9.count 9) = _
  rw [g2_8_hist, g2_9_hist]
  rfl
def g3_5 : Book := .merge g2_10 g2_11
theorem g3_5_rows : g3_5.checked cols u 7680 = true :=
  Bool.and_eq_true_iff.mpr ⟨g2_10_rows, g2_11_rows⟩
theorem g3_5_hist : g3_5.count 9 = ⟨0,5302514231310182528,7744099488507447168,1284236602330510641840⟩ := by
  change (g2_10.count 9).add (g2_11.count 9) = _
  rw [g2_10_hist, g2_11_hist]
  rfl
def g3_6 : Book := .merge g2_12 g2_13
theorem g3_6_rows : g3_6.checked cols u 9216 = true :=
  Bool.and_eq_true_iff.mpr ⟨g2_12_rows, g2_13_rows⟩
theorem g3_6_hist : g3_6.count 9 = ⟨0,66099706038645841144,115231749613672979368,3935939596261538338568⟩ := by
  change (g2_12.count 9).add (g2_13.count 9) = _
  rw [g2_12_hist, g2_13_hist]
  rfl
def g3_7 : Book := .merge g2_14 g2_15
theorem g3_7_rows : g3_7.checked cols u 10752 = true :=
  Bool.and_eq_true_iff.mpr ⟨g2_14_rows, g2_15_rows⟩
theorem g3_7_hist : g3_7.count 9 = ⟨0,5369578657122819008,7600323792208040000,716448848359033810736⟩ := by
  change (g2_14.count 9).add (g2_15.count 9) = _
  rw [g2_14_hist, g2_15_hist]
  rfl
def g3_8 : Book := .merge g2_16 g2_17
theorem g3_8_rows : g3_8.checked cols u 12288 = true :=
  Bool.and_eq_true_iff.mpr ⟨g2_16_rows, g2_17_rows⟩
theorem g3_8_hist : g3_8.count 9 = ⟨0,50559881892507231208,110287349950531799800,5531716574345169325144⟩ := by
  change (g2_16.count 9).add (g2_17.count 9) = _
  rw [g2_16_hist, g2_17_hist]
  rfl
def g4_0 : Book := .merge g3_0 g3_1
theorem g4_0_rows : g4_0.checked cols u 0 = true :=
  Bool.and_eq_true_iff.mpr ⟨g3_0_rows, g3_1_rows⟩
theorem g4_0_hist : g4_0.count 9 = ⟨0,55057321709676776471416,44155289192100037995727,3507388138980518877120⟩ := by
  change (g3_0.count 9).add (g3_1.count 9) = _
  rw [g3_0_hist, g3_1_hist]
  rfl
def g4_1 : Book := .merge g3_2 g3_3
theorem g4_1_rows : g4_1.checked cols u 3072 = true :=
  Bool.and_eq_true_iff.mpr ⟨g3_2_rows, g3_3_rows⟩
theorem g4_1_hist : g4_1.count 9 = ⟨0,28032122693288000232,37781516517631995640,3337336032067354774040⟩ := by
  change (g3_2.count 9).add (g3_3.count 9) = _
  rw [g3_2_hist, g3_3_hist]
  rfl
def g4_2 : Book := .merge g3_4 g3_5
theorem g4_2_rows : g4_2.checked cols u 6144 = true :=
  Bool.and_eq_true_iff.mpr ⟨g3_4_rows, g3_5_rows⟩
theorem g4_2_hist : g4_2.count 9 = ⟨0,24937812073049949824,56784975544445255040,4695233765881487175360⟩ := by
  change (g3_4.count 9).add (g3_5.count 9) = _
  rw [g3_4_hist, g3_5_hist]
  rfl
def g4_3 : Book := .merge g3_6 g3_7
theorem g4_3_rows : g4_3.checked cols u 9216 = true :=
  Bool.and_eq_true_iff.mpr ⟨g3_6_rows, g3_7_rows⟩
theorem g4_3_hist : g4_3.count 9 = ⟨0,71469284695768660152,122832073405881019368,4652388444620572149304⟩ := by
  change (g3_6.count 9).add (g3_7.count 9) = _
  rw [g3_6_hist, g3_7_hist]
  rfl
def g4_4 : Book := .merge g3_8 g1_36
theorem g4_4_rows : g4_4.checked cols u 12288 = true :=
  Bool.and_eq_true_iff.mpr ⟨g3_8_rows, g1_36_rows⟩
theorem g4_4_hist : g4_4.count 9 = ⟨0,50898709729590235240,111128539027160476280,6081747508855766024056⟩ := by
  change (g3_8.count 9).add (g1_36.count 9) = _
  rw [g3_8_hist, g1_36_hist]
  rfl
def g5_0 : Book := .merge g4_0 g4_1
theorem g5_0_rows : g5_0.checked cols u 0 = true :=
  Bool.and_eq_true_iff.mpr ⟨g4_0_rows, g4_1_rows⟩
theorem g5_0_hist : g5_0.count 9 = ⟨0,55085353832370064471648,44193070708617669991367,6844724171047873651160⟩ := by
  change (g4_0.count 9).add (g4_1.count 9) = _
  rw [g4_0_hist, g4_1_hist]
  rfl
def g5_1 : Book := .merge g4_2 g4_3
theorem g5_1_rows : g5_1.checked cols u 6144 = true :=
  Bool.and_eq_true_iff.mpr ⟨g4_2_rows, g4_3_rows⟩
theorem g5_1_hist : g5_1.count 9 = ⟨0,96407096768818609976,179617048950326274408,9347622210502059324664⟩ := by
  change (g4_2.count 9).add (g4_3.count 9) = _
  rw [g4_2_hist, g4_3_hist]
  rfl
def g6_0 : Book := .merge g5_0 g5_1
theorem g6_0_rows : g6_0.checked cols u 0 = true :=
  Bool.and_eq_true_iff.mpr ⟨g5_0_rows, g5_1_rows⟩
theorem g6_0_hist : g6_0.count 9 = ⟨0,55181760929138883081624,44372687757567996265775,16192346381549932975824⟩ := by
  change (g5_0.count 9).add (g5_1.count 9) = _
  rw [g5_0_hist, g5_1_hist]
  rfl
def g7_0 : Book := .merge g6_0 g4_4
theorem g7_0_rows : g7_0.checked cols u 0 = true :=
  Bool.and_eq_true_iff.mpr ⟨g6_0_rows, g4_4_rows⟩
theorem g7_0_hist : g7_0.count 9 = ⟨0,55232659638868473316864,44483816296595156742055,22274093890405698999880⟩ := by
  change (g6_0.count 9).add (g4_4.count 9) = _
  rw [g6_0_hist, g4_4_hist]
  rfl
abbrev rows := g7_0
theorem size_eq : rows.size = 14189 := by decide +kernel
theorem separated (i j : Fin rows.size) (hne : i ≠ j) :
    WordSep 9 (rows.wordAt i) (rows.wordAt j) := book_separated good g7_0_rows i j hne
theorem counts : (rows.count 9).total = sideJ 9 ∧ (rows.count 9).avoid = sideQ 9 := by
  rw [g7_0_hist]
  decide +kernel
end F9
end C7Sides
