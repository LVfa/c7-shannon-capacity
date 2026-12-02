import TenResult
import TenEditData
namespace C7Ten
open C7Geo
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
theorem support0_check : support0.all (fun x => fibre x rects == afterEdits x) = true := by decide +kernel
theorem support1_check : support1.all (fun x => fibre x rects == afterEdits x) = true := by decide +kernel
theorem support2_check : support2.all (fun x => fibre x rects == afterEdits x) = true := by decide +kernel
theorem support3_check : support3.all (fun x => fibre x rects == afterEdits x) = true := by decide +kernel
theorem support4_check : support4.all (fun x => fibre x rects == afterEdits x) = true := by decide +kernel
theorem support5_check : support5.all (fun x => fibre x rects == afterEdits x) = true := by decide +kernel
theorem support6_check : support6.all (fun x => fibre x rects == afterEdits x) = true := by decide +kernel
theorem support7_check : support7.all (fun x => fibre x rects == afterEdits x) = true := by decide +kernel
theorem support8_check : support8.all (fun x => fibre x rects == afterEdits x) = true := by decide +kernel
theorem support9_check : support9.all (fun x => fibre x rects == afterEdits x) = true := by decide +kernel
theorem support10_check : support10.all (fun x => fibre x rects == afterEdits x) = true := by decide +kernel
theorem support11_check : support11.all (fun x => fibre x rects == afterEdits x) = true := by decide +kernel
theorem support12_check : support12.all (fun x => fibre x rects == afterEdits x) = true := by decide +kernel
theorem support13_check : support13.all (fun x => fibre x rects == afterEdits x) = true := by decide +kernel
theorem support14_check : support14.all (fun x => fibre x rects == afterEdits x) = true := by decide +kernel
theorem support15_check : support15.all (fun x => fibre x rects == afterEdits x) = true := by decide +kernel
theorem support_check : support.all (fun x => fibre x rects == afterEdits x) = true := by
  simp only [support, List.all_flatten, List.all_cons, List.all_nil, Bool.and_true, support0_check, support1_check, support2_check, support3_check, support4_check, support5_check, support6_check, support7_check, support8_check, support9_check, support10_check, support11_check, support12_check, support13_check, support14_check, support15_check]
end C7Ten
