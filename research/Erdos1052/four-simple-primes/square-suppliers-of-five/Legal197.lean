import QuickLegalBlock0
import QuickLegalBlock1
import QuickLegalBlock2
import QuickLegalBlock3
import QuickLegalBlock4
import QuickLegalBlock5
import QuickLegalBlock6
import QuickLegalBlock7
import QuickLegalBlock8
import QuickLegalBlock9
import QuickLegalBlock10

/-! The admissible prime powers in the valuation certificate. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 3000000
namespace Erdos1052Data197
open Erdos1052Cost197
theorem valid_slots : ∀p∈slots, Admissible p (k p) (j p) (weight p) := by
  have ev : slots.all admissibleTest=true := by
    change (slotBlock0++slotBlock1++slotBlock2++slotBlock3++slotBlock4++slotBlock5++slotBlock6++slotBlock7++slotBlock8++slotBlock9++slotBlock10).all admissibleTest=true
    simp only [List.all_append,block0_ok,block1_ok,block2_ok,block3_ok,block4_ok,block5_ok,block6_ok,block7_ok,block8_ok,block9_ok,block10_ok,Bool.and_true]
  exact fun q hq => valid_of_test (List.all_eq_true.mp ev q hq)
end Erdos1052Data197
#print axioms Erdos1052Data197.valid_slots
