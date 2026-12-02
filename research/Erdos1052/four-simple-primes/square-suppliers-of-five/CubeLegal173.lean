import CubeLegalRows0
import CubeLegalRows1
import CubeLegalRows2
import CubeLegalRows3
import CubeLegalRows4
import CubeLegalRows5
import CubeLegalRows6
import CubeLegalRows7
import CubeLegalRows8

/-! The full legal-power table. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

namespace Erdos1052CubeData
theorem valid_slots : ∀p∈slots, Erdos1052Cost173.Admissible p (k p) (j p) (weight p) := by
  have ev : slots.all admissibleTest=true := by
    change (group0++group1++group2++group3++group4++group5++group6++group7++group8).all admissibleTest=true
    simp only [List.all_append,group0_ok,group1_ok,group2_ok,group3_ok,group4_ok,group5_ok,group6_ok,group7_ok,group8_ok,Bool.and_true]
  exact fun q hq => valid_of_test (List.all_eq_true.mp ev q hq)

end Erdos1052CubeData
