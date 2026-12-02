import CubeRowGroup0
import CubeRowGroup1
import CubeRowGroup2
import CubeRowGroup3
import CubeRowGroup4
import CubeRowGroup5
import CubeRowGroup6
import CubeRowGroup7

/-! Checked valuation rows and fixed column information. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

namespace Erdos1052CubeData
theorem basics : Disjoint columns constants ∧ slots.Nodup ∧
    (∀ p∈expensive, 31209000 ≤ weight p) := by
  have distinct : Disjoint columns constants := by
    have ev : (columnsList.all (fun p => decide (p∉constants)))=true := by decide +kernel
    exact Finset.disjoint_left.mpr (fun p hp=>of_decide_eq_true (List.all_eq_true.mp ev p hp))
  refine ⟨distinct,?_,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨columnsNodup,expensiveNodup,?_⟩
    have inc : expensiveList.all (fun p=>decide (p∈constants))=true := by decide +kernel
    intro p hp q hq eq
    subst q
    exact Finset.disjoint_left.mp distinct hp (of_decide_eq_true (List.all_eq_true.mp inc p hq))
  · have ev : (expensiveList.all (fun p => decide (31209000≤weight p)))=true := by decide +kernel
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp ev p hp)

theorem verifiedRows : rowIdsList.all Erdos1052CubeRows.rowTest=true := by
  change (rowGroup0++rowGroup1++rowGroup2++rowGroup3++rowGroup4++rowGroup5++rowGroup6++rowGroup7).all Erdos1052CubeRows.rowTest=true
  simp only [List.all_append,checkedRowGroup0,checkedRowGroup1,checkedRowGroup2,checkedRowGroup3,checkedRowGroup4,checkedRowGroup5,checkedRowGroup6,checkedRowGroup7,Bool.and_true]

theorem all_rows : ∀q∈rowIds, q.Prime ∧ q≠2 ∧ q∈columns∪constants ∧
    demand q=(∑p∈columns∪constants, incoming q p)-k q ∧
    ∀p∈columns∪constants, 0<k p ∧ q^incoming q p ∣ 1+p^k p := by
  intro q hq
  obtain ⟨pr,odd,dom,d,rows⟩ := Erdos1052CubeRows.row_sound q (List.all_eq_true.mp verifiedRows q hq)
  exact ⟨pr,odd,dom,by rwa [Finset.sum_union basics.1],rows⟩
#print axioms all_rows

end Erdos1052CubeData
