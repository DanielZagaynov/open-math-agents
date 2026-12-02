import RawRows197
import DualBound

/-! Kernel replay of exact integer inequalities for a finite valuation model. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 5000000
namespace Erdos1052Data197

theorem basics : Disjoint columns constants ∧ slots.Nodup ∧
    (∀ p∈expensive, 23564000 ≤ weight p) := by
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
  · have ev : (expensiveList.all (fun p => decide (23564000≤weight p)))=true := by decide +kernel
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp ev p hp)

theorem all_rows : ∀q∈donorRowIds, q.Prime ∧ q≠2 ∧ q∈columns∪constants ∧
    demand q=(∑p∈columns∪constants, incoming q p)-k q ∧
    ∀p∈columns∪constants, 0<k p ∧ q^incoming q p ∣ 1+p^k p := by
  intro q hq
  have ht := List.all_eq_true.mp checked_donor_rows q hq
  simp only [rowTest, Bool.and_eq_true] at ht
  obtain ⟨pr,odd,mem,eq⟩ := of_decide_eq_true ht.1
  refine ⟨pr,odd,mem,by rwa [Finset.sum_union basics.1],?_⟩
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp ht.2 p
    (List.mem_append.mpr (Finset.mem_union.mp hp)))

end Erdos1052Data197
#print axioms Erdos1052Data197.basics
#print axioms Erdos1052Data197.all_rows
