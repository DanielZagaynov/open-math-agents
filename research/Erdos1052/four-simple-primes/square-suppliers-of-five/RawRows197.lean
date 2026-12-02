import FastRowsTotal197

/-! Exact independent checks of all finite donor valuations. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 5000000
namespace Erdos1052Data197
def rowTest (q : ℕ) : Bool :=
  decide (q.Prime ∧ q≠2 ∧ q∈columns∪constants ∧
    demand q=((∑p∈columns, incoming q p)+(∑p∈constants,incoming q p))-k q) &&
    (columnsList++constantsList).all (fun p=>decide (0<k p ∧ q^incoming q p ∣ 1+p^k p))

theorem checked_donor_rows : donorRowIdsList.all rowTest = true := by
  apply List.all_eq_true.mpr
  intro q hq
  obtain ⟨pr,od,mem,hd,hv⟩ := Erdos1052FastRows.row_sound q
    (List.all_eq_true.mp Erdos1052FastRows.full_check q hq)
  simp only [rowTest, Bool.and_eq_true]
  refine ⟨decide_eq_true ⟨pr,od,mem,hd⟩, List.all_eq_true.mpr ?_⟩
  intro p hp
  exact decide_eq_true (hv p (Finset.mem_union.mpr (List.mem_append.mp hp)))

end Erdos1052Data197
#print axioms Erdos1052Data197.checked_donor_rows
