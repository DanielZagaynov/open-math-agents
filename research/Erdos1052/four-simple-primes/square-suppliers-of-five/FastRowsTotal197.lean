import FastRowsBlock0
import FastRowsBlock1
import FastRowsBlock2
import FastRowsBlock3

/-! Collect the per-block sparse valuation checks. -/
namespace Erdos1052FastRows
open Erdos1052Data197
theorem full_check : donorRowIdsList.all rowTest = true := by
  change (group0 ++ group1 ++ group2 ++ group3).all rowTest = true
  simp only [List.all_append, verified0, verified1, verified2, verified3, Bool.and_true]
end Erdos1052FastRows
#print axioms Erdos1052FastRows.full_check
