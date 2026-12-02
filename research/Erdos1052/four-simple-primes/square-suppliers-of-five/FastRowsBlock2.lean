import FastRowsCommon197

/-! A finite set of donor-row checks. -/
set_option maxRecDepth 120000
namespace Erdos1052FastRows
def group2 : List ℕ := [401, 409, 421, 449, 457, 461, 509, 521, 541, 569, 601, 641, 661, 677, 701, 709, 761]
theorem verified2 : group2.all rowTest=true := by decide +kernel
end Erdos1052FastRows
