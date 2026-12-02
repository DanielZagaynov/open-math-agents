import FastRowsCommon197

/-! A finite set of donor-row checks. -/
set_option maxRecDepth 120000
namespace Erdos1052FastRows
def group0 : List ℕ := [11, 17, 19, 31, 37, 41, 43, 53, 61, 67, 73, 79, 89, 97, 101, 113, 139]
theorem verified0 : group0.all rowTest=true := by decide +kernel
end Erdos1052FastRows
