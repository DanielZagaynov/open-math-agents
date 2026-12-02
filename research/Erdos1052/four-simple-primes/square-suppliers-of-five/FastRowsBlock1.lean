import FastRowsCommon197

/-! A finite set of donor-row checks. -/
set_option maxRecDepth 120000
namespace Erdos1052FastRows
def group1 : List ℕ := [149, 157, 173, 181, 193, 197, 241, 257, 269, 271, 281, 293, 313, 317, 337, 349, 353]
theorem verified1 : group1.all rowTest=true := by decide +kernel
end Erdos1052FastRows
