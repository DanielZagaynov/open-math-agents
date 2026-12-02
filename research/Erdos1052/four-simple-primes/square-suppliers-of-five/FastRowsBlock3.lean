import FastRowsCommon197

/-! A finite set of donor-row checks. -/
set_option maxRecDepth 120000
namespace Erdos1052FastRows
def group3 : List ℕ := [769, 797, 809, 881, 929, 1021, 1069, 1093, 1129, 1181, 1229, 1289, 1301, 1361, 1481, 1489]
theorem verified3 : group3.all rowTest=true := by decide +kernel
end Erdos1052FastRows
