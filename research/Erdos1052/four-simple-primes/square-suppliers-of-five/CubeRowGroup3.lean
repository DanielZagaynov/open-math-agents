import CubeScan173

/-! Sparse valuation scan for four or fewer receiving primes. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

namespace Erdos1052CubeData
def rowGroup3 : List ℕ := [269,409,449,461]
theorem checkedRowGroup3 : rowGroup3.all Erdos1052CubeRows.rowTest = true := by decide +kernel

end Erdos1052CubeData
