import CubeScan173

/-! Sparse valuation scan for four or fewer receiving primes. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

namespace Erdos1052CubeData
def rowGroup1 : List ℕ := [61,89,101,149]
theorem checkedRowGroup1 : rowGroup1.all Erdos1052CubeRows.rowTest = true := by decide +kernel

end Erdos1052CubeData
