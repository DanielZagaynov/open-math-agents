import CubeScan173

/-! Sparse valuation scan for four or fewer receiving primes. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

namespace Erdos1052CubeData
def rowGroup2 : List ℕ := [173,181,193,241]
theorem checkedRowGroup2 : rowGroup2.all Erdos1052CubeRows.rowTest = true := by decide +kernel

end Erdos1052CubeData
