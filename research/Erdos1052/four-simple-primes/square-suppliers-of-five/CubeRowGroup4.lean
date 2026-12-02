import CubeScan173

/-! Sparse valuation scan for four or fewer receiving primes. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

namespace Erdos1052CubeData
def rowGroup4 : List ℕ := [509,521,569,601]
theorem checkedRowGroup4 : rowGroup4.all Erdos1052CubeRows.rowTest = true := by decide +kernel

end Erdos1052CubeData
