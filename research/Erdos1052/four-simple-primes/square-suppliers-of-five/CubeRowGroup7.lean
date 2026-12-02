import CubeScan173

/-! Sparse valuation scan for four or fewer receiving primes. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

namespace Erdos1052CubeData
def rowGroup7 : List ℕ := [1361,1601]
theorem checkedRowGroup7 : rowGroup7.all Erdos1052CubeRows.rowTest = true := by decide +kernel

end Erdos1052CubeData
