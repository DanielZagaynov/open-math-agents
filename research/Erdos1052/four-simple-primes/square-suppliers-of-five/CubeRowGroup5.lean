import CubeScan173

/-! Sparse valuation scan for four or fewer receiving primes. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

namespace Erdos1052CubeData
def rowGroup5 : List ℕ := [641,661,701,709]
theorem checkedRowGroup5 : rowGroup5.all Erdos1052CubeRows.rowTest = true := by decide +kernel

end Erdos1052CubeData
