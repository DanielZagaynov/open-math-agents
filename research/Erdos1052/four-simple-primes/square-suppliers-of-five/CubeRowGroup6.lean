import CubeScan173

/-! Sparse valuation scan for four or fewer receiving primes. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

namespace Erdos1052CubeData
def rowGroup6 : List ℕ := [809,821,881,1229]
theorem checkedRowGroup6 : rowGroup6.all Erdos1052CubeRows.rowTest = true := by decide +kernel

end Erdos1052CubeData
