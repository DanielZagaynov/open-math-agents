import CubeData173
import DualBound

/-! Exact dual inequality at one terminal branch. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

namespace Erdos1052CubeData
theorem bound1 :
    let L := fun p => ∑ q∈rowIds, lam1 q*coeff q p
    31209000 + (∑ p∈columns, if p∈zero1 then 0 else L p-weight p) ≤
      (∑ q∈rowIds, lam1 q*demand q) +
      (∑ p∈columns, if p∈one1 then weight p-L p else 0) := by decide +kernel
#print axioms bound1

end Erdos1052CubeData
