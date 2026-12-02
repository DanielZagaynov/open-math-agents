import Data197
import DualBound

/-! Kernel replay of exact integer inequalities for a finite valuation model. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 5000000
namespace Erdos1052Data197

theorem dual0 :
    let L := fun p => ∑ q∈donorRowIds, multipliers0 q*coeff q p
    23564000 + (∑ p∈columns, if p∈fixedZero0 then 0 else L p-weight p) ≤
      (∑ q∈donorRowIds, multipliers0 q*demand q) +
      (∑ p∈columns, if p∈fixedOne0 then weight p-L p else 0) := by decide +kernel

end Erdos1052Data197
#print axioms Erdos1052Data197.dual0
