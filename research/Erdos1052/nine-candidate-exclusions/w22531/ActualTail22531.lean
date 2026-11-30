import BranchTail22531
import Predecessors

/-! The outside-prime reciprocal bound for the 22531 case of Erdős 1052. -/

open Finset Erdos1052Outside22531 UnitaryPerfectExceptionalSlice

namespace UnitaryPerfectTail22531

theorem outside_tail {n z : ℕ} (B : Branch n z) (hz : 10000000≤z) (hz3 : z%3=2)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<2224 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607) :
    (∑ q∈outside n z,1/(q:ℚ)) ≤ 185/10^9 := by
  apply tail_of_predecessor_estimate B hz hz3 small
  intro F P a e u w I J hP hT hF
  have pred := UnitaryPerfectPredecessors.predecessor_contribution F allowed P z R a u w e I J
    (by omega) hz3 available_mod hP hT (by norm_num [R]) hF
  have zLower : Z ≤ (z:ℚ) := by norm_num [Z]; exact_mod_cast hz
  have inv := one_div_le_one_div_of_le (by norm_num [Z] : 0<Z) zLower
  have den : (2/3:ℚ)/(1-1/(z:ℚ)) ≤ (2/3)/(1-1/Z) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num [Z]) (by linarith)
  have ratio : 0 ≤ R/(1-R) := by norm_num [R]
  refine pred.trans ?_
  calc
    _ ≤ (2/3)/(1-1/Z)*ordinaryProduct allowed*(R/(1-R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right den (ordinary_nonneg _)) ratio
    _ = _ := by ring

end UnitaryPerfectTail22531

#print axioms UnitaryPerfectTail22531.outside_tail
