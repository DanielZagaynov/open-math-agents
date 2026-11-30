import Mathlib

namespace UnitaryPerfectQuarterBounds

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- For the dyadic fourth-root weights the two-step geometric sum is strictly below three. -/
theorem quarter_dyadic_constant (u : F) (hu : 0 ≤ u) (h4 : u^4 = 1/2) :
    u^2 < 1 ∧ u/(1-u^2) < 3 := by
  have hu27 : u ≤ 27/32 := by
    by_contra! bad
    have hh := pow_lt_pow_left₀ bad (by norm_num : (0:F) ≤ 27/32) (by decide : 4 ≠ 0)
    norm_num [h4] at hh
  have hs := pow_le_pow_left₀ hu hu27 2
  have hu2 : u^2 < 1 := lt_of_le_of_lt hs (by norm_num)
  refine ⟨hu2, (div_lt_iff₀ (by linarith : 0 < 1-u^2)).mpr ?_⟩
  linarith

/-- Above 10^12 a reciprocal is bounded by one billionth of its fourth root. -/
theorem cutoff (v : F) (hv : 0 ≤ v) (h4 : v^4 ≤ 1/10^12) :
    v^4 ≤ v/10^9 := by
  have hv1 : v ≤ 1/1000 := by
    by_contra! bad
    have hh := pow_lt_pow_left₀ bad (by norm_num : (0:F) ≤ 1/1000) (by decide : 4 ≠ 0)
    norm_num at h4 hh
    linarith
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hv1 3) hv
  norm_num at h3 ⊢
  linarith only [h3]

/-- Two integer square roots give the rational majorant used by the numerical certificates. -/
theorem integer_root_majorant (p : ℕ) (hp : 0 < p) (v : F) (hv : 0 ≤ v)
    (h4 : (p : F)*v^4 = 1) : v ≤ 1/(p.sqrt.sqrt : F) := by
  let f := p.sqrt.sqrt
  have hf : 0 < f := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hp)
  have hs : f^4 ≤ p := by
    calc
      _ = (f^2)^2 := by ring
      _ ≤ p.sqrt^2 := Nat.pow_le_pow_left (Nat.sqrt_le' p.sqrt) _
      _ ≤ p := Nat.sqrt_le' p
  have hsf : (f : F)^4 ≤ p := by exact_mod_cast hs
  have hprod : (v*(f:F))^4 ≤ 1 := by
    rw [mul_pow, mul_comm, ← h4]
    exact mul_le_mul_of_nonneg_right hsf (pow_nonneg hv _)
  apply (le_div_iff₀ (show 0 < (f:F) by exact_mod_cast hf)).mpr
  by_contra! bad
  have hh := pow_lt_pow_left₀ bad (show (0:F) ≤ 1 by positivity) (by decide : 4 ≠ 0)
  simp at hh
  exact (not_lt_of_ge hprod) hh

/-- The factor converting reciprocal weights of q+1 back to weights of q. -/
theorem reciprocal_shift (q : ℕ) (hq : 2224 ≤ q) :
    (1 : ℚ)/q ≤ (2225/2224) / ((q:ℚ)+1) := by
  have hp : (0:ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq' : (2224:ℚ) ≤ q := by exact_mod_cast hq
  apply (div_le_div_iff₀ hp (by positivity)).mpr
  linarith

/-- Positive reciprocal fourth roots exist in the reals with the required normalization. -/
theorem sqrt_reciprocal (t : ℝ) (ht : 0 < t) :
    0 ≤ Real.sqrt (Real.sqrt (1/t)) ∧ t * (Real.sqrt (Real.sqrt (1/t)))^4 = 1 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [show (Real.sqrt (Real.sqrt (1/t)))^4 =
      ((Real.sqrt (Real.sqrt (1/t)))^2)^2 by ring,
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  field_simp

end UnitaryPerfectQuarterBounds
