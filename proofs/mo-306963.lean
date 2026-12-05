import OMAStatements.S_mo_306963
import Mathlib

open Real in
theorem OMA.mo306963_inner {n : ℕ} (p q : OMA.S_mo_306963.V n) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : inner ℝ p q = 0) (s t : ℝ) :
    inner ℝ (OMA.S_mo_306963.arc p q s) (OMA.S_mo_306963.arc p q t) = cos (t - s) := by
  have hqp : inner ℝ q p = (0:ℝ) := by rw [real_inner_comm]; exact hpq
  have hpp : inner ℝ p p = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have hqq : inner ℝ q q = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hq]; norm_num
  simp only [OMA.S_mo_306963.arc, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hpp, hqq, hpq, hqp]
  rw [Real.cos_sub]; ring

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_306963.main := by
  intro n _ p hp
  have key : ∀ q : OMA.S_mo_306963.V n, OMA.S_mo_306963.pd p q = π/2 ↔ inner ℝ p q = (0:ℝ) := by
    intro q
    unfold OMA.S_mo_306963.pd
    rw [Real.arccos_eq_pi_div_two, abs_eq_zero]
  refine ⟨?_, ?_⟩
  · ext q
    simp only [Set.mem_setOf_eq]
    rw [key]
  · intro q hq hpd
    have hpq : inner ℝ p q = (0:ℝ) := (key q).1 hpd
    have hI := OMA.mo306963_inner p q hp hq hpq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [OMA.S_mo_306963.arc]
    · simp [OMA.S_mo_306963.arc]
    · intro t
      have h1 := hI t t
      rw [sub_self, Real.cos_zero, real_inner_self_eq_norm_sq] at h1
      have h0 := norm_nonneg (OMA.S_mo_306963.arc p q t)
      nlinarith [sq_nonneg (‖OMA.S_mo_306963.arc p q t‖ - 1)]
    · intro s t hs hst ht
      unfold OMA.S_mo_306963.pd
      rw [hI s t]
      have hc : 0 ≤ cos (t - s) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
      rw [abs_of_nonneg hc, Real.arccos_cos (by linarith) (by linarith [pi_pos])]
    · intro t ht
      unfold OMA.S_mo_306963.pd
      have : Real.arccos |inner ℝ p (OMA.S_mo_306963.arc p q t)| ≤ π/2 :=
        Real.arccos_le_pi_div_two.mpr (abs_nonneg _)
      linarith
