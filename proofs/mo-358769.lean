import OMAStatements.S_mo_358769
import Mathlib

open Complex in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358769.main) := by
  intro H
  have key := H (1/2) (fun w => exp (1/2 * w)) (by fun_prop)
    (by intro w _; rw [← exp_add]; congr 1; ring)
  obtain ⟨f, m, r, -, hr, -, hf⟩ :=
    key.1 ⟨fun _ => 1, 1, MeromorphicAt.const _ _, one_pos, le_rfl, fun w _ => by simp⟩
  set w0 : ℂ := (Real.log (r/2) : ℂ)
  have hn : ∀ z : ℂ, z.re = Real.log (r/2) → ‖exp z‖ < r := by
    intro z hz; rw [Complex.norm_exp, hz, Real.exp_log (by positivity)]; linarith
  have h1 := hf w0 (hn _ (by simp [w0]))
  have h2 := hf (w0 + 2 * Real.pi * I) (hn _ (by simp [w0]))
  have pe : exp (w0 + 2 * Real.pi * I) = exp w0 := Complex.exp_periodic w0
  rw [pe, ← h1] at h2
  have : exp (1/2 * (w0 + 2 * Real.pi * I)) = - exp (1/2*w0) := by
    rw [show 1/2 * (w0 + 2 * Real.pi * I) = 1/2*w0 + Real.pi * I by ring, exp_add,
      exp_pi_mul_I]; ring
  rw [this] at h2
  have hne := exp_ne_zero (1/2*w0)
  apply hne; linear_combination -h2/2
