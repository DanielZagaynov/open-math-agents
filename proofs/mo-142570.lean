import OMAStatements.S_mo_142570
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_142570.main := by
  rintro ⟨D, m, hm, hD, h⟩
  have e1 : (fun t : ℝ => (Complex.exp (Complex.I * (t : ℂ))) ^ 2) = fun t : ℝ => Complex.exp (Complex.I * ((2:ℝ) : ℂ) * (t : ℂ)) := by
    funext t; rw [← Complex.exp_nat_mul]; push_cast; ring_nf
  have e2 : (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) = fun t : ℝ => Complex.exp (Complex.I * ((1:ℝ) : ℂ) * (t : ℂ)) := by
    funext t; push_cast; ring_nf
  rw [e1, e2, hD, hD] at h
  simp at h
  have h2 := hm 2; have h1 := hm 1
  rw [h] at h2
  push_cast at h1 h2
  have : Complex.I * 2 = Complex.I * 4 := by rw [← h2]; linear_combination 4 * h1
  have := congrArg Complex.im this
  simp at this
