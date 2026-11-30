import OMAStatements.S_arxiv_2107_08521
import Mathlib

open OMA.S_arxiv_2107_08521

theorem OMA.nsq (u : ℝ) : Complex.normSq ((u : ℂ) + Complex.I) = u ^ 2 + 1 := by
  rw [Complex.normSq_apply]; simp; ring

theorem OMA.ne0 (u : ℝ) : ((u : ℂ) + Complex.I) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_08521.main := by
  intro j x y hxy
  have e1 : ∀ t : ℝ, (t : ℂ) - (j : ℂ) ^ 2 + Complex.I = ((t - j ^ 2 : ℝ) : ℂ) + Complex.I := by
    intro t; push_cast; ring
  have e2 : ∀ t : ℝ, (t : ℂ) + (j : ℂ) ^ 2 + Complex.I = ((t + j ^ 2 : ℝ) : ℂ) + Complex.I := by
    intro t; push_cast; ring
  have key : blaschke j x - blaschke j y =
      (4 * Complex.I * (((x - y) * (1 + x * y + j ^ 4) : ℝ) : ℂ)) /
      ((((x - j ^ 2 : ℝ) : ℂ) + Complex.I) * (((x + j ^ 2 : ℝ) : ℂ) + Complex.I) *
       ((((y - j ^ 2 : ℝ) : ℂ) + Complex.I) * (((y + j ^ 2 : ℝ) : ℂ) + Complex.I))) := by
    unfold blaschke
    rw [e1, e2, e1, e2, div_mul_div_comm, div_mul_div_comm,
      div_sub_div _ _ (mul_ne_zero (OMA.ne0 _) (OMA.ne0 _)) (mul_ne_zero (OMA.ne0 _) (OMA.ne0 _))]
    congr 1
    push_cast
    linear_combination (-4 * Complex.I * ((x:ℂ) - y)) * Complex.I_sq
  have hxy' : (x - y) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hxy)
  rw [key, Complex.sq_norm, sq_abs, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, OMA.nsq, OMA.nsq, OMA.nsq, OMA.nsq,
    Complex.normSq_ofReal, Complex.normSq_I]
  have h1 : (0:ℝ) < (x - j^2)^2 + 1 := by positivity
  have h2 : (0:ℝ) < (x + j^2)^2 + 1 := by positivity
  have h3 : (0:ℝ) < (y - j^2)^2 + 1 := by positivity
  have h4 : (0:ℝ) < (y + j^2)^2 + 1 := by positivity
  have h1' : (0:ℝ) < 1 + (x - j^2)^2 := by positivity
  have h2' : (0:ℝ) < 1 + (x + j^2)^2 := by positivity
  have h3' : (0:ℝ) < 1 + (y - j^2)^2 := by positivity
  have h4' : (0:ℝ) < 1 + (y + j^2)^2 := by positivity
  have h16 : Complex.normSq 4 = 16 := by rw [Complex.normSq_apply]; norm_num
  rw [h16, div_div, div_eq_div_iff (by positivity) (by positivity)]
  ring
