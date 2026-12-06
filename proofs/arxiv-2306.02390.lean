import OMAStatements.S_arxiv_2306_02390
import Mathlib

open OMA.S_arxiv_2306_02390

set_option maxHeartbeats 4000000 in
theorem OMA.yyy (F : Type) [Field F] (h2 : (2:F) ≠ 0) : ybar F * ybar F * ybar F = 1 := by
  unfold ybar
  simp only [Matrix.cons_mul, Matrix.vecMul_cons, Matrix.empty_mul, Matrix.vecHead, Matrix.vecTail]
  norm_num
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring_nf <;> simp_all

set_option maxHeartbeats 4000000 in
theorem OMA.xx (F : Type) [Field F] (h2 : (2:F) ≠ 0) (a : F) (ha : a ≠ 0) : xbar F a * xbar F a = 1 := by
  unfold xbar
  simp only [Matrix.cons_mul, Matrix.vecMul_cons, Matrix.empty_mul, Matrix.vecHead, Matrix.vecTail]
  norm_num
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring_nf <;> simp_all

set_option maxHeartbeats 4000000 in
theorem OMA.jj (F : Type) [Field F] : J F * J F = 1 := by
  unfold J
  simp only [Matrix.cons_mul, Matrix.vecMul_cons, Matrix.empty_mul, Matrix.vecHead, Matrix.vecTail]
  norm_num
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem OMA.xT (F : Type) [Field F] (a : F) : (xbar F a).transpose =
  !![1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, a / 2;
     0, 0, 0, 0, 0, 0, 0, -1, 0;
     0, 0, 0, 0, 0, 0, 2 / a, 0, 0] := by
  unfold xbar
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem OMA.yT (F : Type) [Field F] : (ybar F).transpose =
  !![0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, -1, -2, 0, 0;
     0, 0, 0, 0, 0, 1, 1, 0, -1/2;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, -2, 0, 0] := by
  unfold ybar
  ext i j; fin_cases i <;> fin_cases j <;> simp

set_option maxHeartbeats 4000000 in
theorem OMA.xjx (F : Type) [Field F] (h2 : (2:F) ≠ 0) (a : F) (ha : a ≠ 0) : (xbar F a).transpose * J F * xbar F a = J F := by
  rw [OMA.xT]
  unfold xbar J
  simp only [Matrix.cons_mul, Matrix.vecMul_cons, Matrix.empty_mul, Matrix.vecHead, Matrix.vecTail]
  simp [h2, ha]

set_option maxHeartbeats 4000000 in
theorem OMA.yjy (F : Type) [Field F] (h2 : (2:F) ≠ 0) : (ybar F).transpose * J F * ybar F = J F := by
  rw [OMA.yT]
  unfold ybar J
  simp only [Matrix.cons_mul, Matrix.vecMul_cons, Matrix.empty_mul, Matrix.vecHead, Matrix.vecTail]
  simp [h2]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

set_option maxHeartbeats 4000000 in
theorem OMA.tr (F : Type) [Field F] (h2 : (2:F) ≠ 0) (a : F) (ha : a ≠ 0) : (xbar F a * ybar F).trace = -(a + a⁻¹) := by
  unfold xbar ybar
  simp only [Matrix.cons_mul, Matrix.vecMul_cons, Matrix.empty_mul, Matrix.vecHead, Matrix.vecTail]
  simp [Matrix.trace, Fin.sum_univ_succ]
  field_simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_02390.main := by
  intro F _ h2 a ha
  have hJ : (J F).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det (OMA.jj F)
    rw [Matrix.det_mul, h0, Matrix.det_one] at this
    simp at this
  have hy3 : (ybar F).det ^ 3 = 1 := by
    have := congrArg Matrix.det (OMA.yyy F h2)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at this
    rw [← this]; ring
  have hy2 : (ybar F).det ^ 2 = 1 := by
    have := congrArg Matrix.det (OMA.yjy F h2)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
    have h' : ((ybar F).det ^ 2 - 1) * (J F).det = 0 := by linear_combination this
    rcases mul_eq_zero.mp h' with h | h
    · linear_combination h
    · exact absurd h hJ
  refine ⟨?_, ?_, ?_, OMA.xjx F h2 a ha, OMA.yjy F h2, OMA.tr F h2 a ha⟩
  · rw [pow_two]; exact OMA.xx F h2 a ha
  · rw [pow_three, ← mul_assoc]; exact OMA.yyy F h2
  · linear_combination hy3 - (ybar F).det * hy2
