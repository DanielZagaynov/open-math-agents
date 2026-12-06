import OMAStatements.S_mo_435903
import Mathlib

open OMA.S_mo_435903

theorem OMA.solution : type_of% @OMA.S_mo_435903.main := by
  let A : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := ![!![1,0,0;0,0,0;0,0,1], !![0,0,0;0,1,0;0,0,1]]
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![!![1,0;0,1], !![2,0;0,2]]
  refine ⟨2,3,2,2,A,B,?_,?_⟩
  · intro i j k hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [A]
  rintro ⟨X,Y,h⟩
  have hval : ∀ N:ℝ, N ≠ 0 → loss A B !![-N,1,1;1,-2/N,0] !![0,1;1,-N;1,N] = 4/N^2 := by
    intro N hN
    simp [loss, A, B, Fin.sum_univ_succ]
    field_simp
    ring
  have hexp : loss A B X Y =
      (X 0 0 * Y 0 0 + X 0 2 * Y 2 0 - 1)^2 + (X 0 0 * Y 0 1 + X 0 2 * Y 2 1)^2
      + (X 1 0 * Y 0 0 + X 1 2 * Y 2 0)^2 + (X 1 0 * Y 0 1 + X 1 2 * Y 2 1 - 1)^2
      + (X 0 1 * Y 1 0 + X 0 2 * Y 2 0 - 2)^2 + (X 0 1 * Y 1 1 + X 0 2 * Y 2 1)^2
      + (X 1 1 * Y 1 0 + X 1 2 * Y 2 0)^2 + (X 1 1 * Y 1 1 + X 1 2 * Y 2 1 - 2)^2 := by
    simp [loss, A, B, Fin.sum_univ_succ, Matrix.mul_apply]
    ring
  have hpos : 0 < loss A B X Y := by
    rw [hexp]
    by_contra hc
    rw [not_lt] at hc
    have q1 := sq_nonneg (X 0 0 * Y 0 0 + X 0 2 * Y 2 0 - 1)
    have q2 := sq_nonneg (X 0 0 * Y 0 1 + X 0 2 * Y 2 1)
    have q3 := sq_nonneg (X 1 0 * Y 0 0 + X 1 2 * Y 2 0)
    have q4 := sq_nonneg (X 1 0 * Y 0 1 + X 1 2 * Y 2 1 - 1)
    have q5 := sq_nonneg (X 0 1 * Y 1 0 + X 0 2 * Y 2 0 - 2)
    have q6 := sq_nonneg (X 0 1 * Y 1 1 + X 0 2 * Y 2 1)
    have q7 := sq_nonneg (X 1 1 * Y 1 0 + X 1 2 * Y 2 0)
    have q8 := sq_nonneg (X 1 1 * Y 1 1 + X 1 2 * Y 2 1 - 2)
    have h1 : X 0 0 * Y 0 0 + X 0 2 * Y 2 0 - 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    have h2 : X 0 0 * Y 0 1 + X 0 2 * Y 2 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    have h3 : X 1 0 * Y 0 0 + X 1 2 * Y 2 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    have h4 : X 1 0 * Y 0 1 + X 1 2 * Y 2 1 - 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    have h5 : X 0 1 * Y 1 0 + X 0 2 * Y 2 0 - 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    have h6 : X 0 1 * Y 1 1 + X 0 2 * Y 2 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    have h7 : X 1 1 * Y 1 0 + X 1 2 * Y 2 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    have h8 : X 1 1 * Y 1 1 + X 1 2 * Y 2 1 - 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    have e1 : 1 - (X 0 2 * Y 2 0 + X 1 2 * Y 2 1) = 0 := by
      linear_combination (X 1 2 * Y 2 1 - 1) * h1 - (X 0 0 * Y 0 0) * h4 - (X 0 2 * Y 2 1) * h3 + (X 1 0 * Y 0 0) * h2
    have e2 : 4 - 2 * (X 0 2 * Y 2 0 + X 1 2 * Y 2 1) = 0 := by
      linear_combination (X 1 2 * Y 2 1 - 2) * h5 - (X 0 1 * Y 1 0) * h8 - (X 0 2 * Y 2 1) * h7 + (X 1 1 * Y 1 0) * h6
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / loss A B X Y)
  have hN : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have key := h !![-((n:ℝ)+1),1,1;1,-2/((n:ℝ)+1),0] !![0,1;1,-((n:ℝ)+1);1,(n:ℝ)+1]
  rw [hval _ hN.ne'] at key
  have h4L : 4 < loss A B X Y * ((n:ℝ)+1) := by
    rw [div_lt_iff₀ hpos] at hn; nlinarith
  rw [le_div_iff₀ (by positivity)] at key
  nlinarith
