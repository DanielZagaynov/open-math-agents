import OMAStatements.S_arxiv_2108_04120
import Mathlib

open scoped ComplexOrder
open Matrix

open OMA.S_arxiv_2108_04120

theorem OMA.e_diag {d : ℕ} (v : Fin d → ℂ) :
    e (diagonal v) = diagonal (fun i => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * v i)) := by
  unfold e
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2108_04120.main) := by
  intro H
  set L : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, 1] with hL
  set h : Matrix (Fin 2) (Fin 2) ℂ := 1 + vecMulVec (fun _ => (1:ℂ)) (star (fun _ => (1:ℂ))) with hh
  have hLH : L.IsHermitian := by
    rw [hL]; apply Matrix.isHermitian_diagonal_of_self_adjoint
    ext i; fin_cases i <;> simp
  have hLim : ∀ i j, (L i j).im = 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [hL]
  have hLd : L.IsDiag := by rw [hL]; exact Matrix.isDiag_diagonal _
  have hT : ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℂ) T
      : Matrix (Fin 2) (Fin 2) ℂ).IsDiag := by
    simp [Matrix.isDiag_one]
  have heL : ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℂ) T
      : Matrix (Fin 2) (Fin 2) ℂ) = e L := by
    rw [hL, OMA.e_diag]
    simp only [MonoidHom.one_apply, Units.val_one]
    rw [← Matrix.diagonal_one]
    congr 1
    ext i; fin_cases i <;> simp [Complex.exp_two_pi_mul_I]
  have hpos : h ∈ Pos (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℂ) := by
    refine ⟨?_, ?_⟩
    · exact Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_vecMulVec_self_star _)
    · simp
  have key := H 2 1 L hLH hLim hLd hT heL h hpos (1/2)
  have hz : ((1/2 : ℂ) • L) = diagonal ![0, 1/2] := by
    rw [hL, ← Matrix.diagonal_smul]; congr 1; ext i; fin_cases i <;> simp
  have hz' : -((1/2 : ℂ) • L) = diagonal ![0, -(1/2)] := by
    rw [hz, Matrix.diagonal_neg]; congr 1; ext i; fin_cases i <;> simp
  rw [hz', hz, OMA.e_diag, OMA.e_diag] at key
  have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1/2)) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (1/2) = Real.pi * Complex.I by ring]
    exact Complex.exp_pi_mul_I
  have h2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-(1/2))) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (-(1/2)) = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have D1 : (diagonal fun i => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (![0, 1/2] : Fin 2 → ℂ) i))
      = diagonal ![1, -1] := by
    congr 1; ext i; fin_cases i
    · simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact h1
  have D2 : (diagonal fun i => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (![0, -(1/2)] : Fin 2 → ℂ) i))
      = diagonal ![1, -1] := by
    congr 1; ext i; fin_cases i
    · simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact h2
  rw [D1, D2] at key
  have := congrFun (congrFun key 0) 1
  simp [hh, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec] at this
  norm_num at this
