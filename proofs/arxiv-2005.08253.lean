import OMAStatements.S_arxiv_2005_08253
import Mathlib

open Matrix

def OMA.colM {K : Type} [Field K] (α : K) : Matrix (Fin 8) (Fin 8) K :=
  !![1, -α, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     α, -α^2, 0, 1, -α, 0, 0, 0;
     -1, α, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, -α;
     0, 0, 0, 0, 0, 0, 0, 1]

def OMA.colMinv {K : Type} [Field K] (α : K) : Matrix (Fin 8) (Fin 8) K :=
  !![1, α, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, α, 0, 0, 0;
     1, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, α;
     0, 0, 0, 0, 0, 0, 0, 1]

theorem OMA.colM_mul {K : Type} [Field K] (α : K) : OMA.colM α * OMA.colMinv α = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OMA.colM, OMA.colMinv, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem OMA.colMinv_mul {K : Type} [Field K] (α : K) : OMA.colMinv α * OMA.colM α = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OMA.colM, OMA.colMinv, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem OMA.restr_mul {K : Type} [Field K] (α x t : K) :
    OMA.S_arxiv_2005_08253.restricted α x t * OMA.colM α = OMA.S_arxiv_2005_08253.reduced x t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OMA.S_arxiv_2005_08253.restricted, OMA.S_arxiv_2005_08253.reduced, OMA.colM, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08253.main := by
  intro K _ α
  refine ⟨LinearEquiv.ofLinear (Matrix.toLin' (OMA.colM α)) (Matrix.toLin' (OMA.colMinv α))
    (by rw [← Matrix.toLin'_mul, OMA.colM_mul, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, OMA.colMinv_mul, Matrix.toLin'_one]), ?_⟩
  intro x t v
  simp only [LinearEquiv.ofLinear_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, OMA.restr_mul]
