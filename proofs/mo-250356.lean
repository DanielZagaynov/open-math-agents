import OMAStatements.S_mo_250356
import Mathlib

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

theorem OMA.aux_id (s : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.trace (star s * s)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      star s * s + Matrix.adjugate s * star (Matrix.adjugate s) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two, Matrix.vecMul,
      dotProduct, Matrix.star_apply] <;> ring

theorem OMA.tr_sq (c : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖Matrix.trace c‖ ^ 2 ≤ 2 * (Matrix.trace (star c * c)).re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
    Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg ((c 0 0).re - (c 1 1).re), sq_nonneg ((c 0 0).im - (c 1 1).im),
    sq_nonneg (c 0 1).re, sq_nonneg (c 0 1).im, sq_nonneg (c 1 0).re, sq_nonneg (c 1 0).im]

theorem OMA.tr_le (c : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.trace (star c * c)).re ≤ 2 * ‖c‖ ^ 2 := by
  have h1 : star c * c ≤ algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (‖c‖ ^ 2) :=
    CStarAlgebra.star_mul_le_algebraMap_norm_sq
  rw [Algebra.algebraMap_eq_smul_one] at h1
  have h2 := (Matrix.le_iff.mp h1).trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one] at h2
  have h3 := (Complex.nonneg_iff.mp h2).1
  simp at h3
  have h4 : ((‖c‖ : ℂ) ^ 2).re = ‖c‖ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h4] at h3
  linarith

theorem OMA.norm_tr (c : Matrix (Fin 2) (Fin 2) ℂ) : ‖Matrix.trace c‖ ≤ 2 * ‖c‖ := by
  have h1 := OMA.tr_sq c
  have h2 := OMA.tr_le c
  by_contra hlt
  have hlt2 := not_le.mp hlt
  nlinarith [norm_nonneg c, norm_nonneg (Matrix.trace c)]

theorem OMA.tr_real (s : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ N : ℝ, 0 ≤ N ∧ ‖s‖ * ‖s‖ ≤ N ∧
      (Matrix.trace (star s * s)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) N := by
  have h0 : 0 ≤ Matrix.trace (star s * s) := by
    have := (Matrix.posSemidef_conjTranspose_mul_self s).trace_nonneg
    simpa [Matrix.star_eq_conjTranspose] using this
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp h0
  have hz : Matrix.trace (star s * s) = (((Matrix.trace (star s * s)).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simpa using him.symm)
  have e : (Matrix.trace (star s * s)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (Matrix.trace (star s * s)).re := by
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, ← hz]
  refine ⟨_, hre, ?_, e⟩
  have hle : star s * s ≤
      algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (Matrix.trace (star s * s)).re := by
    rw [← e, OMA.aux_id]
    exact le_add_of_nonneg_right (mul_star_self_nonneg _)
  have := (CStarAlgebra.norm_le_iff_le_algebraMap (star s * s) hre (star_mul_self_nonneg s)).mpr hle
  rwa [CStarRing.norm_star_mul_self] at this

theorem OMA.lin (t : ℂ) (P X : Matrix (Fin 2) (Fin 2) ℂ)
    (h : t • (1 : Matrix (Fin 2) (Fin 2) ℂ) = P + X) :
    (3 * t) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (2 : ℂ) • P =
      t • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (X + X) := by
  have hP : P = t • (1 : Matrix (Fin 2) (Fin 2) ℂ) - X := by rw [h]; abel
  subst hP
  module

theorem OMA.lin2 (t : ℂ) (P X : Matrix (Fin 2) (Fin 2) ℂ)
    (h : t • (1 : Matrix (Fin 2) (Fin 2) ℂ) = P + X) :
    (3 * t) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (2 : ℂ) • P = P + (X + X + X) := by
  rw [mul_smul, h]
  module

noncomputable def OMA.g : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  (3 : ℂ) • (Matrix.traceLinearMap (Fin 2) ℂ ℂ).smulRight (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (2 : ℂ) • LinearMap.id

theorem OMA.g_apply (a : Matrix (Fin 2) (Fin 2) ℂ) :
    OMA.g a = (3 * Matrix.trace a) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (2 : ℂ) • a := by
  simp [OMA.g, mul_smul]

theorem OMA.g_star (c : Matrix (Fin 2) (Fin 2) ℂ) : OMA.g (star c) = star (OMA.g c) := by
  rw [OMA.g_apply, OMA.g_apply]
  simp [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]

theorem OMA.g_pos (a : Matrix (Fin 2) (Fin 2) ℂ) (ha : 0 ≤ a) : 0 ≤ OMA.g a := by
  obtain ⟨s, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  rw [OMA.g_apply, OMA.lin2 _ _ _ (OMA.aux_id s)]
  exact add_nonneg (star_mul_self_nonneg s) (add_nonneg (add_nonneg (mul_star_self_nonneg _)
    (mul_star_self_nonneg _)) (mul_star_self_nonneg _))

theorem OMA.c64 (a : Matrix (Fin 2) (Fin 2) ℂ) : (64 : ℂ) • a = (64 : ℝ) • a := by
  rw [← Complex.coe_smul]; norm_num

noncomputable def OMA.f : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ]
    Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ :=
  OMA.g.prod ((64 : ℂ) • LinearMap.id)

theorem OMA.f_apply (a : Matrix (Fin 2) (Fin 2) ℂ) : OMA.f a = (OMA.g a, (64 : ℝ) • a) := by
  rw [← OMA.c64]
  simp [OMA.f]

theorem OMA.f_pos (a : Matrix (Fin 2) (Fin 2) ℂ) (ha : 0 ≤ a) : 0 ≤ OMA.f a := by
  rw [OMA.f_apply]
  refine Prod.le_def.mpr ⟨?_, ?_⟩
  · exact OMA.g_pos a ha
  · exact smul_nonneg (by norm_num) ha

theorem OMA.g_cs (a b : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℝ) (hμ : 64 * (‖a‖ * ‖a‖) ≤ μ) :
    OMA.g (star b * a) * OMA.g (star a * b) ≤ μ • OMA.g (star b * b) := by
  have hc : star b * a = star (star a * b) := by simp
  rw [hc, OMA.g_star]
  have hcn : ‖star a * b‖ ≤ ‖a‖ * ‖b‖ := by
    calc ‖star a * b‖ ≤ ‖star a‖ * ‖b‖ := norm_mul_le _ _
      _ = ‖a‖ * ‖b‖ := by rw [norm_star]
  generalize star a * b = c at hcn ⊢
  have h1 : star (OMA.g c) * OMA.g c ≤
      algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (‖OMA.g c‖ ^ 2) :=
    CStarAlgebra.star_mul_le_algebraMap_norm_sq
  have h2 : ‖OMA.g c‖ ≤ 8 * (‖a‖ * ‖b‖) := by
    have ht := OMA.norm_tr c
    rw [OMA.g_apply]
    calc ‖(3 * Matrix.trace c) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (2 : ℂ) • c‖
        ≤ ‖(3 * Matrix.trace c) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ + ‖(2 : ℂ) • c‖ :=
          norm_sub_le _ _
      _ = 3 * ‖Matrix.trace c‖ + 2 * ‖c‖ := by
          rw [norm_smul, norm_smul, norm_one, norm_mul]; norm_num
      _ ≤ 8 * (‖a‖ * ‖b‖) := by linarith
  obtain ⟨N, hN0, hN, hNe⟩ := OMA.tr_real b
  have h3 : algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (‖b‖ * ‖b‖) ≤ OMA.g (star b * b) := by
    rw [OMA.g_apply, OMA.lin _ _ _ (OMA.aux_id b), hNe]
    calc algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (‖b‖ * ‖b‖)
        ≤ algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) N :=
          algebraMap_mono (Matrix (Fin 2) (Fin 2) ℂ) hN
      _ ≤ _ := le_add_of_nonneg_right
          (add_nonneg (mul_star_self_nonneg _) (mul_star_self_nonneg _))
  have hμ0 : 0 ≤ μ := le_trans (by positivity) hμ
  have h4 : ‖OMA.g c‖ ^ 2 ≤ μ * (‖b‖ * ‖b‖) := by
    have s1 : ‖OMA.g c‖ ^ 2 ≤ (8 * (‖a‖ * ‖b‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    have s2 : (64 * (‖a‖ * ‖a‖)) * (‖b‖ * ‖b‖) ≤ μ * (‖b‖ * ‖b‖) :=
      mul_le_mul_of_nonneg_right hμ (mul_nonneg (norm_nonneg b) (norm_nonneg b))
    calc ‖OMA.g c‖ ^ 2 ≤ (8 * (‖a‖ * ‖b‖)) ^ 2 := s1
      _ = (64 * (‖a‖ * ‖a‖)) * (‖b‖ * ‖b‖) := by ring
      _ ≤ μ * (‖b‖ * ‖b‖) := s2
  calc star (OMA.g c) * OMA.g c
      ≤ algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (‖OMA.g c‖ ^ 2) := h1
    _ ≤ algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (μ * (‖b‖ * ‖b‖)) :=
        algebraMap_mono (Matrix (Fin 2) (Fin 2) ℂ) h4
    _ = μ • algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (‖b‖ * ‖b‖) := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, mul_smul]
    _ ≤ μ • OMA.g (star b * b) := smul_le_smul_of_nonneg_left h3 hμ0

theorem OMA.f_cs (a b : Matrix (Fin 2) (Fin 2) ℂ) :
    OMA.f (star b * a) * OMA.f (star a * b) ≤ ‖OMA.f (star a * a)‖ • OMA.f (star b * b) := by
  have hμ : 64 * (‖a‖ * ‖a‖) ≤ ‖OMA.f (star a * a)‖ := by
    have h1 : ‖(OMA.f (star a * a)).2‖ ≤ ‖OMA.f (star a * a)‖ := norm_snd_le _
    have h2 : (OMA.f (star a * a)).2 = (64 : ℝ) • (star a * a) := by rw [OMA.f_apply]
    rw [h2, norm_smul, CStarRing.norm_star_mul_self] at h1
    simpa using h1
  generalize ‖OMA.f (star a * a)‖ = μ at hμ ⊢
  rw [OMA.f_apply, OMA.f_apply, OMA.f_apply]
  refine Prod.le_def.mpr ⟨?_, ?_⟩
  · exact OMA.g_cs a b μ hμ
  · show ((64:ℝ) • (star b * a)) * ((64:ℝ) • (star a * b)) ≤ μ • ((64:ℝ) • (star b * b))
    have h1 : star b * (a * star a) * b ≤ ‖a * star a‖ • (star b * b) :=
      CStarAlgebra.star_left_conjugate_le_norm_smul (IsSelfAdjoint.mul_star_self a)
    rw [CStarRing.norm_self_mul_star] at h1
    have e1 : ((64:ℝ) • (star b * a)) * ((64:ℝ) • (star a * b)) =
        (64 * 64 : ℝ) • (star b * (a * star a) * b) := by
      rw [smul_mul_smul_comm]
      congr 1
      simp only [mul_assoc]
    rw [e1]
    calc (64 * 64 : ℝ) • (star b * (a * star a) * b)
        ≤ (64 * 64 : ℝ) • ((‖a‖ * ‖a‖) • (star b * b)) :=
          smul_le_smul_of_nonneg_left h1 (by norm_num)
      _ = (64 * (‖a‖ * ‖a‖)) • ((64:ℝ) • (star b * b)) := by
          rw [smul_smul, smul_smul]; congr 1; ring
      _ ≤ μ • ((64:ℝ) • (star b * b)) :=
          smul_le_smul_of_nonneg_right hμ (smul_nonneg (by norm_num) (star_mul_self_nonneg b))

theorem OMA.f_not_tp : ¬ OMA.S_mo_250356.TwoPositive OMA.f := by
  intro h
  have hpsd : (Matrix.fromBlocks (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) !![0, 1; 0, 0]
      !![0, 0; 1, 0] !![0, 0; 0, 1]).PosSemidef := by
    have e : Matrix.fromBlocks (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) !![0, 1; 0, 0]
        !![0, 0; 1, 0] !![0, 0; 0, 1] =
        Matrix.vecMulVec (Sum.elim ![1, 0] ![0, 1]) (star (Sum.elim ![1, 0] ![0, 1])) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.vecMulVec_apply]
    rw [e]
    exact Matrix.posSemidef_vecMulVec_self_star _
  obtain ⟨h1, -⟩ := h _ _ _ _ hpsd
  have key := (h1.submatrix ![Sum.inl 0, Sum.inr 1]).dotProduct_mulVec_nonneg ![1, 1]
  simp [OMA.f_apply, OMA.g_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.trace] at key
  have := (Complex.nonneg_iff.mp key).1
  norm_num at this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250356.main) := by
  intro H
  exact OMA.f_not_tp (H OMA.f OMA.f_pos OMA.f_cs)
