import OMAStatements.S_mo_216280
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_216280.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · refine ⟨1/2, ⟨by norm_num, by norm_num⟩, fun s => ?_⟩
    simp only [OMA.S_mo_216280.normSq, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    nlinarith [sq_nonneg (s - 1/2)]
  · refine ⟨2/5, ⟨by norm_num, by norm_num⟩, fun s => ?_⟩
    simp only [OMA.S_mo_216280.normSq, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    nlinarith [sq_nonneg (s - 2/5)]
  · refine ⟨3/5, ⟨by norm_num, by norm_num⟩, fun s => ?_⟩
    simp only [OMA.S_mo_216280.normSq, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    nlinarith [sq_nonneg (s - 3/5)]
  · rintro ⟨t, ⟨h0, h1⟩, h⟩
    have h' := h (3/2)
    simp only [OMA.S_mo_216280.normSq, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h'
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  all_goals simp [Matrix.det_fin_two_of]
