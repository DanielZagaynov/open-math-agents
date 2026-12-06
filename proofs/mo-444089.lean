import OMAStatements.S_mo_444089
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444089.main) := by
  rintro ⟨C, hC⟩
  obtain ⟨p, hp, hCp, h1⟩ := Nat.exists_prime_gt_modEq_one (k := 4) (C + 2) (by norm_num)
  haveI := Fact.mk hp
  have hp4 : p % 4 = 1 := h1
  have hchar : ringChar (ZMod p) = p := ZMod.ringChar_zmod_n p
  obtain ⟨j, hj⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).2 (by omega)
  obtain ⟨r, hr⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rw [hchar]; omega)
  let e : Fin p ≃ ZMod p := (ZMod.finEquiv p).toEquiv
  obtain ⟨y₀, y, hy⟩ := hC (ZMod p) (by rw [hchar]; omega) ⟨j, by rw [hj]; ring⟩ p e e.injective
  apply hr
  have := hy (e.symm (r - y₀ ^ 2))
  rw [e.apply_symm_apply] at this
  exact ⟨y (e.symm (r - y₀ ^ 2)), by linear_combination (-1 : ZMod p) * this⟩
