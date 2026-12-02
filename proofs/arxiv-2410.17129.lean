import OMAStatements.S_arxiv_2410_17129
import Mathlib

open OMA.S_arxiv_2410_17129 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_17129.main := by
  intro n _
  have hBS : (PresentedGroup.of 0 : PresentedGroup (relBS n)) ^ n *
      (PresentedGroup.of 1 * PresentedGroup.of 0 ^ n * (PresentedGroup.of 1)⁻¹)⁻¹ = 1 := by
    have := PresentedGroup.one_of_mem (rels := relBS n) (x := FreeGroup.of 0 ^ n *
      (FreeGroup.of 1 * FreeGroup.of 0 ^ n * (FreeGroup.of 1)⁻¹)⁻¹) rfl
    simp only [map_mul, map_pow, map_inv] at this
    exact this
  have hDA : ((PresentedGroup.of 0 : PresentedGroup (relDA n)) * PresentedGroup.of 1) ^ n *
      ((PresentedGroup.of 1 * PresentedGroup.of 0) ^ n)⁻¹ = 1 := by
    have := PresentedGroup.one_of_mem (rels := relDA n) (x := (FreeGroup.of 0 * FreeGroup.of 1) ^ n *
      ((FreeGroup.of 1 * FreeGroup.of 0) ^ n)⁻¹) rfl
    simp only [map_mul, map_pow, map_inv] at this
    exact this
  set x : PresentedGroup (relBS n) := PresentedGroup.of 0 with hx
  set t : PresentedGroup (relBS n) := PresentedGroup.of 1 with ht
  set a : PresentedGroup (relDA n) := PresentedGroup.of 0 with ha
  set b : PresentedGroup (relDA n) := PresentedGroup.of 1 with hb
  have hconj1 : (t * x * t⁻¹) ^ n = t * x ^ n * t⁻¹ := by
    simp [conj_pow]
  have hconj2 : (b * a) ^ n * b = b * (a * b) ^ n := by
    have h := (SemiconjBy.pow_right (a := b) (x := a * b) (y := b * a)
      (by simp [SemiconjBy, mul_assoc]) n)
    exact h.symm
  have h1 : ∀ r ∈ relDA n, FreeGroup.lift (![x * t⁻¹, t] : Fin 2 → PresentedGroup (relBS n)) r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff.mp hr]
    have e1 : x * t⁻¹ * t = x := by group
    simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one, e1]
    have e2 : t * (x * t⁻¹) = t * x * t⁻¹ := by group
    rw [e2, hconj1]
    exact hBS
  have h2 : ∀ r ∈ relBS n, FreeGroup.lift (![a * b, b] : Fin 2 → PresentedGroup (relDA n)) r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff.mp hr]
    simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have e3 : b * (a * b) ^ n * b⁻¹ = (b * a) ^ n := by
      rw [← hconj2]; group
    rw [e3]
    exact hDA
  let φ := PresentedGroup.toGroup h1
  let ψ := PresentedGroup.toGroup h2
  have hφ0 : φ a = x * t⁻¹ := PresentedGroup.toGroup.of h1
  have hφ1 : φ b = t := PresentedGroup.toGroup.of h1
  have hψ0 : ψ x = a * b := PresentedGroup.toGroup.of h2
  have hψ1 : ψ t = b := PresentedGroup.toGroup.of h2
  have c1 : ψ.comp φ = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    fin_cases i
    · show ψ (φ a) = a
      rw [hφ0, map_mul, map_inv, hψ0, hψ1]; group
    · show ψ (φ b) = b
      rw [hφ1, hψ1]
  have c2 : φ.comp ψ = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    fin_cases i
    · show φ (ψ x) = x
      rw [hψ0, map_mul, hφ0, hφ1]; group
    · show φ (ψ t) = t
      rw [hψ1, hφ1]
  exact ⟨MonoidHom.toMulEquiv φ ψ c1 c2, hφ0, hφ1⟩
