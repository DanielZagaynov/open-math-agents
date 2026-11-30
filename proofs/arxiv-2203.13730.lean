import OMAStatements.S_arxiv_2203_13730
import Mathlib

open OMA.S_arxiv_2203_13730 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_13730.main := by
  intro G V _ _ _ _ ρ _
  classical
  have key : ∀ (g h : G), regularAction g (EuclideanSpace.basisFun G ℂ h) = EuclideanSpace.basisFun G ℂ (g * h) := by
    intro g h
    unfold regularAction
    convert OrthonormalBasis.equiv_apply_basis _ _ _ h using 2
    rfl
  constructor
  · rintro ⟨v, b, hb⟩
    refine ⟨(EuclideanSpace.basisFun G ℂ).equiv b (Equiv.refl G), ?_⟩
    intro g x
    have : ((EuclideanSpace.basisFun G ℂ).equiv b (Equiv.refl G)).toLinearEquiv.toLinearMap ∘ₗ (regularAction g).toLinearEquiv.toLinearMap
        = (ρ g) ∘ₗ ((EuclideanSpace.basisFun G ℂ).equiv b (Equiv.refl G)).toLinearEquiv.toLinearMap := by
      apply (EuclideanSpace.basisFun G ℂ).toBasis.ext
      intro h
      simp only [OrthonormalBasis.coe_toBasis, LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
      rw [key, OrthonormalBasis.equiv_apply_basis, OrthonormalBasis.equiv_apply_basis]
      simp only [Equiv.refl_apply, hb, map_mul, Module.End.mul_apply]
    exact LinearMap.congr_fun this x
  · rintro ⟨U, hU⟩
    refine ⟨U (EuclideanSpace.basisFun G ℂ 1), (EuclideanSpace.basisFun G ℂ).map U, ?_⟩
    intro g
    rw [OrthonormalBasis.map_apply, ← hU, key, mul_one]
