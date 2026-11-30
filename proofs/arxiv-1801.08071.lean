import OMAStatements.S_arxiv_1801_08071
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_08071.main := by
  intro R V W _ _ _ _ _ A B _ _ _ _ dV dW hV hW
  have mem : ∀ (p : ℤ) (f : OMA.S_arxiv_1801_08071.degreeHom A B p),
      (f : V →ₗ[R] W).comp (dV : V →ₗ[R] V) -
        (p.negOnePow : ℤ) • (dW : W →ₗ[R] W).comp (f : V →ₗ[R] W)
        ∈ OMA.S_arxiv_1801_08071.degreeHom A B (p - 1) := by
    intro p f i x hx
    have h1 : (f : V →ₗ[R] W) ((dV : V →ₗ[R] V) x) ∈ B (i + (p - 1)) := by
      have := f.2 (i + -1) _ (dV.2 i x hx)
      have e : i + -1 + p = i + (p - 1) := by ring
      rw [e] at this; exact this
    have h2 : (dW : W →ₗ[R] W) ((f : V →ₗ[R] W) x) ∈ B (i + (p - 1)) := by
      have := dW.2 (i + p) _ (f.2 i x hx)
      have e : i + p + -1 = i + (p - 1) := by ring
      rw [e] at this; exact this
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    exact (B _).sub_mem h1 ((B _).smul_of_tower_mem _ h2)
  refine ⟨fun p =>
    { toFun := fun f => ⟨_, mem p f⟩
      map_add' := fun f g => by
        apply Subtype.ext
        simp only [Submodule.coe_add, LinearMap.add_comp, LinearMap.comp_add, smul_add]
        abel
      map_smul' := fun r f => by
        apply Subtype.ext
        simp only [Submodule.coe_smul, LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply, smul_sub]
        rw [smul_comm r] },
    fun p f => rfl, fun p => ?_⟩
  ext f x
  have hV' : ∀ y, (dV : V →ₗ[R] V) ((dV : V →ₗ[R] V) y) = 0 := fun y => by
    simpa using LinearMap.congr_fun hV y
  have hW' : ∀ y, (dW : W →ₗ[R] W) ((dW : W →ₗ[R] W) y) = 0 := fun y => by
    simpa using LinearMap.congr_fun hW y
  have hs : ((p - 1).negOnePow : ℤ) = - (p.negOnePow : ℤ) := by
    rw [Int.negOnePow_sub, Int.negOnePow_one]; simp
  simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
    Submodule.coe_zero, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_zsmul, hV', hW', hs]
  simp
