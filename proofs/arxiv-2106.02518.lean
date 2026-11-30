import OMAStatements.S_arxiv_2106_02518
import Mathlib

theorem OMA.aux_bij {V₁ V V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    (i : V₁ →ₗ[ℂ] V) (q : V →ₗ[ℂ] V₂)
    (hi : Function.Injective i) (hq : Function.Surjective q) (he : Function.Exact i q)
    (A : Module.End ℂ V₁) (B : Module.End ℂ V) (C : Module.End ℂ V₂)
    (hA : ∀ x, B (i x) = i (A x)) (hC : ∀ v, C (q v) = q (B v)) :
    Function.Bijective B ↔ Function.Bijective A ∧ Function.Bijective C := by
  constructor
  · intro hB
    have hAi : Function.Injective A := by
      intro x y hxy
      apply hi
      apply hB.1
      rw [hA, hA, hxy]
    have hCs : Function.Surjective C := by
      intro z
      obtain ⟨v, rfl⟩ := hq z
      obtain ⟨u, rfl⟩ := hB.2 v
      exact ⟨q u, hC u⟩
    exact ⟨⟨hAi, LinearMap.injective_iff_surjective.mp hAi⟩,
      ⟨LinearMap.injective_iff_surjective.mpr hCs, hCs⟩⟩
  · rintro ⟨hAb, hCb⟩
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have h1 : q v = 0 := by
        apply hCb.1
        rw [hC, hv, map_zero, map_zero]
      obtain ⟨w, rfl⟩ := (he v).mp h1
      have h2 : A w = 0 := by
        apply hi
        rw [← hA, hv, map_zero]
      have h3 : w = 0 := by
        apply hAb.1
        rw [h2, map_zero]
      rw [h3, map_zero]
    · intro v
      obtain ⟨x, hx⟩ := hCb.2 (q v)
      obtain ⟨u, rfl⟩ := hq x
      have h1 : q (v - B u) = 0 := by
        rw [map_sub, ← hC, hx, sub_self]
      obtain ⟨w, hw⟩ := (he _).mp h1
      obtain ⟨w', rfl⟩ := hAb.2 w
      refine ⟨u + i w', ?_⟩
      rw [map_add, hA, hw]
      abel

theorem OMA.aux_nil {V₁ V V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V₂] [Module ℂ V₂]
    (i : V₁ →ₗ[ℂ] V) (q : V →ₗ[ℂ] V₂)
    (hi : Function.Injective i) (hq : Function.Surjective q) (he : Function.Exact i q)
    (A : Module.End ℂ V₁) (B : Module.End ℂ V) (C : Module.End ℂ V₂)
    (hA : ∀ x, B (i x) = i (A x)) (hC : ∀ v, C (q v) = q (B v)) :
    IsNilpotent B ↔ IsNilpotent A ∧ IsNilpotent C := by
  have pA : ∀ n x, (B ^ n) (i x) = i ((A ^ n) x) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hA]
  have pC : ∀ n v, (C ^ n) (q v) = q ((B ^ n) v) := by
    intro n
    induction n with
    | zero => intro v; simp
    | succ n ih => intro v; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hC]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨⟨n, ?_⟩, ⟨n, ?_⟩⟩
    · ext x
      apply hi
      rw [← pA, hn]
      simp
    · ext z
      obtain ⟨v, rfl⟩ := hq z
      rw [pC, hn]
      simp
  · rintro ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
    refine ⟨a + c, ?_⟩
    ext v
    have h1 : q ((B ^ c) v) = 0 := by
      rw [← pC, hc]
      simp
    obtain ⟨w, hw⟩ := (he _).mp h1
    rw [pow_add, Module.End.mul_apply, ← hw, pA, ha]
    simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_02518.main := by
  intro J V₁ V V₂ _ _ _ _ _ _ _ _ i q hi hq he I N _ A B C hA hC
  have hA' : ∀ j x, B j (i x) = i (A j x) := fun j x => LinearMap.congr_fun (hA j) x
  have hC' : ∀ j v, C j (q v) = q (B j v) := fun j v => LinearMap.congr_fun (hC j) v
  unfold OMA.S_arxiv_2106_02518.Satisfies
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun j hj => ?_, fun j hj => ?_⟩, ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
    · exact ((OMA.aux_bij i q hi hq he (A j) (B j) (C j) (hA' j) (hC' j)).mp (h1 j hj)).1
    · exact ((OMA.aux_nil i q hi hq he (A j) (B j) (C j) (hA' j) (hC' j)).mp (h2 j hj)).1
    · exact ((OMA.aux_bij i q hi hq he (A j) (B j) (C j) (hA' j) (hC' j)).mp (h1 j hj)).2
    · exact ((OMA.aux_nil i q hi hq he (A j) (B j) (C j) (hA' j) (hC' j)).mp (h2 j hj)).2
  · rintro ⟨⟨a1, a2⟩, ⟨c1, c2⟩⟩
    exact ⟨fun j hj => (OMA.aux_bij i q hi hq he (A j) (B j) (C j) (hA' j) (hC' j)).mpr
        ⟨a1 j hj, c1 j hj⟩,
      fun j hj => (OMA.aux_nil i q hi hq he (A j) (B j) (C j) (hA' j) (hC' j)).mpr
        ⟨a2 j hj, c2 j hj⟩⟩
