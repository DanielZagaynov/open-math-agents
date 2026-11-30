import OMAStatements.S_arxiv_1801_01942
import Mathlib

open OMA.S_arxiv_1801_01942

theorem OMA.ker_le {V : Type} [AddCommGroup V] [Module ℂ V] (Y : Module.End ℂ V) (n : ℕ) :
    LinearMap.ker (Y - 1) ≤ LinearMap.ker (Y ^ n - 1) := by
  rw [← geom_sum_mul, Module.End.mul_eq_comp]
  exact LinearMap.ker_le_ker_comp _ _

theorem OMA.range_le {V : Type} [AddCommGroup V] [Module ℂ V] (Y : Module.End ℂ V) (n : ℕ) :
    LinearMap.range (Y ^ n - 1) ≤ LinearMap.range (Y - 1) := by
  rw [← mul_geom_sum, Module.End.mul_eq_comp]
  exact LinearMap.range_comp_le_range _ _

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_01942.main := by
  intro V _ _ _ p X l hp hX hl
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hl hp
  have hXm : (X ^ l) ^ m = X := by
    rw [← pow_mul, pow_eq_pow_mod _ hX, hm, pow_one]
  have hker : LinearMap.ker (X ^ l - 1) = LinearMap.ker (X - 1) := by
    apply le_antisymm
    · have := OMA.ker_le (X ^ l) m
      rwa [hXm] at this
    · exact OMA.ker_le X l
  have hran : LinearMap.range (X ^ l - 1) = LinearMap.range (X - 1) := by
    apply le_antisymm
    · exact OMA.range_le X l
    · have := OMA.range_le (X ^ l) m
      rwa [hXm] at this
  rw [hker, hran]
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hN1 : (X - 1) * cyclicNorm p X = 0 := by
    rw [cyclicNorm, mul_geom_sum, hX, sub_self]
  have h1N : cyclicNorm p X * (X - 1) = 0 := by
    rw [cyclicNorm, geom_sum_mul, hX, sub_self]
  constructor
  · apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, hN1]; rfl
    · intro x hx
      have hr : ∀ r, (X ^ r) x = x := by
        intro r
        have := OMA.ker_le X r hx
        rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
        simpa using this
      have hNx : cyclicNorm p X x = (p : ℂ) • x := by
        simp [cyclicNorm, LinearMap.sum_apply, hr]
        exact (Nat.cast_smul_eq_nsmul ℂ p x).symm
      refine ⟨(p : ℂ)⁻¹ • x, ?_⟩
      rw [map_smul, hNx, smul_smul, inv_mul_cancel₀ hp0, one_smul]
  · apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, h1N]; rfl
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      have key : (p : ℂ) • x = ∑ r ∈ Finset.range p, (x - (X ^ r) x) := by
        rw [Finset.sum_sub_distrib]
        have : ∑ r ∈ Finset.range p, (X ^ r) x = cyclicNorm p X x := by
          simp [cyclicNorm, LinearMap.sum_apply]
        rw [this, hx]; simp
        exact Nat.cast_smul_eq_nsmul ℂ p x
      have hmem : (p : ℂ) • x ∈ LinearMap.range (X - 1) := by
        rw [key]
        apply Submodule.sum_mem
        intro r _
        apply OMA.range_le X r
        refine ⟨-x, ?_⟩
        simp
        abel
      have := Submodule.smul_mem _ (p : ℂ)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hp0, one_smul] at this
