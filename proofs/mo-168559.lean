import OMAStatements.S_mo_168559
import Mathlib

open OMA.S_mo_168559 in
theorem OMA.solution : type_of% @OMA.S_mo_168559.main := by
  let φ : FreeGroup (Fin 2) →* DihedralGroup 0 :=
    FreeGroup.lift (fun i => DihedralGroup.sr (i.val : ZMod 0))
  have hcomp : φ.comp α = 1 := by
    apply FreeGroup.ext_hom
    intro i
    simp [φ, α, pow_two]
  have hrange : ∀ y, φ (α y) = 1 := by
    intro y
    have := congrArg (fun f => f y) hcomp
    simpa using this
  have hab : φ ab = DihedralGroup.r 1 := by
    simp [φ, ab]
  have hpow : ∀ n : ℕ, φ (ab ^ n) = DihedralGroup.r (n : ZMod 0) := by
    intro n
    rw [map_pow, hab, DihedralGroup.r_one_pow]
  have part1 : ∀ j k : ℕ, j ≠ k → (ab ^ j)⁻¹ * ab ^ k ∉ α.range := by
    intro j k hjk hmem
    obtain ⟨y, hy⟩ := hmem
    have h1 := hrange y
    rw [hy, map_mul, map_inv, hpow, hpow, DihedralGroup.inv_r, DihedralGroup.r_mul_r] at h1
    have h2 : (-(j : ZMod 0) + (k : ZMod 0)) = 0 := DihedralGroup.r.inj h1
    apply hjk
    have h3 : ((k : ℤ)) = (j : ℤ) := by
      change (-(j : ℤ) + (k : ℤ)) = 0 at h2
      omega
    exact_mod_cast h3.symm
  refine ⟨part1, ?_⟩
  rw [Subgroup.index_eq_zero_iff_infinite]
  apply Infinite.of_injective (fun k : ℕ => (QuotientGroup.mk (ab ^ k) : FreeGroup (Fin 2) ⧸ α.range))
  intro j k hjk
  by_contra hne
  exact part1 j k hne (QuotientGroup.eq.mp hjk)
