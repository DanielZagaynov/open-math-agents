import OMAStatements.S_arxiv_2204_02069
import Mathlib

open SemidirectProduct

theorem OMA.key {G S : Type} [CommGroup G] [Group S] (φ : S →* MulAut G)
    (a : G ⋊[φ] S) (ν : G) : Commute (inl ν : G ⋊[φ] S) a ↔ φ a.right ν = ν := by
  constructor
  · intro h
    have h1 := congrArg SemidirectProduct.left h.eq
    simp [SemidirectProduct.mul_left] at h1
    rw [mul_comm] at h1
    exact (mul_left_cancel h1).symm
  · intro h
    show _ = _
    ext
    · simp [SemidirectProduct.mul_left, h, mul_comm]
    · simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_02069.main := by
  intro G S X _ _ φ _ a hS
  have hb : ∀ b : G ⋊[φ] S, Commute b a ↔
        ∃ (ν : G) (m : ℤ), φ a.right ν = ν ∧ b = inl ν * a ^ m := by
    intro b
    constructor
    · intro h
      have hr : Commute b.right a.right := by
        have := h.map (SemidirectProduct.rightHom (φ := φ))
        simpa using this
      obtain ⟨m, hm⟩ := hS _ hr
      set c := b * a ^ (-m) with hc
      have hcr : c.right = 1 := by
        have : (SemidirectProduct.rightHom (φ := φ)) c = 1 := by
          rw [hc, map_mul, map_zpow]
          simp [hm]
        simpa using this
      have hcinl : c = inl c.left := by
        ext
        · simp
        · simp [hcr]
      have hcc : Commute c a := h.mul_left (Commute.zpow_left (Commute.refl a) _)
      refine ⟨c.left, m, ?_, ?_⟩
      · rw [← OMA.key, ← hcinl]; exact hcc
      · rw [← hcinl, hc, mul_assoc, ← zpow_add]; simp
    · rintro ⟨ν, m, hν, rfl⟩
      exact ((OMA.key φ a ν).2 hν).mul_left (Commute.zpow_left (Commute.refl a) _)
  refine ⟨hb, ?_⟩
  intro x y hx
  constructor
  · rintro ⟨b, hba, rfl⟩
    obtain ⟨ν, m, hν, rfl⟩ := (hb b).1 hba
    refine ⟨ν, hν, ?_⟩
    have : a ^ m ∈ MulAction.stabilizer (G ⋊[φ] S) x :=
      Subgroup.zpow_mem _ (MulAction.mem_stabilizer_iff.2 hx) m
    rw [mul_smul, MulAction.mem_stabilizer_iff.1 this]
  · rintro ⟨ν, hν, rfl⟩
    exact ⟨inl ν, (OMA.key φ a ν).2 hν, rfl⟩
