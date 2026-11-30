import OMAStatements.S_arxiv_1808_03245
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_03245.main := by
  intro r n _ _ B _ hB c
  have : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  split_ifs with hc
  · subst hc
    simp [Finset.card_univ, ZMod.card]
  · have hx : ∃ x, B c x ≠ 0 := by
      by_contra h
      push Not at h
      exact hc (hB.1 c h)
    obtain ⟨x0, hx0⟩ := hx
    let ψ : AddChar (Fin n → ZMod r) ℂ := ZMod.stdAddChar.compAddMonoidHom (B c).toAddMonoidHom
    have hψ : ψ ≠ 1 := by
      intro h
      have := congrArg (fun χ : AddChar (Fin n → ZMod r) ℂ => χ x0) h
      simp only [AddChar.one_apply] at this
      have h2 : ZMod.stdAddChar (B c x0) = ZMod.stdAddChar (0 : ZMod r) := by
        rw [AddChar.map_zero_eq_one]; exact this
      exact hx0 (ZMod.injective_stdAddChar h2)
    have := AddChar.sum_eq_zero_of_ne_one hψ
    exact this
