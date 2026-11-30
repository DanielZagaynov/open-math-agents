import OMAStatements.S_arxiv_2011_01932
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_01932.main := by
  intro D h v hD hh hv0 hhd hvd
  have hvc : ContinuousOn v (Ici 0) := fun t ht => (hvd t ht).continuousWithinAt
  have hhc : ContinuousOn h (Ici 0) := fun t ht => (hhd t ht).continuousWithinAt
  have key : ∀ t ∈ Ici (0:ℝ), v t ≤ 0 := by
    intro t2 ht2
    by_contra hpos
    rw [not_le] at hpos
    have hcl : IsClosed (Icc 0 t2 ∩ v ⁻¹' Iic 0) :=
      ContinuousOn.preimage_isClosed_of_isClosed (hvc.mono Icc_subset_Ici_self) isClosed_Icc isClosed_Iic
    have hKc : IsCompact (Icc 0 t2 ∩ v ⁻¹' Iic 0) :=
      isCompact_Icc.of_isClosed_subset hcl inter_subset_left
    have hne : (Icc 0 t2 ∩ v ⁻¹' Iic 0).Nonempty :=
      ⟨0, ⟨le_refl 0, ht2⟩, by simp only [mem_preimage, mem_Iic]; linarith⟩
    obtain ⟨t0, ⟨⟨ht00, ht0t2⟩, ht0v⟩, ht0max⟩ := hKc.exists_isGreatest hne
    simp only [mem_preimage, mem_Iic] at ht0v
    have hlt : t0 < t2 := lt_of_le_of_ne ht0t2 (by rintro rfl; linarith)
    have hposon : ∀ s ∈ Ioc t0 t2, 0 < v s := by
      intro s hs
      by_contra hc
      rw [not_lt] at hc
      have : s ≤ t0 := ht0max ⟨⟨by linarith [hs.1], hs.2⟩, hc⟩
      linarith [hs.1]
    have hanti : AntitoneOn v (Icc t0 t2) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc t0 t2) (hvc.mono (fun x hx => le_trans ht00 hx.1))
      · rw [interior_Icc]
        intro s hs
        have hs0 : (0:ℝ) < s := lt_of_le_of_lt ht00 hs.1
        exact ((hvd s (le_of_lt hs0)).hasDerivAt (Ici_mem_nhds hs0)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        have hs0 : (0:ℝ) < s := lt_of_le_of_lt ht00 hs.1
        rw [((hvd s (le_of_lt hs0)).hasDerivAt (Ici_mem_nhds hs0)).deriv]
        have h1 := hD (h s) (hh s (le_of_lt hs0))
        have h2 := hposon s ⟨hs.1, le_of_lt hs.2⟩
        nlinarith
    have := hanti ⟨le_refl t0, ht0t2⟩ ⟨ht0t2, le_refl t2⟩ ht0t2
    linarith
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hhc
  · rw [interior_Ici]
    intro s hs
    exact ((hhd s (mem_Ici.mpr (le_of_lt (mem_Ioi.mp hs)))).hasDerivAt (Ici_mem_nhds (mem_Ioi.mp hs))).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro s hs
    rw [((hhd s (mem_Ici.mpr (le_of_lt (mem_Ioi.mp hs)))).hasDerivAt (Ici_mem_nhds (mem_Ioi.mp hs))).deriv]
    exact key s (mem_Ici.mpr (le_of_lt (mem_Ioi.mp hs)))
