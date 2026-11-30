import OMAStatements.S_arxiv_2312_03981
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_03981.main := by
  intro G _ H hH
  constructor
  · intro h
    infer_instance
  · intro h
    rw [Group.residuallyFinite_iff_exists_finiteIndex]
    intro g hg
    by_cases hgH : g ∈ H
    · have hne : (⟨g, hgH⟩ : H) ≠ 1 := by
        intro h1
        exact hg (congrArg Subtype.val h1)
      obtain ⟨K, hK, hgK⟩ := Group.residuallyFinite_iff_exists_finiteIndex.mp h ⟨g, hgH⟩ hne
      refine ⟨K.map H.subtype, ?_, ?_⟩
      · constructor
        rw [Subgroup.index_map_subtype]
        exact Nat.mul_ne_zero hK.index_ne_zero hH.index_ne_zero
      · intro hmem
        obtain ⟨x, hx, hxg⟩ := Subgroup.mem_map.mp hmem
        apply hgK
        have : x = ⟨g, hgH⟩ := Subtype.ext hxg
        rw [← this]
        exact hx
    · exact ⟨H, hH, hgH⟩
