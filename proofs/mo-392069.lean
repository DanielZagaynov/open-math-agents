import OMAStatements.S_mo_392069
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392069.main := by
  intro E
  have hv : (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 4)) ∈ Metric.sphere (0:EuclideanSpace ℝ (Fin 4)) 1 := by simp
  have hw : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) ∈ Metric.sphere (0:EuclideanSpace ℝ (Fin 4)) 1 := by simp
  have hwK : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) ∈ (ℝ ∙ (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 4)))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; simp [EuclideanSpace.inner_single_left]
  refine ⟨(ℝ ∙ (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection, ⟨_, hw⟩, ⟨_, hv⟩, ?_, ?_, ?_, ?_⟩
  · exact Submodule.reflection_mem_subspace_eq_self hwK
  · rw [map_neg, Submodule.reflection_mem_subspace_eq_self hwK]
  · exact Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  · intro h
    have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 1) h
    simp at h2
    rw [PiLp.neg_apply] at h2; simp at h2; norm_num at h2
