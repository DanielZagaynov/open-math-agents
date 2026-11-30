import OMAStatements.S_arxiv_2603_08404
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_08404.main := by
  intro E F G _ _ _ _ _ _ _ _ _ f g k ℓ μ hgf hF bnd
  have hle : LinearMap.range f ≤ LinearMap.ker g := by
    rintro _ ⟨x, rfl⟩
    have := congrArg (fun h => h x) hgf
    simpa using this
  have h1 := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have h2 := Submodule.finrank_quotient_add_finrank bnd
  have h3 := LinearMap.finrank_range_add_finrank_ker g
  show (Module.finrank ℝ (LinearMap.range g) : ℤ) = (μ k : ℤ) + μ (k - ℓ + 1) - Module.finrank ℝ (LinearMap.ker g ⧸ bnd) - Module.finrank ℝ (LinearMap.range f)
  have h1' : Module.finrank ℝ bnd = Module.finrank ℝ (LinearMap.range f) := h1
  omega
