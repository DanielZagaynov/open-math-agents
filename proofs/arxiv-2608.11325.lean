import OMAStatements.S_arxiv_2608_11325
import Mathlib

open Polynomial OMA.S_arxiv_2608_11325
theorem OMA.degree_aux (K : Type) [Field K] (C : ℕ → Type) [∀ k, AddCommGroup (C k)]
    [∀ k, Module K (C k)] [∀ k, Module.Finite K (C k)] (d : ∀ k, C (k + 1) →ₗ[K] C k)
    (hd : ∀ k, d k ∘ₗ d (k + 1) = 0) (k : ℕ) :
    Module.finrank K (C k) = Module.finrank K (H C d k) + r C d k + r C d (k + 1) := by
  have hle : LinearMap.range (d k) ≤ Z C d k := by
    cases k with
    | zero => simp [Z]
    | succ j =>
      rintro _ ⟨x, rfl⟩
      show d j (d (j+1) x) = 0
      have := LinearMap.congr_fun (hd j) x
      simpa using this
  have h1 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range (d k)).comap (Z C d k).subtype)
  have h2 := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have h3 : Module.finrank K (H C d k) + r C d (k+1) = Module.finrank K (Z C d k) := by
    show _ + Module.finrank K (LinearMap.range (d k)) = _
    rw [← h2]; exact h1
  cases k with
  | zero =>
    have : Module.finrank K (Z C d 0) = Module.finrank K (C 0) := by
      show Module.finrank K (⊤ : Submodule K (C 0)) = _
      exact finrank_top K (C 0)
    simp only [r] at h3 ⊢
    omega
  | succ j =>
    have h4 := LinearMap.finrank_range_add_finrank_ker (d j)
    have : Module.finrank K (Z C d (j+1)) = Module.finrank K (LinearMap.ker (d j)) := rfl
    simp only [r] at h3 h4 ⊢
    omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_11325.main := by
  intro K _ C _ _ _ d hd n hsub
  have hdeg := OMA.degree_aux K C d hd
  have hr0 : Module.finrank K (LinearMap.range (d n)) = 0 := by
    have := hsub (n+1) (by omega)
    have h5 := LinearMap.finrank_range_le (d n)
    have h6 : Module.finrank K (C (n+1)) = 0 := Module.finrank_zero_of_subsingleton
    omega
  have hpoly : ∑ k ∈ Finset.range (n + 1), (Module.finrank K (C k) : ℤ[X]) * X ^ k =
      ∑ k ∈ Finset.range (n + 1), (Module.finrank K (H C d k) : ℤ[X]) * X ^ k +
        (1 + X) * ∑ k ∈ Finset.range (n + 1), (r C d (k + 1) : ℤ[X]) * X ^ k := by
    have e1 : ∑ k ∈ Finset.range (n + 1), (Module.finrank K (C k) : ℤ[X]) * X ^ k =
        ∑ k ∈ Finset.range (n + 1), (Module.finrank K (H C d k) : ℤ[X]) * X ^ k +
        ∑ k ∈ Finset.range (n + 1), (r C d k : ℤ[X]) * X ^ k +
        ∑ k ∈ Finset.range (n + 1), (r C d (k + 1) : ℤ[X]) * X ^ k := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hdeg k]; push_cast; ring
    have e2 : ∑ k ∈ Finset.range (n + 1), (r C d k : ℤ[X]) * X ^ k =
        X * ∑ k ∈ Finset.range (n + 1), (r C d (k + 1) : ℤ[X]) * X ^ k := by
      rw [Finset.sum_range_succ', Finset.mul_sum, Finset.sum_range_succ]
      simp only [r]
      rw [hr0]
      simp only [Nat.cast_zero, zero_mul, add_zero, mul_zero]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    rw [e1, e2]; ring
  refine ⟨hdeg, hpoly, ?_⟩
  have := congrArg (Polynomial.eval (-1 : ℤ)) hpoly
  simpa [Polynomial.eval_finsetSum] using this
