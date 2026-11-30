import OMAStatements.S_arxiv_2203_13468
import Mathlib

open OMA.S_arxiv_2203_13468 in
theorem OMA.dec_aux {N : ℕ} (g : Fin N → ℕ) (j : Fin N) (hj : g j ≠ 0) :
    (∀ k, Function.update g j (g j - 1) k ≤ g k) ∧ Function.update g j (g j - 1) j < g j ∧
    ∀ k, ((Function.update g j (g j - 1) k : ℕ) : ℝ) = (g k : ℝ) - (if k = j then 1 else 0) := by
  refine ⟨fun k => ?_, ?_, fun k => ?_⟩
  · rcases eq_or_ne k j with rfl | h
    · simp
    · simp [Function.update_of_ne h]
  · simp; omega
  · rcases eq_or_ne k j with rfl | h
    · simp [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hj)]
    · simp [Function.update_of_ne h, h]

open OMA.S_arxiv_2203_13468 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_13468.main := by
  intro N freqs ω hfreq hω m hm
  by_contra h
  push_neg at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h1
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h2
  simp only [Pi.zero_apply] at hi hj
  rcases lt_abs.mp hm.1 with hpos | hneg
  · obtain ⟨A, B, C⟩ := OMA.dec_aux m.2 j hj
    apply hm.2
    refine ⟨(m.1, Function.update m.2 j (m.2 j - 1)), ?_, ?_, ?_⟩
    · have : frequency freqs (m.1, Function.update m.2 j (m.2 j - 1)) = frequency freqs m + freqs j := by
        unfold frequency
        simp only [C]
        have : ∀ k, freqs k * ((m.1 k : ℝ) - ((m.2 k : ℝ) - if k = j then 1 else 0))
            = freqs k * ((m.1 k : ℝ) - (m.2 k : ℝ)) + (if k = j then freqs j else 0) := by
          intro k; split_ifs with hk <;> [subst hk; skip] <;> ring
        simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [this, lt_abs]; left; linarith [hfreq j]
    · intro k; simp only; linarith [A k]
    · unfold degree
      apply Finset.sum_lt_sum
      · intro k _; simp only; linarith [A k]
      · exact ⟨j, Finset.mem_univ _, by simp only; omega⟩
  · obtain ⟨A, B, C⟩ := OMA.dec_aux m.1 i hi
    apply hm.2
    refine ⟨(Function.update m.1 i (m.1 i - 1), m.2), ?_, ?_, ?_⟩
    · have : frequency freqs (Function.update m.1 i (m.1 i - 1), m.2) = frequency freqs m - freqs i := by
        unfold frequency
        simp only [C]
        have : ∀ k, freqs k * (((m.1 k : ℝ) - if k = i then 1 else 0) - (m.2 k : ℝ))
            = freqs k * ((m.1 k : ℝ) - (m.2 k : ℝ)) - (if k = i then freqs i else 0) := by
          intro k; split_ifs with hk <;> [subst hk; skip] <;> ring
        simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [this, lt_abs]; right; linarith [hfreq i]
    · intro k; simp only; linarith [A k]
    · unfold degree
      apply Finset.sum_lt_sum
      · intro k _; simp only; linarith [A k]
      · exact ⟨i, Finset.mem_univ _, by simp only; omega⟩
