import OMAStatements.S_arxiv_2606_15086
import Mathlib

theorem OMA.aux_tele (N : ℕ) (decay threshold : ℝ) (R m l : ℕ → ℝ)
    (hd : 0 < decay) (hN : 0 ≤ R N)
    (hstep : ∀ k < N, R (k + 1) - (1 - decay) * R k ≤ m k + l k)
    (hthr : ∀ k < N, threshold ≤ R k) :
    decay * threshold * N - R 0 - ∑ k ∈ Finset.range N, l k ≤
      ∑ k ∈ Finset.range N, m k := by
  have h1 : ∑ k ∈ Finset.range N, (R (k + 1) - R k + decay * R k) ≤
      ∑ k ∈ Finset.range N, (m k + l k) := by
    apply Finset.sum_le_sum
    intro k hk
    have := hstep k (Finset.mem_range.mp hk)
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_sub, ← Finset.mul_sum] at h1
  have h2 : ∑ k ∈ Finset.range N, threshold ≤ ∑ k ∈ Finset.range N, R k := by
    apply Finset.sum_le_sum
    intro k hk
    exact hthr k (Finset.mem_range.mp hk)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hd.le
  nlinarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_15086.main := by
  intro N θ decay threshold interpolation pressure A C D E flux transport cutoff hθ hdec hp
  intro reservoir supply tax leakage hN hstep hthr
  apply OMA.aux_tele N decay threshold reservoir (fun k => max (supply k - tax k) 0) leakage
    hdec.1 hN _ hthr
  intro k hk
  have := hstep k hk
  have h2 : supply k - tax k ≤ max (supply k - tax k) 0 := le_max_left _ _
  linarith
