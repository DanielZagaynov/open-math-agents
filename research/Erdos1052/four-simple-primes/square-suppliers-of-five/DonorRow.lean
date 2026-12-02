import FortyOne

/-! A row of the finite valuation certificate. Every component whose exponent
matches its proposed value supplies a certified power of q. Their product
divides the unitary divisor sum, so the available exponent of q bounds the
total contribution from matching components. -/

namespace Erdos1052DonorCertificate

theorem donor_row {n q : ℕ} (hn : 0<n)
    (hb : ∏ p∈n.primeFactors, (1+p^n.factorization p)=2*n)
    (hq : q.Prime) (hodd : q≠2) (R : ℕ) (D : Finset ℕ) (k v : ℕ→ℕ)
    (hvalid : ∀ p∈D, 0<k p ∧ q^(v p) ∣ 1+p^(k p)) :
    (∑ p∈D,v p)-R ≤
      (if n.factorization q=R then 0 else (∑ p∈D,v p)-R) +
      ∑ p∈D, (if n.factorization p=k p then 0 else v p) := by
  classical
  by_cases hexp : n.factorization q = R
  · rw [if_pos hexp, zero_add]
    let matched := D.filter (fun p => n.factorization p = k p)
    have hmatch {p : ℕ} (hp : p ∈ matched) : p ∈ D ∧ n.factorization p = k p :=
      Finset.mem_filter.mp hp
    have hsub : matched ⊆ n.primeFactors := by
      intro p hp
      obtain ⟨hD, he⟩ := hmatch hp
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, he]
      exact (hvalid p hD).1.ne'
    have part : (∏ p∈matched, q^(v p)) ∣ ∏ p∈matched, (1+p^n.factorization p) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      obtain ⟨hD, he⟩ := hmatch hp
      rw [he]
      exact (hvalid p hD).2
    rw [Finset.prod_pow_eq_pow_sum] at part
    have full := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) hsub
    rw [hb] at full
    have cap := (hq.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide : 2≠0) hn.ne')).mp
      (part.trans full)
    have hz : (2:ℕ).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun h => hodd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
    rw [Nat.factorization_mul (by decide) hn.ne', Finsupp.add_apply, hz, zero_add, hexp] at cap
    have split : (∑ p∈matched, v p) + (∑ p∈D, if n.factorization p=k p then 0 else v p) =
        ∑ p∈D, v p := by
      simp only [matched, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : n.factorization p = k p <;> simp [h]
    omega
  · simp [hexp]

end Erdos1052DonorCertificate

#print axioms Erdos1052DonorCertificate.donor_row
