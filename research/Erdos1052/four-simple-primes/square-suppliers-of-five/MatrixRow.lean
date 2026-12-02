import DonorRow

/-! Translate a divisibility bound into a linear inequality on missing prime powers. -/

namespace Erdos1052DonorCertificate

/-- Move the receiver's missing exponent to its column and omit columns
whose exponents are already fixed. -/
theorem matrix_row {n q : ℕ} (hn : 0<n)
    (hb : ∏ p∈n.primeFactors, (1+p^n.factorization p)=2*n)
    (hq : q.Prime) (hodd : q≠2)
    (J C : Finset ℕ) (dis : Disjoint J C) (k v : ℕ→ℕ) (d : ℕ)
    (hqdom : q∈J∪C) (fixed : ∀ p∈C, n.factorization p=k p)
    (valid : ∀ p∈J∪C, 0<k p ∧ q^(v p)∣1+p^(k p))
    (hd : d=(∑ p∈J∪C, v p)-k q) :
    d ≤ ∑ p∈J, (v p+(if p=q then d else 0))*(if n.factorization p=k p then 0 else 1) := by
  classical
  let miss := fun p => if n.factorization p=k p then 0 else 1
  have term (p : ℕ) : v p * miss p = if n.factorization p=k p then 0 else v p := by
    by_cases he : n.factorization p=k p <;> simp [miss,he]
  have outside : (∑ p∈C, if n.factorization p=k p then 0 else v p) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    simp only [fixed p hp, if_true]
  have supplies : (∑ p∈J∪C, if n.factorization p=k p then 0 else v p) =
      ∑ p∈J, v p * miss p := by
    rw [Finset.sum_union dis, outside, add_zero]
    exact Finset.sum_congr rfl (fun p _ => (term p).symm)
  have diagonal : (∑ p∈J, (if p=q then d else 0)*miss p) =
      if n.factorization q=k q then 0 else d := by
    have shape (p : ℕ) : (if p=q then d else 0)*miss p =
        if p=q then d*miss q else 0 := by
      by_cases hp : p=q
      · subst p
        simp
      · simp [hp]
    simp_rw [shape]
    by_cases hqJ : q∈J
    · by_cases he : n.factorization q=k q <;> simp [hqJ, miss, he]
    · have he := fixed q ((Finset.mem_union.mp hqdom).resolve_left hqJ)
      simp [hqJ, he]
  have row := donor_row hn hb hq hodd (k q) (J∪C) k v valid
  rw [←hd, supplies, ←diagonal, add_comm, ←Finset.sum_add_distrib] at row
  change d ≤ ∑ p∈J, (v p+(if p=q then d else 0))*miss p
  simpa only [add_mul] using row

end Erdos1052DonorCertificate

#print axioms Erdos1052DonorCertificate.matrix_row
