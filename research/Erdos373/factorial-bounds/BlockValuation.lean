import Mathlib

/-!
# A congruence for factorial divisors of a consecutive block

For consecutive positive integers this is the prime-by-prime consequence of
Theorem 2.3 in Bakir Farhi, C. R. Acad. Sci. Paris, Ser. I 341 (2005), 469–474,
https://doi.org/10.1016/j.crma.2005.09.019. The proof here uses the valuations
of the differences from an entry with maximal valuation.
-/

namespace Erdos373Block

open Finset

private theorem sum_factorization_succ (m p : ℕ) :
    (∑ i ∈ range m, (i+1).factorization p) = m.factorial.factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ, Nat.factorization_mul (by omega)
      (Nat.factorial_ne_zero _), Finsupp.add_apply, Nat.add_comm]

/-- A positive divisor of a positive block of length `d` has, for every prime
`p`, all but at most `vₚ((d-1)!)` of its `p`-valuation in a single block entry. -/
theorem exists_pow_dvd_block {n d x p : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (hx : 0 < x) (hp : p.Prime) (hdiv : x ∣ ∏ i ∈ range d, (n-i)) :
    ∃ j < d, p ^ (x.factorization p - (d-1).factorial.factorization p) ∣ n-j := by
  let val (i : ℕ) := (n-i).factorization p
  have nonzero (i : ℕ) (hi : i ∈ range d) : n-i ≠ 0 := by
    have := mem_range.mp hi
    omega
  obtain ⟨j, hj, hmax⟩ := (range d).exists_max_image val ⟨0,mem_range.mpr hd⟩
  have hjd := mem_range.mp hj
  have powers (i : ℕ) (hi : i < d) : p^(val i) ∣ n-i ∧ p^(val i) ∣ n-j := by
    exact ⟨(hp.pow_dvd_iff_le_factorization (nonzero i (mem_range.mpr hi))).mpr le_rfl,
      (hp.pow_dvd_iff_le_factorization (nonzero j hj)).mpr (hmax i (mem_range.mpr hi))⟩
  let r := d-1-j
  have split : d = (j+1) + r := by dsimp [r]; omega
  have left : (∑ i ∈ range j, val i) ≤ j.factorial.factorization p := by
    rw [← sum_factorization_succ, ← sum_range_reflect (fun i : ℕ => (i+1).factorization p) j]
    apply sum_le_sum
    intro i hi
    have hij := mem_range.mp hi
    have h := powers i (by omega)
    have hsub := Nat.dvd_sub h.1 h.2
    rw [show (n-i)-(n-j)=j-1-i+1 by omega] at hsub
    exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hsub
  have right : (∑ i ∈ range r, val (j+1+i)) ≤ r.factorial.factorization p := by
    rw [← sum_factorization_succ]
    apply sum_le_sum
    intro i hi
    have hir := mem_range.mp hi
    have h := powers (j+1+i) (by omega)
    have hsub := Nat.dvd_sub h.2 h.1
    rw [show (n-j)-(n-(j+1+i))=i+1 by omega] at hsub
    exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hsub
  have hfac := (Nat.factorization_le_iff_dvd
    (Nat.mul_ne_zero (Nat.factorial_ne_zero j) (Nat.factorial_ne_zero r))
    (Nat.factorial_ne_zero (j+r))).mpr (Nat.factorial_mul_factorial_dvd_factorial_add j r) p
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.add_apply, show j+r=d-1 by omega] at hfac
  have hxsum := (Nat.factorization_le_iff_dvd hx.ne' (prod_ne_zero_iff.mpr nonzero)).mpr hdiv p
  rw [Nat.factorization_prod_apply nonzero] at hxsum
  change x.factorization p ≤ ∑ i ∈ range d, val i at hxsum
  rw [split, sum_range_add, sum_range_succ] at hxsum
  refine ⟨j, hjd, (hp.pow_dvd_iff_le_factorization (nonzero j hj)).mpr ?_⟩
  change x.factorization p - (d-1).factorial.factorization p ≤ val j
  omega

/-- A factorial divisor of a consecutive block forces a small residue for the
upper endpoint modulo the indicated prime power. -/
theorem factorial_divisor_residue {n d k p : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (hp : p.Prime) (hdiv : k.factorial ∣ ∏ i ∈ range d, (n-i)) :
    n % p ^ (k.factorial.factorization p - (d-1).factorial.factorization p) < d := by
  obtain ⟨j, hj, h⟩ := exists_pow_dvd_block hd hn (Nat.factorial_pos k) hp hdiv
  have eq := (Nat.modEq_iff_dvd' (by omega : j ≤ n)).mpr h
  exact (eq.symm.le.trans (Nat.mod_le _ _)).trans_lt hj

/-- Every prime power dividing `k!/(d-1)!` divides some member of the block
whenever `k!` divides the product of the block. -/
theorem prime_power_of_factorial_quotient {n d k p e : ℕ}
    (hd : 0 < d) (hn : d ≤ n) (hk : d-1 ≤ k) (hp : p.Prime)
    (hfac : k.factorial ∣ ∏ i ∈ range d, (n-i))
    (hpow : p^e ∣ k.factorial / (d-1).factorial) :
    ∃ j < d, p^e ∣ n-j := by
  have hden := Nat.factorial_dvd_factorial hk
  have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hden) (Nat.factorial_pos _)
  have he := (hp.pow_dvd_iff_le_factorization hpos.ne').mp hpow
  rw [Nat.factorization_div hden] at he
  obtain ⟨j,hj,hjpow⟩ := exists_pow_dvd_block hd hn (Nat.factorial_pos k) hp hfac
  exact ⟨j,hj,(pow_dvd_pow p he).trans hjpow⟩

/-- The fifteen prime exponents used in the nine-term calculation. -/
def sieveExponents : List (ℕ × ℕ) :=
  [(2,90),(3,46),(5,23),(7,15),(11,9),(13,7),(17,5),(19,5),(23,4),
   (29,3),(31,3),(37,2),(41,2),(43,2),(47,2)]

/-- The concrete residue conditions used to check the finite range. -/
theorem nine_term_residues {n : ℕ} (hn : 9 ≤ n)
    (hfac : (101 : ℕ).factorial ∣ ∏ i ∈ range 9, (n-i)) :
    ∀ z ∈ sieveExponents, n % (z.1 ^ z.2) < 9 := by
  have cert : ∀ z ∈ sieveExponents, z.1.Prime ∧ z.1^z.2 ∣
      (101 : ℕ).factorial / (8 : ℕ).factorial := by decide
  intro z hz
  obtain ⟨hprime,hpow⟩ := cert z hz
  obtain ⟨j,hj,h⟩ := prime_power_of_factorial_quotient (by decide) hn (by decide) hprime hfac hpow
  have eq := (Nat.modEq_iff_dvd' (by omega : j ≤ n)).mpr h
  exact (eq.symm.le.trans (Nat.mod_le _ _)).trans_lt hj

end Erdos373Block
