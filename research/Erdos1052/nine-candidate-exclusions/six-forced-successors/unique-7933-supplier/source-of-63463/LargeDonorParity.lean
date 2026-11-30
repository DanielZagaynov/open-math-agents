import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! Parity for the six large repeated primes in the 63463 supplier menu.
The small forbidden divisors and the double supply of 5 are the first parity
steps of DanielZagaynov's SixExponents calculation. This statement only
needs repeated support, the divisor 19 and the exclusions below 2224. -/

namespace Erdos1052LargeDonor
open Finset

private theorem force_prime {n p q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (h2 : ¬ q ∣ 2)
    (hd : q ∣ p ^ n.factorization p + 1) : q ∣ n := by
  obtain ⟨hn, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.ne'] at hsum
  have h : 1 + p ^ n.factorization p ∣ 2*n := by
    rw [← hsum]
    exact Finset.dvd_prod_of_mem _ hp
  rw [add_comm] at hd
  exact (hq.dvd_mul.mp (hd.trans h)).resolve_left h2

theorem exponent_even {n z w : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ q, q∈({3967,z,w} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hz : 2097153≤z) (h19 : 19∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<2224 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (hw : w∈({15391,15619,16651,17029,17839,18121} : Finset ℕ)) :
    Even (n.factorization w) := by
  have wmem : w∈n.primeFactors := by
    obtain ⟨hp,_,hd⟩ := (supp w).mp (by simp)
    exact Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self _ (by decide : 2≠0)).trans hd,hu.2.ne'⟩
  have largew : 15000 < w := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw; omega
  have nosmall (q : ℕ) (hp : q.Prime) (lt : q<2224)
      (out : q∉({2,3,5,7,19,31,223,607} : Finset ℕ)) : ¬ q∣n := by
    intro h
    exact out (by simpa only [Finset.mem_insert,Finset.mem_singleton] using small q hp h lt)
  have qsimple (q : ℕ) (hp : q.Prime) (h2 : q≠2) (hq : q∣n)
      (exc : q∉({3967,z,w}:Finset ℕ)) : n.factorization q=1 := by
    have low := hp.factorization_pos_of_dvd hu.2.ne' hq
    have high : ¬2≤n.factorization q := fun h => exc ((supp q).mpr
      ⟨hp,h2,(hp.pow_dvd_iff_le_factorization hu.2.ne').mpr h⟩)
    omega
  have noFive : ¬5∣w^n.factorization w+1 := by
    intro h
    have exp := qsimple 19 (by norm_num1) (by decide) h19
      (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)
    have h19n : 19∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num1,h19,hu.2.ne'⟩
    have sub : ({w,19}:Finset ℕ) ⊆ n.primeFactors :=
      Finset.insert_subset wmem (Finset.singleton_subset_iff.mpr h19n)
    have pair := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1+q^n.factorization q) sub
    obtain ⟨hn,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
    rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.ne'] at bal
    rw [Finset.prod_pair (by omega),bal,exp,pow_one, Nat.add_comm 1 (w^_)] at pair
    have h5sq : 5^2∣2*n := (pow_two 5 ▸ Nat.mul_dvd_mul h (by decide : 5 ∣ 1+19)).trans pair
    have h5n : 5^2∣n := (by decide : Nat.Coprime (5^2) 2).dvd_of_dvd_mul_left h5sq
    have := (supp 5).mpr ⟨by norm_num1,by decide,h5n⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
  by_contra notEven
  have odd : Odd (n.factorization w) := by simpa using notEven
  have lift := odd.nat_add_dvd_pow_add_pow w 1
  simp only [one_pow] at lift
  have complete (q : ℕ) (hq : q.Prime) (h2 : ¬ q ∣ 2) (hsmall : q<2224)
      (out : q ∉ ({2,3,5,7,19,31,223,607} : Finset ℕ)) (hd : q ∣ w+1) : False :=
    nosmall q hq hsmall out (force_prime hu wmem hq h2 (hd.trans lift))
  simp only [Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
  · exact complete 13 (by norm_num1) (by decide) (by decide) (by decide) (by decide)
  · exact complete 11 (by norm_num1) (by decide) (by decide) (by decide) (by decide)
  · exact complete 23 (by norm_num1) (by decide) (by decide) (by decide) (by decide)
  · exact complete 13 (by norm_num1) (by decide) (by decide) (by decide) (by decide)
  · exact noFive ((by decide : 5 ∣ 17839+1).trans lift)
  · exact complete 13 (by norm_num1) (by decide) (by decide) (by decide) (by decide)

end Erdos1052LargeDonor

#print axioms Erdos1052LargeDonor.exponent_even
