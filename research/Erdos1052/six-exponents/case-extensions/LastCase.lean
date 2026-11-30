import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! In the large-valuation branch, the actual prime divisors of a unitary
perfect number force a contradiction if the exponent of 15391 is an odd
multiple of 256. The only arithmetic hypothesis verified outside Lean is the
primality of (15391^256+1)/2. The source and lifting lemmas are shared with
the earlier valuation argument in official PR 133815. -/

namespace Erdos1052SixExponentsLast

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

private theorem lift_power {n w d q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hw : w ∈ n.primeFactors) (hq : q.Prime) (h2 : ¬ q ∣ 2)
    (hd : q ∣ w^d + 1) (hno : ¬ q ∣ n) (hm : d ∣ n.factorization w) :
    (2*d) ∣ n.factorization w := by
  obtain ⟨t,ht⟩ := hm
  by_cases he : Even t
  · obtain ⟨x,hx⟩ := he
    exact ⟨x, by rw [ht,hx]; ring⟩
  · have hodd : Odd t := by simpa using he
    have hs := hodd.nat_add_dvd_pow_add_pow (w^d) 1
    simp only [one_pow, ← pow_mul, ← ht] at hs
    exact (hno (force_prime hu hw hq h2 (hd.trans hs))).elim


private theorem prime_23810517733 : Nat.Prime 23810517733 := by
  refine lucas_primality 23810517733 (2 : ZMod 23810517733) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 23810517733 - 1 = [2^2, 3^1, 1499^1, 1323689^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)] <;>
    reduce_mod_char <;> decide

private theorem prime_11905258867 : Nat.Prime 11905258867 := by
  refine lucas_primality 11905258867 (2 : ZMod 11905258867) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 11905258867 - 1 = [2^1, 3^1, 1499^1, 1323689^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)] <;>
    reduce_mod_char <;> decide

/-- A primality certificate for the 1072-digit odd part gives the 512 divisor
of the exponent of 15391. Both shorter prime certificates are verified above. -/
theorem multiple_512_of_prime {n z : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ q, q ∈ ({3967,z,15391} : Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hz3 : z % 3 = 2)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hm : 256 ∣ n.factorization 15391) (hP : Nat.Prime ((15391^256+1)/2)) :
    512 ∣ n.factorization 15391 := by
  let P : ℕ := (15391^256+1)/2
  have step {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : p ∣ n)
      (large : 15391 < p) (mod3 : p % 3 = 1) (oddq : ¬ q ∣ 2) (next : q ∣ p+1) : q ∣ n := by
    have simple : n.factorization p = 1 := by
      have pos := hp.factorization_pos_of_dvd hu.2.ne' hd
      by_contra bad
      have hsq := (hp.pow_dvd_iff_le_factorization hu.2.ne').mpr (by omega : 2 ≤ n.factorization p)
      have hs := (supp p).mpr ⟨hp,by omega,hsq⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> omega
    exact force_prime hu (Nat.mem_primeFactors.mpr ⟨hp,hd,hu.2.ne'⟩) hq oddq
      (by simpa only [simple,pow_one] using next)
  have notP : ¬ P ∣ n := by
    intro pd
    have d1 := step (p:=P) (q:=23810517733) hP prime_23810517733 pd
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    have d2 := step (q:=11905258867) prime_23810517733 prime_11905258867 d1
      (by decide) (by decide) (by decide) (by decide)
    have d3 := step (q:=1321) prime_11905258867 (by norm_num1) d2
      (by decide) (by decide) (by decide) (by decide)
    have hbad := small 1321 (by norm_num1) d3 (by decide)
    omega
  obtain ⟨hp,_,sq⟩ := (supp 15391).mp (by simp)
  have hd := (dvd_pow_self 15391 (by decide : 2 ≠ 0)).trans sq
  exact lift_power hu (Nat.mem_primeFactors.mpr ⟨hp,hd,hu.2.ne'⟩) hP
    (by decide +kernel) (by decide +kernel) notP hm

end Erdos1052SixExponentsLast

#print axioms Erdos1052SixExponentsLast.multiple_512_of_prime
