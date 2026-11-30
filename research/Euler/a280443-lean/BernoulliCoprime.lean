import Parity
import Endpoint
import Mathlib.NumberTheory.Bernoulli

namespace EulerPeriodEndpoint

open Finset

/-- A prime in the reduced denominator of an even Bernoulli number occurs in
the von Staudt–Clausen sum for that index. -/
theorem dvd_period_of_dvd_bernoulli_den {p n : ℕ} (hp : p.Prime)
    (hd : p ∣ (bernoulli (2*n)).den) : p-1 ∣ 2*n := by
  classical
  by_contra hx
  let primes := (range (2*n+2)).filter (fun q => q.Prime ∧ q-1 ∣ 2*n)
  let correction := ∑ q ∈ primes, (1:ℚ)/q
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen n
  change (z:ℚ) = bernoulli (2*n) + correction at hz
  have hden : (bernoulli (2*n)).den ∣ correction.den := by
    have hb : bernoulli (2*n) = (z:ℚ) - correction := by linarith
    rw [hb]
    simp
  have hc : (∏ q ∈ primes, ((1:ℚ)/q).den).Coprime p := by
    refine Nat.Coprime.prod_left fun q hq => ?_
    obtain ⟨_, hprime, hperiod⟩ := mem_filter.mp hq
    rw [show ((1:ℚ)/q).den=q by simp [hprime.ne_zero]]
    exact (Nat.coprime_primes hprime hp).2 (fun he => hx (he ▸ hperiod))
  have hcop := Nat.Coprime.of_dvd_left (Rat.den_sum_dvd_prod_den primes (fun q => (1:ℚ)/q)) hc
  exact hp.coprime_iff_not_dvd.mp hcop.symm (hd.trans hden)

/-- The reduced numerator of the defining coefficient and the A280443 term
are both coprime to the denominator of the corresponding Bernoulli number. -/
theorem coprime_bernoulli_den {E c : ℕ → ℚ} (H : EulerPrimeAvoidance.Recurrences E c)
    {n : ℕ} (hn : 0<n) :
    (c n).num.natAbs.Coprime (bernoulli (2*n)).den ∧
      (EulerPrimeAvoidance.term (c n) n).natAbs.Coprime (bernoulli (2*n)).den := by
  have hnum : (c n).num.natAbs.Coprime (bernoulli (2*n)).den := by
    refine Nat.coprime_of_dvd fun p hp hpn hpd => ?_
    have hzi := Int.dvd_natAbs.1 (Int.natCast_dvd_natCast.2 hpn)
    obtain rfl | ho := hp.eq_two_or_odd
    · exact EulerPrimeAvoidance.two_avoids_numerator H n hzi
    · have hd := dvd_period_of_dvd_bernoulli_den hp hpd
      have he : p-1 = 2*((p-1)/2) := by omega
      rw [he] at hd
      exact (prime_avoids_period_multiples H hp (Nat.odd_iff.mpr ho) hn
        (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd)).1 hzi
  refine ⟨hnum, Nat.Coprime.of_dvd_left ?_ hnum⟩
  exact Int.natAbs_dvd_natAbs.mpr (term_dvd_numerator _ _)

end EulerPeriodEndpoint

#print axioms EulerPeriodEndpoint.coprime_bernoulli_den
