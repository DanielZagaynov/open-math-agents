import OMAReductions.R_Erdos1052_erdos_1052_R1

/-!
# Stronger exponent bounds in five unitary-perfect cases of Erdős 1052

Let v be the exponent of the repeated prime w in n. KevinBigham and
The HOMIES BOARD give starting divisors of v in their nine-prime branch:
256, 512, 64, 32 and 512 for w = 15619, 16651, 17029, 17839 and 18121.
See https://github.com/lefttosolve2/open-math-agents/pull/110002.

The theorem below takes those starting divisibilities as explicit assumptions.
It increases the respective divisors to 512, 2048, 16384, 2048 and 16384.
The new step in four cases finds two coprime factors congruent to 2 modulo 3
in w^d+1. The support condition would require both to contain the same prime.
For w = 15619 a forced simple prime instead forces the forbidden prime 2143.
FactorDB lists the integer factors used for several of these steps. Their
divisibility and all required coprimality or primality facts are kernel-checked.

Daniel Zagaynov, with OpenAI Codex.
-/

namespace Erdos1052CaseLifts

private theorem prime_factor_two_mod_three (m : ℕ) (hm : m % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ q ∣ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    by_cases hr : p % 3 = 2
    · exact ⟨p,hp,hr,hd⟩
    obtain ⟨u,hu⟩ := hd
    have hmu : (p % 3 * (u % 3)) % 3 = 2 := by rwa [hu, Nat.mul_mod] at hm
    have hr1 : p % 3 = 1 := by
      by_contra hn
      have hz : p % 3 = 0 := by omega
      simp [hz] at hmu
    have hu2 : u % 3 = 2 := by simpa [hr1] using hmu
    have hlt : u < m := by
      rw [hu]
      exact lt_mul_of_one_lt_left (show 0 < u by omega) hp.one_lt
    obtain ⟨q,hq,hqr,hqd⟩ := ih u hlt hu2
    exact ⟨q,hq,hqr,hu ▸ dvd_mul_of_dvd_right hqd p⟩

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


private theorem exclude_pair {n w d z : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (wmem : w∈n.primeFactors)
    (unique : ∀ q, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q=z)
    (base : d∣n.factorization w) (a b : ℕ)
    (ha : a∣w^d+1) (hb : b∣w^d+1) (ha3 : a%3=2) (hb3 : b%3=2)
    (ha2 : ¬2∣a) (hb2 : ¬2∣b) (ha5 : ¬5∣a) (hb5 : ¬5∣b)
    (hab : a.Coprime b) : (2*d)∣n.factorization w := by
  obtain ⟨t,ht⟩ := base
  by_cases even : Even t
  · obtain ⟨k,hk⟩ := even
    exact ⟨k, by rw [ht,hk]; ring⟩
  exfalso
  have odd : Odd t := by simpa using even
  have lift := odd.nat_add_dvd_pow_add_pow (w^d) 1
  simp only [one_pow, ←pow_mul, ←ht] at lift
  have shared (m : ℕ) (h3 : m%3=2) (h2 : ¬2∣m) (h5 : ¬5∣m)
      (hm : m∣w^d+1) : z.Prime ∧ z∣m := by
    obtain ⟨q,hq,hr,hd⟩ := prime_factor_two_mod_three m h3
    have ne2 : q≠2 := fun he => h2 (he ▸ hd)
    have ne5 : q≠5 := fun he => h5 (he ▸ hd)
    have hq2 := fun (h : q∣2) => ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    have eq := unique q hq ne2 ne5 hr (force_prime hu wmem hq hq2 (hd.trans (hm.trans lift)))
    exact eq ▸ ⟨hq,hd⟩
  obtain ⟨hp, d1⟩ := shared a ha3 ha2 ha5 ha
  obtain ⟨_, d2⟩ := shared b hb3 hb2 hb5 hb
  exact hp.not_dvd_one (by simpa only [hab.gcd_eq_one] using Nat.dvd_gcd d1 d2)

private theorem prime_999207862273 : Nat.Prime 999207862273 := by
  refine lucas_primality 999207862273 (5 : ZMod 999207862273) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 999207862273 - 1 = [2^17, 3^2, 19^1, 109^1, 409^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)] <;>
    reduce_mod_char <;> decide

private theorem prime_40857913267411969 : Nat.Prime 40857913267411969 := by
  refine lucas_primality 40857913267411969 (17 : ZMod 40857913267411969) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 40857913267411969 - 1 = [2^10, 3^4, 7^1, 13^1, 139^1, 4111^1, 9473^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)] <;>
    reduce_mod_char <;> decide

set_option maxHeartbeats 1000000 in
theorem strengthened_exponents {n z w : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ q, q∈({3967,z,w} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hz : 2097153≤z) (hz3 : z%3=2)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<2224 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (oddEx : ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n →
      q∈({3967,z,w} : Finset ℕ))
    (hw : w∈({15619,16651,17029,17839,18121} : Finset ℕ))
    (baseline : (if w=15619 then 256 else if w=17029 then 64 else if w=17839 then 32 else 512) ∣ n.factorization w) :
    (if w=15619 then 512 else if w=16651 then 2048 else if w=17839 then 2048 else 16384) ∣ n.factorization w := by
  have wmem : w∈n.primeFactors := by
    obtain ⟨hp,_,hd⟩ := (supp w).mp (by simp)
    exact Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self _ (by decide : 2≠0)).trans hd,hu.2.ne'⟩
  have wrange : w<19000 ∧ w%3=1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    constructor <;> omega
  have unique (q : ℕ) (hq : q.Prime) (h2 : q≠2) (h5 : q≠5)
      (hr : q%3=2) (hd : q∣n) : q=z := by
    have exc := oddEx q hq h2 h5 hr hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at exc
    omega
  have bounded (q : ℕ) (hq : q.Prime) (h2 : q≠2) (h5 : q≠5)
      (hr : q%3=2) (hlt : q<2097153) : ¬q∣n := by
    intro hd
    have := unique q hq h2 h5 hr hd
    omega
  have successor (p q : ℕ) (hp : p.Prime) (hp3 : p%3=1) (large : 19000<p)
      (hq : q.Prime) (hq2 : ¬q∣2) (hd : q∣p+1) (no : ¬q∣n) : ¬p∣n := by
    intro h
    have hp1 := hp.factorization_pos_of_dvd hu.2.ne' h
    have hi : ¬2≤n.factorization p := by
      intro h2
      have exc := (supp p).mpr ⟨hp, by omega, (hp.pow_dvd_iff_le_factorization hu.2.ne').mpr h2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at exc
      omega
    have he : n.factorization p=1 := by omega
    apply no
    exact force_prime hu (Nat.mem_primeFactors.mpr ⟨hp,h,hu.2.ne'⟩) hq hq2 (by simpa [he] using hd)

  have forbidden (p : ℕ) (hp : p.Prime) (lt : p<2224)
      (out : p∉({2,3,5,7,19,31,223,607} : Finset ℕ)) : ¬p∣n := by
    intro h
    exact out (by simpa only [Finset.mem_insert, Finset.mem_singleton] using small p hp h lt)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · change 256∣n.factorization 15619 at baseline
    have h512 : 512∣n.factorization 15619 := by
      exact lift_power (d:=256) hu wmem (q:=999207862273) prime_999207862273
        (by decide) (by decide +kernel) (successor 999207862273 2143 prime_999207862273 (by decide) (by decide) (by norm_num1) (by decide) (by decide +kernel) (forbidden 2143 (by norm_num1) (by decide) (by decide))) baseline
    exact h512
  · change 512∣n.factorization 16651 at baseline
    have h1024 : 1024∣n.factorization 16651 := by
      let b : ℕ := (16651^512+1)/(2*10448450561)
      exact exclude_pair hu wmem unique baseline 10448450561 b
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
        (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    have h2048 : 2048∣n.factorization 16651 := by
      exact lift_power (d:=1024) hu wmem (q:=40961) (by norm_num1)
        (by decide) (by decide +kernel) (bounded 40961 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h1024
    exact h2048
  · change 64∣n.factorization 17029 at baseline
    have h128 : 128∣n.factorization 17029 := by
      let b : ℕ := (17029^64+1)/(2*4542600901889)
      exact exclude_pair hu wmem unique baseline 4542600901889 b
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
        (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    have h256 : 256∣n.factorization 17029 := by
      exact lift_power (d:=128) hu wmem (q:=769) (by norm_num1)
        (by decide) (by decide +kernel) (forbidden 769 (by norm_num1) (by decide) (by decide)) h128
    have h512 : 512∣n.factorization 17029 := by
      exact lift_power (d:=256) hu wmem (q:=80897) (by norm_num1)
        (by decide) (by decide +kernel) (bounded 80897 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h256
    have h1024 : 1024∣n.factorization 17029 := by
      exact lift_power (d:=512) hu wmem (q:=19457) (by norm_num1)
        (by decide) (by decide +kernel) (bounded 19457 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h512
    have h2048 : 2048∣n.factorization 17029 := by
      exact lift_power (d:=1024) hu wmem (q:=79873) (by norm_num1)
        (by decide) (by decide +kernel) (successor 79873 39937 (by norm_num1) (by decide) (by decide) (by norm_num1) (by decide) (by decide +kernel) (successor 39937 1051 (by norm_num1) (by decide) (by decide) (by norm_num1) (by decide) (by decide +kernel) (forbidden 1051 (by norm_num1) (by decide) (by decide)))) h1024
    have h4096 : 4096∣n.factorization 17029 := by
      exact lift_power (d:=2048) hu wmem (q:=974849) (by norm_num1)
        (by decide) (by decide +kernel) (bounded 974849 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h2048
    have h8192 : 8192∣n.factorization 17029 := by
      exact lift_power (d:=4096) hu wmem (q:=114689) (by norm_num1)
        (by decide) (by decide +kernel) (bounded 114689 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h4096
    have h16384 : 16384∣n.factorization 17029 := by
      exact lift_power (d:=8192) hu wmem (q:=557057) (by norm_num1)
        (by decide) (by decide +kernel) (bounded 557057 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h8192
    exact h16384
  · change 32∣n.factorization 17839 at baseline
    have h64 : 64∣n.factorization 17839 := by
      let b : ℕ := (17839^32+1)/(2*125337857450329003278177820626914710105600605932583550337)
      exact exclude_pair hu wmem unique baseline 125337857450329003278177820626914710105600605932583550337 b
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
        (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    have h128 : 128∣n.factorization 17839 := by
      exact lift_power (d:=64) hu wmem (q:=1153) (by norm_num1)
        (by decide) (by decide +kernel) (forbidden 1153 (by norm_num1) (by decide) (by decide)) h64
    have h256 : 256∣n.factorization 17839 := by
      exact lift_power (d:=128) hu wmem (q:=257) (by norm_num1)
        (by decide) (by decide +kernel) (forbidden 257 (by norm_num1) (by decide) (by decide)) h128
    have h512 : 512∣n.factorization 17839 := by
      exact lift_power (d:=256) hu wmem (q:=40857913267411969) prime_40857913267411969
        (by decide) (by decide +kernel) (successor 40857913267411969 409 prime_40857913267411969 (by decide) (by decide) (by norm_num1) (by decide) (by decide +kernel) (forbidden 409 (by norm_num1) (by decide) (by decide))) h256
    have h1024 : 1024∣n.factorization 17839 := by
      exact lift_power (d:=512) hu wmem (q:=59393) (by norm_num1)
        (by decide) (by decide +kernel) (bounded 59393 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h512
    have h2048 : 2048∣n.factorization 17839 := by
      let b : ℕ := (17839^1024+1)/(2*43126743041)
      exact exclude_pair hu wmem unique h1024 43126743041 b
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
        (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    exact h2048
  · change 512∣n.factorization 18121 at baseline
    have h1024 : 1024∣n.factorization 18121 := by
      let b : ℕ := (18121^512+1)/(2*14497735784298497)
      exact exclude_pair hu wmem unique baseline 14497735784298497 b
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
        (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    have h2048 : 2048∣n.factorization 18121 := by
      exact lift_power (d:=1024) hu wmem (q:=65537) (by norm_num1)
        (by decide) (by decide +kernel) (bounded 65537 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h1024
    have h4096 : 4096∣n.factorization 18121 := by
      exact lift_power (d:=2048) hu wmem (q:=40961) (by norm_num1)
        (by decide) (by decide +kernel) (bounded 40961 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h2048
    have h8192 : 8192∣n.factorization 18121 := by
      exact lift_power (d:=4096) hu wmem (q:=188417) (by norm_num1)
        (by decide) (by decide +kernel) (bounded 188417 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h4096
    have h16384 : 16384∣n.factorization 18121 := by
      exact lift_power (d:=8192) hu wmem (q:=147457) (by norm_num1)
        (by decide) (by decide +kernel) (successor 147457 17 (by norm_num1) (by decide) (by decide) (by norm_num1) (by decide) (by decide +kernel) (forbidden 17 (by norm_num1) (by decide) (by decide))) h8192
    exact h16384

end Erdos1052CaseLifts

#print axioms Erdos1052CaseLifts.strengthened_exponents
