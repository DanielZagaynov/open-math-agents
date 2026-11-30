import FullExponents

/-!
# Further exponent restrictions for two repeated primes in Erdős 1052

Daniel Zagaynov with OpenAI Codex. The starting exponent divisors are given in FullExponents,
which extends the nine-candidate bounds of KevinBigham and the HOMIES BOARD in official PR 110002.
The unitary-perfect product identity is due to Adam Carter. The generic odd-quotient and
coprime-factor arguments are shared with the preceding CaseLifts module.
-/

namespace Erdos1052FurtherLifts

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

private def repeatedSquare (w m : ℕ) : ℕ → ℕ
  | 0 => w % m
  | k+1 => let a := repeatedSquare w m k; (a*a)%m

private theorem repeatedSquare_eq (k w m : ℕ) : repeatedSquare w m k = w^(2^k)%m := by
  induction k with
  | zero => simp [repeatedSquare]
  | succ k ih => simp only [repeatedSquare,ih,←Nat.mul_mod,pow_succ _ k,pow_mul,sq]

private def plusOneMod (k w m : ℕ) := (repeatedSquare w m k + 1)%m

private theorem plusOneMod_eq (k w m : ℕ) : plusOneMod k w m = (w^(2^k)+1)%m := by
  rw [plusOneMod,repeatedSquare_eq]
  simp

private theorem checked_factor {k w p : ℕ} (h : plusOneMod k w p = 0) : p∣w^(2^k)+1 :=
  Nat.dvd_iff_mod_eq_zero.mpr ((plusOneMod_eq k w p).symm.trans h)

/-- A modular residue of N modulo 2p² certifies coprimality with the complementary factor. -/
private theorem pair_from_remainder {n w z k p r : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (wmem : w∈n.primeFactors) (unique : ∀ q, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q=z)
    (base : (2^k)∣n.factorization w) (hpos : 0<p) (p3 : p%3=2) (p2 : ¬2∣p) (p5 : ¬5∣p)
    (hdiv : plusOneMod k w (2*p)=0) (h4 : plusOneMod k w 4=2) (h3 : plusOneMod k w 3=2)
    (h5 : plusOneMod k w 5≠0) (hrem : plusOneMod k w (2*p*p)=(2*p)*r) (hcop : p.Coprime r) :
    (2*(2^k))∣n.factorization w := by
  have hd := checked_factor hdiv
  obtain ⟨b,hb⟩ := hd
  rw [plusOneMod_eq,hb,Nat.mul_mod_mul_left] at hrem
  have bp : b%p=r := Nat.eq_of_mul_eq_mul_left (by positivity) hrem
  have gc : p.Coprime b := by
    change p.gcd b = 1
    rw [Nat.gcd_rec,bp,Nat.gcd_comm]
    exact hcop
  have hb3 : b%3=2 := by
    rw [plusOneMod_eq,hb,Nat.mul_mod] at h3
    have hp : (2*p)%3=1 := by rw [Nat.mul_mod,p3]
    simpa [hp] using h3
  have hb2 : ¬2∣b := by
    rintro ⟨c,hc⟩
    have dv : 4∣w^(2^k)+1 := ⟨p*c, by rw [hb,hc]; ring⟩
    rw [plusOneMod_eq,Nat.dvd_iff_mod_eq_zero.mp dv] at h4
    contradiction
  have db : b∣w^(2^k)+1 := hb ▸ dvd_mul_left _ _
  have hb5 : ¬5∣b := fun h => h5 ((plusOneMod_eq k w 5).trans (Nat.dvd_iff_mod_eq_zero.mp (h.trans db)))
  exact exclude_pair hu wmem unique base p b ((dvd_mul_left p 2).trans ⟨b,hb⟩) db
    p3 hb3 p2 hb2 p5 hb5 gc


private theorem prime_786433 : Nat.Prime 786433 := by
  refine lucas_primality 786433 (10 : ZMod 786433) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 786433-1 = [2^18, 3^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)] <;>
    reduce_mod_char <;> decide

private theorem prime_3735553 : Nat.Prime 3735553 := by
  refine lucas_primality 3735553 (5 : ZMod 3735553) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 3735553-1 = [2^16, 3^1, 19^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)] <;>
    reduce_mod_char <;> decide

private theorem prime_17006593 : Nat.Prime 17006593 := by
  refine lucas_primality 17006593 (5 : ZMod 17006593) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 17006593-1 = [2^15, 3^1, 173^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)] <;>
    reduce_mod_char <;> decide

private theorem prime_192479233 : Nat.Prime 192479233 := by
  refine lucas_primality 192479233 (5 : ZMod 192479233) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 192479233-1 = [2^16, 3^1, 11^1, 89^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)] <;>
    reduce_mod_char <;> decide

private theorem prime_3479175169 : Nat.Prime 3479175169 := by
  refine lucas_primality 3479175169 (11 : ZMod 3479175169) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 3479175169-1 = [2^21, 3^1, 7^1, 79^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)] <;>
    reduce_mod_char <;> decide

private theorem prime_149247098881 : Nat.Prime 149247098881 := by
  refine lucas_primality 149247098881 (17 : ZMod 149247098881) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 149247098881-1 = [2^17, 3^1, 5^1, 11^1, 67^1, 103^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)] <;>
    reduce_mod_char <;> decide

theorem from_floor {n z w : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ q, q∈({3967,z,w} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hz : 2097153≤z) (hz3 : z%3=2)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<2224 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (oddEx : ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n →
      q∈({3967,z,w} : Finset ℕ))
    (hw : w∈({17029,18121} : Finset ℕ))
    (baseline : 16384 ∣ n.factorization w) :
    (if w=17029 then 131072 else 4194304) ∣ n.factorization w := by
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
  rcases hw with rfl | rfl
  · have step32768 : 32768∣n.factorization 17029 := by
      exact lift_power (d:=2^14) hu wmem (q:=17006593) prime_17006593 (by decide)
        (checked_factor (k:=14) (w:=17029) (p:=17006593) (by decide +kernel))
        (successor 17006593 11 prime_17006593 (by decide) (by decide) (by norm_num1)
          (by decide) (by decide +kernel) (forbidden 11 (by norm_num1) (by decide) (by decide))) baseline
    have step65536 : 65536∣n.factorization 17029 := by
      exact lift_power (d:=2^15) hu wmem (q:=786433) prime_786433 (by decide)
        (checked_factor (k:=15) (w:=17029) (p:=786433) (by decide +kernel))
        (successor 786433 11 prime_786433 (by decide) (by decide) (by norm_num1)
          (by decide) (by decide +kernel) (forbidden 11 (by norm_num1) (by decide) (by decide))) step32768
    have step131072 : 131072∣n.factorization 17029 := by
      exact pair_from_remainder (k:=16) (p:=1398691987457) (r:=1029544526543) hu wmem unique step65536
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact step131072
  · have step32768 : 32768∣n.factorization 18121 := by
      exact lift_power (d:=2^14) hu wmem (q:=3735553) prime_3735553 (by decide)
        (checked_factor (k:=14) (w:=18121) (p:=3735553) (by decide +kernel))
        (successor 3735553 113 prime_3735553 (by decide) (by decide) (by norm_num1)
          (by decide) (by decide +kernel) (forbidden 113 (by norm_num1) (by decide) (by decide))) baseline
    have step65536 : 65536∣n.factorization 18121 := by
      exact lift_power (d:=2^15) hu wmem (q:=192479233) prime_192479233 (by decide)
        (checked_factor (k:=15) (w:=18121) (p:=192479233) (by decide +kernel))
        (successor 192479233 79 prime_192479233 (by decide) (by decide) (by norm_num1)
          (by decide) (by decide +kernel) (forbidden 79 (by norm_num1) (by decide) (by decide))) step32768
    have step131072 : 131072∣n.factorization 18121 := by
      exact lift_power (d:=2^16) hu wmem (q:=149247098881) prime_149247098881 (by decide)
        (checked_factor (k:=16) (w:=18121) (p:=149247098881) (by decide +kernel))
        (successor 149247098881 15329 prime_149247098881 (by decide) (by decide) (by norm_num1)
          (by decide) (by decide +kernel) (bounded 15329 (by norm_num1) (by decide) (by decide) (by decide) (by decide))) step65536
    have step262144 : 262144∣n.factorization 18121 := by
      exact lift_power (d:=2^17) hu wmem (q:=786433) prime_786433 (by decide)
        (checked_factor (k:=17) (w:=18121) (p:=786433) (by decide +kernel))
        (successor 786433 11 prime_786433 (by decide) (by decide) (by norm_num1)
          (by decide) (by decide +kernel) (forbidden 11 (by norm_num1) (by decide) (by decide))) step131072
    have step524288 : 524288∣n.factorization 18121 := by
      exact pair_from_remainder (k:=18) (p:=2112547717121) (r:=1703783064448) hu wmem unique step262144
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have step1048576 : 1048576∣n.factorization 18121 := by
      exact pair_from_remainder (k:=19) (p:=24496832513) (r:=294844905) hu wmem unique step524288
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have step2097152 : 2097152∣n.factorization 18121 := by
      exact lift_power (d:=2^20) hu wmem (q:=3479175169) prime_3479175169 (by decide)
        (checked_factor (k:=20) (w:=18121) (p:=3479175169) (by decide +kernel))
        (successor 3479175169 1459 prime_3479175169 (by decide) (by decide) (by norm_num1)
          (by decide) (by decide +kernel) (forbidden 1459 (by norm_num1) (by decide) (by decide))) step1048576
    have step4194304 : 4194304∣n.factorization 18121 := by
      exact pair_from_remainder (k:=21) (p:=2910846977) (r:=2292435101) hu wmem unique step2097152
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact step4194304

theorem two_exponents : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q) →
    n.factorization 3967 % 2 = 1 → 7 ≤ n.factorization 3967 →
    (∀ d ∈ ({3, 5, 11, 13, 17, 23, 29, 31, 41, 47, 53, 137, 173, 193, 233, 281, 443, 491} : Finset ℕ),
      ¬ d ∣ n.factorization 3967) →
    (∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) →
    64 ∣ padicValNat 2 n → padicValNat 2 n % 4096 ≠ 2048 → padicValNat 2 n % 8192 ≠ 4096 →
    S.card = 3 → 7933 ∣ n → 8191 ∣ n → 16381 ∣ n → 19423 ∣ n →
    n.factorization 7933 = 1 → n.factorization 8191 = 1 → n.factorization 16381 = 1 →
    n.factorization 19423 = 1 →
    ∀ z0 w : ℕ, (S = {3967, z0, w} ∧ z0 % 3 = 2 ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
      Even (n.factorization z0) ∧ 2097153 ≤ z0 ∧
      w ∈ ({15391, 15619, 16651, 17029, 17839, 18121} : Finset ℕ)) →
    (w = 17029 → 131072 ∣ n.factorization w) ∧
    (w = 18121 → 4194304 ∣ n.factorization w) := by
  intro n hu hn S hS hcap h3 h5 h7 h19 h31 h223 h607 hin hsmall hres hodd hpow
    hforbid hnocross ha h4096 h8192 hcard h7933 h8191 h16381 h19423 e7933 e8191
    e16381 e19423 z w witness


  have bound := Erdos1052CompleteLifts.all_six n hu hn S hS hcap h3 h5 h7 h19 h31 h223 h607 hin hsmall
    hres hodd hpow hforbid hnocross ha h4096 h8192 hcard h7933 h8191 h16381 h19423
    e7933 e8191 e16381 e19423 z w witness
  obtain ⟨hS',hz3,_,_,hz,_⟩ := witness
  have hs := hS' ▸ hS
  have exc : ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q∈({3967,z,w} : Finset ℕ) := by
    intro q hq h2 h5 hr hd
    simpa only [←hS'] using (hres q hq h2 h5 hr hd).1
  constructor <;> intro heq <;> subst w
  · exact from_floor hu hs hz hz3 hsmall exc (by decide : 17029∈({17029,18121}:Finset ℕ)) bound
  · exact from_floor hu hs hz hz3 hsmall exc (by decide : 18121∈({17029,18121}:Finset ℕ)) bound

end Erdos1052FurtherLifts

#print axioms Erdos1052FurtherLifts.two_exponents
