import OMAReductions.R_Erdos1052_erdos_1052_R1

/-!
# The exponent of each surviving repeated prime is divisible by 16

For a fixed prime w dividing a unitary-perfect n, write v for its exponent
in n. Every odd prime divisor of w^v+1 divides n. If 2^j divides v with
odd quotient, then w^(2^j)+1 divides w^v+1. For each of the six remaining
values of w we exclude j = 0, 1, 2, 3 by ruling out these four divisors.

For w = 15619 at j = 3, the odd part of w^8+1 has two coprime factors
congruent to 2 modulo 3, namely 32042753 and 55267011536897341409749457.
Each would require the unique exceptional prime z. For w = 16651 at j = 1,
the prime 2293 would have to divide n to the first power, forcing the
forbidden factor 37 of 2294. For w = 17839 at j = 0, the factor 5 would
be supplied twice, since it already divides the component 19+1.

Daniel Zagaynov, with OpenAI Codex. The source-prime and exponent-lifting
lemmas are reused from the other binary branch in official PR 133815.
-/

namespace Erdos1052SixExponents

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


set_option maxHeartbeats 1000000 in
theorem exponent_multiple {n z w : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ q, q∈({3967,z,w} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hz : 2097153≤z) (h19 : 19∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<2224 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (oddEx : ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n →
      q∈({3967,z,w} : Finset ℕ))
    (hw : w∈({15391,15619,16651,17029,17839,18121} : Finset ℕ)) :
    16 ∣ n.factorization w := by
  have wmem : w∈n.primeFactors := by
    obtain ⟨hp,_,hd⟩ := (supp w).mp (by simp)
    exact Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self _ (by decide : 2≠0)).trans hd,hu.2.ne'⟩
  have largew : 15000 < w := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw; omega
  have wmod : w%3=1 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw; omega
  have nosmall (q : ℕ) (hp : q.Prime) (lt : q<2224)
      (out : q∉({2,3,5,7,19,31,223,607} : Finset ℕ)) : ¬ q∣n := by
    intro h
    exact out (by simpa only [Finset.mem_insert,Finset.mem_singleton] using small q hp h lt)
  have uniqueP (q : ℕ) (hp : q.Prime) (h2 : q≠2) (h5 : q≠5)
      (hr : q%3=2) (hd : q∣n) : q=z := by
    have h := oddEx q hp h2 h5 hr hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at h; omega
  have qsimple (q : ℕ) (hp : q.Prime) (h2 : q≠2) (hq : q∣n)
      (exc : q∉({3967,z,w}:Finset ℕ)) : n.factorization q=1 := by
    have low := hp.factorization_pos_of_dvd hu.2.ne' hq
    have high : ¬2≤n.factorization q := fun h => exc ((supp q).mpr
      ⟨hp,h2,(hp.pow_dvd_iff_le_factorization hu.2.ne').mpr h⟩)
    omega
  have no2293 : ¬2293∣n := by
    intro h
    have exp := qsimple 2293 (by norm_num1) (by decide) h
      (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)
    apply nosmall 37 (by norm_num1) (by decide) (by decide)
    apply force_prime hu (Nat.mem_primeFactors.mpr ⟨by norm_num1,h,hu.2.ne'⟩) (by norm_num1) (by decide)
    rw [exp]; decide
  have no121169 : ¬121169∣n := fun h => by
    have := uniqueP 121169 (by norm_num1) (by decide) (by decide) (by decide) h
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
  simp only [Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · have h2 : 2∣n.factorization 15391 := by
      exact lift_power (d:=1) hu wmem (q:=13) (by norm_num1) (by decide) (by decide +kernel) (nosmall 13 (by norm_num1) (by decide) (by decide)) (one_dvd _)
    have h4 : 4∣n.factorization 15391 := by
      exact lift_power (d:=2) hu wmem (q:=149) (by norm_num1) (by decide) (by decide +kernel) (nosmall 149 (by norm_num1) (by decide) (by decide)) h2
    have h8 : 8∣n.factorization 15391 := by
      exact lift_power (d:=4) hu wmem (q:=337) (by norm_num1) (by decide) (by decide +kernel) (nosmall 337 (by norm_num1) (by decide) (by decide)) h4
    have h16 : 16∣n.factorization 15391 := by
      exact lift_power (d:=8) hu wmem (q:=17) (by norm_num1) (by decide) (by decide +kernel) (nosmall 17 (by norm_num1) (by decide) (by decide)) h8
    exact h16
  · have h2 : 2∣n.factorization 15619 := by
      exact lift_power (d:=1) hu wmem (q:=11) (by norm_num1) (by decide) (by decide +kernel) (nosmall 11 (by norm_num1) (by decide) (by decide)) (one_dvd _)
    have h4 : 4∣n.factorization 15619 := by
      exact lift_power (d:=2) hu wmem (q:=17) (by norm_num1) (by decide) (by decide +kernel) (nosmall 17 (by norm_num1) (by decide) (by decide)) h2
    have h8 : 8∣n.factorization 15619 := by
      exact lift_power (d:=4) hu wmem (q:=593) (by norm_num1) (by decide) (by decide +kernel) (nosmall 593 (by norm_num1) (by decide) (by decide)) h4
    have h16 : 16∣n.factorization 15619 := by
      obtain ⟨t,ht⟩ := h8
      by_contra no
      have odd : Odd t := ⟨t/2,by omega⟩
      have lift := odd.nat_add_dvd_pow_add_pow (15619^8) 1
      simp only [one_pow,←pow_mul,←ht] at lift
      let c : ℕ := 55267011536897341409749457
      have cd : c∣15619^8+1 := by decide +kernel
      have pd : 32042753∣15619^8+1 := by decide +kernel
      have force (v : ℕ) (prime : v.Prime) (two : v≠2) (divides : v∣15619^8+1) : v∣n :=
        force_prime hu wmem prime (fun h => two ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)) (divides.trans lift)
      have e1 := uniqueP 32042753 (by norm_num1) (by decide) (by decide) (by decide)
        (force _ (by norm_num1) (by decide) pd)
      obtain ⟨p,pp,pr,pc⟩ := prime_factor_two_mod_three c (by decide)
      have ne2 : p≠2 := fun h => (by decide : ¬2∣c) (h ▸ pc)
      have ne5 : p≠5 := fun h => (by decide : ¬5∣c) (h ▸ pc)
      have e2 := uniqueP p pp ne2 ne5 pr (force p pp ne2 (pc.trans cd))
      have eq : p=32042753 := e2.trans e1.symm
      exact (by decide +kernel : ¬32042753∣c) (eq ▸ pc)
    exact h16
  · have h2 : 2∣n.factorization 16651 := by
      exact lift_power (d:=1) hu wmem (q:=23) (by norm_num1) (by decide) (by decide +kernel) (nosmall 23 (by norm_num1) (by decide) (by decide)) (one_dvd _)
    have h4 : 4∣n.factorization 16651 := by
      exact lift_power (d:=2) hu wmem (q:=2293) (by norm_num1) (by decide) (by decide +kernel) no2293 h2
    have h8 : 8∣n.factorization 16651 := by
      exact lift_power (d:=4) hu wmem (q:=17) (by norm_num1) (by decide) (by decide +kernel) (nosmall 17 (by norm_num1) (by decide) (by decide)) h4
    have h16 : 16∣n.factorization 16651 := by
      exact lift_power (d:=8) hu wmem (q:=113) (by norm_num1) (by decide) (by decide +kernel) (nosmall 113 (by norm_num1) (by decide) (by decide)) h8
    exact h16
  · have h2 : 2∣n.factorization 17029 := by
      exact lift_power (d:=1) hu wmem (q:=13) (by norm_num1) (by decide) (by decide +kernel) (nosmall 13 (by norm_num1) (by decide) (by decide)) (one_dvd _)
    have h4 : 4∣n.factorization 17029 := by
      exact lift_power (d:=2) hu wmem (q:=269) (by norm_num1) (by decide) (by decide +kernel) (nosmall 269 (by norm_num1) (by decide) (by decide)) h2
    have h8 : 8∣n.factorization 17029 := by
      exact lift_power (d:=4) hu wmem (q:=41) (by norm_num1) (by decide) (by decide +kernel) (nosmall 41 (by norm_num1) (by decide) (by decide)) h4
    have h16 : 16∣n.factorization 17029 := by
      exact lift_power (d:=8) hu wmem (q:=17) (by norm_num1) (by decide) (by decide +kernel) (nosmall 17 (by norm_num1) (by decide) (by decide)) h8
    exact h16
  · have h2 : 2∣n.factorization 17839 := by
      by_contra no
      have odd : Odd (n.factorization 17839) := ⟨n.factorization 17839/2,by omega⟩
      have lift := odd.nat_add_dvd_pow_add_pow 17839 1
      simp only [one_pow] at lift
      exact noFive ((by decide : 5∣17839+1).trans lift)
    have h4 : 4∣n.factorization 17839 := by
      exact lift_power (d:=2) hu wmem (q:=73) (by norm_num1) (by decide) (by decide +kernel) (nosmall 73 (by norm_num1) (by decide) (by decide)) h2
    have h8 : 8∣n.factorization 17839 := by
      exact lift_power (d:=4) hu wmem (q:=881) (by norm_num1) (by decide) (by decide +kernel) (nosmall 881 (by norm_num1) (by decide) (by decide)) h4
    have h16 : 16∣n.factorization 17839 := by
      exact lift_power (d:=8) hu wmem (q:=17) (by norm_num1) (by decide) (by decide +kernel) (nosmall 17 (by norm_num1) (by decide) (by decide)) h8
    exact h16
  · have h2 : 2∣n.factorization 18121 := by
      exact lift_power (d:=1) hu wmem (q:=13) (by norm_num1) (by decide) (by decide +kernel) (nosmall 13 (by norm_num1) (by decide) (by decide)) (one_dvd _)
    have h4 : 4∣n.factorization 18121 := by
      exact lift_power (d:=2) hu wmem (q:=137) (by norm_num1) (by decide) (by decide +kernel) (nosmall 137 (by norm_num1) (by decide) (by decide)) h2
    have h8 : 8∣n.factorization 18121 := by
      exact lift_power (d:=4) hu wmem (q:=121169) (by norm_num1) (by decide) (by decide +kernel) no121169 h4
    have h16 : 16∣n.factorization 18121 := by
      exact lift_power (d:=8) hu wmem (q:=97) (by norm_num1) (by decide) (by decide +kernel) (nosmall 97 (by norm_num1) (by decide) (by decide)) h8
    exact h16

end Erdos1052SixExponents

#print axioms Erdos1052SixExponents.exponent_multiple
