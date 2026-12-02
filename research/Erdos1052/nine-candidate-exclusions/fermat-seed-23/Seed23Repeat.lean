import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! A restriction on the exceptional Fermat divisor in the six-candidate branch.
Daniel Zagaynov with OpenAI Codex. The unitary divisor product is the merged first
reduction for Erdős 1052. The six-candidate witness is from PR 147041; the lift
helper and modular squaring are reused from our earlier public exponent analysis. -/
namespace Seed23Repeat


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

private theorem prime_27962027 : Nat.Prime 27962027 := by
  refine lucas_primality 27962027 (2 : ZMod 27962027) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 27962027-1 = [2^1,13981013^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char; decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char; decide

private theorem prime_7036874501652481 : Nat.Prime 7036874501652481 := by
  refine lucas_primality 7036874501652481 (7 : ZMod 7036874501652481) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 7036874501652481-1 = [2^24,3^1,5^1,27962027^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char; decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char; decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char; decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_27962027).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char; decide

private theorem prime_14073749003304961 : Nat.Prime 14073749003304961 := by
  refine lucas_primality 14073749003304961 (14 : ZMod 14073749003304961) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 14073749003304961-1 = [2^25,3^1,5^1,27962027^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char; decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char; decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char; decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_27962027).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char; decide

private theorem prime_80976641 : Nat.Prime 80976641 := by
  refine lucas_primality 80976641 (6 : ZMod 80976641) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 80976641-1 = [2^8,5^1,41^1,1543^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char; decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char; decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char; decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char; decide

/-- Only the repeated-prime support, the order of the two witnesses,
the unique residue-two exception, and its even exponent are needed here. -/
theorem divisor_128 {n w : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ q, q∈({3967,167772161,w} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hw : w<167772161)
    (unique : ∀ q, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q=167772161)
    (heven : Even (n.factorization 167772161)) : 128∣n.factorization 167772161 := by
  have seed : 167772161∈n.primeFactors := by
    obtain ⟨hp,_,hd⟩ := (supp 167772161).mp (by simp)
    exact Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self _ (by decide : 2≠0)).trans hd,hu.2.ne'⟩
  have no (q : ℕ) (hp : q.Prime) (h2 : q≠2) (h5 : q≠5) (h3 : q%3=2)
      (hz : q≠167772161) : ¬ q∣n := fun hd => hz (unique q hp h2 h5 h3 hd)
  have succ (p q : ℕ) (hp : p.Prime) (big : 167772161 < p) (hq : q.Prime)
      (hq2 : ¬q∣2) (hdiv : q∣p+1) (hn : ¬q∣n) : ¬p∣n := by
    intro hd
    have pos := hp.factorization_pos_of_dvd hu.2.ne' hd
    have simple : ¬2≤n.factorization p := by
      intro h2
      have hmem := (supp p).mpr ⟨hp, by omega, (hp.pow_dvd_iff_le_factorization hu.2.ne').mpr h2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega
    have e : n.factorization p=1 := by omega
    exact hn (force_prime hu (Nat.mem_primeFactors.mpr ⟨hp,hd,hu.2.ne'⟩) hq hq2 (by simpa [e] using hdiv))
  have no911 := no 911 (by norm_num1) (by decide) (by decide) (by decide) (by decide)
  have noB := succ 7036874501652481 911 prime_7036874501652481 (by decide)
    (by norm_num1) (by decide) (by decide +kernel) no911
  have noA := succ 14073749003304961 7036874501652481 prime_14073749003304961 (by decide)
    prime_7036874501652481 (by decide) (by decide +kernel) noB
  have h2 : 2∣n.factorization 167772161 := even_iff_two_dvd.mp heven
  have h4 : 4∣n.factorization 167772161 := lift_power (d:=2) hu seed prime_14073749003304961
    (by decide) (checked_factor (k:=1) (by decide +kernel)) noA h2

  have h8 : 8∣n.factorization 167772161 := lift_power (d:=4) hu seed (q:=41) (by norm_num1)
    (by decide) (checked_factor (k:=2) (by decide +kernel))
    (no 41 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h4

  have h16 : 16∣n.factorization 167772161 := lift_power (d:=8) hu seed (q:=17) (by norm_num1)
    (by decide) (checked_factor (k:=3) (by decide +kernel))
    (no 17 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h8

  have h32 : 32∣n.factorization 167772161 := lift_power (d:=16) hu seed (q:=1601) (by norm_num1)
    (by decide) (checked_factor (k:=4) (by decide +kernel))
    (no 1601 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h16

  have h64 : 64∣n.factorization 167772161 := lift_power (d:=32) hu seed (q:=80976641) prime_80976641
    (by decide) (checked_factor (k:=5) (by decide +kernel))
    (no 80976641 prime_80976641 (by decide) (by decide) (by decide) (by decide)) h32

  have h128 : 128∣n.factorization 167772161 := lift_power (d:=64) hu seed (q:=257) (by norm_num1)
    (by decide) (checked_factor (k:=6) (by decide +kernel))
    (no 257 (by norm_num1) (by decide) (by decide) (by decide) (by decide)) h64

  exact h128

theorem divisor_of_six_candidate_witness : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
      w ∈ ({15391, 15619, 16651, 17029, 17839, 18121} : Finset ℕ) ∧
      (if w=15391 ∨ w=15619 then 512 else if w=16651 ∨ w=17839 then 2048 else 16384) ∣ n.factorization w) → z0 = 167772161 → 128 ∣ n.factorization z0 := by
  intro n hu hn S hS hcap h3 h5 h7 h19 h31 h223 h607 hin hsmall hres hodd hpow
    hforbid hnocross ha h4096 h8192 hcard h7933 h8191 h16381 h19423 e7933 e8191
    e16381 e19423 z w witness hseed

  subst z
  obtain ⟨hs,_,_,he,_,hw,_⟩ := witness
  have wb : w<167772161 ∧ w%3=1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have unique (q : ℕ) (hp : q.Prime) (h2 : q≠2) (h5 : q≠5)
      (hr : q%3=2) (hd : q∣n) : q=167772161 := by
    have hmem := (hres q hp h2 h5 hr hd).1
    rw [hs] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | heq | rfl
    · exact False.elim ((by decide : 3967 % 3 ≠ 2) hr)
    · exact heq
    · exact False.elim ((by decide : 1 ≠ 2) (wb.2.symm.trans hr))
  exact divisor_128 hu (hs ▸ hS) wb.1 unique he

end Seed23Repeat

#print axioms Seed23Repeat.divisor_128
#print axioms Seed23Repeat.divisor_of_six_candidate_witness
