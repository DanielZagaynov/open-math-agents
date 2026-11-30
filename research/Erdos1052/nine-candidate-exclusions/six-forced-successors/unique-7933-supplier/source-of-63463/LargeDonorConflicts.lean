import ForcedSuccessors

/-!
# Three excluded prime divisors in the six-candidate branch

The proven divisor 4w−3 already supplies the simple prime 2w−1. A second ordinary prime
cannot supply it as well, since the unitary divisor product equals 2n. This uses the earlier
simple-supplier argument from CodeWhale44's #55291 and the forced-successor result proved
for these six cases by Daniel Zagaynov with OpenAI Codex.
-/

namespace Erdos1052LargeDonor

private theorem simple {n z w p : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ r, r∈({3967,z,w}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (hz : z%3=2) (prime : p.Prime) (p2 : p≠2) (p3 : p%3=1) (p3967 : p≠3967)
    (pw : p≠w) (hd : p∣n) : n.factorization p=1 := by
  have pos := prime.factorization_pos_of_dvd hu.2.ne' hd
  by_contra h
  have big := (prime.pow_dvd_iff_le_factorization hu.2.ne').mpr (show 2≤n.factorization p by omega)
  have member := (supp p).mpr ⟨prime,p2,big⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  omega

private theorem conflict {n f r q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (r2 : r≠2) (sq : ¬r^2∣n) (fmem : f∈n.primeFactors) (qmem : q∈n.primeFactors)
    (f1 : n.factorization f=1) (q1 : n.factorization q=1) (diff : f≠q)
    (fr : r∣f+1) (qr : r∣q+1) : False := by
  obtain ⟨hn,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.ne'] at bal
  have sub : ({f,q}:Finset ℕ) ⊆ n.primeFactors := Finset.insert_subset fmem (Finset.singleton_subset_iff.mpr qmem)
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun k => 1+k^n.factorization k) sub
  rw [Finset.prod_pair diff,bal,f1,q1,pow_one,pow_one] at both
  have sq2n : r^2∣2*n := by rw [pow_two]; exact (Nat.mul_dvd_mul (by simpa only [add_comm] using fr) (by simpa only [add_comm] using qr)).trans both
  exact sq (((Nat.coprime_primes hr Nat.prime_two).mpr r2).pow_left 2 |>.dvd_of_dvd_mul_left sq2n)

private theorem exclude {n z w f r q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ a, a∈({3967,z,w}:Finset ℕ) ↔ a.Prime ∧ a≠2 ∧ a^2∣n)
    (hz : z%3=2) (fd : f∣n) (num : f.Prime ∧ r.Prime ∧ q.Prime ∧ f%3=1 ∧ r%3=1 ∧ q%3=1 ∧
      f≠2 ∧ r≠2 ∧ q≠2 ∧ f≠3967 ∧ r≠3967 ∧ q≠3967 ∧ f≠w ∧ r≠w ∧ q≠w ∧
      f≠q ∧ r∣f+1 ∧ r∣q+1) : ¬q∣n := by
  intro qd
  obtain ⟨fp,rp,qp,f3,r3,q3,f2,r2,q2,f3967,r3967,q3967,fw,rw',qw,fq,fr,qr⟩ := num
  have sq : ¬r^2∣n := by
    intro dr
    have mem := (supp r).mpr ⟨rp,r2,dr⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    omega
  exact conflict hu rp r2 sq (Nat.mem_primeFactors.mpr ⟨fp,fd,hu.2.ne'⟩)
    (Nat.mem_primeFactors.mpr ⟨qp,qd,hu.2.ne'⟩) (simple hu supp hz fp f2 f3 f3967 fw fd)
    (simple hu supp hz qp q2 q3 q3967 qw qd) fq fr qr

private theorem prime_156217 : Nat.Prime 156217 := by
  refine lucas_primality 156217 (5 : ZMod 156217) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 156217-1 = [2^3, 3^1, 23^1, 283^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

private theorem prime_2643191641 : Nat.Prime 2643191641 := by
  refine lucas_primality 2643191641 (11 : ZMod 2643191641) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 2643191641-1 = [2^3, 3^2, 5^1, 47^1, 156217^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_156217).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

private theorem prime_15859149847 : Nat.Prime 15859149847 := by
  refine lucas_primality 15859149847 (5 : ZMod 15859149847) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 15859149847-1 = [2^1, 3^1, 2643191641^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_2643191641).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

private theorem prime_1315519 : Nat.Prime 1315519 := by
  refine lucas_primality 1315519 (3 : ZMod 1315519) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 1315519-1 = [2^1, 3^1, 233^1, 941^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

private theorem prime_23679343 : Nat.Prime 23679343 := by
  refine lucas_primality 23679343 (3 : ZMod 23679343) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 23679343-1 = [2^1, 3^2, 1315519^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_1315519).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

private theorem prime_16907050903 : Nat.Prime 16907050903 := by
  refine lucas_primality 16907050903 (5 : ZMod 16907050903) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 16907050903-1 = [2^1, 3^1, 7^1, 17^1, 23679343^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_23679343).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

private theorem prime_25981 : Nat.Prime 25981 := by
  refine lucas_primality 25981 (11 : ZMod 25981) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 25981-1 = [2^2, 3^1, 5^1, 433^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

private theorem prime_4322718781 : Nat.Prime 4322718781 := by
  refine lucas_primality 4322718781 (2 : ZMod 4322718781) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 4322718781-1 = [2^2, 3^1, 5^1, 47^1, 59^1, 25981^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hqz⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_25981).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

theorem excluded_three_donors : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
      w ∈ ({15391, 15619, 16651, 17029, 17839, 18121} : Finset ℕ)) → (w=15619 → ¬15859149847∣n) ∧ (w=16651 → ¬16907050903∣n) ∧ (w=17029 → ¬4322718781∣n) := by
  intro n hu hn S hS hcap h3 h5 h7 h19 h31 h223 h607 hin hsmall hres hodd hpow
    hforbid hnocross ha h4096 h8192 hcard h7933 h8191 h16381 h19423 e7933 e8191
    e16381 e19423 z w witness
  have earlier := Erdos1052ForcedSuccessors.forced_successors n hu hn S hS hcap h3 h5 h7 h19 h31 h223 h607 hin hsmall hres hodd hpow hforbid hnocross ha h4096 h8192 hcard h7933 h8191 h16381 h19423 e7933 e8191 e16381 e19423 z w witness
  obtain ⟨hs,hz,_,_,_,_⟩ := witness
  have supp := hs ▸ hS
  refine ⟨?_,?_,?_⟩ <;> intro eqw <;> subst w
  · exact exclude (r:=31237) (f:=62473) hu supp hz (earlier.2 (by decide))
      ⟨by norm_num1,by norm_num1,prime_15859149847,by decide,by decide,by decide,by decide,by decide,
       by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact exclude (r:=33301) (f:=66601) hu supp hz (earlier.2 (by decide))
      ⟨by norm_num1,by norm_num1,prime_16907050903,by decide,by decide,by decide,by decide,by decide,
       by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact exclude (r:=34057) (f:=68113) hu supp hz (earlier.2 (by decide))
      ⟨by norm_num1,by norm_num1,prime_4322718781,by decide,by decide,by decide,by decide,by decide,
       by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

end Erdos1052LargeDonor

#print axioms Erdos1052LargeDonor.excluded_three_donors
