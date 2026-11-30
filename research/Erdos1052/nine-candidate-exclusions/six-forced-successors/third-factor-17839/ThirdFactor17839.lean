import Analytic17839
import SeedCutoff

/-!
# A further forced factor for the 17839 case

If 142711 is absent, no simple prime whose successor is divisible by it
can occur. Repeating the implication removes 25 entries from the finite
list. Even the full remaining product is too small for unitary perfection.
-/
namespace Erdos1052ExtraFactor

open Erdos1052ForcedNumerics Erdos1052ForcedProduct

private theorem verifiedPrime73068031 : Nat.Prime 73068031 := by
  refine lucas_primality 73068031 (3 : ZMod 73068031) (by reduce_mod_char) (fun q hq hd => ?_)
  have f : 73068031-1=[2^1, 3^2, 5^1, 7^1, 115981^1].prod := by norm_num
  rw [f] at hd
  obtain ⟨t,ht,hqt⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqt)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqt)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqt)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqt)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqt)]
    reduce_mod_char
    decide

private theorem verifiedPrime77924963 : Nat.Prime 77924963 := by
  refine lucas_primality 77924963 (2 : ZMod 77924963) (by reduce_mod_char) (fun q hq hd => ?_)
  have f : 77924963-1=[2^1, 853^1, 45677^1].prod := by norm_num
  rw [f] at hd
  obtain ⟨t,ht,hqt⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqt)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqt)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqt)]
    reduce_mod_char
    decide

private theorem verifiedPrime4675497781 : Nat.Prime 4675497781 := by
  refine lucas_primality 4675497781 (2 : ZMod 4675497781) (by reduce_mod_char) (fun q hq hd => ?_)
  have f : 4675497781-1=[2^2, 3^1, 5^1, 77924963^1].prod := by norm_num
  rw [f] at hd
  obtain ⟨t,ht,hqt⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqt)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqt)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqt)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq verifiedPrime77924963).mp (hq.dvd_of_dvd_pow hqt)]
    reduce_mod_char
    decide

private theorem verifiedPrime10183000693 : Nat.Prime 10183000693 := by
  refine lucas_primality 10183000693 (2 : ZMod 10183000693) (by reduce_mod_char) (fun q hq hd => ?_)
  have f : 10183000693-1=[2^2, 3^1, 17839^1, 47569^1].prod := by norm_num
  rw [f] at hd
  obtain ⟨t,ht,hqt⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqt)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqt)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqt)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqt)]
    reduce_mod_char
    decide

private theorem verifiedPrime73067647 : Nat.Prime 73067647 := by
  refine lucas_primality 73067647 (3 : ZMod 73067647) (by reduce_mod_char) (fun q hq hd => ?_)
  have f : 73067647-1=[2^1, 3^1, 29^1, 419929^1].prod := by norm_num
  rw [f] at hd
  obtain ⟨t,ht,hqt⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqt)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqt)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqt)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num1)).mp (hq.dvd_of_dvd_pow hqt)]
    reduce_mod_char
    decide

private def removed : List ℕ := [142711,285421,570841,73067647,73068031,146136061,4675497781,4676354047,9057010903,10183000693,37403982247,72454945543,74821664767,81462863863,81464005543,81466288927,130353367303,144909383383,149615404831,149641401421,289860882943,325863443167,354800096383,521410728991,579645651583]

private def kept : List ℕ := L17839.filter fun q => q∉removed

set_option maxRecDepth 15000 in
private theorem gap : omitted kept 142711 < 4196191/4194304 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem force_extra {n z : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ q, q∈({3967,z,17839} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hz : 10000000≤z) (hz3 : z%3=2) (a : 64≤n.factorization 2) (b : 7≤n.factorization 3967)
    (tail : ∑ q∈outside L17839 n z 17839, 1/(q:ℚ) ≤ 210/10^9) : 142711∣n := by
  by_contra absent
  have step {p q : ℕ} (large : 17839<p) (res : p%3=1) (hq : q.Prime) (oddq : ¬q∣2)
      (next : q∣p+1) (miss : q∉n.primeFactors) : p∉n.primeFactors := by
    intro hp
    obtain ⟨pp,hd,hn⟩ := Nat.mem_primeFactors.mp hp
    have positive := pp.factorization_pos_of_dvd hn hd
    have high : ¬2≤n.factorization p := by
      intro high
      have e := (supp p).mpr ⟨pp,by omega,(pp.pow_dvd_iff_le_factorization hn).mpr high⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at e
      omega
    have he : n.factorization p=1 := by omega
    obtain ⟨hn',bal⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
    rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn'.ne'] at bal
    have comp : 1+p^n.factorization p ∣ 2*n := by
      rw [←bal]
      exact Finset.dvd_prod_of_mem _ hp
    have jump : q∣1+p^n.factorization p := by simpa [he,Nat.add_comm 1] using next
    exact miss (Nat.mem_primeFactors.mpr ⟨hq,(hq.dvd_mul.mp (jump.trans comp)).resolve_left oddq,hn⟩)
  have no142711 : 142711∉n.primeFactors := fun h => absent (Nat.dvd_of_mem_primeFactors h)
  have no285421 : 285421∉n.primeFactors := step (q:=142711) (by decide) (by decide) (by norm_num1) (by decide) (by decide) no142711
  have no570841 : 570841∉n.primeFactors := step (q:=285421) (by decide) (by decide) (by norm_num1) (by decide) (by decide) no285421
  have no73067647 : 73067647∉n.primeFactors := step (q:=570841) (by decide) (by decide) (by norm_num1) (by decide) (by decide) no570841
  have no73068031 : 73068031∉n.primeFactors := step (q:=142711) (by decide) (by decide) (by norm_num1) (by decide) (by decide) no142711
  have no146136061 : 146136061∉n.primeFactors := step (q:=73068031) (by decide) (by decide) verifiedPrime73068031 (by decide) (by decide) no73068031
  have no4675497781 : 4675497781∉n.primeFactors := step (q:=142711) (by decide) (by decide) (by norm_num1) (by decide) (by decide) no142711
  have no4676354047 : 4676354047∉n.primeFactors := step (q:=142711) (by decide) (by decide) (by norm_num1) (by decide) (by decide) no142711
  have no9057010903 : 9057010903∉n.primeFactors := step (q:=142711) (by decide) (by decide) (by norm_num1) (by decide) (by decide) no142711
  have no10183000693 : 10183000693∉n.primeFactors := step (q:=142711) (by decide) (by decide) (by norm_num1) (by decide) (by decide) no142711
  have no37403982247 : 37403982247∉n.primeFactors := step (q:=4675497781) (by decide) (by decide) verifiedPrime4675497781 (by decide) (by decide) no4675497781
  have no72454945543 : 72454945543∉n.primeFactors := step (q:=142711) (by decide) (by decide) (by norm_num1) (by decide) (by decide) no142711
  have no74821664767 : 74821664767∉n.primeFactors := step (q:=142711) (by decide) (by decide) (by norm_num1) (by decide) (by decide) no142711
  have no81462863863 : 81462863863∉n.primeFactors := step (q:=142711) (by decide) (by decide) (by norm_num1) (by decide) (by decide) no142711
  have no81464005543 : 81464005543∉n.primeFactors := step (q:=10183000693) (by decide) (by decide) verifiedPrime10183000693 (by decide) (by decide) no10183000693
  have no81466288927 : 81466288927∉n.primeFactors := step (q:=142711) (by decide) (by decide) (by norm_num1) (by decide) (by decide) no142711
  have no130353367303 : 130353367303∉n.primeFactors := step (q:=73068031) (by decide) (by decide) verifiedPrime73068031 (by decide) (by decide) no73068031
  have no144909383383 : 144909383383∉n.primeFactors := step (q:=285421) (by decide) (by decide) (by norm_num1) (by decide) (by decide) no285421
  have no149615404831 : 149615404831∉n.primeFactors := step (q:=285421) (by decide) (by decide) (by norm_num1) (by decide) (by decide) no285421
  have no149641401421 : 149641401421∉n.primeFactors := step (q:=570841) (by decide) (by decide) (by norm_num1) (by decide) (by decide) no570841
  have no289860882943 : 289860882943∉n.primeFactors := step (q:=142711) (by decide) (by decide) (by norm_num1) (by decide) (by decide) no142711
  have no325863443167 : 325863443167∉n.primeFactors := step (q:=570841) (by decide) (by decide) (by norm_num1) (by decide) (by decide) no570841
  have no354800096383 : 354800096383∉n.primeFactors := step (q:=142711) (by decide) (by decide) (by norm_num1) (by decide) (by decide) no142711
  have no521410728991 : 521410728991∉n.primeFactors := step (q:=73067647) (by decide) (by decide) verifiedPrime73067647 (by decide) (by decide) no73067647
  have no579645651583 : 579645651583∉n.primeFactors := step (q:=570841) (by decide) (by decide) (by norm_num1) (by decide) (by decide) no570841
  have clearList (q : ℕ) (hq : q∈n.primeFactors) : q∉removed := by
    intro bad
    simp only [removed,List.mem_cons,List.mem_nil_iff,or_false] at bad
    rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact no142711 hq
    · exact no285421 hq
    · exact no570841 hq
    · exact no73067647 hq
    · exact no73068031 hq
    · exact no146136061 hq
    · exact no4675497781 hq
    · exact no4676354047 hq
    · exact no9057010903 hq
    · exact no10183000693 hq
    · exact no37403982247 hq
    · exact no72454945543 hq
    · exact no74821664767 hq
    · exact no81462863863 hq
    · exact no81464005543 hq
    · exact no81466288927 hq
    · exact no130353367303 hq
    · exact no144909383383 hq
    · exact no149615404831 hq
    · exact no149641401421 hq
    · exact no289860882943 hq
    · exact no325863443167 hq
    · exact no354800096383 hq
    · exact no521410728991 hq
    · exact no579645651583 hq
  have same : outside kept n z 17839 = outside L17839 n z 17839 := by
    ext p
    simp only [outside, Finset.mem_sdiff, Finset.mem_union, kept, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq]
    by_cases hp : p∈n.primeFactors
    · simp only [hp, clearList p hp, not_false_eq_true, and_true]
    · simp only [hp, false_and]
  have keptTail : ∑ q∈outside kept n z 17839, 1/(q:ℚ) ≤ 210/10^9 := by
    rw [same]
    exact tail
  have result := forced_by_omission (s:=142711) (w:=17839) (z:=z) (n:=n) kept hu hz
    (by decide : 3967<17839) (by decide) supp a b keptTail estimates_17839.2.1.le gap
  exact absent result

theorem forced_142711 : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
      w ∈ ({15391, 15619, 16651, 17029, 17839, 18121} : Finset ℕ)) → w=17839 → 142711∣n := by
  intro n hu hn S hS hcap h3 h5 h7 h19 h31 h223 h607 hin hsmall hres hodd hpow
    hforbid hnocross ha h4096 h8192 hcard h7933 h8191 h16381 h19423 e7933 e8191
    e16381 e19423 z w witness
  obtain ⟨hs, hz3, hzd, he, hz, hw⟩ := witness


  have modw : w%3=1 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hz10 := (Erdos1052SeedCutoff.nine_candidate_lower_bound hu
    (fun q hp h2 h5' hm hd => (hres q hp h2 h5' hm hd).1) ha hs modw hzd hz).2.2
  have epos : 0<padicValNat 2 n := by
    by_contra! hle
    have heq : padicValNat 2 n=0 := Nat.eq_zero_of_le_zero hle
    have dvd : z∣2 := by simpa [heq] using hzd
    have tooSmall := Nat.le_of_dvd (by decide : 0<2) dvd
    exact (by decide : ¬ 2097153≤2) (hz.trans tooSmall)
  have v64 : 64≤n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact Nat.le_of_dvd epos ha
  intro eqw
  subst w
  have tail := UnitaryPerfectTail17839.outside_tail_for_nine hu hz hS hs h3 h5 h7 h19 h31 h223 h607 h8191 h16381 h19423 hodd hsmall hz10 hz3
  exact force_extra hu (hs ▸ hS) hz10 hz3 v64 hpow tail

end Erdos1052ExtraFactor
#print axioms Erdos1052ExtraFactor.force_extra
#print axioms Erdos1052ExtraFactor.forced_142711
