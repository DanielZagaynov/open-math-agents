import SeedCutoff
import ForcedProduct
import Analytic15391
import Analytic15619
import Analytic16651
import Analytic17029
import Analytic17839
import Analytic18121


/-!
# The unique source of 7933 in five repeated-prime cases

The possible sources in KevinBigham's reduction #110002 include 63463.
For the five candidates specified below, omitting 63463 forces the abundance
below the required value. The factor 63463+1 then consumes the single copy
of 7933 in the unitary product. The general unique-source observation also
appears in CodeWhale44's #55291.
-/
namespace Erdos1052FiveSuppliers

open Erdos1052ForcedNumerics

set_option maxRecDepth 15000 in
private theorem gap15619 : omitted L15619 63463 < 4196191/4194304 := by decide +kernel

set_option maxRecDepth 15000 in
private theorem gap16651 : omitted L16651 63463 < 4196191/4194304 := by decide +kernel

set_option maxRecDepth 15000 in
private theorem gap17029 : omitted L17029 63463 < 4196191/4194304 := by decide +kernel

set_option maxRecDepth 15000 in
private theorem gap17839 : omitted L17839 63463 < 4196191/4194304 := by decide +kernel

set_option maxRecDepth 15000 in
private theorem gap18121 : omitted L18121 63463 < 4196191/4194304 := by decide +kernel

private theorem unique_source {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (e : n.factorization 7933=1) (h : 63463∣n) (simple : n.factorization 63463=1) :
    ∀ p∈n.primeFactors, 7933∣1+p^n.factorization p ↔ p=63463 := by
  obtain ⟨hn,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.ne'] at bal
  have hp : Nat.Prime 7933 := by norm_num
  have mem : 63463∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,h,hn.ne'⟩
  have pays : 7933∣1+63463^n.factorization 63463 := by rw [simple]; decide
  intro q hq
  constructor
  · intro hd
    by_contra ne
    have sub : ({q,63463}:Finset ℕ) ⊆ n.primeFactors :=
      Finset.insert_subset hq (Finset.singleton_subset_iff.mpr mem)
    have both := Finset.prod_dvd_prod_of_subset _ _ (fun i => 1+i^n.factorization i) sub
    rw [Finset.prod_pair ne,bal] at both
    have sq : 7933^2∣2*n := by
      rw [pow_two]
      exact (Nat.mul_dvd_mul hd pays).trans both
    have c := ((Nat.coprime_primes hp Nat.prime_two).mpr (by decide)).pow_left 2
    have small : 7933^2∣n := c.dvd_of_dvd_mul_left sq
    have le : 2≤n.factorization 7933 := (hp.pow_dvd_iff_le_factorization hn.ne').mp small
    clear * - le e
    omega
  · rintro rfl
    exact pays

set_option maxHeartbeats 1500000 in
theorem unique_supplier_7933 : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
      w ∈ ({15391, 15619, 16651, 17029, 17839, 18121} : Finset ℕ)) → w≠15391 → 63463∣n ∧ ∀ p∈n.primeFactors, 7933∣1+p^n.factorization p ↔ p=63463 := by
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
  intro other
  have won : w < 63463 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have finish (hd : 63463∣n) : 63463∣n ∧ ∀ p∈n.primeFactors, 7933∣1+p^n.factorization p ↔ p=63463 := by
    refine ⟨hd,unique_source hu e7933 hd ?_⟩
    have pp : Nat.Prime 63463 := by norm_num
    have hnz := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu).1.ne'
    have lo := pp.factorization_pos_of_dvd hnz hd
    by_contra fail
    have big : 2≤n.factorization 63463 := by
      clear * - lo fail
      omega
    have sm := (hS 63463).mpr ⟨pp,by decide,(pp.pow_dvd_iff_le_factorization hnz).mpr big⟩
    rw [hs] at sm
    simp only [Finset.mem_insert,Finset.mem_singleton] at sm
    clear * - sm won hz10
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (other rfl).elim
  · have ht : ∑ p ∈ Erdos1052ForcedProduct.outside L15619 n z 15619, 1/(p:ℚ) ≤ 210/10^9 := UnitaryPerfectTail15619.outside_tail_for_nine hu hz hS hs h3 h5 h7 h19 h31 h223 h607 h8191 h16381 h19423 hodd hsmall hz10 hz3
    exact finish (Erdos1052ForcedProduct.forced_by_omission (s:=63463) (n:=n) (z:=z) (w:=15619) L15619 hu hz10
      (by decide : 3967<15619) (by decide) (hs ▸ hS) v64 hpow ht estimates_15619.2.1.le gap15619)
  · have ht : ∑ p ∈ Erdos1052ForcedProduct.outside L16651 n z 16651, 1/(p:ℚ) ≤ 210/10^9 := UnitaryPerfectTail16651.outside_tail_for_nine hu hz hS hs h3 h5 h7 h19 h31 h223 h607 h8191 h16381 h19423 hodd hsmall hz10 hz3
    exact finish (Erdos1052ForcedProduct.forced_by_omission (s:=63463) (n:=n) (z:=z) (w:=16651) L16651 hu hz10
      (by decide : 3967<16651) (by decide) (hs ▸ hS) v64 hpow ht estimates_16651.2.1.le gap16651)
  · have ht : ∑ p ∈ Erdos1052ForcedProduct.outside L17029 n z 17029, 1/(p:ℚ) ≤ 210/10^9 := UnitaryPerfectTail17029.outside_tail_for_nine hu hz hS hs h3 h5 h7 h19 h31 h223 h607 h8191 h16381 h19423 hodd hsmall hz10 hz3
    exact finish (Erdos1052ForcedProduct.forced_by_omission (s:=63463) (n:=n) (z:=z) (w:=17029) L17029 hu hz10
      (by decide : 3967<17029) (by decide) (hs ▸ hS) v64 hpow ht estimates_17029.2.1.le gap17029)
  · have ht : ∑ p ∈ Erdos1052ForcedProduct.outside L17839 n z 17839, 1/(p:ℚ) ≤ 210/10^9 := UnitaryPerfectTail17839.outside_tail_for_nine hu hz hS hs h3 h5 h7 h19 h31 h223 h607 h8191 h16381 h19423 hodd hsmall hz10 hz3
    exact finish (Erdos1052ForcedProduct.forced_by_omission (s:=63463) (n:=n) (z:=z) (w:=17839) L17839 hu hz10
      (by decide : 3967<17839) (by decide) (hs ▸ hS) v64 hpow ht estimates_17839.2.1.le gap17839)
  · have ht : ∑ p ∈ Erdos1052ForcedProduct.outside L18121 n z 18121, 1/(p:ℚ) ≤ 210/10^9 := UnitaryPerfectTail18121.outside_tail_for_nine hu hz hS hs h3 h5 h7 h19 h31 h223 h607 h8191 h16381 h19423 hodd hsmall hz10 hz3
    exact finish (Erdos1052ForcedProduct.forced_by_omission (s:=63463) (n:=n) (z:=z) (w:=18121) L18121 hu hz10
      (by decide : 3967<18121) (by decide) (hs ▸ hS) v64 hpow ht estimates_18121.2.1.le gap18121)

end Erdos1052FiveSuppliers
#print axioms Erdos1052FiveSuppliers.unique_supplier_7933
