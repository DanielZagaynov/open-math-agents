import SeedCutoff
import ForcedProduct
import Analytic15391
import Analytic15619
import Analytic16651
import Analytic17029
import Analytic17839
import Analytic18121


/-!
# Ordinary prime factors forced by the six-prime abundance estimate

In the six cases of the three-repeated-prime alternative in Erdős 1052,
the exponent-free conditions below force 2w−1 to divide n. In five of
the cases they also force 4w−3. The same successor shapes occur in the
different eight-repeated-prime branch of official reduction 61933.
-/

namespace Erdos1052ForcedSuccessors

open Erdos1052ForcedNumerics

set_option maxHeartbeats 1500000 in
theorem forced_successors : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
      w ∈ ({15391, 15619, 16651, 17029, 17839, 18121} : Finset ℕ)) → (2*w-1)∣n ∧ (w≠15391 → (4*w-3)∣n) := by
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
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
  · have ht : ∑ p ∈ Erdos1052ForcedProduct.outside L15391 n z 15391, 1/(p:ℚ) ≤ 210/10^9 :=
      UnitaryPerfectTail15391.outside_tail_for_nine hu hz hS hs h3 h5 h7 h19 h31 h223 h607 h8191 h16381 h19423 hodd hsmall hz10 hz3
    have force := fun (s : ℕ) => Erdos1052ForcedProduct.forced_by_omission (s:=s) L15391 hu hz10
      (by decide : 3967<15391) (by decide) (hs ▸ hS) v64 hpow ht estimates_15391.2.1.le
    exact ⟨force _ estimates_15391.2.2, fun ne => (ne rfl).elim⟩
  · have ht : ∑ p ∈ Erdos1052ForcedProduct.outside L15619 n z 15619, 1/(p:ℚ) ≤ 210/10^9 :=
      UnitaryPerfectTail15619.outside_tail_for_nine hu hz hS hs h3 h5 h7 h19 h31 h223 h607 h8191 h16381 h19423 hodd hsmall hz10 hz3
    have force := fun (s : ℕ) => Erdos1052ForcedProduct.forced_by_omission (s:=s) L15619 hu hz10
      (by decide : 3967<15619) (by decide) (hs ▸ hS) v64 hpow ht estimates_15619.2.1.le
    exact ⟨force _ estimates_15619.2.2.1, fun _ => force _ estimates_15619.2.2.2⟩
  · have ht : ∑ p ∈ Erdos1052ForcedProduct.outside L16651 n z 16651, 1/(p:ℚ) ≤ 210/10^9 :=
      UnitaryPerfectTail16651.outside_tail_for_nine hu hz hS hs h3 h5 h7 h19 h31 h223 h607 h8191 h16381 h19423 hodd hsmall hz10 hz3
    have force := fun (s : ℕ) => Erdos1052ForcedProduct.forced_by_omission (s:=s) L16651 hu hz10
      (by decide : 3967<16651) (by decide) (hs ▸ hS) v64 hpow ht estimates_16651.2.1.le
    exact ⟨force _ estimates_16651.2.2.1, fun _ => force _ estimates_16651.2.2.2⟩
  · have ht : ∑ p ∈ Erdos1052ForcedProduct.outside L17029 n z 17029, 1/(p:ℚ) ≤ 210/10^9 :=
      UnitaryPerfectTail17029.outside_tail_for_nine hu hz hS hs h3 h5 h7 h19 h31 h223 h607 h8191 h16381 h19423 hodd hsmall hz10 hz3
    have force := fun (s : ℕ) => Erdos1052ForcedProduct.forced_by_omission (s:=s) L17029 hu hz10
      (by decide : 3967<17029) (by decide) (hs ▸ hS) v64 hpow ht estimates_17029.2.1.le
    exact ⟨force _ estimates_17029.2.2.1, fun _ => force _ estimates_17029.2.2.2⟩
  · have ht : ∑ p ∈ Erdos1052ForcedProduct.outside L17839 n z 17839, 1/(p:ℚ) ≤ 210/10^9 :=
      UnitaryPerfectTail17839.outside_tail_for_nine hu hz hS hs h3 h5 h7 h19 h31 h223 h607 h8191 h16381 h19423 hodd hsmall hz10 hz3
    have force := fun (s : ℕ) => Erdos1052ForcedProduct.forced_by_omission (s:=s) L17839 hu hz10
      (by decide : 3967<17839) (by decide) (hs ▸ hS) v64 hpow ht estimates_17839.2.1.le
    exact ⟨force _ estimates_17839.2.2.1, fun _ => force _ estimates_17839.2.2.2⟩
  · have ht : ∑ p ∈ Erdos1052ForcedProduct.outside L18121 n z 18121, 1/(p:ℚ) ≤ 210/10^9 :=
      UnitaryPerfectTail18121.outside_tail_for_nine hu hz hS hs h3 h5 h7 h19 h31 h223 h607 h8191 h16381 h19423 hodd hsmall hz10 hz3
    have force := fun (s : ℕ) => Erdos1052ForcedProduct.forced_by_omission (s:=s) L18121 hu hz10
      (by decide : 3967<18121) (by decide) (hs ▸ hS) v64 hpow ht estimates_18121.2.1.le
    exact ⟨force _ estimates_18121.2.2.1, fun _ => force _ estimates_18121.2.2.2⟩

end Erdos1052ForcedSuccessors

#print axioms Erdos1052ForcedSuccessors.forced_successors
