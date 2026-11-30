import Analytic15391
import SeedCutoff

/-!
# The 15391 case without 63463

When 63463 is missing, 61561 divides n and uniquely supplies 30781
in the unitary divisor product. If 61561 were absent, the successor
123121 would be absent as well. Omitting these three entries gives a
strict abundance deficit. This treats the remaining case in the
five-case supplier theorem. The previous supplier alternatives are due
to KevinBigham and the HOMIES BOARD in #110002. General uniqueness
is also proved in CodeWhale44's #55291.
-/
namespace Erdos1052LastSupplier
open Erdos1052ForcedNumerics Erdos1052ForcedProduct

private def removed : List ℕ := [63463,123121]
private def kept : List ℕ := L15391.filter fun p => p∉removed

set_option maxRecDepth 15000 in
private theorem gap : omitted kept 61561 < 4196191/4194304 := by decide +kernel

private theorem simple {n z p : ℕ} (hn : n≠0) (hz : 10000000≤z)
    (supp : ∀ q, q∈({3967,z,15391}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (pp : p.Prime) (low : 15391<p) (high : p<10000000) (hd : p∣n) :
    n.factorization p=1 := by
  have pos := pp.factorization_pos_of_dvd hn hd
  have out : p∉({3967,z,15391}:Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have above : ¬2≤n.factorization p := fun e => out ((supp p).mpr
    ⟨pp,by omega,(pp.pow_dvd_iff_le_factorization hn).mpr e⟩)
  clear * - pos above
  omega

private theorem down {n p q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (mem : p∈n.primeFactors)
    (e : n.factorization p=1) (hq : q.Prime) (oddq : ¬q∣2) (hd : q∣p+1) : q∣n := by
  obtain ⟨hn,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.ne'] at bal
  have comp := Finset.dvd_prod_of_mem (fun t => 1+t^n.factorization t) mem
  rw [bal,e,pow_one,Nat.add_comm 1] at comp
  exact (hq.dvd_mul.mp (hd.trans comp)).resolve_left oddq

private theorem force {n z : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ q, q∈({3967,z,15391} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hz : 10000000≤z) (a : 64≤n.factorization 2) (b : 7≤n.factorization 3967)
    (tail : ∑ q∈outside L15391 n z 15391, 1/(q:ℚ) ≤ 210/10^9)
    (missing : ¬63463∣n) : 61561∣n := by
  by_contra absent
  have hn := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu).1.ne'
  have no123121 : 123121∉n.primeFactors := by
    intro mem
    have e := simple hn hz supp (Nat.prime_of_mem_primeFactors mem) (by decide) (by decide) (Nat.dvd_of_mem_primeFactors mem)
    exact absent (down hu mem e (by norm_num : Nat.Prime 61561) (by decide) (by decide))
  have clearList (q : ℕ) (hq : q∈n.primeFactors) : q∉removed := by
    simp only [removed,List.mem_cons,List.mem_nil_iff,or_false]
    rintro (rfl|rfl)
    · exact missing (Nat.dvd_of_mem_primeFactors hq)
    · exact no123121 hq
  have same : outside kept n z 15391 = outside L15391 n z 15391 := by
    ext p
    simp only [outside, Finset.mem_sdiff, Finset.mem_union, kept, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    by_cases hp : p∈n.primeFactors
    · simp only [hp,clearList p hp,not_false_eq_true,and_true]
    · simp only [hp,false_and]
  have keptTail : ∑ q∈outside kept n z 15391, 1/(q:ℚ) ≤ 210/10^9 := by rw [same]; exact tail
  exact absent (forced_by_omission (s:=61561) (n:=n) (z:=z) (w:=15391) kept hu hz
    (by decide) (by decide) supp a b keptTail estimates_15391.2.1.le gap)

private theorem unique_source {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (e : n.factorization 30781=1) (h : 61561∣n) (simple : n.factorization 61561=1) :
    ∀ p∈n.primeFactors, 30781∣1+p^n.factorization p ↔ p=61561 := by
  obtain ⟨hn,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.ne'] at bal
  have hp : Nat.Prime 30781 := by norm_num
  have mem : 61561∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,h,hn.ne'⟩
  have pays : 30781∣1+61561^n.factorization 61561 := by rw [simple]; decide
  intro q hq
  constructor
  · intro hd
    by_contra ne
    have sub : ({q,61561}:Finset ℕ) ⊆ n.primeFactors :=
      Finset.insert_subset hq (Finset.singleton_subset_iff.mpr mem)
    have both := Finset.prod_dvd_prod_of_subset _ _ (fun i => 1+i^n.factorization i) sub
    rw [Finset.prod_pair ne,bal] at both
    have sq : 30781^2∣2*n := by
      rw [pow_two]
      exact (Nat.mul_dvd_mul hd pays).trans both
    have c := ((Nat.coprime_primes hp Nat.prime_two).mpr (by decide)).pow_left 2
    have small : 30781^2∣n := c.dvd_of_dvd_mul_left sq
    have le : 2≤n.factorization 30781 := (hp.pow_dvd_iff_le_factorization hn.ne').mp small
    clear * - le e
    omega
  · rintro rfl
    exact pays

theorem last_supplier : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
      w ∈ ({15391, 15619, 16651, 17029, 17839, 18121} : Finset ℕ)) → w=15391 → ¬63463∣n → 61561∣n ∧ ∀ p∈n.primeFactors, 30781∣1+p^n.factorization p ↔ p=61561 := by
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
  intro eqw missing
  subst w
  have tail := UnitaryPerfectTail15391.outside_tail_for_nine hu hz hS hs h3 h5 h7 h19 h31 h223 h607 h8191 h16381 h19423 hodd hsmall hz10 hz3
  have support : ∀ q, q∈({3967,z,15391}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n := hs ▸ hS
  have hd := force hu support hz10 v64 hpow tail missing
  have hnz := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu).1.ne'
  have e := simple hnz hz10 support (by norm_num : Nat.Prime 61561) (by decide) (by decide) hd
  have mem : 61561∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,hd,hnz⟩
  have hp := down hu mem e (by norm_num : Nat.Prime 30781) (by decide) (by decide)
  have ep := simple hnz hz10 support (by norm_num : Nat.Prime 30781) (by decide) (by decide) hp
  exact ⟨hd,unique_source hu ep hd e⟩

end Erdos1052LastSupplier
#print axioms Erdos1052LastSupplier.last_supplier
