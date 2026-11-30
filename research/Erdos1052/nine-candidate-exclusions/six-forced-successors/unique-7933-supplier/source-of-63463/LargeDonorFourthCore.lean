import LargeDonorFiniteGap
import Analytic17839
import SeedCutoff

/-! The 144909383383 alternative contradicts the 17839 abundancy interval. -/
namespace Erdos1052LargeDonor.Fourth
open Finset Erdos1052ForcedNumerics Erdos1052ForcedProduct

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

private theorem prime_348221 : Nat.Prime 348221 := by
  refine lucas_primality 348221 (3 : ZMod 348221) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 348221-1 = [2^2, 5^1, 23^1, 757^1].prod := by norm_num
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

private theorem prime_144909383383 : Nat.Prime 144909383383 := by
  refine lucas_primality 144909383383 (5 : ZMod 144909383383) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 144909383383-1 = [2^1, 3^2, 61^1, 379^1, 348221^1].prod := by norm_num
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
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_348221).mp (hq.dvd_of_dvd_pow hqz)]
    reduce_mod_char
    decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 12000 in
theorem exclude_of_interval {n z : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (hz3 : z%3=2)
    (supp : ∀ p, p∈({3967,z,17839}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (interval : let P := n.primeFactors ∩ L17839.toFinset
                ordinaryProduct P ≤ 4196191/4194304 ∧ 4196191/4194304 ≤ ordinaryProduct P*(1+215/10^9)) :
    ¬144909383383∣n := by
  intro hd
  let P := n.primeFactors ∩ L17839.toFinset
  change ordinaryProduct P ≤ _ ∧ _ ≤ ordinaryProduct P*_ at interval
  have props : ∀ x∈L17839.toFinset, 3967<x ∧ x%3=1 ∧ x≠17839 := by decide +kernel
  have one (x : ℕ) (mem : x∈P) : n.factorization x=1 := by
    obtain ⟨m,m'⟩ := Finset.mem_inter.mp mem
    obtain ⟨lo,res,diff⟩ := props x m'
    exact simple hu supp hz3 (Nat.prime_of_mem_primeFactors m) (ne_of_gt ((by decide : 2<3967).trans lo)) res (ne_of_gt lo) diff (Nat.dvd_of_mem_primeFactors m)
  have big : 144909383383 ∈ P := Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime_144909383383,hd,hu.2.ne'⟩,by decide +kernel⟩
  have mid : 285421 ∈ P := by
    apply Finset.mem_inter.mpr
    refine ⟨Nat.mem_primeFactors.mpr ⟨by norm_num1,?_,hu.2.ne'⟩,by decide +kernel⟩
    obtain ⟨hn,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
    rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.ne'] at bal
    have dv := Finset.dvd_prod_of_mem (fun r : ℕ => 1+r^n.factorization r) (Finset.mem_inter.mp big).1
    rw [bal,one _ big,pow_one] at dv
    have p : Nat.Prime 285421 := by norm_num1
    exact (p.dvd_mul.mp ((by decide : 285421∣1+144909383383).trans dv)).resolve_left (by decide)
  have pair (r x y : ℕ) (hr : r.Prime) (num : r≠2 ∧ r%3=1 ∧ r≠3967 ∧ r≠17839 ∧ x≠y ∧ r∣x+1 ∧ r∣y+1) : x∈P → y∈P → False := by
    intro hx hy
    obtain ⟨r2,r3,r3967,rw',xy,dx,dy⟩ := num
    have sq : ¬r^2∣n := by
      intro h
      have m := (supp r).mpr ⟨hr,r2,h⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      omega
    exact conflict hu hr r2 sq (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 (one _ hx) (one _ hy) xy dx dy
  exact impossible P Finset.inter_subset_right mid big (pair 7933 _ _ (by norm_num1) (by decide +kernel))
    (pair 285421 _ _ (by norm_num1) (by decide +kernel)) (pair 223 _ _ (by norm_num1) (by decide +kernel))
    (pair 223 _ _ (by norm_num1) (by decide +kernel)) (pair 223 _ _ (by norm_num1) (by decide +kernel)) interval.1 interval.2

end Erdos1052LargeDonor.Fourth

#print axioms Erdos1052LargeDonor.Fourth.exclude_of_interval
