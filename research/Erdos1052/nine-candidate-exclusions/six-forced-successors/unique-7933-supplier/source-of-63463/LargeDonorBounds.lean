import ForcedProduct

/-! Two-sided finite abundancy bounds from the existing 17839 tail estimate. -/
namespace Erdos1052LargeDonor.Fourth
open Finset Erdos1052ForcedNumerics Erdos1052ForcedProduct

private def A (n p : ℕ) : ℚ := 1+1/(p:ℚ)^n.factorization p
private theorem full_product {n : ℕ} (hn : n ≠ 0)
    (hbal : (∏ p ∈ n.primeFactors, (1+p^n.factorization p))=2*n) :
    (∏ p ∈ n.primeFactors, A n p)=2 := by
  have den : (∏ p ∈ n.primeFactors, p^n.factorization p)=n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  have id : (∏ p ∈ n.primeFactors, A n p)=
      ∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hnz : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    unfold A
    field_simp
    ring
  rw [id,Finset.prod_div_distrib]
  have num : (∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p))=2*(n:ℚ) := by
    exact_mod_cast hbal
  have hd : (∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p)=(n:ℚ) := by exact_mod_cast den
  rw [num,hd]
  field_simp



private def core : Finset ℕ := {3,5,7,19,31,223,607}

set_option maxRecDepth 10000 in
private theorem table_properties : ∀ x∈L17839.toFinset, 3967<x ∧ x%3=1 ∧ x≠17839 := by decide +kernel

private theorem outside_same (L : List ℕ) (n z w : ℕ) : outside (n.primeFactors ∩ L.toFinset).toList n z w = outside L n z w := by
  ext p
  simp only [outside,Finset.mem_sdiff,Finset.mem_union,Finset.toList_toFinset,Finset.mem_inter]
  tauto

private theorem uncrowded {n z p : ℕ} (hn : n≠0) (m : p∈n.primeFactors)
    (supp : ∀ t, t∈({3967,z,17839}:Finset ℕ) ↔ t.Prime ∧ t≠2 ∧ t^2∣n)
    (exc : p≠2 ∧ p≠3967 ∧ p≠z ∧ p≠17839) : n.factorization p=1 := by
  have pq := Nat.prime_of_mem_primeFactors m
  have lo := pq.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors m)
  by_contra fail
  have sq := (pq.pow_dvd_iff_le_factorization hn).mpr (show 2≤n.factorization p by omega)
  have mem := (supp p).mpr ⟨pq,exc.1,sq⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  tauto

private theorem weighted_lower {n : ℕ} (P : Finset ℕ) (hu : Erdos1052.IsUnitaryPerfect n)
    (usub : P∪core ⊆ n.primeFactors) (disj : Disjoint P core)
    (one : ∀ p∈P∪core, n.factorization p=1) : (∏ p∈P, (1+1/(p:ℚ))) ≤ 4196191/4194304 := by
  obtain ⟨hn,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.ne'] at bal
  have val : (∏ p∈P∪core, (1+1/(p:ℚ))) = ∏ p∈P∪core, A n p :=
    Finset.prod_congr rfl fun p hp => by simp [A,one p hp]
  have bound := Finset.prod_le_prod_of_subset_of_one_le (f:=A n) usub
    (fun p _ => by dsimp [A]; positivity) (fun p _ _ => le_add_of_nonneg_right (by positivity))
  rw [←val,full_product hn.ne' bal,Finset.prod_union disj] at bound
  have v : (∏ p∈core, (1+1/(p:ℚ)))=8388608/4196191 := by decide +kernel
  rw [v] at bound
  linarith only [bound]

private theorem core_divs {n : ℕ} (hn : n≠0) (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (h223 : 223∣n) (h607 : 607∣n) : core⊆n.primeFactors := by
  intro p hp
  simp only [core,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact Nat.mem_primeFactors.mpr ⟨by norm_num1,by assumption,hn⟩

private theorem core_small (p : ℕ) (hp : p∈core) : 2<p ∧ p≤607 := by
  simp only [core,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem lower_for_set {n z : ℕ} (P : Finset ℕ) (hu : Erdos1052.IsUnitaryPerfect n)
    (hz : 10000000≤z) (hz3 : z%3=2)
    (supp : ∀ t, t∈({3967,z,17839}:Finset ℕ) ↔ t.Prime ∧ t≠2 ∧ t^2∣n)
    (pm : P⊆n.primeFactors) (cm : core⊆n.primeFactors) (props : ∀ p∈P, 3967<p ∧ p%3=1 ∧ p≠17839) :
    (∏ p∈P, (1+1/(p:ℚ))) ≤ 4196191/4194304 := by
  have sub := Finset.union_subset pm cm
  apply weighted_lower P hu sub
  · exact Finset.disjoint_left.mpr fun p hp hc => (Nat.not_lt_of_ge ((core_small p hc).2.trans (by decide : 607≤3967))) (props p hp).1
  · intro p hp
    apply uncrowded hu.2.ne' (sub hp) supp
    rcases Finset.mem_union.mp hp with h|h
    · obtain ⟨lo,res,diff⟩ := props p h
      exact ⟨ne_of_gt ((by decide : 2<3967).trans lo), ne_of_gt lo,fun eq => by rw [eq,hz3] at res; contradiction,diff⟩
    · obtain ⟨lo,hi⟩ := core_small p h
      exact ⟨ne_of_gt lo, ne_of_lt (hi.trans_lt (by decide)), ne_of_lt ((hi.trans_lt (by decide : 607<10000000)).trans_le hz), ne_of_lt (hi.trans_lt (by decide))⟩

private theorem generic_interval {n z : ℕ} (L : List ℕ) (props : ∀ x∈L.toFinset, 3967<x ∧ x%3=1 ∧ x≠17839) (hu : Erdos1052.IsUnitaryPerfect n) (hz : 10000000 ≤ z) (hz3 : z%3=2)
    (supp : ∀ p, p∈({3967,z,17839}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (a : 64≤n.factorization 2) (b : 7≤n.factorization 3967)
    (tail : ∑ p∈outside L n z 17839, 1/(p:ℚ) ≤ 210/10^9)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n) (h223 : 223∣n) (h607 : 607∣n) :
    let P := n.primeFactors ∩ L.toFinset
    (∏ p∈P, (1+1/(p:ℚ))) ≤ 4196191/4194304 ∧
    4196191/4194304 ≤ (∏ p∈P, (1+1/(p:ℚ)))*(1+215/10^9) := by
  dsimp only
  let P := n.primeFactors ∩ L.toFinset
  constructor
  · apply lower_for_set P hu hz hz3 supp (Finset.inter_subset_left) (core_divs hu.2.ne' h3 h5 h7 h19 h31 h223 h607)
    intro p hp
    exact props p ((Finset.mem_inter.mp hp).2)
  · apply le_of_not_gt
    intro bad
    have n0 : 0∉P := fun h => Nat.prime_zero_false (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp h).1)
    have gap : omitted P.toList 0 < 4196191/4194304 := by
      rw [omitted,Finset.toList_toFinset,Finset.erase_eq_of_notMem n0]
      exact bad
    have altTail : ∑ p∈outside P.toList n z 17839, 1/(p:ℚ) ≤ 210/10^9 := by
      rw [outside_same L n z 17839]
      exact tail
    have impossible := forced_by_omission (s:=0) P.toList hu hz (by decide : 3967<17839) (by decide) supp a b altTail estimates_17839.2.1.le gap
    exact hu.2.ne' (zero_dvd_iff.mp impossible)

theorem product_interval {n z : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (hz : 10000000 ≤ z) (hz3 : z%3=2)
    (supp : ∀ p, p∈({3967,z,17839}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (a : 64≤n.factorization 2) (b : 7≤n.factorization 3967)
    (tail : ∑ p∈outside L17839 n z 17839, 1/(p:ℚ) ≤ 210/10^9)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n) (h223 : 223∣n) (h607 : 607∣n) :
    let P := n.primeFactors ∩ L17839.toFinset
    (∏ p∈P, (1+1/(p:ℚ))) ≤ 4196191/4194304 ∧
    4196191/4194304 ≤ (∏ p∈P, (1+1/(p:ℚ)))*(1+215/10^9) := by
  exact generic_interval L17839 table_properties hu hz hz3 supp a b tail h3 h5 h7 h19 h31 h223 h607

end Erdos1052LargeDonor.Fourth

#print axioms Erdos1052LargeDonor.Fourth.product_interval
