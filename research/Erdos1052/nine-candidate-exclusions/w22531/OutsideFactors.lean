import OMAReductions.R_Erdos1052_erdos_1052_R1
import Candidate22531Data

/-! Ordinary successor factors in the large binary seed branch with third prime 22531. -/

namespace Erdos1052Outside22531

open UnitaryPerfectCandidateBounds

def repeated (z : ℕ) : Finset ℕ := {3967,22531,z}
def smallCore : Finset ℕ := {2,3,5,7,19,31,223,607}
def supplied : Finset ℕ := {3,5,7,19,31,607,8191}
def available : Finset ℕ := insert 223 b22531.toFinset \ supplied
def outside (n z : ℕ) : Finset ℕ := n.primeFactors \ (smallCore ∪ repeated z ∪ b22531.toFinset)

/-- These assumptions are all present in the large-seed nine-candidate branch. -/
structure Branch (n z : ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  large : 2097153 ≤ z
  support : ∀ d, d ∈ repeated z ↔ d.Prime ∧ d≠2 ∧ d^2∣n
  core : ∀ d ∈ ({3,5,7,19,31,223,607,8191,16381,19423} : Finset ℕ), d∣n
  odd : Odd (n.factorization 3967)

private theorem balance {n z : ℕ} (B : Branch n z) :
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2*n := by
  obtain ⟨hpos,h⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect B.perfect
  rwa [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne'] at h

private theorem simple {n z q : ℕ} (B : Branch n z) (hq : q ∈ n.primeFactors)
    (h2 : q≠2) (hrep : q ∉ repeated z) : n.factorization q=1 := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have low := (hp.pow_dvd_iff_le_factorization B.perfect.2.ne').mp
    (by simpa using Nat.dvd_of_mem_primeFactors hq : q^1∣n)
  have hi : ¬2≤n.factorization q := fun k =>
    hrep ((B.support q).mpr ⟨hp,h2,(hp.pow_dvd_iff_le_factorization B.perfect.2.ne').mpr k⟩)
  omega

private theorem outside_info {n z q : ℕ} (B : Branch n z) (hq : q∈outside n z) :
    q∈n.primeFactors ∧ q∉smallCore ∧ q∉repeated z ∧ q∉b22531.toFinset ∧ n.factorization q=1 := by
  obtain ⟨hqn,excluded⟩ := Finset.mem_sdiff.mp hq
  simp only [Finset.mem_union,not_or] at excluded
  exact ⟨hqn,excluded.1.1,excluded.1.2,excluded.2,simple B hqn (fun h => excluded.1.1 (h ▸ by decide)) excluded.1.2⟩

private theorem successor_dvd {n z q : ℕ} (B : Branch n z) (hq : q∈outside n z) : q+1∣2*n := by
  obtain ⟨hqn,_,_,_,hv⟩ := outside_info B hq
  have h := Finset.dvd_prod_of_mem (fun i => 1+i^n.factorization i) hqn
  rwa [balance B,hv,pow_one,Nat.add_comm] at h

/-- Different source primes cannot both pay an ordinary odd divisor, since their
components multiply into the unitary divisor sum. This is the double-supplier
argument used in KevinBigham's nine-prime reduction. -/
private theorem already_supplied {n z q p d : ℕ} (B : Branch n z) (hq : q∈outside n z)
    (prime : d.Prime) (d2 : d≠2) (out : d∉repeated z) (donor : p∈n.primeFactors)
    (ne : q≠p) (paid : d∣1+p^n.factorization p) : ¬d∣q+1 := by
  intro hd
  obtain ⟨hqn,_,_,_,hv⟩ := outside_info B hq
  have sub : ({q,p} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset hqn (Finset.singleton_subset_iff.mpr donor)
  have h := Finset.prod_dvd_prod_of_subset _ _ (fun i => 1+i^n.factorization i) sub
  rw [Finset.prod_pair ne,balance B,hv,pow_one,Nat.add_comm 1 q] at h
  have sq : d^2∣2*n := (pow_two d ▸ Nat.mul_dvd_mul hd paid).trans h
  exact out ((B.support d).mpr ⟨prime,d2,(((Nat.coprime_primes prime Nat.prime_two).mpr d2).pow_left 2).dvd_of_dvd_mul_left sq⟩)

set_option maxRecDepth 12000 in
/-- All seven previously supplied simple divisors are absent from the successor
of an ordinary prime outside the finite list. -/
theorem excluded_factors {n z q : ℕ} (B : Branch n z) (hq : q∈outside n z) :
    ∀ d ∈ supplied, ¬d∣q+1 := by
  have ⟨_,hc,hr,hl,_⟩ := outside_info B hq
  have zl := B.large
  have repel (d : ℕ) (h1 : d≠3967) (h2 : d≠22531) (h3 : d<2097153) : d∉repeated z := by
    simp only [repeated,Finset.mem_insert,Finset.mem_singleton]
    omega
  have others (p : ℕ) (hp : p.Prime) (pc : p∈({3,5,7,19,31,223,607,8191,16381,19423}:Finset ℕ)) :
      p∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,B.core p pc,B.perfect.2.ne'⟩
  have step (d p : ℕ) (pd : d.Prime) (pp : p.Prime) (d2 : d≠2) (p2 : p≠2)
      (dn : d∉repeated z) (pn : p∉repeated z)
      (pc : p∈({3,5,7,19,31,223,607,8191,16381,19423}:Finset ℕ)) (ne : q≠p) (dvd : d∣1+p) : ¬d∣q+1 := by
    have pm := others p pp pc
    apply already_supplied B hq pd d2 dn pm ne
    simpa only [simple B pm p2 pn,pow_one] using dvd
  intro d hd
  simp only [supplied,Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply step 3 5 <;> first | decide | apply repel <;> decide | exact fun e => hc (e ▸ by decide)
  · apply step 5 19 <;> first | decide | apply repel <;> decide | exact fun e => hc (e ▸ by decide)
  · apply step 7 223 <;> first | decide | apply repel <;> decide | exact fun e => hc (e ▸ by decide)
  · apply step 19 607 <;> first | decide | apply repel <;> decide | exact fun e => hc (e ▸ by decide)
  · have mem : 3967∈repeated z := by simp [repeated]
    have ⟨pp,_,sq⟩ := (B.support 3967).mp mem
    have pdiv : 3967∣n := (dvd_pow_self 3967 (by decide : 2≠0)).trans sq
    have hp := Nat.mem_primeFactors.mpr ⟨pp,pdiv,B.perfect.2.ne'⟩
    have hodd : 3967+1∣3967^n.factorization 3967+1 := by
      simpa using B.odd.nat_add_dvd_pow_add_pow 3967 1
    apply already_supplied B hq (by norm_num) (by decide) (repel 31 (by decide) (by decide) (by decide))
      hp (fun e => hr (e ▸ mem))
    rw [Nat.add_comm]
    exact (by decide : 31∣3967+1).trans hodd
  · exact step 607 19423 (by norm_num) (by norm_num) (by decide) (by decide)
      (repel _ (by decide) (by decide) (by decide)) (repel _ (by decide) (by decide) (by decide))
      (by decide) (fun e => hl (e ▸ List.mem_toFinset.mpr (by decide))) (by decide)
  · exact step 8191 16381 (by norm_num) (by norm_num) (by decide) (by decide)
      (repel _ (by decide) (by decide) (by decide)) (repel _ (by decide) (by decide) (by decide))
      (by decide) (fun e => hl (e ▸ List.mem_toFinset.mpr (by decide))) (by decide)

private def exceptional (z : ℕ) : Finset ℕ := insert 2 (repeated z)

private theorem predecessor {n z q d : ℕ} (B : Branch n z) (hq : q∈outside n z)
    (hd : d∈(q+1).primeFactors \ exceptional z) :
    (q+1).factorization d=1 ∧ (d∈available ∨ d∈outside n z ∧ d<q) := by
  obtain ⟨hdf,hde⟩ := Finset.mem_sdiff.mp hd
  have dp := Nat.prime_of_mem_primeFactors hdf
  have dv := Nat.dvd_of_mem_primeFactors hdf
  obtain ⟨qn,qc,_,_,_⟩ := outside_info B hq
  have dn2 : d≠2 := fun h => hde (h ▸ Finset.mem_insert_self _ _)
  have dnrep : d∉repeated z := fun h => hde (Finset.mem_insert_of_mem h)
  have cop := (Nat.coprime_primes dp Nat.prime_two).mpr dn2
  have sh := successor_dvd B hq
  have member := Nat.mem_primeFactors.mpr ⟨dp,cop.dvd_of_dvd_mul_left (dv.trans sh),B.perfect.2.ne'⟩
  have lt : d<q := by
    have q2 : q≠2 := fun h => qc (h ▸ by decide)
    have qodd := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors qn).odd_of_ne_two q2)
    have dodd := Nat.odd_iff.mp (dp.odd_of_ne_two dn2)
    have le := Nat.le_of_dvd (by omega : 0 < q+1) dv
    have neq : d≠q := by
      rintro rfl
      have h := (Nat.dvd_add_iff_right (dvd_refl d)).2 dv
      have := Nat.le_of_dvd (by decide : 0 < 1) h
      have := dp.two_le
      omega
    omega
  have sq : ¬d^2∣q+1 := fun h =>
    dnrep ((B.support d).mpr ⟨dp,dn2,(cop.pow_left 2).dvd_of_dvd_mul_left (h.trans sh)⟩)
  have lo := (dp.pow_dvd_iff_le_factorization (by omega : q+1≠0)).mp
    (by simpa using dv : d^1∣q+1)
  have hi : ¬2≤(q+1).factorization d := fun h => sq ((dp.pow_dvd_iff_le_factorization (by omega : q+1≠0)).mpr h)
  refine ⟨by omega,?_⟩
  have unused : d∉supplied := fun h => excluded_factors B hq d h dv
  by_cases avail : d=223 ∨ d∈b22531.toFinset
  · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_insert.mpr avail,unused⟩)
  · have nocore : d∉smallCore := by
      intro h
      have sub : smallCore ⊆ insert 2 (insert 223 supplied) := by decide
      rcases Finset.mem_insert.mp (sub h) with htwo | htail
      · exact dn2 htwo
      rcases Finset.mem_insert.mp htail with he | hh
      · exact avail (.inl he)
      · exact unused hh
    refine Or.inr ⟨Finset.mem_sdiff.mpr ⟨member,?_⟩,lt⟩
    rintro h
    rcases Finset.mem_union.mp h with hs | hf
    · exact (Finset.mem_union.mp hs).elim nocore dnrep
    · exact avail (.inr hf)

/-- Canonical successor decomposition. The squarefree part splits into an
available subset and a subset of smaller outside primes. The only prime factors
with unrestricted exponents are 2 and the three repeated odd primes. -/
theorem successor_decomposition {n z q : ℕ} (B : Branch n z) (hq : q∈outside n z) :
    ∃ (a u v e : ℕ) (I J : Finset ℕ), 0<a ∧ I⊆available ∧
      J⊆(outside n z).filter (·<q) ∧ Disjoint I J ∧
      q+1 = 2^a * 3967^u * 22531^v * z^e * (∏ d ∈ I, d) * ∏ d ∈ J, d := by
  let f := (q+1).factorization
  let T := (q+1).primeFactors
  let E := exceptional z
  let D := T \ E
  let I := D.filter (·∈available)
  let J := D.filter (·∉available)
  have jp : J ⊆ (outside n z).filter (·<q) := by
    intro d hd
    obtain ⟨hD,no⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ((predecessor B hq hD).2.resolve_left no)
  have disj : Disjoint I J := by
    refine Finset.disjoint_left.mpr (fun d hi hj => ?_)
    exact (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2
  obtain ⟨qn,qsmall,_,_,_⟩ := outside_info B hq
  have odd := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors qn).odd_of_ne_two (fun h => qsmall (h ▸ by decide)))
  have da : 2∣q+1 := by omega
  have apos := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : q+1≠0)).mp
    (by simpa using da : 2^1∣q+1)
  refine ⟨f 2,f 3967,f 22531,f z,I,J,apos,fun _ h => (Finset.mem_filter.mp h).2,jp,disj,?_⟩
  have factorization : (∏ d ∈ T, d^f d)=q+1 := by
    have h := Nat.prod_factorization_pow_eq_self (by omega : q+1≠0)
    rwa [Finsupp.prod,Nat.support_factorization] at h
  have extend : (∏ d ∈ T, d^f d) = ∏ d ∈ T∪E, d^f d := by
    apply Finset.prod_subset Finset.subset_union_left
    intro d _ h
    have : f d=0 := by
      have : d∉(q+1).factorization.support := by simpa [Nat.support_factorization,T] using h
      exact Finsupp.notMem_support_iff.mp this
    rw [this,pow_zero]
  have cover : T∪E = E∪D := by
    ext d
    simp only [D,Finset.mem_union,Finset.mem_sdiff]
    by_cases he : d∈E <;> simp [he]
  have ed : Disjoint E D := Finset.disjoint_left.mpr (fun _ he hd => (Finset.mem_sdiff.mp hd).2 he)
  have Dval : (∏ d∈D, d^f d) = ∏ d∈D, d := by
    apply Finset.prod_congr rfl
    intro d hd
    rw [show f d=1 from (predecessor B hq hd).1,pow_one]
  have split : (∏ d∈D,d) = (∏ d∈I,d) * ∏ d∈J,d := by
    exact (Finset.prod_filter_mul_prod_filter_not D (·∈available) id).symm
  have zl := B.large
  have ze : 2≠z := by omega
  have zs : 3967≠z := by omega
  have zt : 22531≠z := by omega
  have spec : (∏ d ∈ E, d^f d)=2^f 2 * 3967^f 3967 * 22531^f 22531 * z^f z := by
    simp [E,exceptional,repeated,Finset.prod_insert,ze,zs,zt]
    ring
  rw [←factorization,extend,cover,Finset.prod_union ed,spec,Dval,split]
  ring

end Erdos1052Outside22531

#print axioms Erdos1052Outside22531.excluded_factors
#print axioms Erdos1052Outside22531.successor_decomposition
