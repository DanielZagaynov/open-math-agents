import ExteriorPrimeCut

/-! Descent from an exterior prime congruent to three modulo four to an
odd-exponent source congruent to one modulo twelve. -/
namespace Erdos1052Exterior
open Erdos1052Seven
open OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2

abbrev exterior (n : ℕ) := odds n \ core

def inertEdge (n p q : ℕ) : Prop :=
  q∈exterior n ∧ q%4=3 ∧ q∣1+p^n.factorization p

def reached (n q : ℕ) : Prop :=
  ∃s∈exterior n, s%12=1 ∧ Odd (n.factorization s) ∧ Relation.ReflTransGen (inertEdge n) s q

theorem exterior_mod_three {n p : ℕ} (hn : 0<n)
    (bal : ∏q∈n.primeFactors,(1+q^n.factorization q)=2*n)
    (hc : core⊆simples n) (pm : p∈exterior n) (odd : Odd (n.factorization p)) : p%3=1 := by
  have ic := (Finset.mem_sdiff.mp pm).2
  have pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp pm).1)
  have nz : p%3≠0 := by
    intro z
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pr).mp (Nat.dvd_of_mod_eq_zero z)
    exact ic (eq ▸ (by decide : 3∈core))
  have ne : p%3≠2 := by
    intro two
    have even := Partial1052.even_factorization_of_mod_three_eq_two hn bal
      (Finset.mem_filter.mp (hc (by decide : 3∈core))).2
      (Finset.mem_filter.mp (hc (by decide : 5∈core))).2 two (fun eq => ic (eq ▸ (by decide : 5∈core)))
    exact (Nat.not_even_iff_odd.mpr odd) even
  omega

private theorem donor {n p q : ℕ} (hn : 0<n)
    (bal : ∏r∈n.primeFactors,(1+r^n.factorization r)=2*n)
    (hc : core⊆simples n) (pm : p∈n.primeFactors) (edge : inertEdge n p q) :
    p∈exterior n ∧ Odd (n.factorization p) := by
  obtain ⟨qm,qi,dv⟩ := edge
  obtain ⟨qo,qc⟩ := Finset.mem_sdiff.mp qm
  have qp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase qo)
  have od : Odd (n.factorization p) := Nat.not_even_iff_odd.mp
    (fun even => Erdos1052CubeData.inert_no_even qp qi even dv)
  have ne2 : p≠2 := by
    rintro rfl
    have even := (Partial1052.parity_of_two_and_exclusion_of_eleven n hn bal
      (Finset.mem_filter.mp (hc (by decide : 3∈core))).2 (Finset.mem_filter.mp (hc (by decide : 5∈core))).2).1
    exact Nat.not_even_iff_odd.mpr od even
  have nc : p∉core := by
    intro pc
    rw [(Finset.mem_filter.mp (hc pc)).2,pow_one] at dv
    have divides : (1+p)∣168 := by
      simp only [core,Finset.mem_insert,Finset.mem_singleton] at pc
      rcases pc with rfl|rfl|rfl|rfl <;> decide
    have q168 := Nat.mem_primeFactors.mpr ⟨qp,dv.trans divides,(by decide : 168≠0)⟩
    rw [show (168:ℕ).primeFactors={2,3,7} by decide +kernel] at q168
    simp only [Finset.mem_insert,Finset.mem_singleton] at q168
    rcases q168 with rfl|rfl|rfl
    · exact (by decide : ¬2%4=3) qi
    · exact qc (by decide)
    · exact qc (by decide)
  exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ne2,pm⟩,nc⟩,od⟩

theorem inert_reachable {n q : ℕ} (hn : 0<n)
    (bal : ∏p∈n.primeFactors,(1+p^n.factorization p)=2*n)
    (hc : core⊆simples n) (qm : q∈exterior n) (qi : q%4=3) : reached n q := by
  classical
  by_contra unreachable
  let W := (exterior n).filter fun z => z%4=3 ∧ ¬reached n z
  have wsub : W⊆odds n := fun z zk => (Finset.mem_sdiff.mp (Finset.mem_filter.mp zk).1).1
  obtain ⟨p,pm,y,ym,dv⟩ := outside_supplier hn bal wsub
    (show W.Nonempty from ⟨q,Finset.mem_filter.mpr ⟨qm,qi,unreachable⟩⟩)
  obtain ⟨pn,pout⟩ := Finset.mem_sdiff.mp pm
  obtain ⟨ym,yi,yn⟩ := Finset.mem_filter.mp ym
  have edge : inertEdge n p y := ⟨ym,yi,dv⟩
  obtain ⟨pe,odd⟩ := donor hn bal hc pn edge
  have pr := Nat.prime_of_mem_primeFactors pn
  have pn2 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp pe).1).1
  have po := pr.odd_of_ne_two pn2
  rw [Nat.odd_iff] at po
  have already : reached n p := by
    by_cases pi : p%4=3
    · by_contra bad
      exact pout (Finset.mem_filter.mpr ⟨pe,pi,bad⟩)
    · have mod3 := exterior_mod_three hn bal hc pe odd
      exact ⟨p,pe,by omega,odd,Relation.ReflTransGen.refl⟩
  obtain ⟨s,sm,residue,os,chain⟩ := already
  exact yn ⟨s,sm,residue,os,chain.tail edge⟩

#print axioms inert_reachable
end Erdos1052Exterior
