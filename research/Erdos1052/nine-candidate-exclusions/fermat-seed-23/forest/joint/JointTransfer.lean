import JointRatio

/-! The binary component and two distinct odd rooted cuts consume disjoint
parts of the valuation of every odd prime in the unitary-perfect product. -/
namespace Seed23JointMask
open UnitaryCut

theorem shared_valuation {n r s t : ℕ} {K : Finset ℕ}
    (hu : Erdos1052.IsUnitaryPerfect n) (two : 2∈K) (binary : 2∈n.primeFactors)
    (rm : r∈n.primeFactors) (sm : s∈n.primeFactors) (rk : r∈K) (sk : s∈K)
    (distinct : r≠s) (r2 : r≠2) (s2 : s≠2)
    (simple : ∀q∈ordinary n K,n.factorization q=1) (tm : t∈n.primeFactors) (t2 : t≠2) :
    (shift n 2).factorization t + incoming n r K t + incoming n s K t ≤ n.factorization t := by
  classical
  let Vr := insert r (forest n r K)
  let Vs := insert s (forest n s K)
  let val := fun x => (shift n x).factorization t
  have d : Disjoint Vr Vs := forest_disjoint hu two rm sm rk sk distinct simple
  have sub {a : ℕ} (am : a∈n.primeFactors) : insert a (forest n a K)⊆n.primeFactors :=
    Finset.insert_subset am fun _ m => (Finset.mem_sdiff.mp (Finset.mem_filter.mp m).1).1
  have no2 {a : ℕ} : 2∉forest n a K :=
    fun m => (Finset.mem_sdiff.mp (Finset.mem_filter.mp m).1).2 two
  have nb : 2∉Vr∪Vs := by simp [Vr,Vs,r2.symm,s2.symm,no2]
  have inc := Finset.sum_le_sum_of_subset (f:=val)
    (Finset.insert_subset binary (Finset.union_subset (sub rm) (sub sm)))
  change (∑q∈insert 2 (Vr∪Vs),val q) ≤ ∑q∈n.primeFactors,val q at inc
  rw [Finset.sum_insert nb,Finset.sum_union d] at inc
  have bal := congrArg (fun x : ℕ => x.factorization t) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hu)
  change (∏q∈n.primeFactors,shift n q).factorization t = (2*n).factorization t at bal
  have nt : ¬t∣2 := fun h => t2 ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors tm) Nat.prime_two).mp h)
  rw [Nat.factorization_prod_apply (fun q _ => by dsimp [shift]; omega),
    Nat.factorization_mul (by decide : 2≠0) hu.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nt,zero_add] at bal
  change (∑q∈n.primeFactors,val q) = _ at bal
  rw [bal] at inc
  simpa only [incoming,Vr,Vs,val,Nat.add_assoc] using inc

end Seed23JointMask
#print axioms Seed23JointMask.shared_valuation
