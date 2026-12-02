import JointAdmissible
import WForest

/-! The two denominators in the strict paired window are prime powers whose
exponents are the corresponding valuations supplied from outside. -/
namespace Seed23JointMask
open UnitaryCut

theorem outside_account {n z w : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (wm : w∈n.primeFactors) (w2 : w≠2) :
    WForest.outside n z w + incoming n w (WForest.roots z w) w = n.factorization w := by
  classical
  have ds : forest n w (WForest.roots z w) ⊆ n.primeFactors := fun _ h =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
  rw [WForest.outside,incoming,Finset.sum_sdiff (Finset.insert_subset wm ds)]
  have e := congrArg (fun a : ℕ => a.factorization w)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hu)
  change (∏p∈n.primeFactors,shift n p).factorization w=(2*n).factorization w at e
  have not_two : ¬w∣2 := fun h => w2 ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors wm) Nat.prime_two).mp h)
  rw [Nat.factorization_prod_apply (fun q _ => by dsimp [shift]; omega),
    Nat.factorization_mul (by decide : 2≠0) hu.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd not_two,zero_add] at e
  exact e

theorem four_ratio {n r s j : ℕ} {K : Finset ℕ}
    (form : K={2,3967,r,s}) (hl : 3967<r) (hl' : 3967<s) (diff : r≠s)
    (split : j+incoming n r K r=n.factorization r) :
    (↑((3967^incoming n r K 3967*s^incoming n r K s)*2^incoming n r K 2) : ℚ)/(r^j:ℕ)
       = forestRatio n r K := by
  let B := incoming n r K 2
  let C := incoming n r K 3967
  let D := incoming n r K s
  let F := incoming n r K r
  have h2 : (2:ℕ)≠3967 := by decide
  have h2r : 2≠r := by omega
  have h2s : 2≠s := by omega
  have h3r : 3967≠r := by omega
  have h3s : 3967≠s := by omega
  have num : (∏k∈K,(k:ℚ)^incoming n r K k)=2^B*(3967^C*((r:ℚ)^F*(s:ℚ)^D)) := by
    conv_lhs => arg 1; rw [form]
    simp only [Finset.prod_insert,Finset.prod_singleton,Finset.mem_insert,Finset.mem_singleton,
      h2,h2r,h2s,h3r,h3s,diff,or_false,not_false_eq_true,Nat.cast_ofNat,B,C,D,F]
  have rpos : (0:ℚ)<r := by exact_mod_cast (by omega : 0<r)
  rw [forestRatio,num,←split,pow_add]
  change (↑((3967^C*s^D)*2^B) : ℚ)/(r^j:ℕ) = _/((r:ℚ)^j*(r:ℚ)^F)
  push_cast
  field_simp [rpos.ne']

end Seed23JointMask
#print axioms Seed23JointMask.outside_account
#print axioms Seed23JointMask.four_ratio
