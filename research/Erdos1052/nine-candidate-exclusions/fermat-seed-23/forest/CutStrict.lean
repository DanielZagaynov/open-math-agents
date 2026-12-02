import CutBox

/-! Strict Euler intervals for the forest of simple prime factors reachable
from a specified odd root. -/
namespace UnitaryCut

private theorem strict_product {n r : ℕ} {A B : Finset ℕ} (sub : A⊆B)
    (mem : r∈B) (missing : r∉A) (pos : 0<r) :
    (∏q∈A,gain n q) < ∏q∈B,gain n q := by
  classical
  have ip := gain_mono (n:=n) (Finset.insert_subset mem sub)
  rw [Finset.prod_insert missing] at ip
  have prem : 0 < ∏q∈A,gain n q := Finset.prod_pos fun q _ => by dsimp [gain]; positivity
  have gr : 1 < gain n r := by
    dsimp [gain]
    have pp : (0:ℚ)<r := by exact_mod_cast pos
    exact lt_add_of_pos_right _ (by positivity)
  exact lt_of_lt_of_le (lt_mul_of_one_lt_left prem gr) ip

theorem strict_box {n r t : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    {V H : Finset ℕ} (vu : V⊆n.primeFactors) (hs : H⊆n.primeFactors)
    (rv : r∈V) (rh : r∉H) (tm : t∈n.primeFactors) (tv : t∉V) (th : t∉H) :
    let a := ∏q∈V,gain n q
    let i := ∏q∈V∩H,gain n q
    i < a ∧ a * (∏q∈H,gain n q) < 2*i := by
  classical
  refine ⟨strict_product Finset.inter_subset_left rv
    (fun h => rh (Finset.mem_inter.mp h).2) (Nat.prime_of_mem_primeFactors (vu rv)).pos,?_⟩
  rw [←Finset.prod_union_inter,←full_gain hu]
  exact mul_lt_mul_of_pos_right (strict_product (Finset.union_subset vu hs) tm
    (by simp [tv,th]) (Nat.prime_of_mem_primeFactors tm).pos)
    (Finset.prod_pos fun _ _ => by dsimp [gain]; positivity)

theorem forest_window {n r : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    {K H : Finset ℕ} (two : 2∈K) (binary : 2∈n.primeFactors) (rm : r∈n.primeFactors)
    (rk : r∈K) (odd : r≠2) (simple : ∀q∈ordinary n K,n.factorization q=1)
    (sub : H⊆ordinary n K) :
    let D := forest n r K
    let R := (∏k∈K,(k:ℚ)^incoming n r K k)/(r:ℚ)^n.factorization r
    let I := ∏q∈D∩H,(1+1/(q:ℚ))
    I < R ∧ R * (∏q∈H,(1+1/(q:ℚ))) < 2*I := by
  classical
  let D := forest n r K
  have ds : D⊆ordinary n K := fun _ m => (Finset.mem_filter.mp m).1
  have dn : D⊆n.primeFactors := ds.trans Finset.sdiff_subset
  have rn : r∉D := fun m => (Finset.mem_sdiff.mp (ds m)).2 rk
  have hr : r∉H := fun m => (Finset.mem_sdiff.mp (sub m)).2 rk
  have no2 : 2∉D := fun m => (Finset.mem_sdiff.mp (ds m)).2 two
  have nh2 : 2∉H := fun m => (Finset.mem_sdiff.mp (sub m)).2 two
  have gain_eq {S : Finset ℕ} (s : S⊆ordinary n K) :
      (∏q∈S,gain n q)=∏q∈S,(1+1/(q:ℚ)) :=
    Finset.prod_congr rfl (fun q m => by rw [gain,simple q (s m),pow_one])
  have b := strict_box (r:=r) (t:=2) hu (Finset.insert_subset rm dn) (sub.trans Finset.sdiff_subset)
    (Finset.mem_insert_self r D) hr binary (by simp [Ne.symm odd,no2]) nh2
  dsimp only at b ⊢
  have inter : insert r D ∩ H=D∩H := by ext q; by_cases eq : q=r <;> simp_all
  rw [inter,Finset.prod_insert rn,gain_eq ds,gain_eq sub,gain_eq (Finset.inter_subset_left.trans ds)] at b
  change (∏q∈D∩H,(1+1/(q:ℚ))) < _ ∧ _ < 2*(∏q∈D∩H,(1+1/(q:ℚ)))
  rw [←ratio hu two simple rm rk]
  exact b

end UnitaryCut
#print axioms UnitaryCut.forest_window
