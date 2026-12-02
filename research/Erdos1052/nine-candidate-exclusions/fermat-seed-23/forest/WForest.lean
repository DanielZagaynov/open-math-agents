import CutAccounting
import WCutNumerics

/-! Contributions to the third repeated odd prime from components outside its
own descendants in the six-candidate branch of Erdős 1052. -/
namespace WForest
open UnitaryCut Seed23CutGroups

def roots (z w : ℕ) : Finset ℕ := {2,3967,z,w}

noncomputable def outside (n z w : ℕ) : ℕ :=
  ∑p∈n.primeFactors \ insert w (forest n w (roots z w)),(shift n p).factorization w

private theorem accounting {n z w : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (wm : w∈n.primeFactors) (w2 : w≠2) :
    outside n z w + incoming n w (roots z w) w = n.factorization w := by
  classical
  have ds : forest n w (roots z w) ⊆ n.primeFactors := fun q h =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
  rw [outside,incoming,Finset.sum_sdiff (Finset.insert_subset wm ds)]
  have e := congrArg (fun a : ℕ => a.factorization w) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hu)
  change (∏p∈n.primeFactors,shift n p).factorization w=(2*n).factorization w at e
  have not_two : ¬w∣2 := fun h => w2 ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors wm) Nat.prime_two).mp h)
  rw [Nat.factorization_prod_apply (fun q _ => by dsimp [shift]; omega),
    Nat.factorization_mul (by decide : 2≠0) hu.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd not_two,zero_add] at e
  exact e

/-- An arbitrary exceptional seed satisfies the disjunction; the specified
Fermat seed additionally obeys the stronger unconditional first bound. -/
theorem outside_bounds {n z w : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (ws : w∈({15391,15619,16651,17029,17839,18121}:Finset ℕ)) (wz : w<z)
    (wm : w∈n.primeFactors) (tm : 2∈n.primeFactors) (fm : 3967∈n.primeFactors)
    (odd : Odd (n.factorization 3967))
    (simple : ∀q∈ordinary n (roots z w),n.factorization q=1)
    (known : H⊆ordinary n (roots z w)) :
    let j := outside n z w
    2≤j ∧ (WCutNumerics.threshold w false≤j ∨ z<w^j) ∧
      (z=167772161 → WCutNumerics.threshold w true≤j) := by
  classical
  let K := roots z w
  let j := outside n z w
  let B := incoming n w K 2
  let C := incoming n w K 3967
  let D := incoming n w K z
  let F := incoming n w K w
  have ws' := ws
  simp only [Finset.mem_insert,Finset.mem_singleton] at ws'
  have wl : 3967<w := by rcases ws' with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have w2 : w≠2 := by omega
  have e : j+F=n.factorization w := accounting hu wm w2
  let x := w^j
  let v := (3967^C*z^D)*2^B
  have xp : 0<x := Nat.pow_pos (show 0<w by omega)
  have wp : 0<(w:ℚ) := by exact_mod_cast (by omega : 0<w)
  have rep : (v:ℚ)/x = (∏k∈K,(k:ℚ)^incoming n w K k)/(w:ℚ)^n.factorization w := by
    have h2 : (2:ℕ)≠3967 := by decide
    have h2z : 2≠z := by omega
    have h2w : 2≠w := by omega
    have h3z : 3967≠z := by omega
    have h3w : 3967≠w := by omega
    have hzw : z≠w := by omega
    rw [←e,pow_add]
    simp only [K,roots,Finset.prod_insert,Finset.mem_insert,Finset.mem_singleton,h2,h2z,h2w,h3z,h3w,hzw,
      or_false,not_false_eq_true,Finset.prod_singleton, v,x,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    change _=(2^B* (3967^C*((z:ℚ)^D*(w:ℚ)^F)))/((w:ℚ)^j*(w:ℚ)^F)
    field_simp [wp.ne']
  have info := Seed23CutAccounting.forest_admissible hu (K:=K)
    (by simp [K,roots]) (by simp [K,roots]) tm fm wm (by simp [K,roots]) w2 (by omega) odd simple known xp rep
  obtain ⟨low,high,valid⟩ := info
  change x<v at low
  change v<2*x at high
  change ∃T∈Seed23CutNumerics.boxes,Seed23CutNumerics.allowed x v B C T=true at valid
  have bp : 0<B := by
    obtain ⟨T,mem,adm⟩ := valid
    have tab : ∀T∈Seed23CutNumerics.boxes, 0<T.minTwo := by decide +kernel
    have m := tab T mem
    have a := of_decide_eq_true adm
    exact m.trans_le a.1
  have split : WCutNumerics.threshold w false≤j ∨ z<x := by
    by_cases dz : D=0
    · left
      have ve : v=(3967^C*167772161^0)*2^B := by simp [v,dz]
      rw [ve] at low high valid
      exact WCutNumerics.bound false (fun _ => rfl) ws bp low high valid
    · right
      have zp : 0<z := by omega
      have zle : z≤z^D := by simpa using Nat.pow_le_pow_right zp (show 1≤D by omega)
      have cpos : 0<3967^C := by positivity
      have dcap := Nat.le_mul_of_pos_left (z^D) cpos
      have bcap := Nat.pow_le_pow_right (by decide : 0<2) bp
      have cmp := Nat.mul_le_mul (zle.trans dcap) bcap
      change (3967^C*z^D)*2^B<2*x at high
      omega
  have seed (eq : z=167772161) : WCutNumerics.threshold w true≤j := by
    have ve : v=(3967^C*167772161^D)*2^B := by rw [←eq]
    rw [ve] at low high valid
    exact WCutNumerics.bound true (by simp) ws bp low high valid
  have floor : 2≤j := by
    rcases split with bound|bound
    · rcases ws' with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [WCutNumerics.threshold] at bound <;> omega
    · by_contra! bad
      have dis : j=0 ∨ j=1 := by omega
      rcases dis with h|h <;> simp [x,h] at bound <;> omega
  exact ⟨floor,split,seed⟩

end WForest
#print axioms WForest.outside_bounds
