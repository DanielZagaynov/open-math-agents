import JointMask

/-! The two actual root masks satisfy the integral tests used in the
six-candidate paired-forest enumeration. -/
namespace Seed23JointMask
open Seed23CutGroups Seed23CutNumerics UnitaryCut

theorem exact_box {n r x v : ℕ} {K : Finset ℕ}
    (hu : Erdos1052.IsUnitaryPerfect n) (two : 2∈K) (binary : 2∈n.primeFactors)
    (root : r∈n.primeFactors) (rk : r∈K) (r2 : r≠2)
    (simple : ∀q∈ordinary n K,n.factorization q=1) (hs : H⊆ordinary n K)
    (m : Flag) (mask : forest n r K ∩ H=m.primes) (pos : 0<x)
    (rep : (v:ℚ)/x=forestRatio n r K) :
    0 < incoming n r K 2 ∧ x<v ∧ v<2*x ∧
    allowed x v (incoming n r K 2) (incoming n r K 3967) m.tab=true := by
  classical
  have setbud (k : ℕ) : (shift n r).factorization k+∑q∈m.primes,(1+q).factorization k
       ≤ incoming n r K k := by
    let D := forest n r K
    have ds : D⊆ordinary n K := fun _ h => (Finset.mem_filter.mp h).1
    have rd : r∉D := fun h => (Finset.mem_sdiff.mp (ds h)).2 rk
    change _≤∑q∈insert r D,(shift n q).factorization k
    rw [Finset.sum_insert rd,←mask]
    apply Nat.add_le_add_left
    have same : (∑q∈D∩H,(1+q).factorization k)=∑q∈D∩H,(shift n q).factorization k :=
      Finset.sum_congr rfl fun q qm => by rw [shift,simple q (ds (Finset.mem_inter.mp qm).1),pow_one]
    rw [←show D = forest n r K from rfl,same]
    exact Finset.sum_le_sum_of_subset Finset.inter_subset_left
  have evenShift : 2∣shift n r := by
    have rp : Odd (r^n.factorization r) := ((Nat.prime_of_mem_primeFactors root).odd_of_ne_two r2).pow
    obtain ⟨k,hk⟩ := rp
    exact ⟨k+1,by rw [shift,hk]; ring⟩
  have roottwo := Nat.prime_two.factorization_pos_of_dvd (show shift n r≠0 by dsimp [shift]; omega) evenShift
  obtain ⟨dy,fix⟩ := budgets m
  have dy' := setbud 2
  have fi' := setbud 3967
  have dm : m.tab.minTwo ≤ incoming n r K 2 := by omega
  have fm : m.tab.min3967 ≤ incoming n r K 3967 := by omega
  obtain ⟨lo,hi⟩ := forest_window hu two binary root rk r2 simple hs
  change g (forest n r K∩H) < forestRatio n r K at lo
  change forestRatio n r K*g H < 2*g (forest n r K∩H) at hi
  rw [mask,←rep] at lo hi
  obtain ⟨ld,ud,low,up⟩ := weights m
  have xx : 0<(x:ℚ) := by exact_mod_cast pos
  have gp : 0<g H := Finset.prod_pos fun p _ => by positivity
  have ge (p : ℕ) : 1≤1+1/(p:ℚ) := le_add_of_nonneg_right (by positivity)
  have i1 : 1≤g m.primes := by
    simpa only [Finset.prod_empty,g] using (Finset.prod_le_prod_of_subset_of_one_le
      (Finset.empty_subset m.primes) (f:=fun p : ℕ => 1+1/(p:ℚ)) (fun _ _ => by positivity) (fun p _ _ => ge p))
  have sub : ∀u : Flag, u.primes⊆H := by decide +kernel
  have ig : g m.primes≤g H := Finset.prod_le_prod_of_subset_of_one_le (sub m)
    (fun _ _ => by positivity) (fun p _ _ => ge p)
  have vl := (lt_div_iff₀ xx).mp (i1.trans_lt lo)
  have hi' := (lt_div_iff₀ gp).mpr hi
  have vu := (div_lt_iff₀ xx).mp (hi'.trans_le ((div_le_iff₀ gp).mpr
    (mul_le_mul_of_nonneg_left ig (by norm_num : 0≤(2:ℚ)))))
  refine ⟨by omega,by exact_mod_cast (by simpa only [one_mul] using vl : (x:ℚ)<v),
    by exact_mod_cast vu,?_⟩
  apply decide_eq_true
  refine ⟨dm,fm,?_,?_⟩
  · rw [←low] at lo
    have l := (div_lt_div_iff₀ (by exact_mod_cast ld) xx).mp lo
    exact_mod_cast (by simpa only [mul_comm] using l :
      (x:ℚ)*(m.tab.lowerNum:ℚ)<(v:ℚ)*(m.tab.lowerDen:ℚ))
  · rw [←up] at hi'
    have u := (div_lt_div_iff₀ xx (by exact_mod_cast ud)).mp hi'
    exact_mod_cast (by simpa only [mul_comm] using u :
      (v:ℚ)*(m.tab.upperDen:ℚ)<(x:ℚ)*(m.tab.upperNum:ℚ))

theorem paired_integral {n r s x y v u : ℕ} {K : Finset ℕ}
    (hu : Erdos1052.IsUnitaryPerfect n) (two : 2∈K) (binary : 2∈n.primeFactors)
    (rm : r∈n.primeFactors) (sm : s∈n.primeFactors) (rk : r∈K) (sk : s∈K)
    (distinct : r≠s) (r2 : r≠2) (s2 : s≠2)
    (simple : ∀q∈ordinary n K,n.factorization q=1) (hs : H⊆ordinary n K)
    (m h : Flag) (mr : forest n r K∩H=m.primes) (ms : forest n s K∩H=h.primes)
    (xp : 0<x) (yp : 0<y) (rr : (v:ℚ)/x=forestRatio n r K)
    (ss : (u:ℚ)/y=forestRatio n s K) :
    (m.idx &&& h.idx)=0 ∧ v*u*17447050509549568*m.tab.lowerDen*h.tab.lowerDen <
        x*y*17448605820327127*m.tab.lowerNum*h.tab.lowerNum := by
  obtain ⟨d,main⟩ := paired_window hu two binary rm sm rk sk distinct r2 s2 simple hs
  change forestRatio n r K * forestRatio n s K * g H < 2*g (forest n r K∩H)*g (forest n s K∩H) at main
  rw [mr,ms] at d main
  refine ⟨bits_apart m h d,?_⟩
  obtain ⟨ld,_,lm,_⟩ := weights m
  obtain ⟨hd,_,lh,_⟩ := weights h
  have X : 0<(x:ℚ) := by exact_mod_cast xp
  have Y : 0<(y:ℚ) := by exact_mod_cast yp
  have M : 0<(m.tab.lowerDen:ℚ) := by exact_mod_cast ld
  have T : 0<(h.tab.lowerDen:ℚ) := by exact_mod_cast hd
  have GH : g H=2*17447050509549568/17448605820327127 := by linarith only [totals]
  rw [←rr,←ss,GH,←lm,←lh] at main
  field_simp at main
  exact_mod_cast (by linarith only [main] :
    (v:ℚ)*u*17447050509549568*m.tab.lowerDen*h.tab.lowerDen <
    (x:ℚ)*y*17448605820327127*m.tab.lowerNum*h.tab.lowerNum)

end Seed23JointMask
#print axioms Seed23JointMask.exact_box
#print axioms Seed23JointMask.paired_integral
