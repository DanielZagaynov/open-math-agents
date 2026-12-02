import ExteriorReach
import Seven

/-! Every four-core solution at binary exponent at least 24 has an exterior
prime congruent to one modulo twelve with odd exponent. -/
namespace Erdos1052Exterior
open Erdos1052Seven

theorem four_core_split {n : ℕ} (hn : 0<n)
    (bal : ∏p∈n.primeFactors,(1+p^n.factorization p)=2*n)
    (hc : core⊆simples n) (h24 : 24≤n.factorization 2) :
    ∃p∈exterior n,p%12=1 ∧ Odd (n.factorization p) := by
  classical
  have from_inert (p : ℕ) (pm : p∈exterior n) (pi : p%4=3) :
      ∃z∈exterior n,z%12=1 ∧ Odd (n.factorization z) := by
    obtain ⟨z,zm,cong,odd,_⟩ := inert_reachable hn bal hc pm pi
    exact ⟨z,zm,cong,odd⟩
  by_cases more : (simples n \ core).Nonempty
  · obtain ⟨p,pm⟩ := more
    obtain ⟨ps,pc⟩ := Finset.mem_sdiff.mp pm
    obtain ⟨po,ep⟩ := Finset.mem_filter.mp ps
    have ext : p∈exterior n := Finset.mem_sdiff.mpr ⟨po,pc⟩
    by_cases pi : p%4=3
    · exact from_inert p ext pi
    have odd : Odd (n.factorization p) := by rw [ep]; decide
    have pn := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase po)
    have pp := pn.odd_of_ne_two (Finset.mem_erase.mp po).1
    rw [Nat.odd_iff] at pp
    have t := exterior_mod_three hn bal hc ext odd
    exact ⟨p,ext,by omega,odd⟩
  · have empty := Finset.not_nonempty_iff_eq_empty.mp more
    have low : (∏p∈simples n\core,(1+(p:ℚ)⁻¹))≤1+1/2000000 := by rw [empty]; norm_num
    obtain ⟨r,hr,listed,er,five⟩ := Erdos1052SaturationRefined.low_gain_suppliers hn bal hc h24 low
    have mandatory := Erdos1052SmallCore.mandatory_small hn bal hc h24 low hr er (by simpa [er] using five)
    have bound : 17≤r := by rcases supplier_data listed with rfl|⟨g,_⟩ <;> omega
    have e11 : n.factorization 11=2 := mandatory 11 (Or.inl rfl) (by simpa [Erdos1052SmallCore.threshold] using bound)
    have m11 := mem_repeat_of_exp (by decide : Nat.Prime 11) (by decide) e11.ge
    exact from_inert 11 (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp m11).1,by decide⟩) (by decide)

/-- The normalized Euler product outside the four simple factors,
including the binary factor, equals 65/64. -/
theorem outside_gain {n : ℕ} (hn : 0<n)
    (bal : ∏p∈n.primeFactors,(1+p^n.factorization p)=2*n)
    (hc : core⊆simples n) :
    (∏p∈n.primeFactors\core, (1+((p:ℚ)^n.factorization p)⁻¹))=65/64 := by
  let f := fun p : ℕ => 1+((p:ℚ)^n.factorization p)⁻¹
  have power : (∏p∈n.primeFactors,p^n.factorization p)=n :=
    (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have norm : ∏p∈n.primeFactors,f p=2 := by
    have all : (∏p∈n.primeFactors,(1+(p:ℚ)^n.factorization p))=2*(n:ℚ) := by exact_mod_cast bal
    have base : (∏p∈n.primeFactors,(p:ℚ)^n.factorization p)=(n:ℚ) := by exact_mod_cast power
    have mul : (∏p∈n.primeFactors,f p)*(n:ℚ)=2*(n:ℚ) := by
      conv_lhs => rhs; rw [←base]
      rw [←Finset.prod_mul_distrib,←all]
      refine Finset.prod_congr rfl (fun p pm => ?_)
      have pp := (Nat.prime_of_mem_primeFactors pm).pos
      dsimp [f]
      field_simp
      all_goals ring
    exact (mul_right_cancel₀ (by exact_mod_cast hn.ne') mul)
  have sub : core⊆n.primeFactors := fun p hp => Finset.mem_of_mem_erase (Finset.mem_filter.mp (hc hp)).1
  have simple (p : ℕ) (hp : p∈core) : n.factorization p=1 := (Finset.mem_filter.mp (hc hp)).2
  have coreProd : (∏p∈core,f p)=128/65 := by
    norm_num [core,f,Finset.prod_insert,simple 3 (by decide),simple 5 (by decide),simple 7 (by decide),simple 13 (by decide)]
  rw [←Finset.prod_sdiff (f:=f) sub,coreProd] at norm
  change (∏p∈n.primeFactors\core,f p)=65/64
  linarith

#print axioms four_core_split
#print axioms outside_gain
end Erdos1052Exterior
