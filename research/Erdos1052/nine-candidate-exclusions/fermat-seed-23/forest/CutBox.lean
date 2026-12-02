import UnitaryCut

/-! Euler product bounds for the part of a unitary-perfect number captured
by a rooted cut. A chosen finite family of known components determines an
upper and lower interval by its intersection with the cut.
Daniel Zagaynov with OpenAI Codex. -/
namespace UnitaryCut
def gain (n q : ℕ) : ℚ := 1+1/(q:ℚ)^n.factorization q

theorem full_gain {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) :
    ∏q∈n.primeFactors,gain n q = 2 := by
  classical
  have hp := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hu
  have den := Nat.prod_primeFactors_pow_factorization hu.2.ne'
  have hp' := congrArg (fun m : ℕ => (m:ℚ)) hp
  have den' := congrArg (fun m : ℕ => (m:ℚ)) den
  push_cast at hp' den'
  have cmp (q : ℕ) (qm : q∈n.primeFactors) :
      gain n q=(1+(q:ℚ)^n.factorization q)/(q:ℚ)^n.factorization q := by
    have nz : (q:ℚ)≠0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors qm).ne_zero
    dsimp [gain]
    field_simp [nz]; ring
  rw [Finset.prod_congr rfl cmp,Finset.prod_div_distrib,←den',hp']
  have nz : (n:ℚ)≠0 := by exact_mod_cast hu.2.ne'
  field_simp

theorem gain_mono {n : ℕ} {A B : Finset ℕ} (sub : A⊆B) :
    (∏q∈A,gain n q) ≤ ∏q∈B,gain n q :=
  Finset.prod_le_prod_of_subset_of_one_le sub (fun _ _ => by dsimp [gain]; positivity)
    (fun _ _ _ => by dsimp [gain]; exact le_add_of_nonneg_right (by positivity))

theorem gain_box {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    {V H : Finset ℕ} (vu : V⊆n.primeFactors) (hs : H⊆n.primeFactors) :
    let a := ∏q∈V,gain n q
    let i := ∏q∈V∩H,gain n q
    i ≤ a ∧ a * (∏q∈H,gain n q) ≤ 2*i := by
  classical
  refine ⟨gain_mono Finset.inter_subset_left,?_⟩
  rw [←Finset.prod_union_inter,←full_gain hu]
  exact mul_le_mul_of_nonneg_right (gain_mono (Finset.union_subset vu hs))
    (Finset.prod_nonneg fun _ _ => by dsimp [gain]; positivity)

end UnitaryCut
#print axioms UnitaryCut.full_gain
#print axioms UnitaryCut.gain_box
