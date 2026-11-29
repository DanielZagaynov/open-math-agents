import FibCore

noncomputable section

namespace FibonacciDigitDeletion

open OMA.R_oeis_a077371_R1
open scoped BigOperators

abbrev K := QuadraticAlgebra ℚ 1 1

instance rootIrreducible : Fact (∀ q : ℚ, q^2 ≠ 1+1*q) := by
  constructor
  intro q h
  have square : IsSquare (5 : ℚ) := ⟨2*q-1, by nlinarith⟩
  have contra : ¬IsSquare (5 : ℕ) := (Nat.prime_iff.mp (by decide : Nat.Prime 5)).not_isSquare
  exact contra ((Rat.isSquare_natCast_iff (n := 5)).mp square)

instance : NumberField K := NumberField.of_module_finite ℚ K

/-- Qualitative unit-equation input. The tuple may have vanishing subsums. -/
def coverProperty (K : Type) [Field K] : Prop :=
  ∀ (k : ℕ) (Γ : Subgroup Kˣ), Γ.FG → ∃ S : Set K, S.Finite ∧
    ∀ x : Fin k → Kˣ, (∀ i, x i ∈ Γ) → ∑ i, (x i : K) = 1 → ∃ i, (x i : K) ∈ S

/-- Normalize a relation by its distinguished term. Invert the resulting
finite set of normalized values to recover ratios in the other direction. -/
theorem ratio_cover {F : Type} [Field F] (hc : coverProperty F)
    (k : ℕ) (Γ : Subgroup Fˣ) (fg : Γ.FG) :
    ∃ R : Finset F, ∀ (T : F) (v : Fin k → F),
      T ∈ Γ.toSubmonoid.map (Units.coeHom F) →
      (∀ i, v i ∈ Γ.toSubmonoid.map (Units.coeHom F)) →
      ∑ i, v i = T → ∃ i, ∃ z ∈ R, T = z*(v i) := by
  classical
  obtain ⟨S, hS, hhit⟩ := hc k Γ fg
  refine ⟨hS.toFinset.image (fun x => x⁻¹), ?_⟩
  rintro T v ⟨t, ht, rfl⟩ hv hs
  choose w hw he using hv
  let x : Fin k → Fˣ := fun i => w i / t
  have xmem (i) : x i ∈ Γ := Γ.div_mem (hw i) ht
  have xval (i) : (x i : F) = v i / (t : F) := by
    rw [show x i = w i / t by rfl, Units.val_div_eq_div_val]
    exact congrArg (fun y : F => y / (t : F)) (he i)
  have xsum : ∑ i, (x i : F) = 1 := by
    simp only [xval, ← Finset.sum_div, hs, Units.coeHom_apply, div_self t.ne_zero]
  obtain ⟨i, hi⟩ := hhit x xmem xsum
  refine ⟨i, ((x i : F))⁻¹, Finset.mem_image.mpr ⟨_, hS.mem_toFinset.mpr hi, rfl⟩, ?_⟩
  change (t : F) = _
  rw [xval i]
  have vi : v i ≠ 0 := by rw [← he i]; exact (w i).ne_zero
  field_simp

theorem signed_ratio_cover {F : Type} [Field F] (hc : coverProperty F)
    (k : ℕ) (Γ : Subgroup Fˣ) (fg : Γ.FG) (negOne : (-1 : F) ∈ Γ.toSubmonoid.map (Units.coeHom F)) :
    ∃ Z : Finset F, ∀ (T : F) (v : Fin k → F) (sgn : Fin k → Bool),
      T ∈ Γ.toSubmonoid.map (Units.coeHom F) →
      (∀ i, v i ∈ Γ.toSubmonoid.map (Units.coeHom F)) →
      ∑ i, (if sgn i then -(v i) else v i) = T →
      ∃ z ∈ Z, ∃ i, T = z*(v i) := by
  classical
  obtain ⟨R, hr⟩ := ratio_cover hc k Γ fg
  refine ⟨R ∪ R.image (fun z => -z), ?_⟩
  intro T v sgn hT hv eq
  have hm (i) : (if sgn i then -(v i) else v i) ∈ Γ.toSubmonoid.map (Units.coeHom F) := by
    split
    · simpa only [neg_one_mul] using (Γ.toSubmonoid.map (Units.coeHom F)).mul_mem negOne (hv i)
    · exact hv i
  obtain ⟨i,z,hz,heq⟩ := hr T _ hT hm eq
  by_cases hi : sgn i = true
  · refine ⟨-z,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩),i,?_⟩
    simpa only [hi, ite_true, mul_neg, neg_mul] using heq
  · refine ⟨z,Finset.mem_union_left _ hz,i,?_⟩
    simpa only [ite_eq_right hi] using heq

def a : K := ⟨0,1⟩
def b : K := ⟨1,-1⟩
def delta : K := a-b

theorem roots_ne : a ≠ 0 ∧ b ≠ 0 ∧ delta ≠ 0 := by
  constructor
  · intro h
    have := congrArg QuadraticAlgebra.im h
    norm_num [a] at this
  constructor
  · intro h
    have := congrArg QuadraticAlgebra.re h
    norm_num [b] at this
  · intro h
    have := congrArg QuadraticAlgebra.re h
    norm_num [delta, a, b] at this

theorem generators :
    ∃ Γ : Subgroup Kˣ, Γ.FG ∧
      let M := Γ.toSubmonoid.map (Units.coeHom K)
      a ∈ M ∧ b ∈ M ∧ delta ∈ M ∧ (-1 : K) ∈ M ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 10 → (j : K) ∈ M := by
  classical
  obtain ⟨ha,hb,hd⟩ := roots_ne
  let U : Fin 10 → Kˣ := fun i => Units.mk0 (((i : ℕ)+1 : ℕ) : K) (by exact_mod_cast Nat.succ_ne_zero (i : ℕ))
  let A := Units.mk0 a ha
  let B := Units.mk0 b hb
  let D := Units.mk0 delta hd
  let N := Units.mk0 (-1 : K) (by norm_num)
  let s : Finset Kˣ := {A,B,D,N} ∪ Finset.univ.image U
  let Γ := Subgroup.closure (s : Set Kˣ)
  refine ⟨Γ, (Subgroup.fg_iff _).mpr ⟨(s : Set Kˣ), rfl, s.finite_toSet⟩, ?_⟩
  have mem (x : Kˣ) (hx : x ∈ s) : (x : K) ∈ Γ.toSubmonoid.map (Units.coeHom K) :=
    ⟨x,Subgroup.subset_closure hx,rfl⟩
  refine ⟨mem A (by simp [s]),mem B (by simp [s]),mem D (by simp [s]),mem N (by simp [s]),?_⟩
  intro j hj hj'
  let i : Fin 10 := ⟨j-1, by omega⟩
  have eq : (i : ℕ)+1 = j := by dsimp [i]; omega
  have := mem (U i) (by simp [s])
  simpa only [U, Units.val_mk0, eq] using this

theorem decimal_hypotheses (cover : coverProperty K) : H1 ∧ H2 := by
  classical
  obtain ⟨Γ, fg, ha, hb, hdlt, hneg, hnum⟩ := generators
  let M := Γ.toSubmonoid.map (Units.coeHom K)
  have hten : (10 : K) ∈ M := hnum 10 (by decide) (by decide)
  have marked (d t : ℕ) (hd : 0 < d) (hlt : d < 10) :
      delta * (d*10^t : ℕ) ∈ M := by
    apply M.mul_mem hdlt
    push_cast
    exact M.mul_mem (hnum d hd (by omega)) (M.pow_mem hten _)
  constructor
  · obtain ⟨Z, hz⟩ := signed_ratio_cover cover 4 Γ fg hneg
    refine ⟨Z,?_⟩
    intro n m t d hd hlt rel
    let v : Fin 4 → K := ![a^n,b^n,10*a^m,10*b^m]
    let sgn : Fin 4 → Bool := ![false,true,true,false]
    let T : K := delta * (d*10^t : ℕ)
    have mem (i) : v i ∈ M := by
      fin_cases i
      · exact M.pow_mem ha _
      · exact M.pow_mem hb _
      · exact M.mul_mem hten (M.pow_mem ha _)
      · exact M.mul_mem hten (M.pow_mem hb _)
    have sum : ∑ i, (if sgn i then -(v i) else v i) = T := by
      simp only [Fin.sum_univ_succ, v, sgn, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, ite_true, ite_false,
        Bool.false_eq_true]
      change a^n - b^n - 10*(a^m-b^m) = T at rel
      linear_combination rel
    obtain ⟨z,hz',i,heq⟩ := hz T v sgn (marked d t hd hlt) mem sum
    refine ⟨z,hz',v i,?_,heq⟩
    change v i ∈ ({a^n,b^n,10*a^m,10*b^m} : Finset K)
    fin_cases i <;> simp [v]
  · obtain ⟨Z, hz⟩ := signed_ratio_cover cover 5 Γ fg hneg
    refine ⟨Z,?_⟩
    intro n m t d e hd hlt he hle rel
    let v : Fin 5 → K := ![a^n,b^n,10*a^m,10*b^m,delta*e]
    let sgn : Fin 5 → Bool := ![false,true,true,false,true]
    let T : K := delta * (d*10^t : ℕ)
    have mem (i) : v i ∈ M := by
      fin_cases i
      · exact M.pow_mem ha _
      · exact M.pow_mem hb _
      · exact M.mul_mem hten (M.pow_mem ha _)
      · exact M.mul_mem hten (M.pow_mem hb _)
      · exact M.mul_mem hdlt (hnum e he (by omega))
    have sum : ∑ i, (if sgn i then -(v i) else v i) = T := by
      simp only [Fin.sum_univ_succ, v, sgn, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, ite_true, ite_false,
        Bool.false_eq_true]
      change a^n - b^n - 10*(a^m-b^m) - delta*e = T at rel
      linear_combination rel
    obtain ⟨z,hz',i,heq⟩ := hz T v sgn (marked d t hd hlt) mem sum
    refine ⟨z,hz',v i,?_,heq⟩
    change v i ∈ ({a^n,b^n,10*a^m,10*b^m,delta*e} : Finset K)
    fin_cases i <;> simp [v]

end FibonacciDigitDeletion
