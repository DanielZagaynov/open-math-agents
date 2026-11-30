import RankinSmooth
import ExceptionalSlice

open Finset UnitaryPerfectPrimePrefix UnitaryPerfectRankin

namespace UnitaryPerfectPredecessors

private theorem all_pairs (s : Finset (ℕ × ℕ)) (v : ℚ) (hv : 0 ≤ v) (hv1 : v < 1)
    (hp : ∀ x∈s, 0<x.1 ∧ (x.1+x.2)%2=1) :
    (∑ x∈s, (1/2:ℚ)^x.1 * v^x.2) ≤ (2/3)/(1-v) := by
  let A := s.filter (fun x => x.2=0)
  let B := s.filter (fun x => ¬ x.2=0)
  have zi {x : ℕ×ℕ} (hx : x∈A) : x.2=0 := (Finset.mem_filter.mp hx).2
  have inj : Set.InjOn Prod.fst (A : Set (ℕ×ℕ)) := by
    intro i hi j hj h
    exact Prod.ext h (by rw [zi hi,zi hj])
  have zeroPart : (∑ x∈A, (1/2:ℚ)^x.1 * v^x.2) ≤ 2/3 := by
    calc
      _ = ∑ x∈A, (1/2:ℚ)^x.1 := Finset.sum_congr rfl fun x hx => by simp [zi hx]
      _ = ∑ j∈A.image Prod.fst, (1/2:ℚ)^j := (Finset.sum_image inj).symm
      _ ≤ _ := odd_dyadic _ (by
        intro j hj
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
        have hh := (hp x (Finset.mem_filter.mp hx).1).2
        rw [zi hx, Nat.add_zero] at hh
        exact ⟨x.1/2,by omega⟩)
  have plus : 0<1+v := by linarith
  have hd : 0<1-v^2 := by nlinarith [mul_pos (sub_pos.mpr hv1) plus]
  have posPart := UnitaryPerfectExceptionalSlice.positive_exponent_pairs B v hv (by linarith : v^2<1)
    (fun x hx => by
      obtain ⟨hs,he⟩ := Finset.mem_filter.mp hx
      exact ⟨(hp _ hs).1,by omega,(hp _ hs).2⟩)
  rw [←Finset.sum_filter_add_sum_filter_not s (fun x => x.2=0)]
  calc
    _ ≤ (2/3:ℚ)+(v/3+2*v^2/3)/(1-v^2) := add_le_add zeroPart posPart
    _ = ((2/3)+v/3)/(1-v^2) := by field_simp; ring
    _ ≤ ((2/3)*(1+v))/(1-v^2) := by
      apply div_le_div_of_nonneg_right _ hd.le
      linarith
    _ = (2/3)/(1-v) := by
      rw [show 1-v^2=(1-v)*(1+v) by ring]
      field_simp

abbrev Code := (ℕ × ℕ) × (ℕ × ℕ × Finset ℕ × Finset ℕ)

private def weight (v : ℚ) (x : Code) : ℚ :=
  ((1/2:ℚ)^x.1.1 * v^x.1.2) *
    ((1/3967:ℚ)^x.2.1 * ((1/22531:ℚ)^x.2.2.1 *
      ((∏ i∈x.2.2.2.1, 1/(i:ℚ))*(∏ j∈x.2.2.2.2, 1/(j:ℚ)))))

private theorem box_bound (X : Finset Code) (S P : Finset ℕ) (v T : ℚ)
    (hv : 0≤v) (hv1 : v<1) (hP : (∑ p∈P, 1/(p:ℚ)) ≤ T) (hT : T<1)
    (hX : ∀ x∈X, 0<x.1.1 ∧ (x.1.1+x.1.2)%2=1 ∧ x.2.2.2.1 ⊆ S ∧
      x.2.2.2.2 ⊆ P ∧ x.2.2.2.2 ≠ ∅) :
    (∑ x∈X, weight v x) ≤
      (2/3)/(1-v)*((1/(1-1/(3967:ℚ)))*((1/(1-1/(22531:ℚ)))*
      ∏ p∈S, (1+1/(p:ℚ))))*(T/(1-T)) := by
  classical
  let A := X.image (·.1)
  let U := X.image (·.2.1)
  let W := X.image (·.2.2.1)
  let box := A ×ˢ (U ×ˢ (W ×ˢ (S.powerset ×ˢ P.powerset.erase ∅)))
  have subset : X ⊆ box := by
    intro x hx
    obtain ⟨_,_,hs,hd,hn⟩ := hX x hx
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx,Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hx,Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx,
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hs,Finset.mem_erase.mpr
      ⟨hn,Finset.mem_powerset.mpr hd⟩⟩⟩⟩⟩
  have first := all_pairs A v hv hv1 (fun x hx => by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(hX _ hu).1,(hX _ hu).2.1⟩)
  have u := progression_bound U (1/3967:ℚ) 0 1 (by norm_num) (by norm_num)
  have w := progression_bound W (1/22531:ℚ) 0 1 (by norm_num) (by norm_num)
  simp only [zero_add,one_mul,pow_one,pow_zero] at u w
  have tail := nonempty_subsets_bound P (fun p : ℕ => 1/(p:ℚ)) (fun _ _ => by positivity) T hP hT
  calc
    _ ≤ ∑ x∈box, weight v x :=
      Finset.sum_le_sum_of_subset_of_nonneg subset (fun x _ _ => by unfold weight; positivity)
    _ = (∑ i∈A,(1/2:ℚ)^i.1*v^i.2)*((∑ i∈U,(1/3967:ℚ)^i)*
        ((∑ i∈W,(1/22531:ℚ)^i)*((∏ p∈S, (1+1/(p:ℚ)))*
          (∑ J∈P.powerset.erase ∅, ∏ j∈J, 1/(j:ℚ))))) := by
      simp only [box,Finset.sum_product,weight,←Finset.mul_sum,←Finset.sum_mul,
        Finset.prod_one_add]
    _ ≤ ((2/3)/(1-v))*((1/(1-1/(3967:ℚ)))*((1/(1-1/(22531:ℚ)))*
        ((∏ p∈S, (1+1/(p:ℚ)))*(T/(1-T))))) := by gcongr
    _ = _ := by ring

def predValue (z : ℕ) (x : Code) : ℕ :=
  2^x.1.1 * 3967^x.2.1 * 22531^x.2.2.1 * z^x.1.2 *
    (∏ p∈x.2.2.2.1, p) * ∏ p∈x.2.2.2.2, p

private theorem parity {x : Code} {q z : ℕ} (h : q+1=predValue z x)
    (hq : q%3=1) (hz : z%3=2) (hI : ∀ p∈x.2.2.2.1, p%3=1)
    (hJ : ∀ p∈x.2.2.2.2, p%3=1) : (x.1.1+x.1.2)%2=1 := by
  have h1 := (show (3967:ℕ) ≡ 1 [MOD 3] by decide).pow x.2.1
  have h2 := (show (22531:ℕ) ≡ 1 [MOD 3] by decide).pow x.2.2.1
  have h3 := (show z ≡ 2 [MOD 3] from hz).pow x.1.2
  have hh := (((((Nat.ModEq.refl (2^x.1.1)).mul h1).mul h2).mul h3).mul
    (one_mod_three_prod hI)).mul (one_mod_three_prod hJ)
  simp only [one_pow,mul_one,←pow_add] at hh
  change predValue z x % 3=2^(x.1.1+x.1.2)%3 at hh
  rw [←h,two_mod_three] at hh
  split_ifs at hh <;> omega

/-- If every encoded successor has a nonempty squarefree product of earlier
outside primes from P, sum its reciprocal over all the possible earlier subsets.
The available squarefree factors and two unrestricted odd exponents contribute
the usual ordinary Euler product. The positive binary exponent supplies 2/3. -/
theorem predecessor_contribution (Q S P : Finset ℕ) (z : ℕ) (T : ℚ)
    (a u w e : ℕ → ℕ) (I J : ℕ → Finset ℕ)
    (hz : 2≤z) (hz3 : z%3=2) (hS : ∀ p∈S, p%3=1) (hPrev : ∀ p∈P, p%3=1)
    (hP : (∑ p∈P, 1/(p:ℚ)) ≤ T) (hT : T<1)
    (hQ : ∀ q∈Q, q%3=1 ∧ 0<a q ∧ I q ⊆ S ∧ J q ⊆ P ∧ J q ≠ ∅ ∧
      q+1 = 2^(a q)*3967^(u q)*22531^(w q)*z^(e q)*(∏ i∈I q, i)*∏ j∈J q, j) :
    (∑ q∈Q, 1/((q+1:ℕ):ℚ)) ≤
      (2/3)/(1-1/(z:ℚ))*((1/(1-1/(3967:ℚ)))*((1/(1-1/(22531:ℚ)))*
      ∏ p∈S, (1+1/(p:ℚ))))*(T/(1-T)) := by
  classical
  let pick (q : ℕ) : Code := ((a q,e q),u q,w q,I q,J q)
  let v := 1/(z:ℚ)
  have h1 : v<1 := by
    have zl : (2:ℚ)≤z := by exact_mod_cast hz
    apply (div_lt_iff₀ (by linarith : 0<(z:ℚ))).mpr
    linarith
  have repr (q : ℕ) (hq : q∈Q) : q+1=predValue z (pick q) := (hQ q hq).2.2.2.2.2
  have inj : Set.InjOn pick (Q : Set ℕ) := by
    intro q hq r hr h
    have eq := repr q hq
    rw [h,←repr r hr] at eq
    omega
  have hx (x : Code) (hx : x∈Q.image pick) :
      0<x.1.1 ∧ (x.1.1+x.1.2)%2=1 ∧ x.2.2.2.1 ⊆ S ∧ x.2.2.2.2 ⊆ P ∧ x.2.2.2.2 ≠ ∅ := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hq3,ha,hs,hp,hj,_⟩ := hQ q hq
    refine ⟨ha,parity (repr q hq) hq3 hz3 ?_ ?_,hs,hp,hj⟩
    · exact fun p h => hS p (hs h)
    · exact fun p h => hPrev p (hp h)
  have eq (q : ℕ) (hq : q∈Q) : 1/((q+1:ℕ):ℚ)=weight v (pick q) := by
    rw [repr q hq]
    simp only [predValue,weight,v,Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,Nat.cast_ofNat,
      one_div,mul_inv_rev,←inv_pow,←Finset.prod_inv_distrib]
    ring
  rw [Finset.sum_congr rfl eq,←Finset.sum_image inj]
  exact box_bound _ S P v T (by dsimp [v]; positivity) h1 hP hT hx

end UnitaryPerfectPredecessors

#print axioms UnitaryPerfectPredecessors.predecessor_contribution
