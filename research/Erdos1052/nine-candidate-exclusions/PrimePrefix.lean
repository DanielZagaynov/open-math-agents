import Mathlib

/-! Finite reciprocal estimates for the two exceptional candidates in Erdős 1052. -/

open Finset

namespace UnitaryPerfectPrimePrefix

variable {ι F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private theorem prod_mul_remaining (s : Finset ι) (w : ι → F) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∏ i ∈ s, (1 + w i)) * (1 - ∑ i ∈ s, w i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsa : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw _ (mem_insert_of_mem hi)
    have hx := hw a (mem_insert_self a s)
    have hs := Finset.sum_nonneg hsa
    have hp : 0 ≤ ∏ i ∈ s, (1+w i) := Finset.prod_nonneg fun i hi => by linarith [hsa i hi]
    have hcor := mul_nonneg (mul_nonneg hp hx) (add_nonneg hx hs)
    rw [prod_insert ha, sum_insert ha]
    nlinarith only [ih hsa, hcor]

/-- The total weight of all nonempty subfamilies, controlled by their first moment. -/
theorem nonempty_subsets_bound [DecidableEq ι] (s : Finset ι) (w : ι → F)
    (hw : ∀ i ∈ s, 0 ≤ w i) (T : F) (hT : ∑ i ∈ s, w i ≤ T) (hlt : T < 1) :
    (∑ D ∈ s.powerset.erase ∅, ∏ i ∈ D, w i) ≤ T / (1-T) := by
  classical
  let P := ∏ i ∈ s, (1+w i)
  have hp : 0 ≤ P := Finset.prod_nonneg fun i hi => by linarith [hw i hi]
  have closure : P * (1-T) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith : 1-T ≤ 1-∑ i ∈ s, w i) hp).trans
      (prod_mul_remaining s w hw)
  have hempty : (∅ : Finset ι) ∈ s.powerset := mem_powerset.mpr (empty_subset _)
  have expand := Finset.sum_erase_add s.powerset (fun D => ∏ i ∈ D, w i) hempty
  rw [← Finset.prod_one_add] at expand
  simp only [Finset.prod_empty] at expand
  change _ + 1 = P at expand
  apply (le_div_iff₀ (by linarith : 0 < 1-T)).mpr
  rw [show (∑ D ∈ s.powerset.erase ∅, ∏ i ∈ D, w i) = P-1 by linarith]
  linarith only [closure]

/-- The full multiplicative contribution of the outside primes. -/
theorem prod_bound (s : Finset ι) (w : ι → F)
    (hw : ∀ i ∈ s, 0 ≤ w i) (T : F) (hT : ∑ i ∈ s, w i ≤ T) (hlt : T < 1) :
    (∏ i ∈ s, (1+w i)) ≤ 1 / (1-T) := by
  have hp : 0 ≤ ∏ i ∈ s, (1+w i) := Finset.prod_nonneg fun i hi => by linarith [hw i hi]
  apply (le_div_iff₀ (by linarith : 0 < 1-T)).mpr
  exact (mul_le_mul_of_nonneg_left (by linarith : 1-T ≤ 1-∑ i ∈ s, w i) hp).trans
      (prod_mul_remaining s w hw)

/-- Bound the total weight along any finite part of an arithmetic progression of exponents. -/
theorem progression_bound (s : Finset ℕ) (u : F) (r d : ℕ)
    (hu : 0 ≤ u) (hd : u^d < 1) :
    (∑ i ∈ s, u^(r+d*i)) ≤ u^r/(1-u^d) := by
  classical
  let v := u^d
  have hv : 0 ≤ v := pow_nonneg hu _
  have geom (n : ℕ) : (∑ i ∈ range n, v^i) * (1-v) = 1-v^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, add_mul, ih, pow_succ]
      ring
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range s
  have hsub : (∑ i ∈ s, v^i) ≤ ∑ i ∈ range n, v^i :=
    Finset.sum_le_sum_of_subset_of_nonneg hn (fun i _ _ => pow_nonneg hv i)
  have hall : (∑ i ∈ range n, v^i) ≤ 1 / (1-v) := by
    apply (le_div_iff₀ (by dsimp [v]; linarith)).mpr
    rw [geom]
    linarith [pow_nonneg hv n]
  simp_rw [pow_add, pow_mul]
  rw [← Finset.mul_sum]
  calc
    _ ≤ u^r * (1/(1-v)) := mul_le_mul_of_nonneg_left (hsub.trans hall) (pow_nonneg hu _)
    _ = _ := by simp [v, div_eq_mul_inv]

/-- The parity of the original exponent suffices to bound a sparse family of exponents. -/
theorem parity_progression_bound (s : Finset ℕ) (u : F) (r : ℕ)
    (hu : 0 ≤ u) (hd : u^2 < 1) (h : ∀ b ∈ s, ∃ j : ℕ, b = r+2*j) :
    (∑ b ∈ s, u^b) ≤ u^r/(1-u^2) := by
  let idx := fun b : ℕ => (b-r)/2
  have repr (b : ℕ) (hb : b ∈ s) : r+2*idx b = b := by
    obtain ⟨j,hj⟩ := h b hb
    dsimp [idx]
    omega
  have unique : Set.InjOn idx (s : Set ℕ) := by
    intro i hi j hj he
    rw [← repr i hi, ← repr j hj, he]
  have hex : (∑ i ∈ s.image idx, u^(r+2*i)) = ∑ b ∈ s, u^b := by
    rw [sum_image unique]
    exact sum_congr rfl (fun b hb => by rw [repr b hb])
  rw [← hex]
  exact progression_bound (s.image idx) u r 2 hu hd

/-- An odd positive dyadic exponent contributes at most two thirds in total. -/
theorem odd_dyadic (s : Finset ℕ) (h : ∀ b ∈ s, Odd b) :
    (∑ b ∈ s, (1/2 : ℚ)^b) ≤ 2/3 := by
  have hp := parity_progression_bound s (1/2 : ℚ) 1 (by norm_num) (by norm_num)
    (fun b hb => by obtain ⟨j,hj⟩ := h b hb; exact ⟨j, by omega⟩)
  norm_num at hp ⊢
  exact hp

/-- A positive even dyadic exponent contributes at most one third in total. -/
theorem even_dyadic (s : Finset ℕ) (h : ∀ b ∈ s, 0 < b ∧ Even b) :
    (∑ b ∈ s, (1/2 : ℚ)^b) ≤ 1/3 := by
  have hp := parity_progression_bound s (1/2 : ℚ) 2 (by norm_num) (by norm_num)
    (fun b hb => by obtain ⟨hp, j, hj⟩ := h b hb; exact ⟨j-1, by omega⟩)
  norm_num at hp ⊢
  exact hp

/-- Splitting positive exceptional exponents into odd and even yields the paper's constant. -/
theorem exceptional_weight (odd even : Finset ℕ) (v : F) (hv : 0 ≤ v) (hv2 : v^2 < 1) :
    (1/3 : F) * (∑ j ∈ odd, v^(1+2*j)) + (2/3 : F) * (∑ j ∈ even, v^(2+2*j)) ≤
      (v/3 + 2*v^2/3)/(1-v^2) := by
  have ho := progression_bound odd v 1 2 hv hv2
  have he := progression_bound even v 2 2 hv hv2
  calc
    _ ≤ (1/3 : F) * (v^1/(1-v^2)) + (2/3 : F) * (v^2/(1-v^2)) :=
      add_le_add (mul_le_mul_of_nonneg_left ho (by positivity))
        (mul_le_mul_of_nonneg_left he (by positivity))
    _ = _ := by ring

/-- Sum a finite family of possible weights with bounded contributions from each factor. -/
theorem product_weight_bound {κ : Type*} (s : Finset ι) (t : Finset κ)
    (z : Finset (ι × κ)) (W : ι × κ → F) (x : ι → F) (y : κ → F)
    (hz : z ⊆ s ×ˢ t) (hW : ∀ e ∈ z, W e ≤ x e.1 * y e.2)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ j ∈ t, 0 ≤ y j) :
    (∑ e ∈ z, W e) ≤ (∑ i ∈ s, x i) * (∑ j ∈ t, y j) := by
  classical
  calc
    _ ≤ ∑ e ∈ z, x e.1*y e.2 := sum_le_sum hW
    _ ≤ ∑ e ∈ s ×ˢ t, x e.1*y e.2 := sum_le_sum_of_subset_of_nonneg hz fun e he _ =>
      mul_nonneg (hx _ (mem_product.mp he).1) (hy _ (mem_product.mp he).2)
    _ = _ := by rw [sum_product, sum_mul]; simp_rw [mul_sum]

/-- Close the sorted outside-prime prefix induction with a strict rational margin. -/
theorem bootstrap (w : ℕ → F) (m : ℕ) (A B R : F) (hB : 0 ≤ B)
    (hR : 0 < R) (hR1 : R < 1) (hmargin : A + B * (R/(1-R)) < R)
    (hstep : ∀ i < m, let T := ∑ j ∈ range i, w j
      T < R → ∑ j ∈ range (i+1), w j ≤ A + B*(T/(1-T))) :
    ∑ j ∈ range m, w j < R := by
  have partialSumBound (i : ℕ) (hi : i ≤ m) : ∑ j ∈ range i, w j < R := by
    induction i with
    | zero => simpa using hR
    | succ i ih =>
      let T := ∑ j ∈ range i, w j
      have ht : T < R := ih (by omega)
      have hur : 0 < 1-R := by linarith
      have hut : 0 < 1-T := by linarith
      have ratio : T/(1-T) ≤ R/(1-R) := by
        apply (div_le_div_iff₀ hut hur).mpr
        nlinarith only [ht]
      exact ((hstep i (by omega) ht).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ratio hB))).trans_lt hmargin
  exact partialSumBound m le_rfl

end UnitaryPerfectPrimePrefix
