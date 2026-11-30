import PrimePrefix

open Finset UnitaryPerfectPrimePrefix

namespace UnitaryPerfectExceptionalSlice

private theorem rectangle (s : Finset (ℕ × ℕ)) (v : ℚ) (hv : 0 ≤ v) :
    (∑ x ∈ s, (1/2 : ℚ)^x.1 * v^x.2) ≤
      (∑ a ∈ s.image Prod.fst, (1/2 : ℚ)^a) * (∑ e ∈ s.image Prod.snd, v^e) := by
  apply product_weight_bound
  · intro x hx
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx,Finset.mem_image_of_mem _ hx⟩
  · intro x _; exact le_rfl
  · intros; positivity
  · intros; positivity

/-- Joint weight of the possible dyadic and exceptional exponents. The
two positive exponents have opposite parity since the successor is 2 mod 3. -/
theorem positive_exponent_pairs (s : Finset (ℕ × ℕ)) (v : ℚ) (hv : 0 ≤ v) (hv2 : v^2 < 1)
    (hp : ∀ x ∈ s, 0 < x.1 ∧ 0 < x.2 ∧ (x.1+x.2)%2=1) :
    (∑ x ∈ s, (1/2 : ℚ)^x.1 * v^x.2) ≤ (v/3 + 2*v^2/3)/(1-v^2) := by
  let A := s.filter (fun x => x.2%2=1)
  let B := s.filter (fun x => ¬ x.2%2=1)
  have inA {x : ℕ × ℕ} (hx : x ∈ A) : 0 < x.1 ∧ Even x.1 ∧ x.2%2=1 := by
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp hx
    obtain ⟨ha,_,ht⟩ := hp _ hs
    exact ⟨ha,⟨x.1/2,by omega⟩,he⟩
  have inB {x : ℕ × ℕ} (hx : x ∈ B) : Odd x.1 ∧ 0 < x.2 ∧ x.2%2=0 := by
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,hz,ht⟩ := hp _ hs
    exact ⟨⟨x.1/2,by omega⟩,hz,by omega⟩
  have da := even_dyadic (A.image Prod.fst) (by
    intro a ha; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨(inA hx).1,(inA hx).2.1⟩)
  have db := odd_dyadic (B.image Prod.fst) (by
    intro a ha; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact (inB hx).1)
  have ea := parity_progression_bound (A.image Prod.snd) v 1 hv hv2 (by
    intro e he; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    have := (inA hx).2.2; exact ⟨x.2/2,by omega⟩)
  have eb := parity_progression_bound (B.image Prod.snd) v 2 hv hv2 (by
    intro e he; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨_,hz,he⟩ := inB hx
    exact ⟨x.2/2-1,by omega⟩)
  rw [← Finset.sum_filter_add_sum_filter_not s (fun x => x.2%2=1)]
  calc
    _ ≤ (1/3 : ℚ)*(v^1/(1-v^2)) + (2/3 : ℚ)*(v^2/(1-v^2)) := add_le_add
      ((rectangle A v hv).trans (mul_le_mul da ea (by positivity) (by norm_num)))
      ((rectangle B v hv).trans (mul_le_mul db eb (by positivity) (by norm_num)))
    _ = _ := by ring

private theorem two_pow_mod (k : ℕ) :
    2^k % 3 = if k%2=0 then 1 else 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    split_ifs <;> omega

/-- Summing reciprocals of actual successors with a fixed odd cofactor m.
Different primes give different exponent pairs, and the two mod-3 residues
force opposite parity, so the bound for pairs applies without multiplicity. -/
theorem exceptional_successors (Q : Finset ℕ) (m z : ℕ) (a e : ℕ → ℕ)
    (hz : 2 ≤ z) (hm : m%3=1) (hz3 : z%3=2)
    (hQ : ∀ q ∈ Q, q%3=1 ∧ 0<a q ∧ 0<e q ∧ q+1=2^(a q)*z^(e q)*m) :
    (∑ q ∈ Q, 1/((q+1 : ℕ) : ℚ)) ≤
      (1/(m : ℚ)) * (((1/(z : ℚ))/3 + 2*(1/(z : ℚ))^2/3)/(1-(1/(z : ℚ))^2)) := by
  let pair := fun q => (a q,e q)
  let s := Q.image pair
  let v : ℚ := 1/(z : ℚ)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hv2 : v^2 < 1 := by
    have hz' : (2 : ℚ) ≤ z := by exact_mod_cast hz
    have lt : v < 1 := by dsimp [v]; apply (div_lt_iff₀ (by linarith : (0 : ℚ) < z)).mpr; linarith
    nlinarith [mul_pos (sub_pos.mpr lt) (by linarith : (0:ℚ)<1+v)]
  have inject : Set.InjOn pair (↑Q : Set ℕ) := by
    intro q hq r hr h
    have ha := congrArg Prod.fst h
    have he := congrArg Prod.snd h
    change a q = a r at ha
    change e q = e r at he
    have fq := (hQ q hq).2.2.2
    rw [ha,he,← (hQ r hr).2.2.2] at fq
    omega
  have pairs (x : ℕ × ℕ) (hx : x∈s) : 0<x.1 ∧ 0<x.2 ∧ (x.1+x.2)%2=1 := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨qr,aq,eq,fq⟩ := hQ q hq
    refine ⟨aq,eq,?_⟩
    change (a q+e q)%2=1
    have zm : z ≡ 2 [MOD 3] := hz3
    have mm : m ≡ 1 [MOD 3] := hm
    have modprod := ((Nat.ModEq.refl (2^a q)).mul (zm.pow (e q))).mul mm
    rw [←fq,mul_one,←pow_add] at modprod
    change (q+1)%3=2^(a q+e q)%3 at modprod
    rw [two_pow_mod] at modprod
    split_ifs at modprod <;> omega
  have weight (q : ℕ) (hq : q∈Q) : 1/((q+1 : ℕ) : ℚ) =
      (1/(m : ℚ))*((1/2 : ℚ)^(a q) * v^(e q)) := by
    rw [(hQ q hq).2.2.2]
    simp [v,div_eq_mul_inv,mul_comm,mul_left_comm]
  rw [Finset.sum_congr rfl weight,←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have bound := positive_exponent_pairs s v hv hv2 pairs
  rw [show s=Q.image pair from rfl,Finset.sum_image inject] at bound
  exact bound

private abbrev Cofactors := ℕ × ℕ × Finset ℕ

private def cofactor (x : Cofactors) : ℕ := 3967^x.1 * 22531^x.2.1 * ∏ p ∈ x.2.2, p

private theorem cofactor_mod (x : Cofactors) (h : ∀ p∈x.2.2, p%3=1) : cofactor x % 3=1 := by
  have hI : (∏ p ∈ x.2.2, p) ≡ 1 [MOD 3] :=
    Finset.prod_induction id (fun n => n ≡ 1 [MOD 3]) (fun _ _ ha hb => by simpa using ha.mul hb)
      (Nat.ModEq.refl 1) h
  have h1 := (show 3967 ≡ 1 [MOD 3] by decide).pow x.1
  have h2 := (show 22531 ≡ 1 [MOD 3] by decide).pow x.2.1
  change cofactor x ≡ 1 [MOD 3]
  simpa [cofactor] using (h1.mul h2).mul hI

def leak (v : ℚ) := (v/3 + 2*v^2/3)/(1-v^2)
def ordinaryProduct (S : Finset ℕ) : ℚ :=
  (1/(1-1/(3967:ℚ))) * ((1/(1-1/(22531:ℚ))) * ∏ p∈S, (1+1/(p:ℚ)))

theorem leak_mono {v w : ℚ} (hv : 0 ≤ v) (h : v ≤ w) (hw : w < 1) : leak v ≤ leak w := by
  have hw0 := hv.trans h
  have hpow := pow_le_pow_left₀ hv h 2
  have den : 0 < 1-w^2 := by nlinarith [mul_pos (sub_pos.mpr hw) (show 0 < 1+w by linarith)]
  unfold leak
  apply div_le_div₀ (by positivity) (by linarith) den (by linarith)

theorem ordinary_nonneg (S : Finset ℕ) : 0 ≤ ordinaryProduct S := by
  unfold ordinaryProduct
  positivity

/-- Full contribution of successors containing a positive power of z and
whose remaining odd factors come from the two repeated primes and S. -/
theorem exceptional_contribution (Q S : Finset ℕ) (z : ℕ) (a e u w : ℕ → ℕ)
    (I : ℕ → Finset ℕ) (hz : 2 ≤ z) (hz3 : z%3=2) (hS : ∀ p∈S, p%3=1)
    (hQ : ∀ q∈Q, q%3=1 ∧ 0<a q ∧ 0<e q ∧ I q ⊆ S ∧
      q+1 = 2^(a q)*z^(e q)*(3967^(u q)*22531^(w q)*∏ p∈I q, p)) :
    (∑ q ∈ Q, 1/((q+1 : ℕ) : ℚ)) ≤ ordinaryProduct S * leak (1/(z:ℚ)) := by
  let pick (q : ℕ) : Cofactors := (u q, w q, I q)
  let U := Q.image u
  let W := Q.image w
  let box := U ×ˢ (W ×ˢ S.powerset)
  have inbox (q : ℕ) (hq : q∈Q) : pick q ∈ box := Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem _ hq, Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hq,Finset.mem_powerset.mpr (hQ q hq).2.2.2.1⟩⟩
  have mass (x : Cofactors) : (1 / (cofactor x : ℚ)) =
      (1/3967 : ℚ)^x.1 * ((1/22531 : ℚ)^x.2.1 * ∏ p∈x.2.2, (1/(p:ℚ))) := by
    simp [cofactor,div_eq_mul_inv,← Finset.prod_inv_distrib,mul_comm,mul_left_comm,mul_assoc]
  have weight : (∑ x ∈ box, 1/(cofactor x : ℚ)) ≤ ordinaryProduct S := by
    simp_rw [mass]
    simp only [box,Finset.sum_product,←Finset.mul_sum,←Finset.sum_mul,←Finset.prod_one_add]
    have gu := progression_bound U (1/3967:ℚ) 0 1 (by norm_num) (by norm_num)
    have gw := progression_bound W (1/22531:ℚ) 0 1 (by norm_num) (by norm_num)
    simp only [zero_add,one_mul,pow_zero,pow_one] at gu gw
    unfold ordinaryProduct
    gcongr
  have pos : 0 ≤ leak (1/(z:ℚ)) := by
    have hz' : (2:ℚ) ≤ z := by exact_mod_cast hz
    have h : 1/(z:ℚ) < 1 := (div_lt_iff₀ (by linarith : (0:ℚ) < z)).mpr (by linarith)
    have hplus : 0 < 1+1/(z:ℚ) := by positivity
    have h2 : 0 < 1-(1/(z:ℚ))^2 := by nlinarith [mul_pos (sub_pos.mpr h) hplus]
    unfold leak; positivity
  rw [←Finset.sum_fiberwise_of_maps_to inbox (fun q => 1/((q+1 : ℕ):ℚ))]
  calc
    _ ≤ ∑ x∈box, (1/(cofactor x:ℚ)) * leak (1/(z:ℚ)) := by
      apply Finset.sum_le_sum
      intro x hx
      have sub := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_product.mp hx).2).2
      apply exceptional_successors _ _ _ a e hz (cofactor_mod x (fun p hp => hS _ (sub hp))) hz3
      intro q hq
      obtain ⟨hs,eq⟩ := Finset.mem_filter.mp hq
      obtain ⟨h1,h2,h3,_,h5⟩ := hQ q hs
      exact ⟨h1,h2,h3,eq ▸ h5⟩
    _ ≤ _ := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right weight pos

end UnitaryPerfectExceptionalSlice

#print axioms UnitaryPerfectExceptionalSlice.exceptional_contribution
