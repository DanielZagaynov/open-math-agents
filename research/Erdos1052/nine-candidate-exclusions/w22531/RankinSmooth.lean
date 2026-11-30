import PrimePrefix

open Finset

namespace UnitaryPerfectRankin

abbrev Code := ℕ × ℕ × ℕ × Finset ℕ

def value (c : Code) : ℕ :=
  2^c.1 * 3967^c.2.1 * 22531^c.2.2.1 * ∏ p ∈ c.2.2.2, p

theorem one_mod_three_prod {s : Finset ℕ} (h : ∀ p ∈ s, p%3=1) :
    (∏ p ∈ s, p) ≡ 1 [MOD 3] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; rfl
  | @insert p s hp ih =>
    have pmod : p ≡ 1 [MOD 3] := h p (Finset.mem_insert_self ..)
    simpa [Finset.prod_insert hp] using pmod.mul (ih (fun q hq => h q (Finset.mem_insert_of_mem hq)))

theorem two_mod_three (k : ℕ) : 2^k%3 = if k%2=0 then 1 else 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    split_ifs <;> omega

theorem smooth_odd {x : Code} {q : ℕ} (h : q+1=value x) (hq : q%3=1)
    (hI : ∀ p∈x.2.2.2, p%3=1) : Odd x.1 := by
  have h1 : (3967 : ℕ) ≡ 1 [MOD 3] := by decide
  have h2 : (22531 : ℕ) ≡ 1 [MOD 3] := by decide
  have hh := (((Nat.ModEq.refl (2^x.1)).mul (h1.pow x.2.1)).mul (h2.pow x.2.2.1)).mul
    (one_mod_three_prod hI)
  simp only [one_pow,mul_one] at hh
  change value x % 3=2^x.1%3 at hh
  rw [←h,two_mod_three] at hh
  split_ifs at hh <;> exact ⟨x.1/2,by omega⟩

def root (p : ℕ) : ℕ := p.sqrt.sqrt

def mass (a b c : ℚ) (w : ℕ → ℚ) (x : Code) : ℚ :=
  a^x.1 * (b^x.2.1 * (c^x.2.2.1 * ∏ i ∈ x.2.2.2, w i))

private theorem root_four (p : ℕ) : (root p)^4 ≤ p := by
  calc
    _ = (p.sqrt.sqrt*p.sqrt.sqrt)*(p.sqrt.sqrt*p.sqrt.sqrt) := by unfold root; ring
    _ ≤ p.sqrt*p.sqrt := Nat.mul_le_mul (Nat.sqrt_le _) (Nat.sqrt_le _)
    _ ≤ p := Nat.sqrt_le _

private theorem root_pos {p : ℕ} (hp : 0<p) : 0<root p :=
  Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hp)

private theorem rankin_scale {N D : ℚ} (hD : 0<D) (hN : 10^12 ≤ N)
    (hr : D^4 ≤ N) : 1/N ≤ (1/D)/10^9 := by
  have hn : 0<N := by linarith
  have hpow : (10^9*D)^4 ≤ N^4 := calc
    _ = (10^12:ℚ)^3 * D^4 := by ring
    _ ≤ (10^12:ℚ)^3 * N := mul_le_mul_of_nonneg_left hr (by norm_num)
    _ ≤ N^3 * N := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hN _) hn.le
    _ = _ := by ring
  have h := le_of_pow_le_pow_left₀ (by decide : 4≠0) hn.le hpow
  rw [div_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- For a large encoded successor, replace each odd prime denominator by
its fourth-root floor and the binary denominator by 19/16 per exponent. -/
theorem smooth_point (x : Code) (hl : 10^12 ≤ value x)
    (hp : ∀ p∈x.2.2.2, 0<p) :
    1/(value x : ℚ) ≤ mass (16/19) (1/(root 3967 : ℚ)) (1/(root 22531 : ℚ))
      (fun p => 1/(root p : ℚ)) x / 10^9 := by
  rcases x with ⟨a,b,c,I⟩
  let D : ℚ := (19/16)^a * (root 3967 : ℚ)^b * (root 22531 : ℚ)^c * ∏ p∈I, (root p : ℚ)
  have hg (p : ℕ) (hm : p∈I) : 0<(root p : ℚ) := by exact_mod_cast root_pos (hp p hm)
  have hpos : 0<D := by
    have h1 : 0<(root 3967 : ℚ) := by exact_mod_cast root_pos (by decide : 0<3967)
    have h2 : 0<(root 22531 : ℚ) := by exact_mod_cast root_pos (by decide : 0<22531)
    have h3 := Finset.prod_pos hg
    dsimp only [D]
    positivity
  have hroot (p : ℕ) : (root p : ℚ)^4 ≤ p := by exact_mod_cast root_four p
  have h4 : D^4 ≤ (value (a,b,c,I) : ℚ) := by
    simp only [D,value,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_prod,mul_pow,
      ←Finset.prod_pow,pow_right_comm _ a 4,pow_right_comm _ b 4,pow_right_comm _ c 4]
    gcongr
    · norm_num
    · exact hroot _
    · exact hroot _
    · exact hroot _
  have bound := rankin_scale hpos (show (10:ℚ)^12 ≤ value (a,b,c,I) by exact_mod_cast hl) h4
  convert bound using 1
  unfold D mass
  simp only [one_div,mul_inv_rev,← inv_pow,←Finset.prod_inv_distrib]
  norm_num; ring

/-- Sum the weights over the four independent coordinates of a finite box. -/
theorem box_mass (A B C S : Finset ℕ) (a b c : ℚ) (w : ℕ → ℚ) :
    (∑ x ∈ A ×ˢ (B ×ˢ (C ×ˢ S.powerset)), mass a b c w x) =
    (∑ x∈A, a^x) * ((∑ y∈B, b^y) * ((∑ z∈C, c^z) * ∏ p∈S, (1+w p))) := by
  simp only [Finset.sum_product,mass,← Finset.mul_sum,← Finset.sum_mul,Finset.prod_one_add]

/-- Bound a finite set of factorizations by summing the odd binary exponents,
the two repeatable odd-prime exponents, and the squarefree subsets separately. -/
theorem smooth_mass_bound (Q : Finset Code) (S : Finset ℕ) (w : ℕ → ℚ)
    (hw : ∀ p∈S, 0≤w p) (hOdd : ∀ x∈Q, Odd x.1) (hS : ∀ x∈Q, x.2.2.2 ⊆ S)
    (b c : ℚ) (hb : 0≤b) (hb1 : b<1) (hc : 0≤c) (hc1 : c<1) :
    (∑ x ∈ Q, mass (16/19) b c w x) ≤
    3 * ((1/(1-b)) * ((1/(1-c)) * ∏ p∈S, (1+w p))) := by
  classical
  let A := Q.image (·.1)
  let B := Q.image (·.2.1)
  let C := Q.image (·.2.2.1)
  have box : Q ⊆ A ×ˢ (B ×ˢ (C ×ˢ S.powerset)) := by
    intro x hx
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hx,Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hx,Finset.mem_powerset.mpr (hS _ hx)⟩⟩⟩
  have nonneg (x : Code) (hx : x ∈ A ×ˢ (B ×ˢ (C ×ˢ S.powerset))) :
      0 ≤ mass (16/19) b c w x := by
    have inside := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_product.mp
      (Finset.mem_product.mp hx).2).2).2
    have hP := Finset.prod_nonneg (fun p (hp : p∈x.2.2.2) => hw _ (inside hp))
    unfold mass
    positivity
  have sumA : (∑ j∈A, (16/19:ℚ)^j) ≤ 3 := by
    apply le_trans (UnitaryPerfectPrimePrefix.parity_progression_bound A (16/19:ℚ) 1
      (by norm_num) (by norm_num) ?_) (by norm_num)
    intro j hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨k,hk⟩ := hOdd x hx
    exact ⟨k,by omega⟩
  have geom (M : Finset ℕ) {q : ℚ} (hq : 0≤q) (h1 : q<1) :
      (∑ i∈M, q^i) ≤ 1/(1-q) := by
    simpa using UnitaryPerfectPrimePrefix.progression_bound M q 0 1 hq (by simpa using h1)
  have prod0 : 0 ≤ ∏ p∈S, (1+w p) := Finset.prod_nonneg fun p hp => by linarith [hw p hp]
  calc
    _ ≤ ∑ x ∈ A ×ˢ (B ×ˢ (C ×ˢ S.powerset)), mass (16/19) b c w x :=
      Finset.sum_le_sum_of_subset_of_nonneg box (fun x hx _ => nonneg x hx)
    _ = _ := box_mass A B C S _ _ _ _
    _ ≤ _ := by
      have gb := geom B hb hb1
      have gc := geom C hc hc1
      gcongr

def quarterProduct (S : Finset ℕ) : ℚ :=
  (∏ p∈S, (1 + 1/(root p : ℚ))) *
  (1/(1-1/(root 3967 : ℚ))) * (1/(1-1/(root 22531 : ℚ)))

/-- The sum of the large smooth successors after encoding each successor by
its binary exponent, its two unrestricted odd exponents, and a squarefree
subset of available primes. Different integers automatically give different
codes. -/
theorem smooth_successors (Q S : Finset ℕ) (enc : ℕ → Code)
    (repr : ∀ q∈Q, q+1=value (enc q)) (hcut : ∀ q∈Q, 10^12 ≤ q+1)
    (hodd : ∀ q∈Q, Odd (enc q).1) (hsub : ∀ q∈Q, (enc q).2.2.2 ⊆ S)
    (hpos : ∀ p∈S, 0<p) :
    (∑ q∈Q, 1/((q+1 : ℕ) : ℚ)) ≤ 3*quarterProduct S/10^9 := by
  classical
  let b := 1/(root 3967 : ℚ)
  let c := 1/(root 22531 : ℚ)
  let w := fun p : ℕ => 1/(root p : ℚ)
  let f := mass (16/19) b c w
  have hrb : root 3967=7 := by decide +kernel
  have hrc : root 22531=12 := by decide +kernel
  have hb : 0≤b ∧ b<1 := by norm_num [b,hrb]
  have hc : 0≤c ∧ c<1 := by norm_num [c,hrc]
  have inj : Set.InjOn enc (Q : Set ℕ) := by
    intro i hi j hj h
    have hi' := repr i hi
    have hj' := repr j hj
    rw [h] at hi'
    omega
  have point (q : ℕ) (hq : q∈Q) : 1/((q+1 : ℕ) : ℚ) ≤ f (enc q)/10^9 := by
    rw [repr _ hq]
    apply smooth_point _ (by rw [←repr _ hq]; exact hcut _ hq)
    exact fun p hp => hpos _ (hsub _ hq hp)
  have bound := smooth_mass_bound (Q.image enc) S w (fun p _ => by dsimp [w]; positivity)
    (fun x hx => by obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx; exact hodd _ hq)
    (fun x hx => by obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx; exact hsub _ hq)
    b c hb.1 hb.2 hc.1 hc.2
  calc
    _ ≤ ∑ q∈Q, f (enc q)/10^9 := Finset.sum_le_sum point
    _ = (∑ x∈Q.image enc, f x)/10^9 := by rw [Finset.sum_image inj,Finset.sum_div]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      calc
        _ ≤ 3 * ((1/(1-b)) * ((1/(1-c)) * ∏ p∈S, (1+w p))) := bound
        _ = _ := by unfold quarterProduct; dsimp only [b,c,w]; ring

end UnitaryPerfectRankin

#print axioms UnitaryPerfectRankin.smooth_successors
