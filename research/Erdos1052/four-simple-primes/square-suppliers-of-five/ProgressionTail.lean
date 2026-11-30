import FortyOne

/-! A telescoping Euler-product estimate for a finite set with a prescribed gap. -/

namespace Erdos1052Progression

private def envelope (K d x : ℚ) := 1 + 1 / (K*d*(x-d))

private theorem envelope_mono {K d a x : ℚ} (hK : 1≤K) (hd : 1≤d)
    (ha : d<a) (hx : a≤x) : envelope K d x ≤ envelope K d a := by
  apply add_le_add_right
  apply one_div_le_one_div_of_le
  · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  · apply mul_le_mul_of_nonneg_left (by linarith)
    exact mul_nonneg (by linarith) (by linarith)

private theorem envelope_step {K d x : ℚ} (hK : 1≤K) (hd : 1≤d) (hx : d<x) :
    (1+1/(K*x^2))*envelope K d (x+d) ≤ envelope K d x := by
  have hK' : 0<K := by linarith
  have hd' : 0<d := by linarith
  have hx' : 0<x := by linarith
  have hxd : 0<x-d := by linarith
  have hh : x ≤ K*d^2*x := by
    have d2 : 1≤d^2 := one_le_pow₀ hd
    calc x = 1*x := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hK d2) hx'.le
  unfold envelope
  rw [add_sub_cancel_right]
  apply le_of_sub_nonneg
  have heq : (1+1/(K*d*(x-d)))-(1+1/(K*x^2))*(1+1/(K*d*x)) =
      (K*d^2*x-x+d)/(K^2*d*x^3*(x-d)) := by
    field_simp; ring
  rw [heq]
  exact div_nonneg (by linarith) (by positivity)

theorem gap_tail (d K : ℕ) (hd : 0<d) (hK : 0<K) (s : Finset ℕ) (a : ℕ)
    (ha : d<a) (large : ∀ p∈s,a≤p)
    (gap : ∀ p∈s, ∀ q∈s, p<q → p+d≤q) :
    (∏ p∈s, (1+1/((K:ℚ)*(p:ℚ)^2))) ≤ 1+1/((K:ℚ)*(d:ℚ)*((a:ℚ)-d)) := by
  classical
  change _ ≤ envelope K d a
  have k1 : (1:ℚ)≤K := by exact_mod_cast hK
  have d1 : (1:ℚ)≤d := by exact_mod_cast hd
  induction s using Finset.strongInduction generalizing a with
  | H s ih =>
    by_cases ne : s.Nonempty
    · let p := s.min' ne
      have hp : p∈s := Finset.min'_mem s ne
      have lp := large p hp
      have cut : ∀q∈s.erase p, p+d≤q := by
        intro q hq
        obtain ⟨neq,hq⟩ := Finset.mem_erase.mp hq
        exact gap p hp q hq (lt_of_le_of_ne (Finset.min'_le _ _ hq) neq.symm)
      have ih' := ih (s.erase p) (Finset.erase_ssubset hp) (p+d) (by omega) cut
        (fun i hi j hj hij => gap i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij)
      rw [←Finset.insert_erase hp,Finset.prod_insert (Finset.notMem_erase _ _)]
      have p0 : (d:ℚ)<p := by exact_mod_cast (lt_of_lt_of_le ha lp)
      calc _ ≤ (1+1/((K:ℚ)*(p:ℚ)^2))*envelope K d ((p+d:ℕ):ℚ) :=
              mul_le_mul_of_nonneg_left ih' (by positivity)
           _ ≤ envelope K d p := by push_cast; exact envelope_step k1 d1 p0
           _ ≤ _ := envelope_mono k1 d1 (by exact_mod_cast ha) (by exact_mod_cast lp)
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.prod_empty]
      have ad : (0:ℚ)<(a:ℚ)-d := sub_pos.mpr (by exact_mod_cast ha)
      unfold envelope
      have kd : 0≤(K:ℚ)*(d:ℚ) := by positivity
      have := one_div_nonneg.mpr (mul_nonneg kd ad.le)
      linarith

end Erdos1052Progression
#print axioms Erdos1052Progression.gap_tail
