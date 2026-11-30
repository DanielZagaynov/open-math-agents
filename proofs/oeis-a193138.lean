import OMAStatements.S_oeis_a193138
import Mathlib

open OMA.S_oeis_a193138

theorem OMA.a193138_mem (n s : ℕ) (hn : 3 ≤ n) :
    s ∈ squareSatinSteps n ↔ s < n ∧ n ∣ s ^ 2 + 1 := by
  unfold squareSatinSteps
  simp only [Finset.mem_filter, Finset.mem_Ioo]
  constructor
  · rintro ⟨⟨h1, h2⟩, _, h3⟩
    exact ⟨by omega, Nat.dvd_of_mod_eq_zero h3⟩
  · rintro ⟨h1, h2⟩
    have hcop : Nat.Coprime s n := by
      have h0 : Nat.Coprime s (s * s + 1) := by
        rw [Nat.coprime_mul_left_add_right]; exact Nat.coprime_one_right s
      exact Nat.Coprime.coprime_dvd_right (by rw [← pow_two]; exact h2) h0
    refine ⟨⟨?_, ?_⟩, hcop, Nat.mod_eq_zero_of_dvd h2⟩
    · by_contra hs
      interval_cases s
      · have := Nat.le_of_dvd one_pos h2; omega
      · have := Nat.le_of_dvd two_pos h2; omega
    · by_contra hs
      obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
      have hs' : n = k + 2 := by omega
      subst hs'
      have e : (k + 1) ^ 2 + 1 = (k + 2) * k + 2 := by ring
      rw [e] at h2
      have h4 : k + 2 ∣ 2 := (Nat.dvd_add_right (dvd_mul_right _ _)).mp h2
      have := Nat.le_of_dvd two_pos h4
      omega

theorem OMA.a193138_repmem (n x y : ℕ) :
    (x, y) ∈ (Finset.Icc 1 n |>.product (Finset.Icc 1 n) |>.filter fun p =>
      p.1 < p.2 ∧ p.1 * p.1 + p.2 * p.2 = n ∧ Nat.Coprime p.1 p.2) ↔
    1 ≤ x ∧ x < y ∧ x * x + y * y = n ∧ Nat.Coprime x y := by
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hm, h5, h6, h7⟩
    have hm' := Finset.mem_product.mp hm
    simp only [Finset.mem_Icc] at hm'
    exact ⟨hm'.1.1, h5, h6, h7⟩
  · rintro ⟨h1, h5, h6, h7⟩
    refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, h5, h6, h7⟩ <;> simp only [Finset.mem_Icc] <;>
      constructor <;> nlinarith

theorem OMA.a193138_bound (n x y x' y' : ℕ) (h1 : 1 ≤ x) (h2 : x < y) (h3 : x * x + y * y = n)
    (h1' : 1 ≤ x') (h2' : x' < y') (h3' : x' * x' + y' * y' = n) :
    x * y' < n ∧ x * x' < y * y' ∧ y * y' < n := by
  have a1 : y * y < n := by nlinarith
  have a2 : y' * y' < n := by nlinarith
  have a3 : x * x < n := by nlinarith
  refine ⟨?_, Nat.mul_lt_mul'' h2 h2', ?_⟩
  · have h : (x * y') * (x * y') < n * n := by
      calc (x * y') * (x * y') = (x * x) * (y' * y') := by ring
        _ < n * n := Nat.mul_lt_mul'' a3 a2
    exact Nat.mul_self_lt_mul_self_iff.mp h
  · have h : (y * y') * (y * y') < n * n := by
      calc (y * y') * (y * y') = (y * y) * (y' * y') := by ring
        _ < n * n := Nat.mul_lt_mul'' a1 a2
    exact Nat.mul_self_lt_mul_self_iff.mp h

theorem OMA.a193138_sqrt (n : ℕ) (hn : 1 ≤ n) :
    n < (Nat.sqrt n + 1) * (Nat.sqrt (n - 1) + 1) ∧
      Nat.sqrt n ^ 2 + Nat.sqrt (n - 1) ^ 2 < 2 * n := by
  have h1 := Nat.sqrt_le' n
  have h2 := Nat.lt_succ_sqrt' n
  have h3 := Nat.sqrt_le' (n - 1)
  have h4 := Nat.lt_succ_sqrt' (n - 1)
  simp only [Nat.succ_eq_add_one] at h2 h4
  generalize Nat.sqrt n = a at *
  generalize Nat.sqrt (n - 1) = b at *
  have hba : b ≤ a := by
    by_contra h
    have h' : a + 1 ≤ b := by omega
    have : (a + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left h' 2
    omega
  refine ⟨?_, by omega⟩
  by_contra h
  rw [not_lt] at h
  have h5 : n ≤ (b + 1) ^ 2 := by omega
  have h7 : a = b := by
    by_contra hne
    have : b + 1 ≤ a := by omega
    have : (b + 1) * (b + 1) < (a + 1) * (b + 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    nlinarith
  rw [h7] at h h2
  nlinarith

theorem OMA.a193138_thue (n s : ℕ) (hn : 3 ≤ n) (hs : n ∣ s ^ 2 + 1) :
    ∃ X Y : ℤ, X ^ 2 + Y ^ 2 = n ∧ (n : ℤ) ∣ X - s * Y := by
  obtain ⟨hc, hb⟩ := OMA.a193138_sqrt n (by omega)
  have hcard : (Finset.range n).card <
      ((Finset.range (Nat.sqrt n + 1)) ×ˢ (Finset.range (Nat.sqrt (n - 1) + 1))).card := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]; exact hc
  obtain ⟨p, hp, q, hq, hpq, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun p : ℕ × ℕ => (p.1 + s * p.2) % n)
    (by intro p _; simp only [Finset.mem_coe, Finset.coe_range, Set.mem_Iio, Finset.mem_range]; exact Nat.mod_lt _ (by omega))
  simp only [Finset.mem_product, Finset.mem_range] at hp hq
  have hmod : (n : ℤ) ∣ ((q.1 + s * q.2 : ℕ) : ℤ) - ((p.1 + s * p.2 : ℕ) : ℤ) :=
    Nat.modEq_iff_dvd.mp hf
  obtain ⟨X, hXd⟩ : ∃ X : ℤ, X = (p.1 : ℤ) - q.1 := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : ℤ, Y = (q.2 : ℤ) - p.2 := ⟨_, rfl⟩
  have hXY : (n : ℤ) ∣ X - s * Y := by
    have e : X - s * Y = -(((q.1 + s * q.2 : ℕ) : ℤ) - ((p.1 + s * p.2 : ℕ) : ℤ)) := by
      rw [hXd, hYd]; push_cast; ring
    rw [e]; exact dvd_neg.mpr hmod
  have hX : X ^ 2 ≤ ((Nat.sqrt n : ℕ) : ℤ) ^ 2 := by
    have h1 : X ≤ ((Nat.sqrt n : ℕ) : ℤ) := by omega
    have h2 : -((Nat.sqrt n : ℕ) : ℤ) ≤ X := by omega
    nlinarith
  have hY : Y ^ 2 ≤ ((Nat.sqrt (n - 1) : ℕ) : ℤ) ^ 2 := by
    have h1 : Y ≤ ((Nat.sqrt (n - 1) : ℕ) : ℤ) := by omega
    have h2 : -((Nat.sqrt (n - 1) : ℕ) : ℤ) ≤ Y := by omega
    nlinarith
  have hne : X ≠ 0 ∨ Y ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    apply hpq
    ext <;> omega
  have hpos : 0 < X ^ 2 + Y ^ 2 := by
    rcases hne with h | h
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg Y]
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg X]
  have hdiv : (n : ℤ) ∣ X ^ 2 + Y ^ 2 := by
    have hs' : (n : ℤ) ∣ (s : ℤ) ^ 2 + 1 := by exact_mod_cast hs
    have e : X ^ 2 + Y ^ 2 = (X - s * Y) * (X + s * Y) + Y ^ 2 * ((s : ℤ) ^ 2 + 1) := by ring
    rw [e]; exact dvd_add (dvd_mul_of_dvd_left hXY _) (dvd_mul_of_dvd_right hs' _)
  have hlt : X ^ 2 + Y ^ 2 < 2 * n := by
    have h0 : ((Nat.sqrt n ^ 2 + Nat.sqrt (n - 1) ^ 2 : ℕ) : ℤ) < ((2 * n : ℕ) : ℤ) := by
      exact_mod_cast hb
    push_cast at h0; linarith
  obtain ⟨c, hc'⟩ := hdiv
  have hnpos : (0 : ℤ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc1 : c = 1 := by
    have h0 : 0 < c := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    have h2 : c < 2 := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    omega
  exact ⟨X, Y, by rw [hc', hc1, mul_one], hXY⟩

theorem OMA.a193138_thue2 (n s : ℕ) (hn : 3 ≤ n) (hs : n ∣ s ^ 2 + 1) :
    ∃ X Y : ℤ, 0 < X ∧ 0 < Y ∧ X ^ 2 + Y ^ 2 = n ∧ (n : ℤ) ∣ X - s * Y ∧ IsCoprime X Y := by
  obtain ⟨X, Y, h1, h2⟩ := OMA.a193138_thue n s hn hs
  have hs' : (n : ℤ) ∣ (s : ℤ) ^ 2 + 1 := by exact_mod_cast hs
  obtain ⟨k, hk⟩ := h2
  obtain ⟨w, hw⟩ := hs'
  have hnpos : (0 : ℤ) < n := by exact_mod_cast (show 0 < n by omega)
  have key : (1 : ℤ) = Y * (Y * w + 2 * s * k) + n * k ^ 2 := by
    have hX : X = s * Y + n * k := by linarith
    have e : (n : ℤ) * 1 = n * (Y * (Y * w + 2 * s * k) + n * k ^ 2) := by
      calc (n : ℤ) * 1 = X ^ 2 + Y ^ 2 := by rw [h1]; ring
        _ = (s * Y + n * k) ^ 2 + Y ^ 2 := by rw [hX]
        _ = Y ^ 2 * (s ^ 2 + 1) + 2 * s * Y * n * k + n ^ 2 * k ^ 2 := by ring
        _ = Y ^ 2 * (n * w) + 2 * s * Y * n * k + n ^ 2 * k ^ 2 := by rw [hw]
        _ = n * (Y * (Y * w + 2 * s * k) + n * k ^ 2) := by ring
    exact mul_left_cancel₀ (ne_of_gt hnpos) e
  have hcop : IsCoprime X Y := ⟨X * k ^ 2, Y * w + 2 * s * k + Y * k ^ 2, by
    linear_combination (-1 : ℤ) * key + k ^ 2 * h1⟩
  have hX0 : X ≠ 0 := by
    rintro rfl
    have hu := isCoprime_zero_left.mp hcop
    rcases Int.isUnit_iff.mp hu with h | h <;> (rw [h] at h1; norm_num at h1; omega)
  have hY0 : Y ≠ 0 := by
    rintro rfl
    have hu := isCoprime_zero_right.mp hcop
    rcases Int.isUnit_iff.mp hu with h | h <;> (rw [h] at h1; norm_num at h1; omega)
  rcases lt_or_gt_of_ne hX0 with hXn | hXp <;> rcases lt_or_gt_of_ne hY0 with hYn | hYp
  · exact ⟨-X, -Y, by linarith, by linarith, by linear_combination h1,
      ⟨-k, by linear_combination (-1 : ℤ) * hk⟩, hcop.neg_neg⟩
  · exact ⟨Y, -X, hYp, by linarith, by linear_combination h1,
      ⟨s * k + w * Y, by linear_combination (s : ℤ) * hk + Y * hw⟩, hcop.symm.neg_right⟩
  · exact ⟨-Y, X, by linarith, hXp, by linear_combination h1,
      ⟨-(s * k + w * Y), by linear_combination (-(s : ℤ)) * hk - Y * hw⟩, hcop.symm.neg_left⟩
  · exact ⟨X, Y, hXp, hYp, h1, ⟨k, hk⟩, hcop⟩

def OMA.a193138_g (n x y : ℕ) : ℕ := ((x : ZMod n) * (y : ZMod n)⁻¹).val

theorem OMA.a193138_cop (n x y : ℕ) (h3 : x * x + y * y = n) (hc : Nat.Coprime x y) :
    Nat.Coprime y n ∧ Nat.Coprime x n := by
  constructor
  · rw [← h3, Nat.coprime_add_mul_right_right]; exact Nat.Coprime.mul_right hc.symm hc.symm
  · rw [← h3, add_comm, Nat.coprime_add_mul_right_right]; exact Nat.Coprime.mul_right hc hc

theorem OMA.a193138_gspec (n x y : ℕ) [NeZero n] (hy : Nat.Coprime y n) :
    ((OMA.a193138_g n x y : ℕ) : ZMod n) * y = x := by
  unfold OMA.a193138_g
  rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm _ (y : ZMod n), ZMod.coe_mul_inv_eq_one y hy,
    mul_one]

theorem OMA.a193138_geq (n x y s : ℕ) [NeZero n] (hy : Nat.Coprime y n) (hs : s < n)
    (h : (s : ZMod n) * y = x) : OMA.a193138_g n x y = s := by
  unfold OMA.a193138_g
  have e : (x : ZMod n) * (y : ZMod n)⁻¹ = s := by
    rw [← h, mul_assoc, ZMod.coe_mul_inv_eq_one y hy, mul_one]
  rw [e, ZMod.val_cast_of_lt hs]

theorem OMA.a193138_gmem (n x y : ℕ) [NeZero n] (hy : Nat.Coprime y n)
    (hsum : (x : ZMod n) ^ 2 + (y : ZMod n) ^ 2 = 0) :
    OMA.a193138_g n x y < n ∧ n ∣ (OMA.a193138_g n x y) ^ 2 + 1 := by
  refine ⟨ZMod.val_lt _, ?_⟩
  have hs := OMA.a193138_gspec n x y hy
  rw [← CharP.cast_eq_zero_iff (ZMod n) n]
  push_cast
  have hu : (y : ZMod n) * (y : ZMod n)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one y hy
  calc ((OMA.a193138_g n x y : ℕ) : ZMod n) ^ 2 + 1
      = (((OMA.a193138_g n x y : ℕ) : ZMod n) ^ 2 + 1) * ((y : ZMod n) * (y : ZMod n)⁻¹) ^ 2 := by
        rw [hu]; ring
    _ = ((((OMA.a193138_g n x y : ℕ) : ZMod n) * y) ^ 2 + (y : ZMod n) ^ 2) *
        ((y : ZMod n)⁻¹) ^ 2 := by ring
    _ = 0 := by rw [hs, hsum]; ring

theorem OMA.a193138_inj (n x y x' y' : ℕ) (h1 : 1 ≤ x) (h2 : x < y) (h3 : x * x + y * y = n)
    (h4 : Nat.Coprime x y) (h1' : 1 ≤ x') (h2' : x' < y') (h3' : x' * x' + y' * y' = n)
    (h4' : Nat.Coprime x' y') (h : ((x * y' : ℕ) : ZMod n) = ((x' * y : ℕ) : ZMod n)) :
    x = x' ∧ y = y' := by
  have b1 := (OMA.a193138_bound n x y x' y' h1 h2 h3 h1' h2' h3').1
  have b2 := (OMA.a193138_bound n x' y' x y h1' h2' h3' h1 h2 h3).1
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2] at h
  have hx : x = x' := by
    apply Nat.dvd_antisymm
    · exact h4.dvd_of_dvd_mul_right ⟨y', h.symm⟩
    · exact h4'.dvd_of_dvd_mul_right ⟨y, h⟩
  subst hx
  exact ⟨rfl, (Nat.eq_of_mul_eq_mul_left (by omega) h).symm⟩

theorem OMA.a193138_disj (n x y x' y' : ℕ) (h1 : 1 ≤ x) (h2 : x < y) (h3 : x * x + y * y = n)
    (h1' : 1 ≤ x') (h2' : x' < y') (h3' : x' * x' + y' * y' = n) :
    ((x * x' : ℕ) : ZMod n) ≠ ((y * y' : ℕ) : ZMod n) := by
  obtain ⟨-, b1, b2⟩ := OMA.a193138_bound n x y x' y' h1 h2 h3 h1' h2' h3'
  intro h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt b2] at h
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a193138.main := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  unfold a primitiveReps
  have e : (((Finset.Icc 1 n).product (Finset.Icc 1 n)).filter (fun p : ℕ × ℕ =>
      p.1 < p.2 ∧ p.1 * p.1 + p.2 * p.2 = n ∧ Nat.Coprime p.1 p.2) ×ˢ
      (Finset.univ : Finset Bool)).card =
      2 * (((Finset.Icc 1 n).product (Finset.Icc 1 n)).filter (fun p : ℕ × ℕ =>
      p.1 < p.2 ∧ p.1 * p.1 + p.2 * p.2 = n ∧ Nat.Coprime p.1 p.2)).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  have key : (squareSatinSteps n).card =
      2 * (((Finset.Icc 1 n).product (Finset.Icc 1 n)).filter (fun p : ℕ × ℕ =>
      p.1 < p.2 ∧ p.1 * p.1 + p.2 * p.2 = n ∧ Nat.Coprime p.1 p.2)).card := by
    rw [← e]
    symm
    apply Finset.card_bij (fun q _ => if q.2 then OMA.a193138_g n q.1.1 q.1.2
      else OMA.a193138_g n q.1.2 q.1.1)
    · rintro ⟨⟨x, y⟩, b⟩ hq
      obtain ⟨hP, -⟩ := Finset.mem_product.mp hq
      obtain ⟨h1, h2, h3, h4⟩ := (OMA.a193138_repmem n x y).mp hP
      obtain ⟨cy, cx⟩ := OMA.a193138_cop n x y h3 h4
      have hz : (x : ZMod n) ^ 2 + (y : ZMod n) ^ 2 = 0 := by
        have : ((x * x + y * y : ℕ) : ZMod n) = 0 := by rw [h3]; exact ZMod.natCast_self n
        push_cast at this; linear_combination this
      rw [OMA.a193138_mem n _ hn]
      cases b
      · exact OMA.a193138_gmem n y x cx (by linear_combination hz)
      · exact OMA.a193138_gmem n x y cy hz
    · rintro ⟨⟨x, y⟩, b⟩ hq ⟨⟨x', y'⟩, b'⟩ hq' heq
      obtain ⟨hP, -⟩ := Finset.mem_product.mp hq
      obtain ⟨h1, h2, h3, h4⟩ := (OMA.a193138_repmem n x y).mp hP
      obtain ⟨cy, cx⟩ := OMA.a193138_cop n x y h3 h4
      obtain ⟨hP', -⟩ := Finset.mem_product.mp hq'
      obtain ⟨h1', h2', h3', h4'⟩ := (OMA.a193138_repmem n x' y').mp hP'
      obtain ⟨cy', cx'⟩ := OMA.a193138_cop n x' y' h3' h4'
      cases b <;> cases b' <;> simp only [if_true, if_false, Bool.false_eq_true] at heq
      · -- both minus: g n y x = g n y' x'
        have s1 := OMA.a193138_gspec n y x cx
        have s2 := OMA.a193138_gspec n y' x' cx'
        rw [heq] at s1
        have hh : ((x' * y : ℕ) : ZMod n) = ((x * y' : ℕ) : ZMod n) := by
          push_cast
          linear_combination (-(x' : ZMod n)) * s1 + (x : ZMod n) * s2
        obtain ⟨rfl, rfl⟩ := OMA.a193138_inj n x y x' y' h1 h2 h3 h4 h1' h2' h3' h4' hh.symm
        rfl
      · -- minus, plus: g n y x = g n x' y'
        have s1 := OMA.a193138_gspec n y x cx
        have s2 := OMA.a193138_gspec n x' y' cy'
        rw [heq] at s1
        exfalso
        apply OMA.a193138_disj n x' y' x y h1' h2' h3' h1 h2 h3
        push_cast
        linear_combination (y' : ZMod n) * s1 - (x : ZMod n) * s2
      · -- plus, minus: g n x y = g n y' x'
        have s1 := OMA.a193138_gspec n x y cy
        have s2 := OMA.a193138_gspec n y' x' cx'
        rw [heq] at s1
        exfalso
        apply OMA.a193138_disj n x y x' y' h1 h2 h3 h1' h2' h3'
        push_cast
        linear_combination (-(x' : ZMod n)) * s1 + (y : ZMod n) * s2
      · -- both plus
        have s1 := OMA.a193138_gspec n x y cy
        have s2 := OMA.a193138_gspec n x' y' cy'
        rw [heq] at s1
        have hh : ((x * y' : ℕ) : ZMod n) = ((x' * y : ℕ) : ZMod n) := by
          push_cast
          linear_combination (-(y' : ZMod n)) * s1 + (y : ZMod n) * s2
        obtain ⟨rfl, rfl⟩ := OMA.a193138_inj n x y x' y' h1 h2 h3 h4 h1' h2' h3' h4' hh
        rfl
    · intro s hs
      rw [OMA.a193138_mem n _ hn] at hs
      obtain ⟨X, Y, hX, hY, h1, h2, h3⟩ := OMA.a193138_thue2 n s hn hs.2
      obtain ⟨x0, rfl⟩ := Int.eq_ofNat_of_zero_le hX.le
      obtain ⟨y0, rfl⟩ := Int.eq_ofNat_of_zero_le hY.le
      have hsum : x0 * x0 + y0 * y0 = n := by
        have : ((x0 * x0 + y0 * y0 : ℕ) : ℤ) = (n : ℤ) := by push_cast; linear_combination h1
        exact_mod_cast this
      have hc : Nat.Coprime x0 y0 := Nat.isCoprime_iff_coprime.mp h3
      have hz : (s : ZMod n) * y0 = x0 := by
        have := (ZMod.intCast_eq_intCast_iff_dvd_sub ((s : ℤ) * (y0 : ℤ)) (x0 : ℤ) n).mpr h2
        push_cast at this; exact this
      obtain ⟨cy, -⟩ := OMA.a193138_cop n x0 y0 hsum hc
      have hg : OMA.a193138_g n x0 y0 = s := OMA.a193138_geq n x0 y0 s cy hs.1 hz
      have hx1 : 1 ≤ x0 := by omega
      have hy1 : 1 ≤ y0 := by omega
      have hne : x0 ≠ y0 := by
        rintro rfl
        rw [Nat.coprime_self] at hc
        subst hc
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨((x0, y0), true), Finset.mem_product.mpr ⟨(OMA.a193138_repmem n x0 y0).mpr
          ⟨hx1, hlt, hsum, hc⟩, Finset.mem_univ _⟩, ?_⟩
        simpa using hg
      · refine ⟨((y0, x0), false), Finset.mem_product.mpr ⟨(OMA.a193138_repmem n y0 x0).mpr
          ⟨hy1, hgt, by linarith, hc.symm⟩, Finset.mem_univ _⟩, ?_⟩
        simpa using hg
  rw [key]
  omega
