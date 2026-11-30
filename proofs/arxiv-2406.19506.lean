import OMAStatements.S_arxiv_2406_19506
import Mathlib

open PowerSeries OMA.S_arxiv_2406_19506

theorem OMA.geomL {R : Type*} [Ring R] : (1 - X : PowerSeries R) * mk (fun _ => 1) = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ_X_mul, coeff_one]

theorem OMA.geomR {R : Type*} [Ring R] : mk (fun _ => (1:R)) * (1 - X) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub]
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ_mul_X, coeff_one]

theorem OMA.expand1 {R : Type*} [Ring R] (i : ℕ) (hi : i ≠ 0) :
    expandSeries i (1 - X ^ 1 : PowerSeries R) = 1 - X ^ i := by
  ext n
  simp only [expandSeries, coeff_mk, map_sub, coeff_one, coeff_X_pow, pow_one]
  by_cases h : i ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hi)]
    rcases k with _ | _ | k
    · simp [Ne.symm hi]
    · simp [coeff_X, hi]
    · have h1 : i * (k + 2) ≠ 0 := by positivity
      have h2 : i * (k + 2) ≠ i := by
        intro h; have := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hi) (h.trans (mul_one i).symm); omega
      simp [coeff_X, h1, h2]
  · rw [if_neg h]
    have h1 : n ≠ 0 := by rintro rfl; exact h (dvd_zero _)
    have h2 : n ≠ i := by rintro rfl; exact h dvd_rfl
    simp [h1, h2]

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_19506.main := by
  intro R _ P F
  have hF1 : ∀ r, F 1 one_ne_zero r = (P.pow (oneSubXPow 1 one_ne_zero) r).val := fun r => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- geometric series
    have h := P.pow_add (oneSubXPow 1 one_ne_zero) (-1) 1
    rw [neg_add_cancel, P.pow_zero, P.pow_one] at h
    have hv : (oneSubXPow 1 one_ne_zero : UnitSeries R).val = 1 - X := by simp [oneSubXPow]
    rw [hv] at h
    show (P.pow (oneSubXPow 1 one_ne_zero) (-1)).val = _
    set g := (P.pow (oneSubXPow 1 one_ne_zero) (-1)).val
    calc g = g * ((1 - X) * mk (fun _ => 1)) := by rw [OMA.geomL, mul_one]
      _ = (g * (1 - X)) * mk (fun _ => 1) := by rw [mul_assoc]
      _ = mk (fun _ => 1) := by rw [← h, one_mul]
  · intro a
    show coeff 1 (P.pow (oneSubXPow 1 one_ne_zero) (-a)).val = a
    have hm := P.mul_pow oneAddX (oneSubXPow 1 one_ne_zero) (-a)
    have he := P.pow_expand (oneSubXPow 1 one_ne_zero) 2 two_ne_zero (-a)
    have hval : oneAddX.val * (oneSubXPow 1 one_ne_zero).val =
        expandSeries 2 (oneSubXPow 1 one_ne_zero : UnitSeries R).val := by
      simp only [oneAddX, oneSubXPow]
      rw [OMA.expand1 2 two_ne_zero]
      rw [pow_one, add_mul, one_mul, mul_sub, mul_one, sq]
      abel
    have heq : (P.pow ⟨oneAddX.val * (oneSubXPow 1 one_ne_zero).val,
        by simp [oneAddX.property, (oneSubXPow 1 one_ne_zero).property]⟩ (-a)).val =
        (P.pow ⟨expandSeries 2 (oneSubXPow 1 one_ne_zero : UnitSeries R).val,
        by simp [expandSeries, coeff_zero_eq_constantCoeff, (oneSubXPow 1 one_ne_zero).property]⟩ (-a)).val := by
      congr 2
      exact Subtype.ext hval
    have h2 := congrArg (coeff 1) (hm.symm.trans (heq.trans he))
    have hz : coeff 1 (expandSeries 2 (P.pow (oneSubXPow 1 one_ne_zero) (-a)).val) = 0 := by
      simp [expandSeries]
    have hA : Finset.HasAntidiagonal.antidiagonal (1:ℕ) = {((0:ℕ), (1:ℕ)), (1, 0)} := by decide
    rw [hz, coeff_mul, hA, Finset.sum_pair (by decide)] at h2
    simp only at h2
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      (P.pow _ _).property, (P.pow _ _).property, P.coeff_one_add_X] at h2
    simp only [mul_one, one_mul] at h2
    exact add_neg_eq_zero.mp h2
  · intro a b
    show (P.pow _ _).val = (P.pow _ _).val * (P.pow _ _).val
    rw [neg_add, P.pow_add]
  · intro i hi a
    show (P.pow (oneSubXPow i hi) a).val = expandSeries i (P.pow (oneSubXPow 1 one_ne_zero) a).val
    rw [← P.pow_expand (oneSubXPow 1 one_ne_zero) i hi a]
    congr 2
    apply Subtype.ext
    simp only [oneSubXPow]
    rw [OMA.expand1 i hi]
