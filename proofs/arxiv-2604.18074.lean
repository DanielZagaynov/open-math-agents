import OMAStatements.S_arxiv_2604_18074
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_18074.main := by
  intro K _ p _ hp a b h10 h11 h30 h31 h1 h2 h3 h4
  intro d s t
  have h2K : (2 : K) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff K p] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hd : d ≠ 0 := h3
  have hb : b ≠ 0 := h30
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr h11
  have hb1 : b - 1 ≠ 0 := sub_ne_zero.mpr h31
  have hdd : d = a ^ 2 - 2 * a + b := rfl
  have hsd : s * d = a ^ 2 - b := div_mul_cancel₀ _ hd
  have htd : t * d = 2 * a * b - a ^ 2 - b := div_mul_cancel₀ _ hd
  clear_value s t d
  have hs1 : s - 1 = 2 * (a - b) / d := by
    rw [eq_div_iff hd]; linear_combination hsd - hdd
  have hs2 : s + 1 = 2 * a * (a - 1) / d := by
    rw [eq_div_iff hd]; linear_combination hsd + hdd
  have ht1 : t - 1 = 2 * (a - 1) * (-(a - b)) / d := by
    rw [eq_div_iff hd]; linear_combination htd - hdd
  have ht2 : t + 1 = 2 * a * (b - 1) / d := by
    rw [eq_div_iff hd]; linear_combination htd + hdd
  have hst1 : s - t = 2 * a * (a - b) / d := by
    rw [eq_div_iff hd]; linear_combination hsd - htd
  have hst2 : s + t = 2 * b * (a - 1) / d := by
    rw [eq_div_iff hd]; linear_combination hsd + htd
  have nz : ∀ x : K, x ≠ 0 → x / d ≠ 0 := fun x hx => div_ne_zero hx hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; rw [h, zero_mul] at hsd; exact h2 hsd.symm
  · intro h
    have := nz _ (mul_ne_zero h2K h1)
    rw [← hs1, h] at this; simp at this
  · intro h
    have := nz _ (mul_ne_zero (mul_ne_zero h2K h10) ha1)
    rw [← hs2, h] at this; simp at this
  · intro h; rw [h, zero_mul] at htd; exact h4 htd.symm
  · intro h
    have := nz _ (mul_ne_zero (mul_ne_zero h2K ha1) (neg_ne_zero.mpr h1))
    rw [← ht1, h] at this; simp at this
  · intro h
    have := nz _ (mul_ne_zero (mul_ne_zero h2K h10) hb1)
    rw [← ht2, h] at this; simp at this
  · intro h
    have e : (s - t) * (s + t) = 0 := by linear_combination h
    rw [hst1, hst2] at e
    rcases mul_eq_zero.mp e with e | e
    · exact nz _ (mul_ne_zero (mul_ne_zero h2K h10) h1) e
    · exact nz _ (mul_ne_zero (mul_ne_zero h2K hb) ha1) e
