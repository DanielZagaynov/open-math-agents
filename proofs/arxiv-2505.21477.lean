import OMAStatements.S_arxiv_2505_21477
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_21477.main := by
  intro a b c d e f hne
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  constructor
  · rintro ⟨h1, h2, u, v, huv, e1, e2, e3, e4, e5, e6⟩
    rcases eq_or_ne u 0 with hu | hu
    · subst hu
      have hv : v ≠ 0 := by
        rcases huv with h | h
        · exact absurd rfl h
        · exact h
      have hd : d = 0 := by
        have : v * d = 0 := by linear_combination -e2
        exact (mul_eq_zero.mp this).resolve_left hv
      have hb : b = 0 := by
        have : v * b = 0 := by linear_combination e4
        exact (mul_eq_zero.mp this).resolve_left hv
      have he : e = 0 := by
        have : v * e = 0 := by linear_combination e5 / 2
        exact (mul_eq_zero.mp this).resolve_left hv
      have hf : f = 0 := by
        have : v * f = 0 := by linear_combination e6 / 2
        exact (mul_eq_zero.mp this).resolve_left hv
      subst hd hb he hf
      have hfac : (a - Complex.I * c) * (a + Complex.I * c) = 0 := by
        linear_combination h1 - c ^ 2 * hI
      have hc : c ≠ 0 := by
        intro hc
        subst hc
        have : a = 0 := by simpa using hfac
        subst this
        exact hne rfl
      left
      refine ⟨rfl, rfl, rfl, rfl, hc, ?_⟩
      rcases mul_eq_zero.mp hfac with h | h
      · left; linear_combination h
      · right; linear_combination h
    · have ha : a = 0 := by
        have : u * a = 0 := by linear_combination e1 / 2
        exact (mul_eq_zero.mp this).resolve_left hu
      have hd : d = 2 * c := by
        have := (mul_eq_zero.mp e3).resolve_left hu
        linear_combination -this
      subst ha hd
      rcases eq_or_ne v 0 with hv | hv
      · subst hv
        have hb : b = 0 := by
          have : u * b = 0 := by linear_combination e2 / 2
          exact (mul_eq_zero.mp this).resolve_left hu
        have hc : c = 0 := by
          have : u * c = 0 := by linear_combination e4
          exact (mul_eq_zero.mp this).resolve_left hu
        subst hb hc
        have hfac : (e - Complex.I * f) * (e + Complex.I * f) = 0 := by
          linear_combination h2 - f ^ 2 * hI
        have hf : f ≠ 0 := by
          intro hf
          subst hf
          have : e = 0 := by simpa using hfac
          subst this
          exact hne (by simp)
        right
        refine ⟨rfl, rfl, rfl, by ring, hf, ?_⟩
        rcases mul_eq_zero.mp hfac with h | h
        · left; linear_combination h
        · right; linear_combination h
      · have he : e = 0 := by
          have : v * e = 0 := by linear_combination e5 / 2
          exact (mul_eq_zero.mp this).resolve_left hv
        have hf : f = 0 := by
          have : v * f = 0 := by linear_combination e6 / 2
          exact (mul_eq_zero.mp this).resolve_left hv
        subst he hf
        have hbc : b * c = 0 := by linear_combination -h2 / 2
        have hsq : (b - c) * (b + c) = 0 := by linear_combination h1
        have hb : b = 0 := by
          rcases mul_eq_zero.mp hbc with h | h
          · exact h
          · subst h; simpa using hsq
        subst hb
        have hc : c = 0 := by simpa using hsq
        subst hc
        exact absurd (by simp) hne
  · rintro (⟨hb, hd, he, hf, hc, ha⟩ | ⟨ha, hb, hc, hd, hf, he⟩)
    · subst hb hd he hf
      have ha2 : a ^ 2 = - c ^ 2 := by
        rcases ha with h | h <;> (subst h; linear_combination c ^ 2 * hI)
      refine ⟨by linear_combination ha2, by ring, 0, 1, Or.inr one_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · subst ha hb hc hd
      have he2 : e ^ 2 = - f ^ 2 := by
        rcases he with h | h <;> (subst h; linear_combination f ^ 2 * hI)
      refine ⟨by ring, by linear_combination he2, 1, 0, Or.inl one_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
