import OMAStatements.S_mo_391406
import Mathlib

theorem OMA.key {R : Type} [CommRing R] (t : R) {α : Type} [DecidableEq α] [Fintype α]
    (F1 F2 : Finset α) (h : F1 ⊆ F2) :
    ∑ F ∈ Finset.Icc F1 F2, t ^ (F.card - F1.card) * (-t) ^ (F2.card - F.card)
      = if F1 = F2 then 1 else 0 := by
  rw [Finset.Icc_eq_image_powerset h, Finset.sum_image]
  · have h1 : ∀ G ∈ (F2 \ F1).powerset,
        t ^ ((F1 ∪ G).card - F1.card) * (-t) ^ (F2.card - (F1 ∪ G).card)
          = t ^ G.card * (-t) ^ ((F2 \ F1).card - G.card) := by
      intro G hG
      rw [Finset.mem_powerset] at hG
      have hd : Disjoint F1 G := by
        rw [Finset.disjoint_left]
        intro x hx hxG
        exact (Finset.mem_sdiff.mp (hG hxG)).2 hx
      have hc1 : (F1 ∪ G).card = F1.card + G.card := Finset.card_union_of_disjoint hd
      have hc2 : (F2 \ F1).card = F2.card - F1.card := Finset.card_sdiff_of_subset h
      have hc3 : G.card ≤ (F2 \ F1).card := Finset.card_le_card hG
      have hc4 : F1.card ≤ F2.card := Finset.card_le_card h
      rw [hc1, hc2]
      congr 2 <;> omega
    rw [Finset.sum_congr rfl h1, Finset.sum_pow_mul_eq_add_pow]
    by_cases he : F1 = F2
    · subst he
      simp
    · rw [if_neg he]
      have hne : (F2 \ F1).card ≠ 0 := by
        intro h0
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
        exact he (Finset.Subset.antisymm h h0)
      simp [hne]
  · intro G1 hG1 G2 hG2 heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hG1 hG2
    ext x
    have hx := Finset.ext_iff.mp heq x
    simp only [Finset.mem_union] at hx
    constructor
    · intro hx1
      have := hx.mp (Or.inr hx1)
      rcases this with h' | h'
      · exact absurd h' (Finset.mem_sdiff.mp (hG1 hx1)).2
      · exact h'
    · intro hx2
      have := hx.mpr (Or.inr hx2)
      rcases this with h' | h'
      · exact absurd h' (Finset.mem_sdiff.mp (hG2 hx2)).2
      · exact h'

theorem OMA.oddNeg_eq {R : Type} [CommRing R] (t : R) (d : ℕ) :
    OMA.S_mo_391406.oddNegated t d = OMA.S_mo_391406.codimMatrix (-t) d := by
  ext F1 F2
  unfold OMA.S_mo_391406.oddNegated OMA.S_mo_391406.codimMatrix
  split_ifs with h1 h2
  · exact (Odd.neg_pow h2 t).symm
  · rw [Nat.not_odd_iff_even] at h2
    exact (Even.neg_pow h2 t).symm
  · rfl

theorem OMA.AB {R : Type} [CommRing R] (t : R) (d : ℕ) :
    OMA.S_mo_391406.codimMatrix t d * OMA.S_mo_391406.codimMatrix (-t) d = 1 := by
  ext F1 F2
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [OMA.S_mo_391406.codimMatrix]
  by_cases h : F1.1 ⊆ F2.1
  · have hsub : Finset.Icc F1.1 F2.1 ⊆
        (Finset.univ.filter (fun s : Finset (Fin (d + 1)) => s.Nonempty)) := by
      intro s hs
      rw [Finset.mem_Icc] at hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact F1.2.mono hs.1
    rw [← Finset.sum_subtype (Finset.univ.filter (fun s : Finset (Fin (d + 1)) => s.Nonempty))
      (by simp) (fun s => (if F1.1 ⊆ s then t ^ (s.card - F1.1.card) else 0) *
        (if s ⊆ F2.1 then (-t) ^ (F2.1.card - s.card) else 0))]
    rw [← Finset.sum_subset hsub]
    · have hc : ∀ s ∈ Finset.Icc F1.1 F2.1,
          (if F1.1 ⊆ s then t ^ (s.card - F1.1.card) else 0) *
            (if s ⊆ F2.1 then (-t) ^ (F2.1.card - s.card) else 0)
          = t ^ (s.card - F1.1.card) * (-t) ^ (F2.1.card - s.card) := by
        intro s hs
        rw [Finset.mem_Icc] at hs
        rw [if_pos hs.1, if_pos hs.2]
      rw [Finset.sum_congr rfl hc, OMA.key t F1.1 F2.1 h]
      by_cases he : F1 = F2
      · rw [if_pos he, if_pos (congrArg Subtype.val he)]
      · rw [if_neg he, if_neg (fun h' => he (Subtype.ext h'))]
    · intro s _ hs
      rw [Finset.mem_Icc, not_and_or] at hs
      rcases hs with hs | hs
      · rw [if_neg hs, zero_mul]
      · rw [if_neg hs, mul_zero]
  · rw [Finset.sum_eq_zero, if_neg]
    · intro heq
      exact h (heq ▸ Finset.Subset.refl _)
    · intro F _
      by_cases h1 : F1.1 ⊆ F.1
      · by_cases h2 : F.1 ⊆ F2.1
        · exact absurd (h1.trans h2) h
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]

theorem OMA.solution : type_of% @OMA.S_mo_391406.main := by
  intro R _ t d
  have h := OMA.AB t d
  rw [OMA.oddNeg_eq]
  exact ⟨h, mul_eq_one_comm.mp h⟩
