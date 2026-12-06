import OMAStatements.S_mo_47644
import Mathlib

open scoped InnerProductSpace

namespace OMA

open Classical in
noncomputable def tens (a b : ℂ) : ℂ := if a = 1 then b else if b = 1 then a else 0

def ordC : PartialOrder ℂ where
  le a b := a = b ∨ a = 0
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with h | h
    · subst h; exact hbc
    · exact Or.inr h
  le_antisymm a b hab hba := by
    rcases hab with h | h
    · exact h
    · rcases hba with h' | h'
      · exact h'.symm
      · rw [h, h']

noncomputable def base : S_mo_47644.ComplexBase where
  order := ordC
  tensor := tens
  unit := 1
  assoc := by intro a b c; unfold tens; split_ifs <;> simp_all
  unit_left := by intro a; simp [tens]
  unit_right := by intro a; unfold tens; split_ifs <;> simp_all
  mono := by
    intro a b c d hab hcd
    change (tens a c = tens b d ∨ tens a c = 0)
    rcases hab with h | ha
    · subst h
      rcases hcd with h | hc
      · subst h; left; rfl
      · right; subst hc; unfold tens; split_ifs <;> simp_all
    · right; subst ha; unfold tens; split_ifs <;> simp_all

theorem collinear {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b : Projectivization ℂ H) (h : S_mo_47644.rayHom a b = 1) :
    ∃ c : ℂ, c ≠ 0 ∧ b.rep = c • a.rep := by
  have h' : ‖⟪a.rep, b.rep⟫_ℂ‖ / (‖a.rep‖ * ‖b.rep‖) = 1 := by
    unfold S_mo_47644.rayHom at h; exact_mod_cast h
  have hpos : ‖a.rep‖ * ‖b.rep‖ ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mpr a.rep_nonzero) (norm_ne_zero_iff.mpr b.rep_nonzero)
  rw [div_eq_one_iff_eq hpos] at h'
  exact (norm_inner_eq_norm_iff a.rep_nonzero b.rep_nonzero).mp h'

theorem rayL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b w : Projectivization ℂ H) (c : ℂ) (hc0 : c ≠ 0) (hc : b.rep = c • a.rep) :
    S_mo_47644.rayHom b w = S_mo_47644.rayHom a w := by
  unfold S_mo_47644.rayHom
  rw [hc, inner_smul_left, norm_mul, norm_smul, Complex.norm_conj]
  congr 1
  rw [mul_assoc, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc0)]

theorem rayR {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b w : Projectivization ℂ H) (c : ℂ) (hc0 : c ≠ 0) (hc : b.rep = c • a.rep) :
    S_mo_47644.rayHom w b = S_mo_47644.rayHom w a := by
  unfold S_mo_47644.rayHom
  rw [hc, inner_smul_right, norm_mul, norm_smul]
  congr 1
  rw [mul_left_comm, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc0)]

theorem rayself {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : Projectivization ℂ H) : S_mo_47644.rayHom a a = 1 := by
  unfold S_mo_47644.rayHom
  have h0 : ‖a.rep‖ ≠ 0 := norm_ne_zero_iff.mpr a.rep_nonzero
  have : ‖⟪a.rep, a.rep⟫_ℂ‖ = ‖a.rep‖ * ‖a.rep‖ := by
    rw [inner_self_eq_norm_sq_to_K]; simp [sq]
  rw [this, div_self (mul_ne_zero h0 h0)]
  simp

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_47644.main := by
  refine ⟨?_, OMA.base, ?_⟩
  · rintro ⟨C, hu, hc⟩
    letI := C.order
    have h1 : ∀ w, C.tensor 0 0 ≤ w := by
      intro w; have := hc 1 0 w; simpa using this
    have hu0 : C.unit ≤ 0 := by simpa using hu 0
    have hub : ∀ w, C.unit ≤ w := by
      intro w
      have := C.mono _ _ _ _ hu0 hu0
      rw [C.unit_left] at this
      exact le_trans this (h1 w)
    have hyz : ∀ y z : ℂ, y ≤ z := by
      intro y z
      have h2 := C.mono y y C.unit (inner ℂ y z) le_rfl (hub _)
      rw [C.unit_right] at h2
      have h3 := hc 1 y z
      simp at h3
      exact le_trans h2 h3
    exact one_ne_zero (le_antisymm (hyz 1 0) (hyz 0 1))
  · intro H _ _ _
    refine ⟨?_, ?_⟩
    · intro x
      change (1 = OMA.S_mo_47644.rayHom x x ∨ (1:ℂ) = 0)
      left; exact (OMA.rayself x).symm
    · intro x y z
      change (OMA.tens (OMA.S_mo_47644.rayHom x y) (OMA.S_mo_47644.rayHom y z) = OMA.S_mo_47644.rayHom x z ∨ OMA.tens (OMA.S_mo_47644.rayHom x y) (OMA.S_mo_47644.rayHom y z) = 0)
      unfold OMA.tens
      split_ifs with h1 h2
      · left
        obtain ⟨c, hc0, hc⟩ := OMA.collinear x y h1
        exact OMA.rayL x y z c hc0 hc
      · left
        obtain ⟨c, hc0, hc⟩ := OMA.collinear y z h2
        exact (OMA.rayR y z x c hc0 hc).symm
      · right; rfl
