import OMAStatements.S_mo_287746
import Mathlib

open OMA.S_mo_287746

theorem OMA.solution : type_of% @OMA.S_mo_287746.main := by
  refine ⟨fun S _ a => ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨b, hm, x, y, hx, hy⟩
    have key : y * b = b * x := by
      calc y * b = y * ((b * b) * x) := by rw [← hx]
        _ = (y * (b * b)) * x := by simp only [mul_assoc]
        _ = b * x := by rw [← hy]
    have hee : (b * x) * (b * x) = b * x := by
      calc (b * x) * (b * x) = (y * b) * (b * x) := by rw [key]
        _ = y * ((b * b) * x) := by simp only [mul_assoc]
        _ = b * x := by rw [← hx, key]
    have heb : (b * x) * b = b := by
      calc (b * x) * b = (y * b) * b := by rw [key]
        _ = y * (b * b) := by simp only [mul_assoc]
        _ = b := hy.symm
    have hbe : b * (b * x) = b := by
      calc b * (b * x) = (b * b) * x := by simp only [mul_assoc]
        _ = b := hx.symm
    have hc : y * (b * x) = (b * x) * x := by
      calc y * (b * x) = (y * b) * x := by simp only [mul_assoc]
        _ = (b * x) * x := by rw [key]
    refine ⟨b, hm, b * x, y * (b * x), hee, heb, hbe, ?_, ?_, ?_, ?_⟩
    · rw [hc]; calc (b * x) * ((b * x) * x) = ((b * x) * (b * x)) * x := by simp only [mul_assoc]
        _ = (b * x) * x := by rw [hee]
    · calc y * (b * x) * (b * x) = y * ((b * x) * (b * x)) := by simp only [mul_assoc]
        _ = y * (b * x) := by rw [hee]
    · rw [hc]; calc b * ((b * x) * x) = (b * (b * x)) * x := by simp only [mul_assoc]
        _ = b * x := by rw [hbe]
    · calc y * (b * x) * b = y * ((b * x) * b) := by simp only [mul_assoc]
        _ = y * b := by rw [heb]
        _ = b * x := key
  · rintro ⟨b, hm, e, c, he, heb, hbe, hec, hce, hbc, hcb⟩
    refine ⟨b, hm, c, c, ?_, ?_⟩
    · calc b = b * e := hbe.symm
        _ = b * (b * c) := by rw [hbc]
        _ = b * b * c := by simp only [mul_assoc]
    · calc b = e * b := heb.symm
        _ = (c * b) * b := by rw [hcb]
        _ = c * (b * b) := by simp only [mul_assoc]
  · rintro ⟨b, hm, hb⟩
    refine ⟨b, hm, b, b, ?_, ?_⟩ <;> simp only [hb]
  · refine ⟨ℤˣ, inferInstance, -1, ⟨-1, ⟨by decide, by decide⟩, -1, -1, by decide, by decide⟩, ?_⟩
    unfold MutualInverses
    decide
