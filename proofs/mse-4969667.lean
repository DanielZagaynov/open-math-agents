import OMAStatements.S_mse_4969667
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4969667.main := by
  constructor
  · intro H offsets hadm B
    have hadm' : OMA.S_mse_4969667.admissible (offsets.image (fun a => a + (B + 1))) := by
      intro p hp
      obtain ⟨t, ht⟩ := hadm p hp
      refine ⟨t + (p - 1) * (B + 1), ?_⟩
      intro a' ha'
      rw [Finset.mem_image] at ha'
      obtain ⟨a, ha, rfl⟩ := ha'
      have h1 := ht a ha
      obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := hp.pos; omega⟩
      intro hdvd
      apply h1
      have e : a + (B + 1) + (t + (k + 1 - 1) * (B + 1)) = (a + t) + (k + 1) * (B + 1) := by
        simp only [Nat.add_sub_cancel]; ring
      rw [e] at hdvd
      have h2 : (k + 1) ∣ (k + 1) * (B + 1) := Dvd.intro _ rfl
      exact (Nat.dvd_add_iff_left h2).mpr hdvd
    obtain ⟨n, hn⟩ := H _ hadm'
    refine ⟨B + 1 + n, by omega, ?_⟩
    intro a ha
    have := hn (a + (B + 1)) (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    rwa [show a + (B + 1 + n) = a + (B + 1) + n by ring]
  · intro H offsets hadm
    obtain ⟨n, _, hn⟩ := H offsets hadm 0
    exact ⟨n, hn⟩
