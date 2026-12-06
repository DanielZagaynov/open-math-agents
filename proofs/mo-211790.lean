import OMAStatements.S_mo_211790
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_211790.main := by
  intro n w m i₀ hm hw hle
  refine ⟨?_, ?_⟩
  · intro x hx hs
    have hx1 : ∀ i, x i ≤ 1 := by
      intro i
      have h1 : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
        Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j))
          (Finset.mem_univ i)
      nlinarith [hx i]
    calc m = ∑ i, m * x i ^ 2 := by rw [← Finset.mul_sum, hs, mul_one]
      _ ≤ ∑ i, w i * x i := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith [mul_nonneg hm (mul_nonneg (hx i) (sub_nonneg.mpr (hx1 i))),
          mul_le_mul_of_nonneg_right (hle i) (hx i)]
  · refine ⟨Pi.single i₀ 1, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = i₀
      · subst h; simp
      · simp [Pi.single_apply, h]
    · simp [Pi.single_apply]
    · simp [Pi.single_apply, hw]
