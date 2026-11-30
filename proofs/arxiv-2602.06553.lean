import OMAStatements.S_arxiv_2602_06553
import Mathlib

open OMA.S_arxiv_2602_06553 in
theorem OMA.rb_anti {d : ℕ} (rank : ℕ → Lex (Fin d → ℕ)) :
    Antitone (runningBest rank) := by
  apply antitone_nat_of_succ_le
  intro n
  show min (runningBest rank n) (rank (n + 1)) ≤ runningBest rank n
  exact min_le_left _ _

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_06553.main := by
  intro d rank
  have anti := OMA.rb_anti rank
  refine ⟨fun k m => ⟨fun h => ?_, fun ⟨j, hkj, hjm, hlt⟩ => ?_⟩, fun m => ?_⟩
  · induction m with
    | zero => exact absurd h (lt_irrefl _)
    | succ m ih =>
      by_cases h2 : OMA.S_arxiv_2602_06553.runningBest rank (k + m) <
          OMA.S_arxiv_2602_06553.runningBest rank k
      · obtain ⟨j, h1, h3, h4⟩ := ih h2
        exact ⟨j, h1, by omega, h4⟩
      · have heq : OMA.S_arxiv_2602_06553.runningBest rank (k + m) =
            OMA.S_arxiv_2602_06553.runningBest rank k :=
          le_antisymm (anti (by omega)) (not_lt.mp h2)
        refine ⟨k + (m + 1), by omega, le_refl _, ?_⟩
        have : k + (m + 1) - 1 = k + m := by omega
        rw [this, heq]
        exact h
  · exact lt_of_le_of_lt (anti hjm) (lt_of_lt_of_le hlt (anti (by omega)))
  · obtain ⟨x, ⟨k0, rfl⟩, hmin⟩ := (wellFounded_lt (α := Lex (Fin d → ℕ))).has_min
      (Set.range (OMA.S_arxiv_2602_06553.runningBest rank)) ⟨_, 0, rfl⟩
    exact ⟨k0, not_lt.mp (hmin _ ⟨k0 + m, rfl⟩)⟩
