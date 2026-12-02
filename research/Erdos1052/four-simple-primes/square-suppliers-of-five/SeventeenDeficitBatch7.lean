import SeventeenDeficitBlocks
import SeventeenLeafStates

/-! Exact multiplicative upper bound for decision-tree leaf 323. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required323 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(61,2),(181,2)]
private def bonus323 : List (ℕ×ℕ) := [(71,2),(79,2),(89,2),(101,2)]

theorem deficit323 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed323) (hx : Avoid n excluded323) : False := by
  apply deficit_of_tables h cap hf hx required323 bonus323 11881 34426721280
  case req =>
    intro p pm
    simp [keys, required323] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    apply small_from_blocks (Or.inr ?_)
    simp only [pblocks,List.all_cons,List.all_nil,Bool.and_eq_true]
    repeat' constructor
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit323

