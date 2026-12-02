import SeventeenDeficitCore
import SeventeenLeafStates

/-! Exact multiplicative upper bound for decision-tree leaf 258. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required258 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(41,2),(59,2),(61,4),(89,2),(181,2),(233,4),(1741,2)]
private def bonus258 : List (ℕ×ℕ) := []

theorem deficit258 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed258) (hx : Avoid n excluded258) : False := by
  apply deficit_of_tables h cap hf hx required258 bonus258 1 1597295469323666595840
  case req =>
    intro p pm
    simp [keys, required258] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    exact small_unit
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit258

/- Exact multiplicative upper bound for decision-tree leaf 260. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required260 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(41,2),(59,2),(61,4),(101,2),(181,2),(1741,2),(5101,2)]
private def bonus260 : List (ℕ×ℕ) := []

theorem deficit260 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed260) (hx : Avoid n excluded260) : False := by
  apply deficit_of_tables h cap hf hx required260 bonus260 1 2057006864180768317440
  case req =>
    intro p pm
    simp [keys, required260] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    exact small_unit
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit260

/- Exact multiplicative upper bound for decision-tree leaf 262. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required262 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(41,2),(59,2),(61,4),(109,2),(181,2),(457,3),(1741,2)]
private def bonus262 : List (ℕ×ℕ) := []

theorem deficit262 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed262) (hx : Avoid n excluded262) : False := by
  apply deficit_of_tables h cap hf hx required262 bonus262 1 2395741576180738007040
  case req =>
    intro p pm
    simp [keys, required262] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    exact small_unit
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit262

/- Exact multiplicative upper bound for decision-tree leaf 314. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required314 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(41,2),(61,4),(71,2),(79,2),(181,2),(2521,2),(3121,2)]
private def bonus314 : List (ℕ×ℕ) := []

theorem deficit314 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed314) (hx : Avoid n excluded314) : False := by
  apply deficit_of_tables h cap hf hx required314 bonus314 1 1822419109255048765440
  case req =>
    intro p pm
    simp [keys, required314] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    exact small_unit
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit314
