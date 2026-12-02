import SeventeenDeficitCore
import SeventeenLeafStates

/-! Exact multiplicative upper bound for decision-tree leaf 233. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required233 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(31,2),(37,4),(61,4),(173,4),(181,4),(439,2),(557,4)]
private def bonus233 : List (ℕ×ℕ) := []

theorem deficit233 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed233) (hx : Avoid n excluded233) : False := by
  apply deficit_of_tables h cap hf hx required233 bonus233 1 6382664688540241920
  case req =>
    intro p pm
    simp [keys, required233] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    exact small_unit
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit233

/- Exact multiplicative upper bound for decision-tree leaf 239. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required239 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(31,2),(37,4),(61,4),(89,4),(181,4),(479,2),(1289,2)]
private def bonus239 : List (ℕ×ℕ) := []

theorem deficit239 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed239) (hx : Avoid n excluded239) : False := by
  apply deficit_of_tables h cap hf hx required239 bonus239 1 7598776224136581120
  case req =>
    intro p pm
    simp [keys, required239] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    exact small_unit
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit239

/- Exact multiplicative upper bound for decision-tree leaf 241. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required241 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(31,2),(37,4),(61,4),(149,4),(181,4),(491,2),(809,2)]
private def bonus241 : List (ℕ×ℕ) := []

theorem deficit241 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed241) (hx : Avoid n excluded241) : False := by
  apply deficit_of_tables h cap hf hx required241 bonus241 1 7984275632479211520
  case req =>
    intro p pm
    simp [keys, required241] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    exact small_unit
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit241

/- Exact multiplicative upper bound for decision-tree leaf 243. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required243 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(31,2),(37,4),(61,4),(181,4),(281,4),(461,4),(509,2)]
private def bonus243 : List (ℕ×ℕ) := []

theorem deficit243 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed243) (hx : Avoid n excluded243) : False := by
  apply deficit_of_tables h cap hf hx required243 bonus243 1 8580408738163691520
  case req =>
    intro p pm
    simp [keys, required243] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    exact small_unit
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit243

/- Exact multiplicative upper bound for decision-tree leaf 256. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required256 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(41,2),(59,2),(61,4),(79,2),(181,4),(1741,2),(3121,2)]
private def bonus256 : List (ℕ×ℕ) := []

theorem deficit256 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed256) (hx : Avoid n excluded256) : False := by
  apply deficit_of_tables h cap hf hx required256 bonus256 1 1258560757323696906240
  case req =>
    intro p pm
    simp [keys, required256] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    exact small_unit
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit256
