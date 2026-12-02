import SeventeenDeficitCore
import SeventeenLeafStates

/-! Exact multiplicative upper bound for decision-tree leaf 45. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required45 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(31,2),(37,4),(61,4),(137,4),(181,4),(311,2),(353,4)]
private def bonus45 : List (ℕ×ℕ) := []

theorem deficit45 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed45) (hx : Avoid n excluded45) : False := by
  apply deficit_of_tables h cap hf hx required45 bonus45 1 3203288124889681920
  case req =>
    intro p pm
    simp [keys, required45] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    exact small_unit
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit45

/- Exact multiplicative upper bound for decision-tree leaf 120. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required120 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(31,2),(37,4),(61,4),(181,4),(331,2),(1889,2),(353641,2)]
private def bonus120 : List (ℕ×ℕ) := []

theorem deficit120 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed120) (hx : Avoid n excluded120) : False := by
  apply deficit_of_tables h cap hf hx required120 bonus120 1 2566393771763265014538240
  case req =>
    intro p pm
    simp [keys, required120] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    exact small_unit
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit120

/- Exact multiplicative upper bound for decision-tree leaf 215. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required215 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(31,2),(37,4),(41,4),(53,4),(61,4),(181,4),(401,2)]
private def bonus215 : List (ℕ×ℕ) := []

theorem deficit215 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed215) (hx : Avoid n excluded215) : False := by
  apply deficit_of_tables h cap hf hx required215 bonus215 1 5325521981126430720
  case req =>
    intro p pm
    simp [keys, required215] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    exact small_unit
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit215

/- Exact multiplicative upper bound for decision-tree leaf 229. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required229 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(31,2),(37,4),(41,4),(61,4),(181,4),(419,2),(2141,2)]
private def bonus229 : List (ℕ×ℕ) := []

theorem deficit229 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed229) (hx : Avoid n excluded229) : False := by
  apply deficit_of_tables h cap hf hx required229 bonus229 1 5814351127787704320
  case req =>
    intro p pm
    simp [keys, required229] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    exact small_unit
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit229

/- Exact multiplicative upper bound for decision-tree leaf 231. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required231 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(31,2),(37,4),(61,4),(181,4),(293,4),(317,4),(431,2)]
private def bonus231 : List (ℕ×ℕ) := []

theorem deficit231 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed231) (hx : Avoid n excluded231) : False := by
  apply deficit_of_tables h cap hf hx required231 bonus231 1 6152159887675576320
  case req =>
    intro p pm
    simp [keys, required231] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    exact small_unit
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit231
