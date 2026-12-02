import SeventeenDeficitBlocks
import SeventeenLeafStates

/-! Exact multiplicative upper bound for decision-tree leaf 235. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required235 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(31,2),(37,4),(61,4),(181,4),(449,2),(100801,2)]
private def bonus235 : List (ℕ×ℕ) := []

theorem deficit235 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed235) (hx : Avoid n excluded235) : False := by
  apply deficit_of_tables h cap hf hx required235 bonus235 212521 6676757020677918720
  case req =>
    intro p pm
    simp [keys, required235] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    apply small_from_blocks (Or.inr ?_)
    simp only [pblocks,List.all_cons,List.all_nil,Bool.and_eq_true]
    repeat' constructor
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit235

/- Exact multiplicative upper bound for decision-tree leaf 237. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required237 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(31,2),(37,4),(61,4),(181,4),(461,2),(106261,2)]
private def bonus237 : List (ℕ×ℕ) := []

theorem deficit237 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed237) (hx : Avoid n excluded237) : False := by
  apply deficit_of_tables h cap hf hx required237 bonus237 229441 7038411104793169920
  case req =>
    intro p pm
    simp [keys, required237] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    apply small_from_blocks (Or.inr ?_)
    simp only [pblocks,List.all_cons,List.all_nil,Bool.and_eq_true]
    repeat' constructor
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit237

/- Exact multiplicative upper bound for decision-tree leaf 245. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required245 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(31,2),(37,4),(61,4),(181,4),(521,2),(135721,2)]
private def bonus245 : List (ℕ×ℕ) := []

theorem deficit245 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed245) (hx : Avoid n excluded245) : False := by
  apply deficit_of_tables h cap hf hx required245 bonus245 279841 8989753470733701120
  case req =>
    intro p pm
    simp [keys, required245] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    apply small_from_blocks (Or.inr ?_)
    simp only [pblocks,List.all_cons,List.all_nil,Bool.and_eq_true]
    repeat' constructor
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit245

/- Exact multiplicative upper bound for decision-tree leaf 246. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required246 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(31,2),(37,4),(61,4),(181,4)]
private def bonus246 : List (ℕ×ℕ) := [(23,4),(67,3)]

theorem deficit246 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed246) (hx : Avoid n excluded246) : False := by
  apply deficit_of_tables h cap hf hx required246 bonus246 323761 33118505871360
  case req =>
    intro p pm
    simp [keys, required246] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    apply small_from_blocks (Or.inr ?_)
    simp only [pblocks,List.all_cons,List.all_nil,Bool.and_eq_true]
    repeat' constructor
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit246

/- Exact multiplicative upper bound for decision-tree leaf 263. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required263 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(41,2),(59,2),(61,4),(181,2),(1741,2)]
private def bonus263 : List (ℕ×ℕ) := [(131,2)]

theorem deficit263 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed263) (hx : Avoid n excluded263) : False := by
  apply deficit_of_tables h cap hf hx required263 bonus263 19321 201627804761886720
  case req =>
    intro p pm
    simp [keys, required263] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    apply small_from_blocks (Or.inr ?_)
    simp only [pblocks,List.all_cons,List.all_nil,Bool.and_eq_true]
    repeat' constructor
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit263
