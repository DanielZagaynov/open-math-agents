import SeventeenDeficitBlocks
import SeventeenLeafStates

/-! Exact multiplicative upper bound for decision-tree leaf 121. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required121 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,6),(31,2),(37,4),(61,4),(181,4),(331,2),(1889,2)]
private def bonus121 : List (ℕ×ℕ) := []

theorem deficit121 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed121) (hx : Avoid n excluded121) : False := by
  apply deficit_of_tables h cap hf hx required121 bonus121 737881 3628529740277944320
  case req =>
    intro p pm
    simp [keys, required121] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    apply small_from_blocks (Or.inr ?_)
    simp only [pblocks,List.all_cons,List.all_nil,Bool.and_eq_true]
    repeat' constructor
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit121

/- Exact multiplicative upper bound for decision-tree leaf 165. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required165 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(31,2),(37,4),(61,4),(181,4),(349,2),(60901,2)]
private def bonus165 : List (ℕ×ℕ) := []

theorem deficit165 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed165) (hx : Avoid n excluded165) : False := by
  apply deficit_of_tables h cap hf hx required165 bonus165 434281 4033900252143390720
  case req =>
    intro p pm
    simp [keys, required165] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    apply small_from_blocks (Or.inr ?_)
    simp only [pblocks,List.all_cons,List.all_nil,Bool.and_eq_true]
    repeat' constructor
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit165

/- Exact multiplicative upper bound for decision-tree leaf 191. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required191 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(31,2),(37,4),(61,4),(181,4),(379,2),(71821,2)]
private def bonus191 : List (ℕ×ℕ) := []

theorem deficit191 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed191) (hx : Avoid n excluded191) : False := by
  apply deficit_of_tables h cap hf hx required191 bonus191 279841 4757208420373893120
  case req =>
    intro p pm
    simp [keys, required191] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    apply small_from_blocks (Or.inr ?_)
    simp only [pblocks,List.all_cons,List.all_nil,Bool.and_eq_true]
    repeat' constructor
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit191

/- Exact multiplicative upper bound for decision-tree leaf 213. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required213 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(31,2),(37,4),(61,4),(181,4),(389,2),(2609,2)]
private def bonus213 : List (ℕ×ℕ) := []

theorem deficit213 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed213) (hx : Avoid n excluded213) : False := by
  apply deficit_of_tables h cap hf hx required213 bonus213 271441 5011558545465937920
  case req =>
    intro p pm
    simp [keys, required213] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    apply small_from_blocks (Or.inr ?_)
    simp only [pblocks,List.all_cons,List.all_nil,Bool.and_eq_true]
    repeat' constructor
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit213

/- Exact multiplicative upper bound for decision-tree leaf 227. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required227 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(31,2),(37,4),(61,4),(181,4),(409,2),(83641,2)]
private def bonus227 : List (ℕ×ℕ) := []

theorem deficit227 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed227) (hx : Avoid n excluded227) : False := by
  apply deficit_of_tables h cap hf hx required227 bonus227 229441 5540129899172843520
  case req =>
    intro p pm
    simp [keys, required227] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    apply small_from_blocks (Or.inr ?_)
    simp only [pblocks,List.all_cons,List.all_nil,Bool.and_eq_true]
    repeat' constructor
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit227
