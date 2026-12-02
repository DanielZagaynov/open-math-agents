import SeventeenDeficitBlocks
import SeventeenLeafStates

/-! Exact multiplicative upper bound for decision-tree leaf 315. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required315 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(41,2),(61,4),(71,2),(181,2),(2521,2)]
private def bonus315 : List (ℕ×ℕ) := [(89,2)]

theorem deficit315 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed315) (hx : Avoid n excluded315) : False := by
  apply deficit_of_tables h cap hf hx required315 bonus315 10201 291960767262904320
  case req =>
    intro p pm
    simp [keys, required315] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    apply small_from_blocks (Or.inr ?_)
    simp only [pblocks,List.all_cons,List.all_nil,Bool.and_eq_true]
    repeat' constructor
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit315

/- Exact multiplicative upper bound for decision-tree leaf 317. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required317 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(41,2),(61,4),(79,2),(181,2),(3121,2)]
private def bonus317 : List (ℕ×ℕ) := [(89,2)]

theorem deficit317 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed317) (hx : Avoid n excluded317) : False := by
  apply deficit_of_tables h cap hf hx required317 bonus317 10201 361447661494456320
  case req =>
    intro p pm
    simp [keys, required317] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    apply small_from_blocks (Or.inr ?_)
    simp only [pblocks,List.all_cons,List.all_nil,Bool.and_eq_true]
    repeat' constructor
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit317

/- Exact multiplicative upper bound for decision-tree leaf 318. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required318 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(41,2),(61,4),(181,2)]
private def bonus318 : List (ℕ×ℕ) := [(89,2),(101,2),(109,2)]

theorem deficit318 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed318) (hx : Avoid n excluded318) : False := by
  apply deficit_of_tables h cap hf hx required318 bonus318 17161 57905745192960
  case req =>
    intro p pm
    simp [keys, required318] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    apply small_from_blocks (Or.inr ?_)
    simp only [pblocks,List.all_cons,List.all_nil,Bool.and_eq_true]
    repeat' constructor
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit318

/- Exact multiplicative upper bound for decision-tree leaf 321. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required321 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(59,2),(61,2),(181,2),(1741,2),(1861,2)]
private def bonus321 : List (ℕ×ℕ) := [(71,2)]

theorem deficit321 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed321) (hx : Avoid n excluded321) : False := by
  apply deficit_of_tables h cap hf hx required321 bonus321 6241 446170445495685120
  case req =>
    intro p pm
    simp [keys, required321] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    apply small_from_blocks (Or.inr ?_)
    simp only [pblocks,List.all_cons,List.all_nil,Bool.and_eq_true]
    repeat' constructor
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit321

/- Exact multiplicative upper bound for decision-tree leaf 322. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required322 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(59,2),(61,4),(181,2),(1741,2)]
private def bonus322 : List (ℕ×ℕ) := [(71,2),(79,2)]

theorem deficit322 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed322) (hx : Avoid n excluded322) : False := by
  apply deficit_of_tables h cap hf hx required322 bonus322 7921 119873843496960
  case req =>
    intro p pm
    simp [keys, required322] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    apply small_from_blocks (Or.inr ?_)
    simp only [pblocks,List.all_cons,List.all_nil,Bool.and_eq_true]
    repeat' constructor
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit322
