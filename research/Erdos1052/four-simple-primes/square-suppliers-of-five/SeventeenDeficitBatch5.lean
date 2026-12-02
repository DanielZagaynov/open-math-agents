import SeventeenDeficitBlocks
import SeventeenLeafStates

/-! Exact multiplicative upper bound for decision-tree leaf 288. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required288 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(41,2),(61,2),(79,2),(181,4),(1861,2),(3121,2)]
private def bonus288 : List (ℕ×ℕ) := []

theorem deficit288 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed288) (hx : Avoid n excluded288) : False := by
  apply deficit_of_tables h cap hf hx required288 bonus288 39601 1345308196082366423040
  case req =>
    intro p pm
    simp [keys, required288] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    apply small_from_blocks (Or.inr ?_)
    simp only [pblocks,List.all_cons,List.all_nil,Bool.and_eq_true]
    repeat' constructor
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit288

/- Exact multiplicative upper bound for decision-tree leaf 304. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required304 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(41,2),(61,2),(89,2),(181,2),(233,4),(1861,2)]
private def bonus304 : List (ℕ×ℕ) := []

theorem deficit304 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed304) (hx : Avoid n excluded304) : False := by
  apply deficit_of_tables h cap hf hx required304 bonus304 36481 1707390504544137584640
  case req =>
    intro p pm
    simp [keys, required304] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    apply small_from_blocks (Or.inr ?_)
    simp only [pblocks,List.all_cons,List.all_nil,Bool.and_eq_true]
    repeat' constructor
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit304

/- Exact multiplicative upper bound for decision-tree leaf 308. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required308 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(41,2),(61,2),(101,2),(181,2),(1861,2),(5101,2)]
private def bonus308 : List (ℕ×ℕ) := []

theorem deficit308 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed308) (hx : Avoid n excluded308) : False := by
  apply deficit_of_tables h cap hf hx required308 bonus308 17161 2198787923170827018240
  case req =>
    intro p pm
    simp [keys, required308] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    apply small_from_blocks (Or.inr ?_)
    simp only [pblocks,List.all_cons,List.all_nil,Bool.and_eq_true]
    repeat' constructor
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit308

/- Exact multiplicative upper bound for decision-tree leaf 310. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required310 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(41,2),(61,2),(109,2),(181,2),(457,3),(1861,2)]
private def bonus310 : List (ℕ×ℕ) := []

theorem deficit310 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed310) (hx : Avoid n excluded310) : False := by
  apply deficit_of_tables h cap hf hx required310 bonus310 17161 2560870231632598179840
  case req =>
    intro p pm
    simp [keys, required310] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    apply small_from_blocks (Or.inr ?_)
    simp only [pblocks,List.all_cons,List.all_nil,Bool.and_eq_true]
    repeat' constructor
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit310

/- Exact multiplicative upper bound for decision-tree leaf 311. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven

private def required311 : List (ℕ×ℕ) := [(11,2),(17,2),(19,2),(29,4),(41,2),(61,2),(181,2),(1861,2)]
private def bonus311 : List (ℕ×ℕ) := [(131,2),(139,2)]

theorem deficit311 {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    (hf : Exact n fixed311) (hx : Avoid n excluded311) : False := by
  apply deficit_of_tables h cap hf hx required311 bonus311 22201 215525183608197120
  case req =>
    intro p pm
    simp [keys, required311] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by norm_num1,by decide +kernel⟩
  case small =>
    apply small_from_blocks (Or.inr ?_)
    simp only [pblocks,List.all_cons,List.all_nil,Bool.and_eq_true]
    repeat' constructor
  all_goals decide +kernel

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit311
