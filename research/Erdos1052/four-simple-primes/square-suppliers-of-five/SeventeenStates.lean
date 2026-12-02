import SeventeenLedger
import RepeatBonus

/-! Positive and negative exponent decisions for the finite eleven-repeat analysis. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven Erdos1052SeventeenLedger

def Exact (n : ℕ) (F : List (ℕ × ℕ)) : Prop := ∀ z ∈ F, n.factorization z.1 = z.2

def Avoid (n : ℕ) (N : List (ℕ × ℕ)) : Prop := ∀ z ∈ N, n.factorization z.1 ≠ z.2

theorem exact_cons {n p e : ℕ} {F : List (ℕ × ℕ)} (h : Exact n F)
    (yes : n.factorization p=e) : Exact n ((p,e)::F) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hm
  · exact yes
  · exact h z hm

theorem avoid_cons {n p e : ℕ} {N : List (ℕ × ℕ)} (h : Avoid n N)
    (no : n.factorization p≠e) : Avoid n ((p,e)::N) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hm
  · exact no
  · exact h z hm

end Erdos1052SeventeenStates
