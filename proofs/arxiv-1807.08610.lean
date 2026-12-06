import OMAStatements.S_arxiv_1807_08610
import Mathlib

open OMA.S_arxiv_1807_08610

theorem OMA.wsymm (S : Steps) : ∀ n x y, walks S n x y = walks S n y x := by
  intro n; induction n with
  | zero => intro x y; rw [walks, walks]; by_cases h : x = 0 ∧ y = 0 <;> by_cases h' : y = 0 ∧ x = 0 <;> simp only [h, h', if_true, if_false] <;> omega
  | succ n ih =>
    intro x y; rw [walks, walks]
    rw [ih (x-1) (y-1), ih (x+1) (y+1), ih (x-1) y, ih x (y-1), ih (x+1) y, ih x (y+1)]
    by_cases h : x < 0 ∧ y < 0 <;> by_cases h' : y < 0 ∧ x < 0 <;> simp only [h, h', if_true, if_false] <;> first | ring | omega

theorem OMA.wneg (S : Steps) (n : ℕ) (x y : ℤ) (h : x < 0 ∧ y < 0) : walks S n x y = 0 := by
  cases n with
  | zero => rw [walks]; rw [if_neg]; omega
  | succ n => rw [walks]; rw [if_pos h]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_08610.main := by
  intro S x y
  constructor
  · have h0 : walks S 0 x y = if x = 0 ∧ y = 0 then 1 else 0 := rfl
    simp only [lower, diag, h0]; split_ifs <;> omega
  · intro n
    show 2 * lower (walks S (n+1)) x y + diag (walks S (n+1)) x y = flag S.ne * (2 * lower (walks S n) (x-1) (y-1) + diag (walks S n) (x-1) (y-1)) + flag S.sw * (2 * lower (walks S n) (x+1) (y+1) + diag (walks S n) (x+1) (y+1) - 2 * axis (walks S n) (x+1) (y+1) - origin (walks S n) (x+1) (y+1)) + 2 * flag S.en * (lower (walks S n) (x-1) y + lower (walks S n) x (y-1) + diag (walks S n) (x-1) y) + 2 * flag S.ws * (lower (walks S n) (x+1) y + lower (walks S n) x (y+1) + diag (walks S n) x (y+1) - axis (walks S n) (x+1) y)
    unfold lower diag axis origin
    have hs := OMA.wsymm S n
    have hn := OMA.wneg S n
    have h1 : walks S (n+1) x y = if x < 0 ∧ y < 0 then 0 else
      flag S.ne * walks S n (x-1) (y-1) + flag S.sw * walks S n (x+1) (y+1) +
      flag S.en * (walks S n (x-1) y + walks S n x (y-1)) +
      flag S.ws * (walks S n (x+1) y + walks S n x (y+1)) := rfl
    rw [h1]
    generalize walks S n = f at hs hn ⊢
    rcases (show x ≤ -2 ∨ x = -1 ∨ x = 0 ∨ x ≥ 1 by omega) with hx|hx|hx|hx <;>
    rcases (show y - x ≤ -2 ∨ y - x = -1 ∨ y = x ∨ y - x = 1 ∨ y - x ≥ 2 by omega) with hd|hd|hd|hd|hd <;>
    rcases (show y ≤ -2 ∨ y = -1 ∨ y = 0 ∨ y ≥ 1 by omega) with hy|hy|hy|hy <;>
    (try omega) <;>
    simp (disch := omega) only [if_pos, if_neg] <;>
    (try simp (disch := omega) only [hn, mul_zero, add_zero, zero_add, sub_zero, sub_self]) <;>
    (try ring1) <;>
    (obtain rfl : y = x := by omega) <;>
    (try rw [hs (y-1) y]) <;>
    (try rw [hs y (y+1)]) <;>
    (try ring1) <;>
    (try subst hx) <;>
    first | ring1 | norm_num
