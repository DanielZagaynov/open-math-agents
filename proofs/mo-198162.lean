import OMAStatements.S_mo_198162
import Mathlib

open OMA.S_mo_198162 OMA.S_mo_198162.Tree

theorem OMA.h198_nil (t : S_mo_198162.Tree) : leavesAt t [] = nodes t + 1 := by
  cases t <;> rfl

theorem OMA.h198_leaf_cons (b : Bool) (w : List Bool) : leavesAt leaf (b :: w) = 0 := by
  rfl

theorem OMA.h198_fork_cons (l r : S_mo_198162.Tree) (b : Bool) (w : List Bool) :
    leavesAt (fork l r) (b :: w) = leavesAt (if b then r else l) w := by
  rfl

theorem OMA.h198_below_leaf (b : S_mo_198162.Tree) : below leaf b := by
  intro w
  cases w with
  | nil => rw [OMA.h198_nil, OMA.h198_nil]; simp [nodes]
  | cons c w => rw [OMA.h198_leaf_cons]; exact Nat.zero_le _

theorem OMA.h198_fits_iff_below : ∀ (a b : S_mo_198162.Tree), fits a b = true ↔ below a b := by
  intro a
  induction a with
  | leaf => intro b; simp [fits, OMA.h198_below_leaf]
  | fork a1 a2 ih1 ih2 =>
    intro b
    cases b with
    | leaf =>
      constructor
      · intro h; simp [fits] at h
      · intro h
        have h0 := h []
        rw [OMA.h198_nil, OMA.h198_nil] at h0
        simp only [nodes] at h0
        omega
    | fork b1 b2 =>
      simp only [fits, Bool.and_eq_true, ih1, ih2]
      constructor
      · rintro ⟨h1, h2⟩ w
        cases w with
        | nil =>
          have e1 := h1 []
          have e2 := h2 []
          rw [OMA.h198_nil, OMA.h198_nil] at e1 e2
          rw [OMA.h198_nil, OMA.h198_nil]
          simp only [nodes]
          omega
        | cons c w =>
          rw [OMA.h198_fork_cons, OMA.h198_fork_cons]
          cases c
          · exact h1 w
          · exact h2 w
      · intro h
        constructor
        · intro w
          have h0 := h (false :: w)
          rw [OMA.h198_fork_cons, OMA.h198_fork_cons] at h0
          exact h0
        · intro w
          have h0 := h (true :: w)
          rw [OMA.h198_fork_cons, OMA.h198_fork_cons] at h0
          exact h0

theorem OMA.h198_belowL (l1 l2 r : S_mo_198162.Tree) (hm : monotoneTree (fork l1 l2)) :
    below (fork l1 l2) (fork (fork l1 l2) r) ↔ below l2 r := by
  constructor
  · intro h w
    have h0 := h (true :: w)
    rw [OMA.h198_fork_cons, OMA.h198_fork_cons] at h0
    exact h0
  · intro h w
    cases w with
    | nil =>
      rw [OMA.h198_nil, OMA.h198_nil]
      simp only [nodes]
      omega
    | cons c w =>
      rw [OMA.h198_fork_cons, OMA.h198_fork_cons]
      cases c
      · have h1 : below l1 (fork l1 l2) := hm.2.2.1
        exact h1 w
      · exact h w

theorem OMA.h198_belowR (r1 r2 l : S_mo_198162.Tree) (hm : monotoneTree (fork r1 r2)) :
    below (fork r1 r2) (fork l (fork r1 r2)) ↔ below r1 l := by
  constructor
  · intro h w
    have h0 := h (false :: w)
    rw [OMA.h198_fork_cons, OMA.h198_fork_cons] at h0
    exact h0
  · intro h w
    cases w with
    | nil =>
      rw [OMA.h198_nil, OMA.h198_nil]
      simp only [nodes]
      omega
    | cons c w =>
      rw [OMA.h198_fork_cons, OMA.h198_fork_cons]
      cases c
      · exact h w
      · have h1 : below r2 (fork r1 r2) := hm.2.2.2
        exact h1 w

theorem OMA.h198_mono_fork (l r : S_mo_198162.Tree) (hl : monotoneTree l) (hr : monotoneTree r) :
    monotoneTree (fork l r) ↔ compatible l r = true := by
  have key : monotoneTree (fork l r) ↔ (below l (fork l r) ∧ below r (fork l r)) := by
    constructor
    · intro h; exact ⟨h.2.2.1, h.2.2.2⟩
    · intro h; exact ⟨hl, hr, h.1, h.2⟩
  rw [key]
  cases l with
  | leaf =>
    cases r with
    | leaf =>
      have e : compatible leaf leaf = true := rfl
      rw [e]
      exact ⟨fun _ => rfl, fun _ => ⟨OMA.h198_below_leaf _, OMA.h198_below_leaf _⟩⟩
    | fork r1 r2 =>
      have e : compatible leaf (fork r1 r2) = fits r1 leaf := by simp [compatible]
      rw [e, OMA.h198_fits_iff_below, ← OMA.h198_belowR r1 r2 leaf hr]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨OMA.h198_below_leaf _, h⟩
  | fork l1 l2 =>
    cases r with
    | leaf =>
      have e : compatible (fork l1 l2) leaf = fits l2 leaf := by simp [compatible]
      rw [e, OMA.h198_fits_iff_below, ← OMA.h198_belowL l1 l2 leaf hl]
      constructor
      · intro h; exact h.1
      · intro h; exact ⟨h, OMA.h198_below_leaf _⟩
    | fork r1 r2 =>
      have e : compatible (fork l1 l2) (fork r1 r2)
          = (fits l2 (fork r1 r2) && fits r1 (fork l1 l2)) := by simp [compatible]
      rw [e, Bool.and_eq_true, OMA.h198_fits_iff_below, OMA.h198_fits_iff_below,
        ← OMA.h198_belowL l1 l2 (fork r1 r2) hl, ← OMA.h198_belowR r1 r2 (fork l1 l2) hr]

theorem OMA.h198_mem_level : ∀ (k : ℕ) (t : S_mo_198162.Tree),
    t ∈ level k ↔ (nodes t = k ∧ monotoneTree t) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro t
    cases k with
    | zero =>
      rw [level]
      cases t with
      | leaf => simp [nodes, monotoneTree]
      | fork l r => simp [nodes]
    | succ k =>
      rw [level]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_filter, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨i, l, r, ⟨⟨hl, hr⟩, hc⟩, rfl⟩
        have hi := i.isLt
        rw [ih i.val (by omega)] at hl
        rw [ih (k - i.val) (by omega)] at hr
        refine ⟨?_, ?_⟩
        · simp only [nodes]; omega
        · exact (OMA.h198_mono_fork l r hl.2 hr.2).2 hc
      · rintro ⟨hn, hm⟩
        cases t with
        | leaf => simp [nodes] at hn
        | fork l r =>
          simp only [nodes] at hn
          have hml : monotoneTree l := hm.1
          have hmr : monotoneTree r := hm.2.1
          refine ⟨⟨nodes l, by omega⟩, l, r, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
          · rw [ih (nodes l) (by omega)]; exact ⟨rfl, hml⟩
          · rw [ih (k - nodes l) (by omega)]; exact ⟨by omega, hmr⟩
          · exact (OMA.h198_mono_fork l r hml hmr).1 hm

theorem OMA.solution : type_of% @OMA.S_mo_198162.main := by
  intro n hn
  have h : ∀ t : S_mo_198162.Tree, (nodes t + 1 = n ∧ monotoneTree t) ↔ t ∈ level (n - 1) := by
    intro t
    rw [OMA.h198_mem_level]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight h)]
  simp
