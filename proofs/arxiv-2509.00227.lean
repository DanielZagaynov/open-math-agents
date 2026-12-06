import OMAStatements.S_arxiv_2509_00227
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_00227.main := by
  intro m n G
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ i, ∑ j, G i j := ⟨_, rfl⟩
  let f : (Σ q : Fin (T+1), (Fin m → Fin q → Fin (T+1)) × (Fin q → Fin n → Fin (T+1))) →
      (Σ q : ℕ, Matrix (Fin m) (Fin q) ℕ × Matrix (Fin q) (Fin n) ℕ) :=
    fun p => ⟨p.1, (Matrix.of fun i l => (p.2.1 i l : ℕ), Matrix.of fun l j => (p.2.2 l j : ℕ))⟩
  apply (Set.finite_range f).subset
  rintro ⟨q, X, Y⟩ ⟨hG, ⟨hX1, hX2⟩, ⟨hY1, hY2⟩⟩
  simp only at hG hX1 hX2 hY1 hY2
  have hGij : ∀ i j, G i j = ∑ l, X i l * Y l j := by
    intro i j; rw [← hG]; rfl
  have hGle : ∀ i j, G i j ≤ T := by
    intro i j
    rw [hT]
    exact (Finset.single_le_sum (f := fun j => G i j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, G i j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  choose il hil using hX2
  choose jl hjl using hY1
  have hXle : ∀ i l, X i l ≤ T := by
    intro i l
    calc X i l ≤ X i l * Y l (jl l) := Nat.le_mul_of_pos_right _ (hjl l)
    _ ≤ ∑ l', X i l' * Y l' (jl l) :=
        Finset.single_le_sum (f := fun l' => X i l' * Y l' (jl l)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ l)
    _ = G i (jl l) := (hGij _ _).symm
    _ ≤ T := hGle _ _
  have hYle : ∀ l j, Y l j ≤ T := by
    intro l j
    calc Y l j ≤ X (il l) l * Y l j := Nat.le_mul_of_pos_left _ (hil l)
    _ ≤ ∑ l', X (il l) l' * Y l' j :=
        Finset.single_le_sum (f := fun l' => X (il l) l' * Y l' j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ l)
    _ = G (il l) j := (hGij _ _).symm
    _ ≤ T := hGle _ _
  have hq : q ≤ T := by
    calc q = ∑ _l : Fin q, 1 := by simp
    _ ≤ ∑ l, X (il l) l * Y l (jl l) :=
        Finset.sum_le_sum fun l _ => Nat.mul_pos (hil l) (hjl l)
    _ ≤ ∑ l, ∑ i, ∑ j, X i l * Y l j := by
        apply Finset.sum_le_sum
        intro l _
        exact (Finset.single_le_sum (f := fun j => X (il l) l * Y l j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (jl l))).trans
          (Finset.single_le_sum (f := fun i => ∑ j, X i l * Y l j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (il l)))
    _ = ∑ i, ∑ j, ∑ l, X i l * Y l j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = T := by rw [hT]; simp only [hGij]
  refine ⟨⟨⟨q, by omega⟩, (fun i l => ⟨X i l, by have := hXle i l; omega⟩,
    fun l j => ⟨Y l j, by have := hYle l j; omega⟩)⟩, ?_⟩
  rfl
