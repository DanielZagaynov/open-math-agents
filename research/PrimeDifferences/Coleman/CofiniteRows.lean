import OMAStatements.S_mse_1022617

namespace ColemanRows
open OMA.S_mse_1022617

private theorem has_difference {a : ℕ → Option ℕ} {i x : ℕ} (hi : a i=some x)
    (ex : ∃ j, i<j ∧ ∃ w, a j=some w ∧ x≤w) :
    ∃ v, nextRow a i=some v := by
  classical
  obtain ⟨w,entry,_⟩ := (Nat.find_spec ex).2
  exact ⟨w-x,by simp [nextRow,hi,ex,entry]⟩

/-- All but finitely many entries of a row survive as long as the input row
has only finitely many absent entries. Two successive new absences force a
strict decrease between the old values at their indices. -/
theorem cofinite_preserved (a : ℕ → Option ℕ)
    (ha : ∃ N, ∀ i≥N, ∃ v, a i=some v) :
    ∃ N, ∀ i≥N, ∃ v, nextRow a i=some v := by
  classical
  obtain ⟨N,hN⟩ := ha
  by_contra! fails
  have descend (x : ℕ) : ∀ i≥N, a i=some x → (∀ v, nextRow a i≠some v) → False := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro i hi hx absent
      obtain ⟨j,hj,bad⟩ := fails (i+1)
      obtain ⟨y,hy⟩ := hN j (by omega)
      by_cases le : x≤y
      · obtain ⟨w,hw⟩ := has_difference hx ⟨j,by omega,y,hy,le⟩
        exact absent w hw
      · exact ih y (by omega) j (by omega) hy bad
  obtain ⟨i,hi,bad⟩ := fails N
  obtain ⟨x,hx⟩ := hN i hi
  exact descend x i hi hx bad

theorem cofinite_rows (r : ℕ) : ∃ N, ∀ i≥N, ∃ v, row r i=some v := by
  induction r with
  | zero => exact ⟨0,fun i _ => ⟨_,rfl⟩⟩
  | succ r ih =>
    have eq : row (r+1) = nextRow (row r) := by
      rw [row,Function.iterate_succ_apply',row]
    rw [eq]
    exact cofinite_preserved (row r) ih

end ColemanRows
#print axioms ColemanRows.cofinite_rows
