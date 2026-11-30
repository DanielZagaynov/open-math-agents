import OMAStatements.S_mse_1022617

/-! A finite certificate for a run of ones in the first column of Coleman's
array. The input is a prefix whose right-hand entries are zero and two, with
all twos isolated and a final two at index B. -/
namespace ColemanRows
open OMA.S_mse_1022617

/-- Adjacent eligible values give an ordinary adjacent difference. -/
private theorem adjacent {a : ℕ → Option ℕ} {i x y : ℕ} (hi : a i = some x)
    (hs : a (i+1) = some y) (hxy : x≤y) : nextRow a i = some (y-x) := by
  classical
  have witness : ∃ j, i<j ∧ ∃ w, a j=some w ∧ x≤w := ⟨i+1,by omega,y,hs,hxy⟩
  have bound := Nat.find_min' witness (show i < i+1 ∧ ∃ w, a (i+1)=some w ∧ x≤w from ⟨by omega,y,hs,hxy⟩)
  have lower := (Nat.find_spec witness).1
  have eq : Nat.find witness=i+1 := by omega
  simp [nextRow,hi,witness,eq,hs]

def Window (a : ℕ → Option ℕ) (B : ℕ) : Prop :=
  a 0=some 1 ∧ a B=some 2 ∧
  (∀ i, 0 < i → i ≤ B → a i=some 0 ∨ a i=some 2) ∧
  (∀ i, 0 < i → i < B → a i=some 2 → a (i+1)=some 0)

private theorem target_two {a : ℕ → Option ℕ} {B i x : ℕ} (w : Window a B)
    (hi : i < B) (entry : a i=some x) (hx : 0 < x) (hl : x ≤ 2) :
    nextRow a i = some (2-x) := by
  classical
  let P := fun j => i < j ∧ ∃ y, a j=some y ∧ x ≤ y
  have atB : P B := ⟨hi,2,w.2.1,hl⟩
  have ex : ∃ j,P j := ⟨B,atB⟩
  have jm := Nat.find_min' ex atB
  obtain ⟨gt,y,ey,le⟩ := Nat.find_spec ex
  have binary := w.2.2.1 (Nat.find ex) (by omega) jm
  rcases binary with zero|two
  · have equal := Option.some.inj (ey.symm.trans zero)
    omega
  · simp [nextRow,entry,show ∃ j, i < j ∧ ∃ y, a j=some y ∧ x ≤ y from ex,two]

theorem shift_window {a : ℕ → Option ℕ} {B : ℕ} (w : Window a B)
    (hp : 1 < B) : Window (nextRow a) (B-1) := by
  have front : nextRow a 0=some 1 := target_two w (by omega) w.1 (by decide) (by decide)
  have shift (i : ℕ) (hi : 0 < i) (hb : i < B) : nextRow a i=a (i+1) := by
    rcases w.2.2.1 i hi (by omega) with zero|two
    · rcases w.2.2.1 (i+1) (by omega) (by omega) with hz|ht
      · rw [hz]; exact adjacent zero hz (by decide)
      · rw [ht]; exact adjacent zero ht (by decide)
    · rw [w.2.2.2 i hi hb two]
      exact target_two w hb two (by decide) (by decide)
  refine ⟨front,?_,?_,?_⟩
  · rw [shift (B-1) (by omega) (by omega),show B-1+1=B by omega]
    exact w.2.1
  · intro i hi hb
    rw [shift i hi (by omega)]
    apply w.2.2.1 <;> omega
  · intro i hi hb h2
    rw [shift i hi (by omega)] at h2
    rw [shift (i+1) (by omega) (by omega)]
    exact w.2.2.2 (i+1) (by omega) (by omega) h2

theorem certified_window {a : ℕ → Option ℕ} {B t : ℕ} (w : Window a B)
    (within : t ≤ B) : (nextRow^[t]) a 0=some 1 := by
  induction t generalizing a B with
  | zero => exact w.1
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    by_cases last : B=1
    · have z : t=0 := by omega
      subst t
      exact target_two w (by omega) w.1 (by decide) (by decide)
    · exact ih (shift_window w (by omega)) (by omega)

end ColemanRows
#print axioms ColemanRows.certified_window
