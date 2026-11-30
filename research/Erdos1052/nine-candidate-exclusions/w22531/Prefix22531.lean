import RankinSmooth
import ExceptionalSlice
import Candidate22531Data

open Finset UnitaryPerfectExceptionalSlice UnitaryPerfectRankin

namespace UnitaryPerfectTail22531

def allowed : Finset ℕ :=
  insert 223 UnitaryPerfectCandidateBounds.b22531.toFinset \ {3,5,7,19,31,607,8191}
def R : ℚ := 185 / 10^9
def Z : ℚ := 10^7
def G : ℚ := 2225 / 2224

set_option maxRecDepth 20000 in
/-- Exact strict margin with the products in the same form as the mass bounds. -/
theorem margin :
    G * (3*quarterProduct allowed/10^9 + ordinaryProduct allowed*leak (1/Z) +
      (2/3)*ordinaryProduct allowed/(1-1/Z)*(R/(1-R))) < R := by
  decide +kernel

theorem available_mod : ∀ p∈allowed, p%3=1 := by decide +kernel

/-- Sum over arbitrary natural cutoffs. A predecessor of any q at most k
is strictly below k. Hence the last class can use the previous prefix bound. -/
theorem close_by_classes (Q : Finset ℕ) (e : ℕ → ℕ) (J : ℕ → Finset ℕ)
    (lower : ∀ q∈Q, 2224≤q)
    (smooth : ∀ F ⊆ Q, (∀ q∈F, J q=∅ ∧ e q=0) →
      (∑ q∈F,1/((q+1:ℕ):ℚ)) ≤ 3*quarterProduct allowed/10^9)
    (exceptional : ∀ F ⊆ Q, (∀ q∈F, J q=∅ ∧ 0<e q) →
      (∑ q∈F,1/((q+1:ℕ):ℚ)) ≤ ordinaryProduct allowed*leak (1/Z))
    (predecessors : ∀ k, (∑ q∈Q.filter (·<k),1/(q:ℚ)) ≤ R →
      ∀ F ⊆ Q.filter (·≤k), (∀ q∈F, J q≠∅) →
      (∑ q∈F,1/((q+1:ℕ):ℚ)) ≤
        (2/3)*ordinaryProduct allowed/(1-1/Z)*(R/(1-R))) :
    (∑ q∈Q,1/(q:ℚ)) ≤ R := by
  have gpos : 0 ≤ G := by norm_num [G]
  have bound (k : ℕ) : (∑ q∈Q.filter (·<k),1/(q:ℚ)) ≤ R := by
    induction k with
    | zero => norm_num [R]
    | succ k ih =>
      let F := Q.filter (·≤k)
      let A := F.filter (fun q => J q=∅)
      let B := F.filter (fun q => ¬J q=∅)
      let W (q : ℕ) : ℚ := 1/((q+1:ℕ):ℚ)
      have fsub : F ⊆ Q := Finset.filter_subset _ _
      have hA := smooth (A.filter (fun q => e q=0))
        ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans fsub)) (by
          intro q hq
          obtain ⟨ha,he⟩ := Finset.mem_filter.mp hq
          exact ⟨(Finset.mem_filter.mp ha).2,he⟩)
      have hE := exceptional (A.filter (fun q => ¬ e q=0))
        ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans fsub)) (by
          intro q hq
          obtain ⟨ha,he⟩ := Finset.mem_filter.mp hq
          exact ⟨(Finset.mem_filter.mp ha).2,Nat.pos_of_ne_zero he⟩)
      have hB := predecessors k ih B (Finset.filter_subset _ _) fun q hq => (Finset.mem_filter.mp hq).2
      have sumW : (∑ q∈F,W q) =
          (∑ q∈A.filter (fun q => e q=0), W q) +
          (∑ q∈A.filter (fun q => ¬e q=0), W q) + (∑ q∈B,W q) := by
        rw [Finset.sum_filter_add_sum_filter_not,Finset.sum_filter_add_sum_filter_not]
      have cmp (q : ℕ) (hq : q∈F) : 1/(q:ℚ) ≤ G*W q := by
        have lo : 2224 ≤ (q:ℚ) := by exact_mod_cast lower q (fsub hq)
        dsimp [G,W]; push_cast
        field_simp
        linarith
      have same : Q.filter (·<k+1) = F := by ext; simp [F]
      rw [same]
      calc
        _ ≤ ∑ q∈F,G*W q := Finset.sum_le_sum cmp
        _ = G * (∑ q∈F,W q) := (Finset.mul_sum ..).symm
        _ ≤ _ := (mul_le_mul_of_nonneg_left (sumW ▸ add_le_add (add_le_add hA hE) hB) gpos).trans margin.le
  obtain ⟨m,hm⟩ := Finset.exists_nat_subset_range Q
  simpa [Finset.filter_true_of_mem (fun q hq => Finset.mem_range.mp (hm hq))] using bound m

end UnitaryPerfectTail22531
