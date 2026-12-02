import MatrixRow
import SevenProduct
import CubeRows173
import CubeBound0
import CubeBound1
import CubeBound2
import CubeBound3

/-! Conditional decision trees for the cost of missing either cube. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

namespace Erdos1052CubeData
private theorem lower37 (x : ℕ→ℕ) (binary : ∀q,x q≤1)
    (rows : ∀q∈rowIds,demand q≤∑p∈columns,coeff q p*x p) (no37 : x 37=1) :
    31209000 ≤ ∑p∈columns,weight p*x p := by
  apply Erdos1052DonorCertificate.weighted_bound rowIds columns zero0 one0 coeff demand weight lam0 x 31209000 (fun q _ => binary q) ?_ ?_ rows bound0
  · simp [zero0]
  · intro p hp
    have cases : p=37 := by simpa [one0] using hp
    subst p; assumption

private theorem lower67 (x : ℕ→ℕ) (binary : ∀q,x q≤1)
    (rows : ∀q∈rowIds,demand q≤∑p∈columns,coeff q p*x p) (no67 : x 67=1) :
    31209000 ≤ ∑p∈columns,weight p*x p := by
  by_cases yes37 : x 37=0
  · by_cases yes17 : x 17=0
    · apply Erdos1052DonorCertificate.weighted_bound rowIds columns zero1 one1 coeff demand weight lam1 x 31209000 (fun q _ => binary q) ?_ ?_ rows bound1
      · intro p hp
        have cases : p=37 ∨ p=17 := by simpa [zero1] using hp
        rcases cases with rfl|rfl <;> assumption
      · intro p hp
        have cases : p=67 := by simpa [one1] using hp
        subst p; assumption
    · have no17 : x 17=1 := by have := binary 17; omega
      apply Erdos1052DonorCertificate.weighted_bound rowIds columns zero2 one2 coeff demand weight lam2 x 31209000 (fun q _ => binary q) ?_ ?_ rows bound2
      · intro p hp
        have cases : p=37 := by simpa [zero2] using hp
        subst p; assumption
      · intro p hp
        have cases : p=67 ∨ p=17 := by simpa [one2] using hp
        rcases cases with rfl|rfl <;> assumption
  · have no37 : x 37=1 := by have := binary 37; omega
    apply Erdos1052DonorCertificate.weighted_bound rowIds columns zero3 one3 coeff demand weight lam3 x 31209000 (fun q _ => binary q) ?_ ?_ rows bound3
    · simp [zero3]
    · intro p hp
      have cases : p=67 ∨ p=37 := by simpa [one3] using hp
      rcases cases with rfl|rfl <;> assumption

theorem failed_cubes_cost {n : ℕ} (ctx : Erdos1052Seven.Context n)
    (fixed : ∀p∈constants,n.factorization p=k p)
    (missing : n.factorization 37≠3 ∨ n.factorization 67≠3) :
    31209000 ≤ (columnsList.map (fun p=>if n.factorization p=k p then 0 else weight p)).sum := by
  let x := fun p => if n.factorization p=k p then 0 else 1
  have binary (p : ℕ) : x p≤1 := by dsimp [x]; split_ifs <;> omega
  have rows (q : ℕ) (hq : q∈rowIds) : demand q ≤ ∑p∈columns,coeff q p*x p := by
    obtain ⟨pr,odd,dom,d,hp⟩ := all_rows q hq
    exact Erdos1052DonorCertificate.matrix_row ctx.pos ctx.balance pr odd columns constants
      basics.1 k (incoming q) (demand q) dom fixed hp d
  have cost : 31209000≤∑p∈columns,weight p*x p := by
    rcases missing with m|m
    · apply lower37 x binary rows
      have eq : k 37=3 := by decide +kernel
      simp [x,eq,m]
    · apply lower67 x binary rows
      have eq : k 67=3 := by decide +kernel
      simp [x,eq,m]
  have eq : (∑ p∈columns,weight p*x p) =
      (columnsList.map (fun p => if n.factorization p=k p then 0 else weight p)).sum := by
    suffices h : (∑ p∈columns,weight p*x p) =
        ∑ p∈columns,(if n.factorization p=k p then 0 else weight p) by exact h
    apply Finset.sum_congr rfl
    intro p hp
    dsimp [x]; split_ifs <;> simp
  rwa [eq] at cost
#print axioms failed_cubes_cost

end Erdos1052CubeData
