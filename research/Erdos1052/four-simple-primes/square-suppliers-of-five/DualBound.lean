import Mathlib

/-! Each nonnegative row multiplier supplies a lower bound on a weighted sum
of binary variables. Fixed zero and one variables allow exact branching. -/
namespace Erdos1052DonorCertificate

theorem weighted_bound (I J Z O : Finset ℕ) (a : ℕ → ℕ → ℕ)
    (d w lam x : ℕ → ℕ) (T : ℕ)
    (binary : ∀ j∈J, x j≤1) (zeros : ∀ j∈Z, x j=0) (ones : ∀ j∈O, x j=1)
    (row : ∀ i∈I, d i ≤ ∑ j∈J, a i j*x j)
    (cert : let L := fun j => ∑ i∈I, lam i*a i j
            T + (∑ j∈J, if j∈Z then 0 else L j-w j) ≤
            (∑ i∈I, lam i*d i) + (∑ j∈J, if j∈O then w j-L j else 0)) :
    T ≤ ∑ j∈J, w j*x j := by
  classical
  let L := fun j => ∑ i∈I, lam i*a i j
  have lower : (∑ i∈I, lam i*d i) ≤ ∑ j∈J, L j*x j := calc
    _ ≤ ∑ i∈I, lam i*(∑ j∈J, a i j*x j) :=
      Finset.sum_le_sum (fun i hi=>Nat.mul_le_mul_left _ (row i hi))
    _ = _ := by
      simp only [Finset.mul_sum,←Nat.mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      simp [L,Finset.sum_mul]
  have column (j : ℕ) (hj : j∈J) :
      L j*x j + (if j∈O then w j-L j else 0) ≤
      w j*x j + (if j∈Z then 0 else L j-w j) := by
    have b := binary j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp b with b | b
    · have ho : j∉O := fun hh => by have := ones j hh; omega
      simp [b,ho]
    · have hz : j∉Z := fun hh => by have := zeros j hh; omega
      simp only [b,mul_one,if_neg hz]
      split_ifs <;> omega
  have bal := Finset.sum_le_sum column
  simp only [Finset.sum_add_distrib] at bal
  dsimp only at cert
  change T + (∑ j∈J, if j∈Z then 0 else L j-w j) ≤
    (∑ i∈I, lam i*d i) + (∑ j∈J, if j∈O then w j-L j else 0) at cert
  omega

end Erdos1052DonorCertificate
#print axioms Erdos1052DonorCertificate.weighted_bound
