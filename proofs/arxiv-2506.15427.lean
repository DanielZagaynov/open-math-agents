import OMAStatements.S_arxiv_2506_15427
import Mathlib

open OMA.S_arxiv_2506_15427 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_15427.main := by
  intro d f a
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (PowerSeries.rescale a (PowerSeries.exp ℂ)) *
      PowerSeries.coeff j (period f))]
  simp only [period, PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  rw [add_comm, add_pow]
  have key : ∀ m ∈ Finset.range (n+1),
      (algebraMap ℂ (Laurent d) a) ^ m * f ^ (n - m) * ((n.choose m : ℕ) : Laurent d)
        = ((n.choose m : ℂ) * a ^ m) • f ^ (n - m) := by
    intro m _
    rw [Algebra.smul_def, map_mul, map_pow, map_natCast]
    ring
  rw [Finset.sum_congr rfl key, map_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m hm
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [map_smul, smul_eq_mul]
  have h := Nat.choose_mul_factorial_mul_factorial hmn
  have h' : ((n.choose m : ℂ) * (m.factorial : ℂ) * ((n - m).factorial : ℂ)) = (n.factorial : ℂ) := by
    exact_mod_cast h
  rw [← h']
  have h1 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2 : ((n - m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : (n.choose m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmn).ne'
  simp only [map_div₀, map_one, map_natCast]
  field_simp
