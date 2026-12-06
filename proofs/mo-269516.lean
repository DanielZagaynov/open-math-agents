import OMAStatements.S_mo_269516
import Mathlib

open Polynomial OMA.S_mo_269516

theorem OMA.sq_root : (AdjoinRoot.root P) ^ 2 = AdjoinRoot.of P (X ^ 4 + X) := by
  have h := AdjoinRoot.eval₂_root P
  simp only [P, eval₂_sub, eval₂_X_pow, eval₂_C] at h
  exact sub_eq_zero.mp h

theorem OMA.key : AdjoinRoot.of P X =
    (AdjoinRoot.root P + AdjoinRoot.of P (X ^ 2)) * (AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)) := by
  have h := OMA.sq_root
  simp only [map_add, map_pow] at h ⊢
  linear_combination -h

theorem OMA.span_eq : Ideal.span {AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)} =
        Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} := by
  apply le_antisymm
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have : AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2) =
        (-AdjoinRoot.of P X) * AdjoinRoot.of P X + 1 * AdjoinRoot.root P := by
      simp only [map_pow]; ring
    rw [SetLike.mem_coe, this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    constructor
    · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      exact ⟨_, by rw [OMA.key, mul_comm]⟩
    · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      refine ⟨1 + AdjoinRoot.of P X * (AdjoinRoot.root P + AdjoinRoot.of P (X ^ 2)), ?_⟩
      have h := OMA.key
      simp only [map_pow] at h ⊢
      linear_combination (AdjoinRoot.of P X) * h

theorem OMA.h0 : P.eval₂ (Polynomial.evalRingHom (0:ℂ)) (0:ℂ) = 0 := by
  simp only [P, eval₂_sub, eval₂_X_pow, eval₂_C, coe_evalRingHom, eval_add, eval_pow, eval_X]; norm_num

theorem OMA.h1 : P.eval₂ (Polynomial.evalRingHom (-1:ℂ)) (0:ℂ) = 0 := by
  simp only [P, eval₂_sub, eval₂_X_pow, eval₂_C, coe_evalRingHom, eval_add, eval_pow, eval_X]; norm_num

theorem OMA.ker_eq : RingHom.ker (AdjoinRoot.lift (Polynomial.evalRingHom (0:ℂ)) (0:ℂ) OMA.h0) =
    Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} := by
  apply le_antisymm
  · intro r hr
    rw [RingHom.mem_ker] at hr
    induction r using AdjoinRoot.induction_on with
    | ih q =>
      obtain ⟨q1, hq1⟩ := (X_dvd_sub_C (p := q))
      obtain ⟨s, hs⟩ := (X_dvd_sub_C (p := q.coeff 0))
      have hq : q = C (C ((q.coeff 0).coeff 0)) + C X * C s + X * q1 := by
        rw [← C_mul, ← C_add, ← hs, ← hq1]; ring
      rw [hq] at hr ⊢
      simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hr ⊢
      simp only [AdjoinRoot.lift_of, AdjoinRoot.lift_root, coe_evalRingHom, eval_C, eval_X,
        zero_mul, add_zero] at hr
      simp only [hr, C_0, map_zero, zero_add]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    simp [AdjoinRoot.lift_of, AdjoinRoot.lift_root]

theorem OMA.ne_zero : AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2) ≠ 0 := by
  intro h
  have := congrArg (AdjoinRoot.lift (Polynomial.evalRingHom (-1:ℂ)) (0:ℂ) OMA.h1) h
  simp [AdjoinRoot.lift_of, AdjoinRoot.lift_root] at this

theorem OMA.solution : type_of% @OMA.S_mo_269516.main := by
  refine ⟨?_, OMA.span_eq⟩
  rw [← Ideal.span_singleton_prime OMA.ne_zero, OMA.span_eq, ← OMA.ker_eq]
  exact RingHom.ker_isPrime _
