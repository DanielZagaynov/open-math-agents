import OMAStatements.S_mo_248275
import Mathlib

def OMA.LT (K : Type) [Field K] : Subalgebra K (Matrix (Fin 2) (Fin 2) K) where
  carrier := {M | M 0 1 = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    simp [ha, hb]
  algebraMap_mem' := by
    intro r
    simp [Matrix.algebraMap_matrix_apply]

theorem OMA.LT_01 {K : Type} [Field K] (x : OMA.LT K) :
    (x : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := x.2

theorem OMA.LT_ext {K : Type} [Field K] (x y : OMA.LT K)
    (h00 : (x : Matrix (Fin 2) (Fin 2) K) 0 0 = (y : Matrix (Fin 2) (Fin 2) K) 0 0)
    (h10 : (x : Matrix (Fin 2) (Fin 2) K) 1 0 = (y : Matrix (Fin 2) (Fin 2) K) 1 0)
    (h11 : (x : Matrix (Fin 2) (Fin 2) K) 1 1 = (y : Matrix (Fin 2) (Fin 2) K) 1 1) :
    x = y := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · simp [OMA.LT_01]
  · exact h10
  · exact h11

theorem OMA.LT_mul00 {K : Type} [Field K] (x y : OMA.LT K) :
    ((x * y : OMA.LT K) : Matrix (Fin 2) (Fin 2) K) 0 0
      = (x : Matrix (Fin 2) (Fin 2) K) 0 0 * (y : Matrix (Fin 2) (Fin 2) K) 0 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, OMA.LT_01]

theorem OMA.LT_mul10 {K : Type} [Field K] (x y : OMA.LT K) :
    ((x * y : OMA.LT K) : Matrix (Fin 2) (Fin 2) K) 1 0
      = (x : Matrix (Fin 2) (Fin 2) K) 1 0 * (y : Matrix (Fin 2) (Fin 2) K) 0 0
        + (x : Matrix (Fin 2) (Fin 2) K) 1 1 * (y : Matrix (Fin 2) (Fin 2) K) 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, OMA.LT_01]

theorem OMA.LT_mul11 {K : Type} [Field K] (x y : OMA.LT K) :
    ((x * y : OMA.LT K) : Matrix (Fin 2) (Fin 2) K) 1 1
      = (x : Matrix (Fin 2) (Fin 2) K) 1 1 * (y : Matrix (Fin 2) (Fin 2) K) 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, OMA.LT_01]

def OMA.II (K : Type) [Field K] : Submodule K (OMA.LT K) where
  carrier := {x | (x : Matrix (Fin 2) (Fin 2) K) 1 1 = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    simp [ha, hb]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq] at *
    simp [hx]

def OMA.JJ (K : Type) [Field K] : Submodule K (OMA.LT K) where
  carrier := {x | (x : Matrix (Fin 2) (Fin 2) K) 0 0 = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    simp [ha, hb]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq] at *
    simp [hx]

theorem OMA.memII {K : Type} [Field K] (x : OMA.LT K) :
    x ∈ OMA.II K ↔ (x : Matrix (Fin 2) (Fin 2) K) 1 1 = 0 := Iff.rfl

theorem OMA.memJJ {K : Type} [Field K] (x : OMA.LT K) :
    x ∈ OMA.JJ K ↔ (x : Matrix (Fin 2) (Fin 2) K) 0 0 = 0 := Iff.rfl

def OMA.E00 (K : Type) [Field K] : OMA.LT K :=
  ⟨Matrix.of ![![1, 0], ![0, 0]], by show Matrix.of ![![(1 : K), 0], ![0, 0]] 0 1 = 0; simp⟩

def OMA.E10 (K : Type) [Field K] : OMA.LT K :=
  ⟨Matrix.of ![![0, 0], ![1, 0]], by show Matrix.of ![![(0 : K), 0], ![1, 0]] 0 1 = 0; simp⟩

def OMA.E11 (K : Type) [Field K] : OMA.LT K :=
  ⟨Matrix.of ![![0, 0], ![0, 1]], by show Matrix.of ![![(0 : K), 0], ![0, 1]] 0 1 = 0; simp⟩

theorem OMA.mulE00 {K : Type} [Field K] (x : OMA.LT K) (hx : x ∈ OMA.II K) :
    x = x * OMA.E00 K := by
  rw [OMA.memII] at hx
  apply OMA.LT_ext <;> simp [OMA.LT_mul00, OMA.LT_mul10, OMA.LT_mul11, OMA.E00, hx]

theorem OMA.E11mul {K : Type} [Field K] (x : OMA.LT K) (hx : x ∈ OMA.JJ K) :
    x = OMA.E11 K * x := by
  rw [OMA.memJJ] at hx
  apply OMA.LT_ext <;> simp [OMA.LT_mul00, OMA.LT_mul10, OMA.LT_mul11, OMA.E11, hx]

theorem OMA.solution : type_of% @OMA.S_mo_248275.main := by
  intro K _
  have twoI : OMA.S_mo_248275.IsTwoSided (OMA.II K) := by
    intro a x hx
    rw [OMA.memII] at hx
    rw [OMA.memII, OMA.memII, OMA.LT_mul11, OMA.LT_mul11, hx]
    simp
  have twoJ : OMA.S_mo_248275.IsTwoSided (OMA.JJ K) := by
    intro a x hx
    rw [OMA.memJJ] at hx
    rw [OMA.memJJ, OMA.memJJ, OMA.LT_mul00, OMA.LT_mul00, hx]
    simp
  have hE00 : OMA.E00 K ∈ OMA.II K := by
    rw [OMA.memII]; simp [OMA.E00]
  have hE11 : OMA.E11 K ∈ OMA.JJ K := by
    rw [OMA.memJJ]; simp [OMA.E11]
  refine ⟨OMA.LT K, inferInstance, inferInstance, OMA.II K, OMA.JJ K, twoI, twoJ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · exact Submodule.mul_le.2 fun m _ n hn => (twoI m n hn).1
    · intro m hm
      rw [OMA.mulE00 m hm]
      exact Submodule.mul_mem_mul hm hE00
  · apply le_antisymm
    · exact Submodule.mul_le.2 fun m _ n hn => (twoJ m n hn).1
    · intro m hm
      rw [OMA.E11mul m hm]
      exact Submodule.mul_mem_mul hE11 hm
  · rw [eq_bot_iff]
    refine Submodule.mul_le.2 fun m hm n hn => ?_
    rw [Submodule.mem_bot]
    rw [OMA.memII] at hm
    rw [OMA.memJJ] at hn
    apply OMA.LT_ext <;> simp [OMA.LT_mul00, OMA.LT_mul10, OMA.LT_mul11, hm, hn]
  · apply le_antisymm
    · exact Submodule.mul_le.2 fun m hm n hn => Submodule.mem_inf.2 ⟨(twoI m n hn).1, (twoJ n m hm).2⟩
    · intro m hm
      rw [OMA.mulE00 m (Submodule.mem_inf.1 hm).1]
      exact Submodule.mul_mem_mul (Submodule.mem_inf.1 hm).2 hE00
  · intro h
    have hm : OMA.E10 K ∈ OMA.II K ⊓ OMA.JJ K := by
      refine Submodule.mem_inf.2 ⟨?_, ?_⟩
      · rw [OMA.memII]; simp [OMA.E10]
      · rw [OMA.memJJ]; simp [OMA.E10]
    rw [h, Submodule.mem_bot] at hm
    have := congrArg (fun x : OMA.LT K => (x : Matrix (Fin 2) (Fin 2) K) 1 0) hm
    simp [OMA.E10] at this
  · rw [eq_bot_iff]
    refine Submodule.mul_le.2 fun m hm n hn => ?_
    rw [Submodule.mem_bot]
    obtain ⟨hm1, hm2⟩ := Submodule.mem_inf.1 hm
    obtain ⟨hn1, hn2⟩ := Submodule.mem_inf.1 hn
    rw [OMA.memII] at hm1 hn1
    rw [OMA.memJJ] at hm2 hn2
    apply OMA.LT_ext <;> simp [OMA.LT_mul00, OMA.LT_mul10, OMA.LT_mul11, hm1, hm2, hn1, hn2]
