import OMAStatements.S_mo_417354
import Mathlib

noncomputable def OMA.u417 (x : GaloisField 2 2) : Matrix (Fin 2) (Fin 2) (GaloisField 2 2) :=
  !![1, x; 0, 1]

theorem OMA.u417_mul (x y : GaloisField 2 2) : OMA.u417 x * OMA.u417 y = OMA.u417 (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OMA.u417, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem OMA.u417_zero : OMA.u417 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OMA.u417]

noncomputable def OMA.rho417 : Multiplicative (GaloisField 2 2) →* GL (Fin 2) (GaloisField 2 2) where
  toFun x := ⟨OMA.u417 x.toAdd, OMA.u417 (-x.toAdd), by rw [OMA.u417_mul]; simp [OMA.u417_zero],
    by rw [OMA.u417_mul]; simp [OMA.u417_zero]⟩
  map_one' := by ext1; simp [OMA.u417_zero]
  map_mul' x y := by ext1; simp [OMA.u417_mul]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417354.main) := by
  intro h
  set F := GaloisField 2 2
  have hF : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K : Subfield F := (algebraMap (ZMod 2) F).fieldRange
  have hKfin : Finite K := by
    have : Finite (Set.range (algebraMap (ZMod 2) F)) := Set.finite_range _
    exact this
  have hchar : CharP F 2 := inferInstance
  have h11 : (1 : F) + 1 = 0 := CharTwo.add_self_eq_zero 1
  obtain ⟨g, hg⟩ := h (Multiplicative F) F K hKfin 2 OMA.rho417 (by
    intro x
    simp [OMA.rho417, OMA.u417, Matrix.trace_fin_two, h11])
  let N : Matrix (Fin 2) (Fin 2) F := !![0, 1; 0, 0]
  let M : Matrix (Fin 2) (Fin 2) F := (g : Matrix (Fin 2) (Fin 2) F)
  let Mi : Matrix (Fin 2) (Fin 2) F := ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
  have hMMi : M * Mi = 1 := by simp [M, Mi]
  have hMiM : Mi * M = 1 := by simp [M, Mi]
  let P := M * N * Mi
  have hu : ∀ x : F, OMA.u417 x = 1 + x • N := by
    intro x; ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.u417, N]
  have hconj : ∀ x : F, ((g * OMA.rho417 (Multiplicative.ofAdd x) * g⁻¹ : GL (Fin 2) F) :
      Matrix (Fin 2) (Fin 2) F) = 1 + x • P := by
    intro x
    have : ((OMA.rho417 (Multiplicative.ofAdd x) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
        = OMA.u417 x := rfl
    rw [Units.val_mul, Units.val_mul, this, hu]
    change M * (1 + x • N) * Mi = 1 + x • P
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hMMi, Matrix.mul_smul, Matrix.smul_mul]
  have hone : ∀ i j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) F) i j ∈ K := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq]; exact K.one_mem
    · rw [Matrix.one_apply_ne hij]; exact K.zero_mem
  have hent : ∀ (x : F) (i j : Fin 2), (1 : Matrix (Fin 2) (Fin 2) F) i j + x * P i j ∈ K := by
    intro x i j
    have := hg (Multiplicative.ofAdd x) i j
    rw [hconj x] at this
    simpa using this
  have hP : ∀ i j, P i j ∈ K := by
    intro i j
    have h1 := hent 1 i j
    have := K.sub_mem h1 (hone i j)
    simpa using this
  have hPne : P ≠ 0 := by
    intro hP0
    have : N = Mi * P * M := by
      simp only [P]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hMiM, Matrix.one_mul, Matrix.mul_assoc, hMiM,
        Matrix.mul_one]
    rw [hP0] at this
    have h01 := congrFun (congrFun this 0) 1
    simp [N] at h01
  obtain ⟨i, j, hij⟩ : ∃ i j, P i j ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hPne (Matrix.ext hc)
  have hall : ∀ y : F, y ∈ K := by
    intro y
    have h1 := hent y i j
    have h2 := K.sub_mem h1 (hone i j)
    simp only [add_sub_cancel_left] at h2
    have h3 := K.div_mem h2 (hP i j)
    rwa [mul_div_assoc, div_self hij, mul_one] at h3
  have hsurj : Function.Surjective (algebraMap (ZMod 2) F) := by
    intro y
    obtain ⟨c, hc⟩ := (RingHom.mem_fieldRange).1 (hall y)
    exact ⟨c, hc⟩
  have hle := Nat.card_le_card_of_surjective _ hsurj
  have hcard : Nat.card F = 4 := by
    have := GaloisField.card 2 2 (by norm_num)
    simpa [F] using this
  rw [hcard, Nat.card_zmod] at hle
  omega
