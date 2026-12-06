import OMAStatements.S_mo_333323
import Mathlib

open MvPolynomial

def OMA.Good333 (m : Fin 2 →₀ ℕ) : Prop := 4 ∣ m 0 + m 1 ∧ ¬ (m 0 = 2 ∧ m 1 = 2)

lemma OMA.good333_add {m n : Fin 2 →₀ ℕ} (hm : OMA.Good333 m) (hn : OMA.Good333 n) :
    OMA.Good333 (m + n) := by
  obtain ⟨⟨k, hk⟩, hm2⟩ := hm
  obtain ⟨⟨l, hl⟩, hn2⟩ := hn
  refine ⟨⟨k + l, by simp; omega⟩, ?_⟩
  simp only [Finsupp.coe_add, Pi.add_apply]
  rintro ⟨h0, h1⟩
  rcases k with _ | _ | k <;> rcases l with _ | _ | l <;> omega

lemma OMA.mem_R333 {p : MvPolynomial (Fin 2) ℂ} (hp : p ∈ OMA.S_mo_333323.R) :
    ∀ m ∈ p.support, OMA.Good333 m := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> intro m hm <;>
      simp [X_pow_eq_monomial, monomial_mul, support_monomial] at hm <;> subst hm <;>
      simp [OMA.Good333, Finsupp.single_apply]
  | algebraMap r =>
    intro m hm
    rw [MvPolynomial.algebraMap_eq, C_apply, support_monomial] at hm
    split_ifs at hm with hr
    · simp at hm
    · simp at hm; subst hm; simp [OMA.Good333]
  | add x y _ _ hx hy =>
    intro m hm
    rcases Finset.mem_union.mp (support_add hm) with h | h
    · exact hx m h
    · exact hy m h
  | mul x y _ _ hx hy =>
    intro m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul x y hm)
    exact OMA.good333_add (hx a ha) (hy b hb)

theorem OMA.solution : type_of% @OMA.S_mo_333323.main := by
  have h1 : (X 0 ^ 3 * X 1 : MvPolynomial (Fin 2) ℂ) ∈ OMA.S_mo_333323.R :=
    Algebra.subset_adjoin (by simp)
  have h2 : (X 0 * X 1 ^ 3 : MvPolynomial (Fin 2) ℂ) ∈ OMA.S_mo_333323.R :=
    Algebra.subset_adjoin (by simp)
  refine ⟨(X 0 ^ 3 * X 1) ^ 2, pow_mem h1 2, ?_, ⟨(X 0 * X 1 ^ 3) ^ 2, pow_mem h2 2, by ring⟩⟩
  rintro ⟨h, hR, heq⟩
  have hx : (X 0 ^ 4 : MvPolynomial (Fin 2) ℂ) ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  have : h = X 0 ^ 2 * X 1 ^ 2 := by
    apply mul_left_cancel₀ hx
    rw [← heq]; ring
  subst this
  have := OMA.mem_R333 hR (Finsupp.single 0 2 + Finsupp.single 1 2) (by
    simp [X_pow_eq_monomial, monomial_mul, support_monomial])
  simp [OMA.Good333, Finsupp.single_apply] at this
