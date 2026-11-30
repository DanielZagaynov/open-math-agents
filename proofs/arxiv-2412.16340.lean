import OMAStatements.S_arxiv_2412_16340
import Mathlib

theorem OMA.gen_periodic {R : Type*} [CommRing R] (A : ℕ → AddSubgroup R)
    [SetLike.GradedMul A] (K : ℕ) (w : R) (hw0 : w ≠ 0)
    (hinj : ∀ n u u', u ∈ A n → u' ∈ A n → w * u = w * u' → u = u')
    (hsurj : ∀ n t, t ∈ A (K + n) → ∃ u ∈ A n, w * u = t)
    {i j : ℕ} (y : A i) (z : A j) (hij : i + j = K) (h : (y : R) * z = w) :
    OMA.S_arxiv_2412_16340.Periodic y := by
  refine ⟨?_, fun n => ⟨?_, ?_⟩⟩
  · intro hy
    apply hw0
    rw [← h, hy, zero_mul]
  · intro a b hab
    have hab' : (y : R) * a = (y : R) * b := congrArg Subtype.val hab
    apply Subtype.ext
    apply hinj n _ _ a.2 b.2
    rw [← h, mul_comm (y : R), mul_assoc, mul_assoc, hab']
  · intro t
    have ht : (z : R) * t ∈ A (K + n) := by
      have := SetLike.mul_mem_graded z.2 t.2
      rw [show K + n = j + (i + n) by omega]
      exact this
    obtain ⟨u, hu, hwu⟩ := hsurj n _ ht
    refine ⟨⟨u, hu⟩, ?_⟩
    apply Subtype.ext
    show (y : R) * u = t
    apply hinj (i + n) _ _ (SetLike.mul_mem_graded y.2 hu) t.2
    calc w * ((y : R) * u) = (y : R) * (w * u) := by ring
      _ = (y : R) * ((z : R) * t) := by rw [hwu]
      _ = w * t := by rw [← h]; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16340.main := by
  intro R _ A _ k x hx hnp i j y z hi hik h
  have xinj : ∀ n u u', u ∈ A n → u' ∈ A n → (x : R) * u = (x : R) * u' → u = u' := by
    intro n u u' hu hu' e
    have := (hx.2 n).1 (a₁ := ⟨u, hu⟩) (a₂ := ⟨u', hu'⟩) (Subtype.ext e)
    exact congrArg Subtype.val this
  have xsurj : ∀ n t, t ∈ A (k + n) → ∃ u ∈ A n, (x : R) * u = t := by
    intro n t ht
    obtain ⟨u, hu⟩ := (hx.2 n).2 ⟨t, ht⟩
    exact ⟨u, u.2, congrArg Subtype.val hu⟩
  rcases h with ⟨hij, h⟩ | ⟨hij, h⟩
  · exact hnp i hi hik y (OMA.gen_periodic A k x hx.1 xinj xsurj y z hij h)
  · refine hnp i hi hik y (OMA.gen_periodic A (k + k) ((x : R) ^ 2) ?_ ?_ ?_ y z hij h)
    · intro h0
      apply hx.1
      apply xinj k _ _ x.2 (zero_mem _)
      rw [mul_zero, ← pow_two]
      exact h0
    · intro n u u' hu hu' e
      apply xinj n _ _ hu hu'
      apply xinj (k + n) _ _ (SetLike.mul_mem_graded x.2 hu) (SetLike.mul_mem_graded x.2 hu')
      rw [← mul_assoc, ← mul_assoc, ← pow_two]
      exact e
    · intro n t ht
      have ht' : t ∈ A (k + (k + n)) := by rw [← add_assoc]; exact ht
      obtain ⟨v, hv, e1⟩ := xsurj (k + n) t ht'
      obtain ⟨u, hu, e2⟩ := xsurj n v hv
      exact ⟨u, hu, by rw [pow_two, mul_assoc, e2, e1]⟩
