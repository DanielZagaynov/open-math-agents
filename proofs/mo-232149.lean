import OMAStatements.S_mo_232149
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232149.main := by
  classical
  intro V G S p q hp hq hpq
  obtain ⟨hpi, hpS, hpo⟩ := hp
  constructor
  · rintro ⟨f, g, ⟨hfi, hfS, -⟩, ⟨hgi, hgS, -⟩, hd⟩
    have off : ∀ x, x ∉ S → f x = g x := by
      intro x hx
      by_contra h
      have := (hd x (f x)).1 (Or.inl ⟨rfl, fun e => h e.symm⟩)
      exact hx this.1
    have offS : ∀ x, x ∉ S → f x ∉ S := by
      intro x hx hy
      have h1 := (hd (f x) (p (f x))).2 ⟨hy, Or.inl rfl⟩
      have e1 : f (f x) = x := hfi x
      have e2 : g (f x) = x := by rw [off x hx]; exact hgi x
      unfold OMA.S_mo_232149.differenceEdges at h1
      rw [e1, e2] at h1
      tauto
    refine ⟨fun x => if x ∈ S then x else f x, ?_, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ S
      · simp [hx]
      · simp [hx, offS x hx, hfi x]
    · intro x hx
      have hx' : x ∉ S := hx
      simp only [hx', if_false]
      exact ⟨offS x hx', (hfS x (Set.mem_univ _)).2⟩
    · intro x hx
      have hx' : x ∈ S := by simpa using hx
      simp [hx']
  · rintro ⟨r, hri, hrS, hro⟩
    have hp' : ∀ x, x ∈ S → p x ∈ S := fun x hx => (hpS x hx).1
    have hq' : ∀ x, x ∈ S → q x ∈ S := fun x hx => (hq.2.1 x hx).1
    refine ⟨fun x => if x ∈ S then p x else r x, fun x => if x ∈ S then q x else r x,
      ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x
      by_cases hx : x ∈ S
      · simp [hx, hp' x hx, hpi x]
      · have : r x ∉ S := (hrS x hx).1
        simp [hx, this, hri x]
    · intro x _
      by_cases hx : x ∈ S
      · simp [hx, (hpS x hx).2]
      · simp [hx, (hrS x hx).2]
    · intro x hx; exact absurd (Set.mem_univ x) hx
    · intro x
      by_cases hx : x ∈ S
      · simp [hx, hq' x hx, hq.1 x]
      · have : r x ∉ S := (hrS x hx).1
        simp [hx, this, hri x]
    · intro x _
      by_cases hx : x ∈ S
      · simp [hx, (hq.2.1 x hx).2]
      · simp [hx, (hrS x hx).2]
    · intro x hx; exact absurd (Set.mem_univ x) hx
    · intro x y
      unfold OMA.S_mo_232149.differenceEdges OMA.S_mo_232149.alternatingEdges
      by_cases hx : x ∈ S
      · have := hpq x hx
        simp only [hx, if_true, true_and]
        constructor
        · rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact Or.inl h
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl ⟨h, fun e => this (h.trans e.symm)⟩
          · exact Or.inr ⟨h, fun e => this (e.trans h.symm)⟩
      · simp only [hx, if_false, false_and, iff_false]
        tauto
