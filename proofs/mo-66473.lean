import OMAStatements.S_mo_66473
import Mathlib

open OMA.S_mo_66473

theorem OMA.row_eq {G : Type*} {A : Type*} [CommGroup G] [AddCommGroup A] [DistribMulAction G A]
    [Fintype G] [Fintype A] [DecidableEq G] [DecidableEq A] (c c' : C2 G A) :
    row G A c = row G A c' ↔ ∃ b, c' = c + d1 G A b := by
  constructor
  · intro h
    have : c' ∈ row G A c' := by
      simp only [row, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨0, by simp⟩
    rw [← h] at this
    simp only [row, Finset.mem_image, Finset.mem_univ, true_and] at this
    obtain ⟨b, hb⟩ := this
    exact ⟨b, hb.symm⟩
  · rintro ⟨b, rfl⟩
    ext z
    simp only [row, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b', rfl⟩
      refine ⟨b' - b, ?_⟩
      rw [map_sub]; abel
    · rintro ⟨b', rfl⟩
      refine ⟨b + b', ?_⟩
      rw [map_add]; abel

theorem OMA.addRows_row {G : Type*} {A : Type*} [CommGroup G] [AddCommGroup A] [DistribMulAction G A]
    [Fintype G] [Fintype A] [DecidableEq G] [DecidableEq A] (c c' : C2 G A) :
    addRows G A (row G A c) (row G A c') = row G A (c + c') := by
  ext z
  simp only [addRows, row, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, _, ⟨b', rfl⟩, rfl⟩
    refine ⟨b + b', ?_⟩
    rw [map_add]; abel
  · rintro ⟨b, rfl⟩
    refine ⟨c + d1 G A b, ⟨b, rfl⟩, c', ⟨0, by simp⟩, ?_⟩
    abel

theorem OMA.solution : type_of% @OMA.S_mo_66473.main := by
  intro G A _ _ _ _ _ _ _ _
  have mem : ∀ c : ↥((d2 G A).ker), row G A c.1 ∈ rows G A := by
    intro c
    simp only [rows, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨c.1, c.2, rfl⟩
  have rel : ∀ a b : ↥((d2 G A).ker), -a + b ∈ (cob G A).range ↔ ∃ x, b.1 = a.1 + d1 G A x := by
    intro a b
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      have := congrArg Subtype.val hx
      change d1 G A x = -a.1 + b.1 at this
      rw [this]; abel
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      apply Subtype.ext
      change d1 G A x = -a.1 + b.1
      rw [hx]; abel
  let f : H2 G A → ↥(rows G A) := Quotient.lift (s := QuotientAddGroup.leftRel _)
    (fun c => ⟨row G A c.1, mem c⟩) (by
      intro a b hab
      have hab' := (rel a b).1 (QuotientAddGroup.leftRel_apply.mp hab)
      apply Subtype.ext
      exact (OMA.row_eq _ _).2 hab')
  have hf : ∀ c : ↥((d2 G A).ker), f (QuotientAddGroup.mk c) = ⟨row G A c.1, mem c⟩ := fun c => rfl
  have bij : Function.Bijective f := by
    constructor
    · intro x y hxy
      induction x using QuotientAddGroup.induction_on with
      | H a =>
      induction y using QuotientAddGroup.induction_on with
      | H b =>
      rw [hf, hf] at hxy
      have := (OMA.row_eq _ _).1 (congrArg Subtype.val hxy)
      rw [QuotientAddGroup.eq, rel]
      exact this
    · rintro ⟨s, hs⟩
      simp only [rows, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      obtain ⟨c, hc, rfl⟩ := hs
      exact ⟨QuotientAddGroup.mk ⟨c, hc⟩, rfl⟩
  refine ⟨Equiv.ofBijective f bij, ?_⟩
  intro x y
  induction x using QuotientAddGroup.induction_on with
  | H a =>
  induction y using QuotientAddGroup.induction_on with
  | H b =>
  simp only [Equiv.ofBijective_apply]
  rw [← QuotientAddGroup.mk_add, hf, hf, hf]
  exact (OMA.addRows_row _ _).symm

