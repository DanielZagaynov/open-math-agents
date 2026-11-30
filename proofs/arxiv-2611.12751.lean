import OMAStatements.S_arxiv_2611_12751
import Mathlib

open OMA.S_arxiv_2611_12751

theorem OMA.memB {V : Type*} (dual : V → (V → ℤ) →ₗ[ℤ] ℤ) (I J : Finset V) (x : V → ℤ) :
    x ∈ B dual I J ↔ (∀ i ∈ I, x i = 0) ∧ (∀ j ∈ J, dual j x = 0) := Iff.rfl

theorem OMA.proj {V : Type*} [DecidableEq V] (mutable : Finset V) (c : V → V → ℤ)
    (dual : V → (V → ℤ) →ₗ[ℤ] ℤ) (S : Finset V) (hS : S ⊆ mutable)
    (hd : ∀ i ∈ mutable, ∀ j ∈ mutable, dual i (c j) = if i = j then 1 else 0)
    (x : V → ℤ) (hx : x ∈ C c S) : x = ∑ j ∈ S, dual j x • c j := by
  unfold C at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j0, hj0, rfl⟩ := hy
    have hj0' : j0 ∈ S := hj0
    rw [Finset.sum_eq_single j0]
    · rw [hd j0 (hS hj0') j0 (hS hj0')]; simp
    · intro b hb hne
      rw [hd b (hS hb) j0 (hS hj0'), if_neg hne, zero_smul]
    · intro h; exact absurd hj0' h
  | zero => simp
  | add y z _ _ hy hz =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    rw [← hy, ← hz]
  | smul a y _ hy =>
    simp only [map_smul, smul_eq_mul, mul_smul]
    rw [← Finset.smul_sum, ← hy]

theorem OMA.disj {V : Type*} [DecidableEq V] (mutable : Finset V) (c : V → V → ℤ)
    (dual : V → (V → ℤ) →ₗ[ℤ] ℤ) (I S T : Finset V) (hS : S ⊆ mutable) (hST : S ⊆ T)
    (hd : ∀ i ∈ mutable, ∀ j ∈ mutable, dual i (c j) = if i = j then 1 else 0) :
    Disjoint (C c S) (B dual I T) := by
  rw [Submodule.disjoint_def]
  intro x hx hB
  rw [OMA.proj mutable c dual S hS hd x hx]
  apply Finset.sum_eq_zero
  intro j hj
  rw [hB.2 j (hST hj), zero_smul]

theorem OMA.CleB {V : Type*} [DecidableEq V] (mutable : Finset V) (c : V → V → ℤ)
    (dual : V → (V → ℤ) →ₗ[ℤ] ℤ) (I S U : Finset V) (hS : S ⊆ I) (hI : I ⊆ mutable)
    (hSU : ∀ j ∈ S, j ∉ U) (hU : U ⊆ mutable)
    (hc : ∀ i ∈ I, ∀ j ∈ I, c j i = 0)
    (hd : ∀ i ∈ mutable, ∀ j ∈ mutable, dual i (c j) = if i = j then 1 else 0) :
    C c S ≤ B dual I U := by
  unfold C
  rw [Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  have hj' : j ∈ S := hj
  refine ⟨fun i hi => hc i hi j (hS hj'), fun k hk => ?_⟩
  rw [hd k (hU hk) j (hI (hS hj'))]
  rw [if_neg]
  rintro rfl
  exact hSU _ hj' hk

theorem OMA.sup {V : Type*} [DecidableEq V] (mutable : Finset V) (c : V → V → ℤ)
    (dual : V → (V → ℤ) →ₗ[ℤ] ℤ) (I S T U : Finset V) (hS : S ⊆ I) (hT : T ⊆ I)
    (hI : I ⊆ mutable) (hUT : U ⊆ T)
    (hSU : ∀ j ∈ S, j ∉ U) (hTSU : ∀ j ∈ T, j ∉ S → j ∈ U)
    (hc : ∀ i ∈ I, ∀ j ∈ I, c j i = 0)
    (hd : ∀ i ∈ mutable, ∀ j ∈ mutable, dual i (c j) = if i = j then 1 else 0) :
    C c S ⊔ B dual I T = B dual I U := by
  apply le_antisymm
  · apply sup_le
    · exact OMA.CleB mutable c dual I S U hS hI hSU (hUT.trans (hT.trans hI)) hc hd
    · intro x hx
      exact ⟨hx.1, fun j hj => hx.2 j (hUT hj)⟩
  · intro x hx
    rw [Submodule.mem_sup]
    refine ⟨∑ j ∈ S, dual j x • c j, ?_, x - ∑ j ∈ S, dual j x • c j, ?_, by abel⟩
    · apply Submodule.sum_mem
      intro j hj
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨j, hj, rfl⟩
    · refine ⟨fun i hi => ?_, fun k hk => ?_⟩
      · simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hx.1 i hi, Finset.sum_eq_zero]
        · simp
        · intro j hj
          rw [hc i hi j (hS hj), mul_zero]
      · rw [map_sub, map_sum]
        have : ∀ j ∈ S, dual k (dual j x • c j) = if k = j then dual j x else 0 := by
          intro j hj
          rw [map_smul, hd k (hI (hT hk)) j (hI (hS hj))]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
        by_cases hkS : k ∈ S
        · rw [if_pos hkS, sub_self]
        · rw [if_neg hkS, hx.2 k (hTSU k hk hkS), sub_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_12751.main := by
  intro V _ _ mutable c dual I J I' J' hI hJ hI' hJ' _ hc hd
  have hJm : J ⊆ mutable := hJ.trans hI
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.CleB mutable c dual I J ∅ hJ hI (by simp) (by simp) hc hd
  · exact OMA.sup mutable c dual I J J ∅ hJ hJ hI (by simp) (by simp) (fun j hj h => absurd hj h) hc hd
  · exact OMA.disj mutable c dual I J J hJm le_rfl hd
  · intro x hx
    exact ⟨fun i hi => hx.1 i (hI' hi), fun j hj => hx.2 j (hJ' hj)⟩
  · refine OMA.sup mutable c dual I (J \ J') J J' (Finset.sdiff_subset.trans hJ) hJ hI hJ'
      (fun j hj => (Finset.mem_sdiff.1 hj).2) (fun j hj h => ?_) hc hd
    by_contra hj'
    exact h (Finset.mem_sdiff.2 ⟨hj, hj'⟩)
  · exact OMA.disj mutable c dual I (J \ J') J (Finset.sdiff_subset.trans hJm) Finset.sdiff_subset hd
  · apply le_antisymm
    · intro x hx
      exact ⟨hx.2.1, hx.1.2⟩
    · intro x hx
      exact ⟨⟨fun i hi => hx.1 i (hI' hi), hx.2⟩, hx.1, by simp⟩
