import OMAStatements.S_arxiv_1808_05851
import Mathlib

theorem OMA.single_sum {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (ω : LinearMap.BilinForm K V) (x : Fin m → V) (j : Fin m) (w : V) :
    (∑ i, ω (x i) (Pi.single (M := fun _ => V) j w i)) = ω (x j) w := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_05851.main := by
  intro K V _ _ _ _ p m _ hp hm ω hAlt hω
  have hsep : ∀ a : V, (∀ b, ω a b = 0) → a = 0 := by
    intro a ha
    exact hω.1 a ha
  constructor
  · intro h hpm
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hmK : (m : K) = 0 := (CharP.cast_eq_zero_iff K p m).2 hpm
    have hsum : (∑ _i : Fin m, v) = 0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K, hmK, zero_smul]
    have := h (fun _ => v) hsum (by
      intro y hy
      rw [← map_sum (ω v), hy, map_zero])
    exact hv (congrFun this ⟨0, hm⟩)
  · intro hpm x hx horth
    have heq : ∀ j k, x j = x k := by
      intro j k
      have : x j - x k = 0 := hsep _ (fun w => by
        have h1 := horth (Pi.single (M := fun _ => V) j w - Pi.single (M := fun _ => V) k w) (by
          simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true, sub_self])
        simp only [Pi.sub_apply, map_sub, Finset.sum_sub_distrib, OMA.single_sum] at h1
        rw [map_sub, LinearMap.sub_apply, h1])
      exact sub_eq_zero.1 this
    have hmK : (m : K) ≠ 0 := fun h0 => hpm ((CharP.cast_eq_zero_iff K p m).1 h0)
    have hall : (∑ i, x i) = (m : K) • x ⟨0, hm⟩ := by
      rw [show (fun i => x i) = fun _ => x ⟨0, hm⟩ from funext fun i => heq i _]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K]
    rw [hall] at hx
    have h0 : x ⟨0, hm⟩ = 0 := (smul_eq_zero.1 hx).resolve_left hmK
    funext i
    rw [heq i ⟨0, hm⟩, h0]; rfl
