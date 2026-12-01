import OMAStatements.S_mo_141516
import Mathlib

namespace OMA

/-- The star: center `0`, one edge `{0, i}` for every other vertex `i`. -/
def starE (n : ℕ) : Finset (Finset (Fin (n+1))) :=
  ((Finset.univ : Finset (Fin (n+1))).erase 0).image (fun i => ({0, i} : Finset (Fin (n+1))))

theorem star_pair_inj (n : ℕ) :
    Function.Injective (fun i : Fin (n+1) => ({0, i} : Finset (Fin (n+1)))) := by
  intro i j h
  simp only at h
  have hi : i ∈ ({0, j} : Finset (Fin (n+1))) := by rw [← h]; simp
  have hj : j ∈ ({0, i} : Finset (Fin (n+1))) := by rw [h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with hi | hi
  · rcases hj with hj | hj
    · rw [hi, hj]
    · exact hj.symm
  · exact hi

theorem star_biUnion (n : ℕ) (S : Finset (Fin (n+1))) (hS : S.Nonempty) :
    (S.image (fun i => ({0, i} : Finset (Fin (n+1))))).biUnion id = insert 0 S := by
  ext x
  rw [Finset.mem_biUnion, Finset.mem_insert]
  constructor
  · rintro ⟨e, he, hx⟩
    rw [Finset.mem_image] at he
    obtain ⟨i, hi, rfl⟩ := he
    simp only [id, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (hx ▸ hi)
  · rintro (hx | hx)
    · obtain ⟨i, hi⟩ := hS
      exact ⟨{0, i}, Finset.mem_image.mpr ⟨i, hi, rfl⟩, by simp [hx]⟩
    · exact ⟨{0, x}, Finset.mem_image.mpr ⟨x, hx, rfl⟩, by simp⟩

theorem star_zero_not_mem (n : ℕ) (S : Finset (Fin (n+1)))
    (hS : S ⊆ (Finset.univ : Finset (Fin (n+1))).erase 0) : (0 : Fin (n+1)) ∉ S := by
  intro h
  have := hS h
  simp at this

theorem star_subgraphs (n t : ℕ) (ht : 1 ≤ t) :
    S_mo_141516.subgraphs (starE n) (t+1) =
      (((Finset.univ : Finset (Fin (n+1))).erase 0).powersetCard t).image
        (fun S => S.image (fun i => ({0, i} : Finset (Fin (n+1))))) := by
  ext F
  simp only [S_mo_141516.subgraphs, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
    Finset.mem_powersetCard]
  constructor
  · rintro ⟨hF, hc⟩
    obtain ⟨S, hS, rfl⟩ := Finset.subset_image_iff.mp hF
    refine ⟨S, ⟨hS, ?_⟩, rfl⟩
    rcases S.eq_empty_or_nonempty with h0 | hne
    · subst h0
      simp at hc
    · rw [star_biUnion n S hne, Finset.card_insert_of_notMem (star_zero_not_mem n S hS)] at hc
      omega
  · rintro ⟨S, ⟨hS, hcard⟩, rfl⟩
    have hne : S.Nonempty := by
      rw [← Finset.card_pos]; omega
    refine ⟨Finset.image_subset_image hS, ?_⟩
    rw [star_biUnion n S hne, Finset.card_insert_of_notMem (star_zero_not_mem n S hS)]
    omega

theorem star_card_of_mem (n t : ℕ) (ht : 1 ≤ t) (F : Finset (Finset (Fin (n+1))))
    (hF : F ∈ S_mo_141516.subgraphs (starE n) (t+1)) : F.card = t := by
  rw [star_subgraphs n t ht] at hF
  simp only [Finset.mem_image, Finset.mem_powersetCard] at hF
  obtain ⟨S, ⟨_, hc⟩, rfl⟩ := hF
  rw [Finset.card_image_of_injective _ (star_pair_inj n), hc]

theorem star_odd (n t : ℕ) (ht : 1 ≤ t) (hodd : t % 2 = 1) :
    S_mo_141516.oddCount (starE n) (t+1) = n.choose t := by
  unfold S_mo_141516.oddCount
  have h1 : (S_mo_141516.subgraphs (starE n) (t+1)).filter (fun F => F.card % 2 = 1) =
      S_mo_141516.subgraphs (starE n) (t+1) := by
    apply Finset.filter_true_of_mem
    intro F hF
    rw [star_card_of_mem n t ht F hF, hodd]
  rw [h1, star_subgraphs n t ht,
    Finset.card_image_of_injective _ (Finset.image_injective (star_pair_inj n)),
    Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]
  simp

theorem star_even (n t : ℕ) (ht : 1 ≤ t) (hodd : t % 2 = 1) :
    S_mo_141516.evenCount (starE n) (t+1) = 0 := by
  unfold S_mo_141516.evenCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro F hF
  rw [star_card_of_mem n t ht F hF]
  omega

theorem star_bits (n t : ℕ) (ht : 1 ≤ t) (hodd : t % 2 = 1) (htn : t ≤ n) :
    Nat.size (n.choose t) ≤ S_mo_141516.bits (starE n) := by
  unfold S_mo_141516.bits
  have h : (S_mo_141516.delta (starE n) (t+1)).natAbs = n.choose t := by
    unfold S_mo_141516.delta
    rw [star_odd n t ht hodd, star_even n t ht hodd]
    simp
  rw [← h]
  exact Finset.le_sup (f := fun w => Nat.size (S_mo_141516.delta (starE n) w).natAbs)
    (Finset.mem_range.mpr (by omega))

theorem star_card (n : ℕ) : (starE n).card = n := by
  unfold starE
  rw [Finset.card_image_of_injective _ (star_pair_inj n),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  simp

theorem star_edge_card (n : ℕ) : ∀ e ∈ starE n, e.card = 2 := by
  intro e he
  unfold starE at he
  rw [Finset.mem_image] at he
  obtain ⟨i, hi, rfl⟩ := he
  rw [Finset.mem_erase] at hi
  exact Finset.card_pair_eq_two_iff.mpr (Ne.symm hi.1)

theorem star_conn (n : ℕ) : S_mo_141516.IsConnectedHypergraph (starE n) := by
  intro u v
  have key : ∀ x : Fin (n+1), x ≠ 0 → ({0, x} : Finset (Fin (n+1))) ∈ starE n := by
    intro x hx
    unfold starE
    exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩
  have h1 : ∀ x : Fin (n+1),
      Relation.ReflTransGen (fun x y => ∃ e ∈ starE n, x ∈ e ∧ y ∈ e) x 0 := by
    intro x
    by_cases hx : x = 0
    · subst hx; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨{0, x}, key x hx, by simp, by simp⟩
  have h2 : ∀ x : Fin (n+1),
      Relation.ReflTransGen (fun x y => ∃ e ∈ starE n, x ∈ e ∧ y ∈ e) 0 x := by
    intro x
    by_cases hx : x = 0
    · subst hx; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨{0, x}, key x hx, by simp, by simp⟩
  exact (h1 u).trans (h2 v)

theorem two_mul_add_one_le_two_pow (t : ℕ) (ht : 3 ≤ t) : 2 * t + 1 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

theorem two_pow_le_central (t : ℕ) (ht : 3 ≤ t) : 2 ^ t ≤ (2 * t).choose t := by
  have h2 := two_mul_add_one_le_two_pow t ht
  have h1 := Nat.four_pow_le_two_mul_add_one_mul_central_binom t
  have h3 : (4:ℕ) ^ t = 2 ^ t * 2 ^ t := by rw [← mul_pow]; norm_num
  rw [h3] at h1
  have h4 : 2 ^ t * 2 ^ t ≤ 2 ^ t * (2 * t).choose t :=
    le_trans h1 (Nat.mul_le_mul_right _ h2)
  exact Nat.le_of_mul_le_mul_left h4 (by positivity)

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141516.main) := by
  intro h
  obtain ⟨M, hM⟩ := h 2 (1/2) (by norm_num)
  have hmain := hM (2 * (2 * M + 3) + 1) (OMA.starE (2 * (2 * M + 3)))
    (OMA.star_edge_card _) (OMA.star_conn _) (by rw [OMA.star_card]; omega)
  rw [OMA.star_card] at hmain
  have hb := OMA.star_bits (2 * (2 * M + 3)) (2 * M + 3) (by omega) (by omega) (by omega)
  have hc := OMA.two_pow_le_central (2 * M + 3) (by omega)
  have hs : 2 * M + 3 < Nat.size ((2 * (2 * M + 3)).choose (2 * M + 3)) := Nat.lt_size.mpr hc
  have hge : 2 * M + 3 + 1 ≤ OMA.S_mo_141516.bits (OMA.starE (2 * (2 * M + 3))) := by omega
  have hR : ((2 * M + 3 + 1 : ℕ) : ℝ) ≤ (OMA.S_mo_141516.bits (OMA.starE (2 * (2 * M + 3))) : ℝ) := by
    exact_mod_cast hge
  push_cast at hR hmain
  linarith
