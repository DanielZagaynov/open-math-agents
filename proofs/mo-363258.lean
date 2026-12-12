import OMAStatements.S_mo_363258
import Mathlib

theorem OMA.dsum_zero {C : Type} [AddCommGroup C] : ∀ (n : ℕ) (f : Fin n → Fin n → C),
    (∀ a, f a a = 0) → (∀ a c, f a c + f c a = 0) → ∑ a, ∑ c, f a c = 0 := by
  intro n
  induction n with
  | zero => intro f _ _; simp
  | succ n ih =>
    intro f h1 h2
    simp only [Fin.sum_univ_succ]
    have := ih (fun a c => f a.succ c.succ) (fun a => h1 _) (fun a c => h2 _ _)
    rw [Finset.sum_add_distrib, this, h1]
    have h3 : ∑ x : Fin n, f 0 x.succ + ∑ x : Fin n, f x.succ 0 = 0 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero (fun x _ => h2 _ _)
    rw [zero_add, add_zero]; exact h3

theorem OMA.part2 : (∀ (R C : Type) [CommRing R] [AddCommGroup C] [Module R C]
      (r : ℕ) (b : C →ₗ[R] C) (j : Fin r → (C →ₗ[R] C)) (u : Fin r → R),
      (∀ x, b (b x) = 0) →
      (∀ a x, j a (j a x) = 0) →
      (∀ a b' x, j a (j b' x) + j b' (j a x) = 0) →
      let b_e : C → C := fun x => b x - ∑ a : Fin r, u a • j a x
      ∀ x, b_e (b_e x) = -∑ a : Fin r, u a • (b (j a x) + j a (b x))) := by
  intro R C _ _ _ r b j u hb hj hjj
  dsimp only
  intro x
  have hS : ∑ a : Fin r, ∑ c : Fin r, (u a * u c) • j a (j c x) = 0 := by
    apply OMA.dsum_zero
    · intro a; rw [hj, smul_zero]
    · intro a c; rw [mul_comm (u c) (u a), ← smul_add, hjj, smul_zero]
  simp only [map_sub, map_sum, map_smul, hb, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_add, Finset.sum_add_distrib, smul_smul] at hS ⊢
  rw [hS]; abel

theorem OMA.part1 : (∀ (M C A : Type) [AddCommGroup M] [AddCommGroup C] [AddCommGroup A]
      (d ι : M →+ M) (b j : C →+ C) (pair : C →+ M →+ A),
      (∀ x, d (d x) = 0) →
      (∀ x, ι (ι x) = 0) →
      (∀ c, b (b c) = 0) →
      (∀ c, j (j c) = 0) →
      (∀ c x, pair (b c) x = pair c (d x)) →
      (∀ c x, pair (j c) x = pair c (ι x)) →
      let d_e : (ℕ → M) → (ℕ → M) := fun ω k =>
        match k with
        | 0 => d (ω 0)
        | k + 1 => d (ω (k + 1)) - ι (ω k)
      let b_BM : (ℕ → C) → (ℕ → C) := fun c k =>
        match k with
        | 0 => b (c 0)
        | k + 1 => b (c (k + 1)) - j (c k)
      let b_ord : (ℕ → C) → (ℕ → C) := fun c k => b (c k) - j (c (k + 1))
      (∀ ω, d_e (d_e ω) 0 = 0 ∧ ∀ k, d_e (d_e ω) (k + 1) = -(d (ι (ω k)) + ι (d (ω k)))) ∧
      (∀ c, b_BM (b_BM c) 0 = 0 ∧ ∀ k, b_BM (b_BM c) (k + 1) = -(b (j (c k)) + j (b (c k)))) ∧
      (∀ c k, b_ord (b_ord c) k = -(b (j (c (k + 1))) + j (b (c (k + 1))))) ∧
      (∀ c x, pair (b (j c) + j (b c)) x = pair c (d (ι x) + ι (d x))) ∧
      (∀ (N : ℕ) (c : ℕ → C) (ω : ℕ → M), c N = 0 →
        (∑ k : Fin N, pair (b_ord c k.1) (ω k.1)) = ∑ k : Fin N, pair (c k.1) (d_e ω k.1))) := by
  intro M C A _ _ _ d ι b j pair hd hι hb hj hpb hpj
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    refine ⟨by simp [hd], ?_⟩
    intro k
    cases k with
    | zero => simp [map_sub, hd]; abel
    | succ k => simp [map_sub, hd, hι]; abel
  · intro c
    refine ⟨by simp [hb], ?_⟩
    intro k
    cases k with
    | zero => simp [map_sub, hb]; abel
    | succ k => simp [map_sub, hb, hj]; abel
  · intro c k
    simp [map_sub, hb, hj]; abel
  · intro c x
    simp [map_add, hpb, hpj]; abel
  · intro N c ω hN
    have key : ∀ n : ℕ, (∑ k ∈ Finset.range (n+1), pair (b (c k) - j (c (k + 1))) (ω k))
        + pair (c (n+1)) (ι (ω n)) = ∑ k ∈ Finset.range (n+1), pair (c k)
          (match k with
            | 0 => d (ω 0)
            | k + 1 => d (ω (k + 1)) - ι (ω k)) := by
      intro n
      induction n with
      | zero => simp [map_sub, hpb, hpj]
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ (n := n+1), ← ih]
        simp [map_sub, hpb, hpj]; abel
    rw [Fin.sum_univ_eq_sum_range (fun k => pair (b (c k) - j (c (k + 1))) (ω k)),
      Fin.sum_univ_eq_sum_range (fun k => pair (c k) (match k with
            | 0 => d (ω 0)
            | k + 1 => d (ω (k + 1)) - ι (ω k)))]
    cases N with
    | zero => simp
    | succ n => rw [← key n, hN]; simp

theorem OMA.part3 : (let bS : (Fin 4 → ℤ) → (Fin 4 → ℤ) := fun v i =>
       match i.1 with
       | 0 => v 2
       | 1 => -v 2
       | _ => 0
     let jS : (Fin 4 → ℤ) → (Fin 4 → ℤ) := fun v i =>
       match i.1 with
       | 3 => v 2
       | _ => 0
     let b_eS : (ℕ → (Fin 4 → ℤ)) → (ℕ → (Fin 4 → ℤ)) := fun c k i =>
       match k with
       | 0 => bS (c 0) i
       | k + 1 => bS (c (k + 1)) i - jS (c k) i
     let N0 : Fin 4 → ℤ := fun i => if i = 0 then 1 else 0
     let S0 : Fin 4 → ℤ := fun i => if i = 1 then 1 else 0
     let e0 : Fin 4 → ℤ := fun i => if i = 2 then 1 else 0
     let σ0 : Fin 4 → ℤ := fun i => if i = 3 then 1 else 0
     (∀ v, bS (bS v) = 0) ∧
     (∀ v, jS (jS v) = 0) ∧
     (∀ v i, bS (jS v) i + jS (bS v) i = 0) ∧
     (∀ c, b_eS (b_eS c) = 0) ∧
     (let eConst : ℕ → (Fin 4 → ℤ) := fun k => if k = 0 then e0 else 0
      b_eS eConst 0 = N0 - S0 ∧
      b_eS eConst 1 = -σ0 ∧
      ∀ k, b_eS eConst (k + 2) = 0) ∧
     (∀ z, b_eS z = 0 → ∀ k, z k 2 = 0 ∧ bS (z k) = 0) ∧
     (∀ z, b_eS z = 0 →
       ∃ z' w,
         b_eS z' = 0 ∧
         (∀ k, z' k 1 = 0 ∧ z' k 2 = 0) ∧
         (∀ k i, z' k i = z k i + b_eS w k i) ∧
         (∀ K, (∀ k, K ≤ k → z k = 0) → ∀ k, K + 1 ≤ k → z' k = 0)) ∧
     (∀ (z₁ z₂ w : ℕ → (Fin 4 → ℤ)),
       (∀ k, z₁ k 1 = 0 ∧ z₁ k 2 = 0) →
       (∀ k, z₂ k 1 = 0 ∧ z₂ k 2 = 0) →
       (∀ k i, z₁ k i - z₂ k i = b_eS w k i) →
       z₁ = z₂)) := by
  intro bS jS b_eS N0 S0 e0 σ0
  have hb : ∀ v i, bS v i = if i = 0 then v 2 else if i = 1 then -v 2 else 0 := by
    intro v i; fin_cases i <;> rfl
  have hj : ∀ v i, jS v i = if i = 3 then v 2 else 0 := by
    intro v i; fin_cases i <;> rfl
  have he0 : ∀ c i, b_eS c 0 i = bS (c 0) i := fun c i => rfl
  have hes : ∀ c k i, b_eS c (k+1) i = bS (c (k+1)) i - jS (c k) i := fun c k i => rfl
  have hb2 : ∀ v, bS v 2 = 0 := fun v => rfl
  have hj2 : ∀ v, jS v 2 = 0 := fun v => rfl
  have hj1 : ∀ v, jS v 1 = 0 := fun v => rfl
  have he2 : ∀ c k, b_eS c k 2 = 0 := by
    intro c k; cases k <;> simp [he0, hes, hb2, hj2]
  have he1 : ∀ c k, b_eS c k 1 = - c k 2 := by
    intro c k; cases k <;> simp [he0, hes, hb, hj1]
  -- b_eS only reads the index-2 entries
  have hread : ∀ c, (∀ k, c k 2 = 0) → b_eS c = 0 := by
    intro c hc; funext k i
    cases k <;> fin_cases i <;> simp [he0, hes, hb, hj, hc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; funext i; fin_cases i <;> simp [hb]
  · intro v; funext i; fin_cases i <;> simp [hj]
  · intro v i; fin_cases i <;> simp [hb, hj]
  · intro c; exact hread _ (he2 c)
  · refine ⟨?_, ?_, ?_⟩
    · funext i; fin_cases i <;> simp [he0, hb, e0, N0, S0]
    · funext i; fin_cases i <;> simp [hes, hb, hj, e0, σ0]
    · intro k; funext i; fin_cases i <;> simp [hes, hb, hj]
  · intro z hz k
    have h2 : z k 2 = 0 := by
      cases k with
      | zero => have := congrFun (congrFun hz 0) 0; simpa [he0, hb] using this
      | succ k => have := congrFun (congrFun hz (k+1)) 0; simpa [hes, hb, hj] using this
    refine ⟨h2, ?_⟩
    funext i; fin_cases i <;> simp [hb, h2]
  · intro z hz
    have hz2 : ∀ k, z k 2 = 0 := by
      intro k
      cases k with
      | zero => have := congrFun (congrFun hz 0) 0; simpa [he0, hb] using this
      | succ k => have := congrFun (congrFun hz (k+1)) 0; simpa [hes, hb, hj] using this
    let w : ℕ → Fin 4 → ℤ := fun k i => if i = 2 then z k 1 else 0
    refine ⟨fun k i => z k i + b_eS w k i, w, ?_, ?_, fun k i => rfl, ?_⟩
    · exact hread (fun k i => z k i + b_eS w k i) (by intro k; simp [he2, hz2])
    · intro k; refine ⟨?_, ?_⟩
      · simp [he1, w]
      · simp [he2, hz2]
    · intro K hK k hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have h1 := hK (m+1) (by omega)
      have h0 := hK m (by omega)
      funext i
      simp only [hes, w, h1, h0]
      fin_cases i <;> simp [hb, hj]
  · intro z₁ z₂ w h1 h2 h
    have hw : ∀ k, w k 2 = 0 := by
      intro k; have := h k 1; rw [he1, (h1 k).1, (h2 k).1] at this; linarith
    have h0 := hread w hw
    funext k i
    have h3 := h k i
    rw [h0] at h3
    simp only [Pi.zero_apply] at h3
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_363258.main := by
  exact ⟨OMA.part1, OMA.part2, OMA.part3⟩
