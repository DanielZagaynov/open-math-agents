import OMAStatements.S_mo_452126
import Mathlib

noncomputable def OMA.sym {V : Type} [AddCommGroup V] [Module ℝ V] (φ ψ : V →ₗ[ℝ] ℝ) :
    V → V → ℝ :=
  fun u v => φ u * ψ v + ψ u * φ v

theorem OMA.sym_apply {V : Type} [AddCommGroup V] [Module ℝ V] (φ ψ : V →ₗ[ℝ] ℝ) (u v : V) :
    OMA.sym φ ψ u v = φ u * ψ v + ψ u * φ v := rfl

noncomputable def OMA.symL {V : Type} [AddCommGroup V] [Module ℝ V] (lam : V →ₗ[ℝ] ℝ) :
    (V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V → V → ℝ) where
  toFun ψ := OMA.sym lam ψ
  map_add' ψ₁ ψ₂ := by
    funext u v
    simp only [OMA.sym_apply, LinearMap.add_apply, Pi.add_apply]
    ring
  map_smul' c ψ := by
    funext u v
    simp only [OMA.sym_apply, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, Pi.smul_apply]
    ring

noncomputable def OMA.resB {V : Type} [AddCommGroup V] [Module ℝ V] (H : Submodule ℝ V) :
    (V → V → ℝ) →ₗ[ℝ] (H → H → ℝ) where
  toFun β := fun u v => β u v
  map_add' β₁ β₂ := rfl
  map_smul' c β := rfl

noncomputable def OMA.matT (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ((Fin n → ℝ) → (Fin n → ℝ) → ℝ) where
  toFun M := fun u v => ∑ i, ∑ j, u i * (M i j * v j)
  map_add' M N := by
    funext u v
    simp only [Matrix.add_apply, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' c M := by
    funext u v
    simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

theorem OMA.matT_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    OMA.matT n M u v = ∑ i, ∑ j, u i * (M i j * v j) := rfl

noncomputable def OMA.coeL {V : Type} [AddCommGroup V] [Module ℝ V] :
    (V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun φ := fun v => φ v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def OMA.resG {V : Type} [AddCommGroup V] [Module ℝ V] (H : Submodule ℝ V) :
    (V → ℝ) →ₗ[ℝ] (H → ℝ) where
  toFun k := fun h => k h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def OMA.resF {V : Type} [AddCommGroup V] [Module ℝ V] (H : Submodule ℝ V) :
    (V →ₗ[ℝ] ℝ) →ₗ[ℝ] (H → ℝ) where
  toFun ψ := fun h => ψ h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option maxHeartbeats 1000000 in
theorem OMA.key : ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
    Module.finrank ℝ V = n →
    ∀ (W : Submodule ℝ (V → V → ℝ)) [FiniteDimensional ℝ W] (B : Submodule ℝ (V → ℝ))
      [FiniteDimensional ℝ B],
      (∀ φ : V →ₗ[ℝ] ℝ, (φ : V → ℝ) ∉ B → ∃ ψ : V →ₗ[ℝ] ℝ, ψ ≠ 0 ∧ OMA.sym φ ψ ∈ W) →
      n ≤ Module.finrank ℝ W + Module.finrank ℝ B := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ _ W _ B _ _
    exact Nat.zero_le _
  | succ n ih =>
    intro V _ _ _ hV W _ B _ hyp
    by_cases hB : ∀ φ : V →ₗ[ℝ] ℝ, (φ : V → ℝ) ∈ B
    · have h1 : Module.finrank ℝ (V →ₗ[ℝ] ℝ) ≤ Module.finrank ℝ B :=
        LinearMap.finrank_le_finrank_of_injective
          (f := LinearMap.codRestrict B OMA.coeL hB)
          (fun a b h => DFunLike.coe_injective (congrArg Subtype.val h))
      have h2 : Module.finrank ℝ (V →ₗ[ℝ] ℝ) = n + 1 := Subspace.dual_finrank_eq.trans hV
      omega
    · push Not at hB
      obtain ⟨lam, hlam⟩ := hB
      have hlam0 : lam ≠ 0 := by
        intro h
        apply hlam
        have e0 : ((0 : V →ₗ[ℝ] ℝ) : V → ℝ) = 0 := rfl
        rw [h, e0]
        exact B.zero_mem
      obtain ⟨v0, hv0⟩ : ∃ v0 : V, lam v0 = 1 := by
        by_contra hcon
        apply hlam0
        refine LinearMap.ext fun v => ?_
        show lam v = 0
        by_contra hv
        exact hcon ⟨(lam v)⁻¹ • v, by rw [map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hv⟩
      have hHdim : Module.finrank ℝ (LinearMap.ker lam) = n := by
        have h := Module.Dual.finrank_ker_add_one_of_ne_zero hlam0
        omega
      have hker : ∀ h : LinearMap.ker lam, lam (h : V) = 0 := fun h => LinearMap.mem_ker.mp h.2
      obtain ⟨π, hπ⟩ : ∃ π : V →ₗ[ℝ] LinearMap.ker lam,
          ∀ v : V, ((π v : LinearMap.ker lam) : V) = v - lam v • v0 :=
        ⟨LinearMap.codRestrict (LinearMap.ker lam) (LinearMap.id - lam.smulRight v0)
          (fun v => by simp [hv0]), fun v => rfl⟩
      have hπker : ∀ h : LinearMap.ker lam, π (h : V) = h := by
        intro h
        apply Subtype.ext
        rw [hπ, hker h, zero_smul, sub_zero]
      obtain ⟨K, hK⟩ : ∃ K : Submodule ℝ (V →ₗ[ℝ] ℝ),
          ∀ ψ : V →ₗ[ℝ] ℝ, ψ ∈ K ↔ OMA.sym lam ψ ∈ W :=
        ⟨W.comap (OMA.symL lam), fun ψ => Iff.rfl⟩
      obtain ⟨f, hf⟩ : ∃ f : W →ₗ[ℝ] (LinearMap.ker lam → LinearMap.ker lam → ℝ),
          ∀ (β : W) (u v : LinearMap.ker lam),
            f β u v = (β : V → V → ℝ) (u : V) (v : V) :=
        ⟨(OMA.resB (LinearMap.ker lam)).domRestrict W, fun β u v => rfl⟩
      obtain ⟨Kf, hKf1, hKf2, hKf3⟩ : ∃ Kf : Submodule ℝ (V → ℝ),
          (∀ ψ : V →ₗ[ℝ] ℝ, ψ ∈ K → (ψ : V → ℝ) ∈ Kf) ∧
          Module.finrank ℝ Kf = Module.finrank ℝ K ∧ FiniteDimensional ℝ Kf :=
        ⟨LinearMap.range (OMA.coeL.domRestrict K), fun ψ hψ => ⟨⟨ψ, hψ⟩, rfl⟩,
          LinearMap.finrank_range_of_inj
            (fun a b h => Subtype.ext (DFunLike.coe_injective h)), inferInstance⟩
      obtain ⟨r, hr⟩ : ∃ r : Kf →ₗ[ℝ] (LinearMap.ker lam → ℝ),
          ∀ (k : Kf) (h : LinearMap.ker lam), r k h = (k : V → ℝ) (h : V) :=
        ⟨(OMA.resG (LinearMap.ker lam)).domRestrict Kf, fun k h => rfl⟩
      have hrn : Module.finrank ℝ (LinearMap.range f) + Module.finrank ℝ (LinearMap.ker f)
          = Module.finrank ℝ W := LinearMap.finrank_range_add_finrank_ker f
      have hKle : Module.finrank ℝ K ≤ Module.finrank ℝ (LinearMap.ker f) := by
        obtain ⟨g, hg⟩ : ∃ g : K →ₗ[ℝ] W, ∀ ψ : K,
            ((g ψ : W) : V → V → ℝ) = OMA.sym lam (ψ : V →ₗ[ℝ] ℝ) :=
          ⟨(OMA.symL lam).restrict (fun ψ hψ => (hK ψ).mp hψ), fun ψ => rfl⟩
        have hinj : Function.Injective g := by
          intro ψ₁ ψ₂ h12
          have h3 : OMA.sym lam (ψ₁ : V →ₗ[ℝ] ℝ) = OMA.sym lam (ψ₂ : V →ₗ[ℝ] ℝ) := by
            rw [← hg, ← hg, h12]
          apply Subtype.ext
          refine LinearMap.ext fun v => ?_
          have e1 := congrFun (congrFun h3 v0) v0
          have e2 := congrFun (congrFun h3 v0) v
          simp only [OMA.sym_apply, hv0] at e1 e2
          have e1' : (ψ₁ : V →ₗ[ℝ] ℝ) v0 = (ψ₂ : V →ₗ[ℝ] ℝ) v0 := by linarith
          rw [e1'] at e2
          linarith
        have hle : LinearMap.range g ≤ LinearMap.ker f := by
          rintro _ ⟨ψ, rfl⟩
          rw [LinearMap.mem_ker]
          funext u v
          rw [hf, hg, OMA.sym_apply, hker u, hker v]
          simp
        calc Module.finrank ℝ K = Module.finrank ℝ (LinearMap.range g) :=
              (LinearMap.finrank_range_of_inj hinj).symm
          _ ≤ Module.finrank ℝ (LinearMap.ker f) := Submodule.finrank_mono hle
      have star : ∀ φ' : LinearMap.ker lam →ₗ[ℝ] ℝ, (lam ∈ K → (φ' : LinearMap.ker lam → ℝ) ∉ LinearMap.range r) →
          ∃ ψ' : LinearMap.ker lam →ₗ[ℝ] ℝ, ψ' ≠ 0 ∧ OMA.sym φ' ψ' ∈ LinearMap.range f := by
        intro φ' hφ'
        have hlift : ∀ (t : ℝ) (h : LinearMap.ker lam),
            (φ'.comp π + t • lam) (h : V) = φ' h := by
          intro t h
          rw [LinearMap.add_apply, LinearMap.comp_apply, hπker h, LinearMap.smul_apply, hker h,
            smul_zero, add_zero]
        have hdiff : ∀ s t : ℝ,
            (φ'.comp π + t • lam) - (φ'.comp π + s • lam) = (t - s) • lam := by
          intro s t
          refine LinearMap.ext fun x => ?_
          simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
          ring
        have hex : ∃ t : ℝ, ((φ'.comp π + t • lam : V →ₗ[ℝ] ℝ) : V → ℝ) ∉ B ∧
            (φ'.comp π + t • lam) ∉ K := by
          by_contra hcon
          push Not at hcon
          have hBB : ∀ s t : ℝ, s ≠ t → ((φ'.comp π + s • lam : V →ₗ[ℝ] ℝ) : V → ℝ) ∈ B →
              ((φ'.comp π + t • lam : V →ₗ[ℝ] ℝ) : V → ℝ) ∈ B → False := by
            intro s t hst hs ht
            have hd := B.sub_mem ht hs
            have e : ((φ'.comp π + t • lam : V →ₗ[ℝ] ℝ) : V → ℝ)
                - ((φ'.comp π + s • lam : V →ₗ[ℝ] ℝ) : V → ℝ) = (t - s) • (lam : V → ℝ) := by
              funext x
              simp only [Pi.sub_apply, Pi.smul_apply, LinearMap.add_apply, LinearMap.smul_apply,
                smul_eq_mul]
              ring
            rw [e] at hd
            exact hlam ((B.smul_mem_iff (sub_ne_zero.mpr (Ne.symm hst))).mp hd)
          have hKK : ∀ s t : ℝ, s ≠ t → (φ'.comp π + s • lam) ∈ K →
              (φ'.comp π + t • lam) ∈ K → lam ∈ K := by
            intro s t hst hs ht
            have hd := K.sub_mem ht hs
            rw [hdiff] at hd
            exact (K.smul_mem_iff (sub_ne_zero.mpr (Ne.symm hst))).mp hd
          have hlamK : lam ∈ K := by
            by_cases h0 : ((φ'.comp π + (0:ℝ) • lam : V →ₗ[ℝ] ℝ) : V → ℝ) ∈ B
            · exact hKK 1 2 (by norm_num)
                (hcon 1 (fun h => hBB 0 1 (by norm_num) h0 h))
                (hcon 2 (fun h => hBB 0 2 (by norm_num) h0 h))
            · by_cases h1 : ((φ'.comp π + (1:ℝ) • lam : V →ₗ[ℝ] ℝ) : V → ℝ) ∈ B
              · exact hKK 0 2 (by norm_num) (hcon 0 h0)
                  (hcon 2 (fun h => hBB 1 2 (by norm_num) h1 h))
              · exact hKK 0 1 (by norm_num) (hcon 0 h0) (hcon 1 h1)
          have h0K : φ'.comp π ∈ K := by
            by_cases h0 : ((φ'.comp π + (0:ℝ) • lam : V →ₗ[ℝ] ℝ) : V → ℝ) ∈ B
            · have h1 : (φ'.comp π + (1:ℝ) • lam) ∈ K :=
                hcon 1 (fun h => hBB 0 1 (by norm_num) h0 h)
              have h2 := K.sub_mem h1 (K.smul_mem (1:ℝ) hlamK)
              rwa [add_sub_cancel_right] at h2
            · have h2 := hcon 0 h0
              rwa [zero_smul, add_zero] at h2
          refine hφ' hlamK (LinearMap.mem_range.mpr
            ⟨⟨((φ'.comp π : V →ₗ[ℝ] ℝ) : V → ℝ), hKf1 _ h0K⟩, ?_⟩)
          funext h
          rw [hr]
          show φ' (π (h : V)) = φ' h
          rw [hπker h]
        obtain ⟨t, htB, htK⟩ := hex
        obtain ⟨ψ, hψ0, hψW⟩ := hyp _ htB
        have hsub : ∀ h : LinearMap.ker lam,
            (ψ.comp (LinearMap.ker lam).subtype) h = ψ (h : V) := fun h => rfl
        refine ⟨ψ.comp (LinearMap.ker lam).subtype, ?_, LinearMap.mem_range.mpr ⟨⟨_, hψW⟩, ?_⟩⟩
        · intro hres0
          have hψv : ∀ v : V, ψ v = ψ v0 * lam v := by
            intro v
            have h1 : ψ ((π v : LinearMap.ker lam) : V) = 0 := by
              rw [← hsub, hres0, LinearMap.zero_apply]
            rw [hπ, map_sub, map_smul, smul_eq_mul] at h1
            linear_combination h1
          have hc : ψ v0 ≠ 0 := by
            intro h0
            apply hψ0
            refine LinearMap.ext fun v => ?_
            rw [hψv v, h0, zero_mul, LinearMap.zero_apply]
          apply htK
          rw [hK]
          have e : OMA.sym (φ'.comp π + t • lam) ψ
              = ψ v0 • OMA.sym lam (φ'.comp π + t • lam) := by
            funext u v
            simp only [Pi.smul_apply, smul_eq_mul, OMA.sym_apply]
            rw [hψv u, hψv v]
            ring
          rw [e] at hψW
          exact (W.smul_mem_iff hc).mp hψW
        · funext u v
          rw [hf]
          show OMA.sym (φ'.comp π + t • lam) ψ (u : V) (v : V) = _
          rw [OMA.sym_apply, OMA.sym_apply, hlift t u, hlift t v, hsub, hsub]
      by_cases hlamK : lam ∈ K
      · have hih := ih (LinearMap.ker lam) hHdim (LinearMap.range f) (LinearMap.range r)
          (fun φ' hφ' => star φ' (fun _ => hφ'))
        have hrn2 : Module.finrank ℝ (LinearMap.range r) + Module.finrank ℝ (LinearMap.ker r)
            = Module.finrank ℝ Kf := LinearMap.finrank_range_add_finrank_ker r
        have hmem : (⟨(lam : V → ℝ), hKf1 lam hlamK⟩ : Kf) ∈ LinearMap.ker r := by
          rw [LinearMap.mem_ker]
          funext h
          rw [hr]
          exact hker h
        have hne : (⟨⟨(lam : V → ℝ), hKf1 lam hlamK⟩, hmem⟩ : LinearMap.ker r) ≠ 0 := by
          intro h
          have h5 : lam v0 = 0 :=
            congrArg (fun z : LinearMap.ker r => ((z : Kf) : V → ℝ) v0) h
          rw [hv0] at h5
          exact one_ne_zero h5
        have hpos : 0 < Module.finrank ℝ (LinearMap.ker r) :=
          (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := LinearMap.ker r)).mpr ⟨_, hne⟩
        omega
      · have hih := ih (LinearMap.ker lam) hHdim (LinearMap.range f) ⊥
          (fun φ' _ => star φ' (fun h => absurd h hlamK))
        have hpos : 0 < Module.finrank ℝ Kf := by
          obtain ⟨ψ, hψ0, hψW⟩ := hyp lam hlam
          have hne : (⟨(ψ : V → ℝ), hKf1 ψ ((hK ψ).mpr hψW)⟩ : Kf) ≠ 0 := by
            intro h
            apply hψ0
            refine LinearMap.ext fun x => ?_
            exact congrFun (congrArg Subtype.val h) x
          exact (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := Kf)).mpr ⟨_, hne⟩
        rw [finrank_bot] at hih
        omega

theorem OMA.solution : type_of% @OMA.S_mo_452126.main := by
  intro n hn W hW hsymm hyp
  have hkey : ∀ φ : (Fin n → ℝ) →ₗ[ℝ] ℝ,
      (φ : (Fin n → ℝ) → ℝ) ∉ (⊥ : Submodule ℝ ((Fin n → ℝ) → ℝ)) →
      ∃ ψ : (Fin n → ℝ) →ₗ[ℝ] ℝ, ψ ≠ 0 ∧ OMA.sym φ ψ ∈ W.map (OMA.matT n) := by
    intro φ hφ
    have hφ0 : φ ≠ 0 := by
      intro h
      apply hφ
      have e0 : ((0 : (Fin n → ℝ) →ₗ[ℝ] ℝ) : (Fin n → ℝ) → ℝ) = 0 := rfl
      rw [h, e0]
      exact Submodule.zero_mem _
    obtain ⟨x, hx⟩ : ∃ x : Fin n → ℝ, x = fun i => φ (fun j => if i = j then 1 else 0) :=
      ⟨_, rfl⟩
    have hφx : ∀ u : Fin n → ℝ, φ u = ∑ i, x i * u i := by
      intro u
      rw [LinearMap.pi_apply_eq_sum_univ φ u, hx]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, mul_comm]
    have hx0 : x ≠ 0 := by
      intro h
      apply hφ0
      refine LinearMap.ext fun u => ?_
      rw [hφx u, h]
      simp
    obtain ⟨a, ha0, haW⟩ := hyp x hx0
    obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ u, ψ u = ∑ i, a i * u i := by
      refine ⟨∑ i, a i • (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ), fun u => ?_⟩
      simp [LinearMap.sum_apply]
    refine ⟨ψ, ?_, Submodule.mem_map.mpr ⟨_, haW, ?_⟩⟩
    · intro h
      apply ha0
      funext j
      show a j = 0
      have h2 : (∑ i, a i * (Pi.single j (1:ℝ) : Fin n → ℝ) i) = a j := by
        simp [Pi.single_apply]
      have h3 := hψ (Pi.single j 1)
      rw [h, LinearMap.zero_apply, h2] at h3
      exact h3.symm
    · funext u v
      rw [OMA.matT_apply, OMA.sym_apply, hφx u, hφx v, hψ u, hψ v, Finset.sum_mul_sum, Finset.sum_mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [OMA.S_mo_452126.symRankTwo, Matrix.of_apply]
      ring
  have key := OMA.key n (Fin n → ℝ) (Module.finrank_fin_fun ℝ) (W.map (OMA.matT n)) ⊥ hkey
  have h1 := Submodule.finrank_map_le (OMA.matT n) W
  rw [finrank_bot] at key
  omega
