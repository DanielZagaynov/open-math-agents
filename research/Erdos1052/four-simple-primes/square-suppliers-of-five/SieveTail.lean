import ProgressionTail

/-! Square factors in the product tail lie in four residue classes modulo 30.
The other factors have exponent at least three. -/

namespace Erdos1052Progression

private def residues : Finset ℕ := {1,11,19,29}

private theorem square_residue {p : ℕ} (hp : p.Prime) (big : 5<p)
    (h5 : ¬5∣1+p^2) : p%30 ∈ residues := by
  have fin : ∀ i:Fin 30, ¬2∣(i:ℕ) → ¬3∣(i:ℕ) → ¬5∣(i:ℕ) →
      ¬5∣1+(i:ℕ)^2 → (i:ℕ)∈residues := by decide
  have h : p ≡ p%30 [MOD 30] := by simp [Nat.ModEq]
  apply fin ⟨p%30,Nat.mod_lt _ (by decide)⟩
  · intro hk
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp ((h.dvd_iff (by decide : 2∣30)).mpr hk)
    omega
  · intro hk
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp ((h.dvd_iff (by decide : 3∣30)).mpr hk)
    omega
  · intro hk
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp ((h.dvd_iff (by decide : 5∣30)).mpr hk)
    omega
  · intro hk
    exact h5 ((((h.pow 2).add_left 1).dvd_iff (by decide : 5∣30)).mpr hk)

theorem sieve_tail (s : Finset ℕ) (e : ℕ → ℕ) (M : ℕ) (cut : 30<M)
    (hs : ∀ p∈s, M≤p ∧ p.Prime ∧ 2≤e p ∧ ¬5∣1+p^e p) :
    (∏ p∈s, (1+((p:ℚ)^e p)⁻¹)) ≤
      (1+1/(30*((M:ℚ)-30)))^4 * (1+1/((M:ℚ)*((M:ℚ)-1))) := by
  classical
  let lo := s.filter (fun p=> e p=2)
  let hi := s.filter (fun p=> ¬e p=2)
  let F := fun p : ℕ => 1+((p:ℚ)^e p)⁻¹
  let B : ℚ := 1+1/(30*((M:ℚ)-30))
  have key : ∀p∈lo, p%30∈residues := by
    intro p hp
    obtain ⟨hp',eq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hM,pr,_,no5⟩ := hs p hp'
    exact square_residue pr (by omega) (by rwa [eq] at no5)
  have one (b : ℕ) : (∏ p∈lo.filter (fun p=>p%30=b), F p) ≤ B := by
    let t := lo.filter (fun p=>p%30=b)
    have get {p : ℕ} (hp : p∈t) : p∈s ∧ e p=2 ∧ p%30=b := by
      obtain ⟨hlo,r⟩ := Finset.mem_filter.mp hp
      obtain ⟨hs,e⟩ := Finset.mem_filter.mp hlo
      exact ⟨hs,e,r⟩
    have hgap (p : ℕ) (hp : p∈t) (q : ℕ) (hq : q∈t) (pq : p<q) : p+30≤q :=
      Nat.ModEq.add_le_of_lt (show p≡q [MOD 30] from (get hp).2.2.trans (get hq).2.2.symm) pq
    have htail := gap_tail 30 1 (by decide) (by decide) t M cut (fun p hp=>(hs p (get hp).1).1) hgap
    calc (∏p∈t,F p) = ∏p∈t, (1+1/((p:ℚ)^2)) := by
               apply Finset.prod_congr rfl
               intro p hp
               simp [F,(get hp).2.1,one_div]
         _ ≤ _ := by simpa [B] using htail
  have hlow : (∏p∈lo,F p) ≤ B^4 := by
    rw [←Finset.prod_fiberwise_of_maps_to key F]
    calc _ ≤ ∏ _ ∈ residues, B := Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg (fun _ _=>by dsimp [F]; positivity)) (fun b _=>one b)
         _ = _ := by rw [Finset.prod_const,show residues.card=4 by decide]
  have hhigh : (∏p∈hi,F p) ≤ 1+1/((M:ℚ)*((M:ℚ)-1)) := by
    have htail := gap_tail 1 M (by decide) (by omega) hi M (by omega)
      (fun p hp => (hs p (Finset.mem_filter.mp hp).1).1) (by intros; omega)
    calc _ ≤ ∏p∈hi, (1+1/((M:ℚ)*(p:ℚ)^2)) := by
                apply Finset.prod_le_prod (fun p hp=>by dsimp [F]; positivity)
                intro p hp
                obtain ⟨hp',neq⟩ := Finset.mem_filter.mp hp
                obtain ⟨mm,pr,emin,_⟩ := hs p hp'
                have p1 : (1:ℚ)≤p := by exact_mod_cast pr.one_le
                have mq : (M:ℚ)≤p := by exact_mod_cast mm
                have pos : (0:ℚ)<M := by exact_mod_cast (by omega : 0<M)
                have mp : (M:ℚ)*(p:ℚ)^2 ≤ (p:ℚ)^e p := calc
                  _ ≤ (p:ℚ)*(p:ℚ)^2 := mul_le_mul_of_nonneg_right mq (by positivity)
                  _ = (p:ℚ)^3 := by ring
                  _ ≤ _ := pow_le_pow_right₀ p1 (by omega)
                dsimp [F]
                simpa only [one_div] using (add_le_add_right (inv_anti₀ (by positivity) mp) 1)
         _ ≤ _ := by simpa using htail
  have split := Finset.prod_filter_mul_prod_filter_not s (fun p=> e p=2) F
  change (∏p∈lo,F p)*(∏p∈hi,F p)=_ at split
  rw [←split]
  have bpos : 0≤B := by
    have : (0:ℚ)<(M:ℚ)-30 := sub_pos.mpr (by exact_mod_cast cut)
    dsimp [B]; positivity
  exact mul_le_mul hlow hhigh (Finset.prod_nonneg (fun p hp=>by dsimp [F]; positivity)) (pow_nonneg bpos _)

end Erdos1052Progression
#print axioms Erdos1052Progression.sieve_tail
