import BranchInputs22531
import SmoothCutoff22531

/-! Estimating the reciprocals of actual outside primes in the 22531 branch. -/

open Finset UnitaryPerfectCandidateBounds UnitaryPerfectExceptionalSlice UnitaryPerfectRankin
  Erdos1052Outside22531

namespace UnitaryPerfectTail22531

private theorem odd_binary {q a m : ℕ} (hq : q%3=1) (hm : m%3=1) (hf : q+1=2^a*m) : Odd a := by
  by_contra bad
  have par : Even a := Nat.not_odd_iff_even.mp bad
  obtain ⟨j,rfl⟩ := par
  have e : 2^(j+j) = 4^j := by rw [←two_mul,pow_mul]; norm_num
  have four := (show 4 ≡ 1 [MOD 3] by decide).pow j
  have co : m ≡ 1 [MOD 3] := hm
  rw [e] at hf
  have hh : q+1 ≡ 1 [MOD 3] := by rw [hf]; simpa using four.mul co
  change (q+1)%3=1 at hh
  omega

theorem real_smooth_class {n z : ℕ} (B : Branch n z) (F : Finset ℕ)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<2224 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (hF : F ⊆ outside n z) (a u w : ℕ → ℕ) (I : ℕ → Finset ℕ)
    (hf : ∀ q∈F, 0<a q ∧ I q⊆allowed ∧
      q+1=2^(a q)*(3967^(u q)*22531^(w q)*∏ p∈I q,p)) :
    (∑ q∈F,1/((q+1:ℕ):ℚ)) ≤ 3*quarterProduct allowed/10^9 := by
  let enc (q : ℕ) : Code := (a q,u q,w q,I q)
  apply smooth_successors F allowed enc
  · intro q hq
    simpa [enc,value,mul_assoc] using (hf q hq).2.2
  · intro q hq
    obtain ⟨hq',extra⟩ := Finset.mem_sdiff.mp (hF hq)
    obtain ⟨lo,mod3⟩ := outside_size_mod_three B small (hF hq)
    exact smooth_cutoff (Nat.prime_of_mem_primeFactors hq') lo mod3
      (fun he => extra (Finset.mem_union_left _ (Finset.mem_union_right _ (he ▸ by simp [repeated]))))
      (fun he => extra (Finset.mem_union_left _ (Finset.mem_union_right _ (he ▸ by simp [repeated]))))
      (fun h => extra (Finset.mem_union_right _ (List.mem_toFinset.mpr h))) (hf q hq).1
      (hf q hq).2.1 (hf q hq).2.2
  · intro q hq
    have hp : (∏ p∈I q,p) ≡ 1 [MOD 3] :=
      Finset.prod_induction id (fun n => n ≡ 1 [MOD 3]) (fun _ _ ha hb => by simpa using ha.mul hb)
        (Nat.ModEq.refl 1) (fun p hp => available_mod p ((hf q hq).2.1 hp))
    have hu := (show 3967 ≡ 1 [MOD 3] by decide).pow (u q)
    have hw := (show 22531 ≡ 1 [MOD 3] by decide).pow (w q)
    apply odd_binary (outside_size_mod_three B small (hF hq)).2 _ (hf q hq).2.2
    change _ ≡ 1 [MOD 3]; simpa using (hu.mul hw).mul hp
  · exact fun q hq => (hf q hq).2.1
  · intro p hp; have := available_mod p hp; omega

theorem real_exceptional_class {z : ℕ} (hz : 10000000≤z) (hz3 : z%3=2)
    (F : Finset ℕ) (a e u w : ℕ → ℕ) (I : ℕ → Finset ℕ)
    (hf : ∀ q∈F, q%3=1 ∧ 0<a q ∧ 0<e q ∧ I q⊆allowed ∧
      q+1=2^(a q)*z^(e q)*(3967^(u q)*22531^(w q)*∏ p∈I q,p)) :
    (∑ q∈F,1/((q+1:ℕ):ℚ)) ≤ ordinaryProduct allowed*leak (1/Z) := by
  have base : (Z:ℚ) ≤ z := by norm_num [Z]; exact_mod_cast hz
  exact (exceptional_contribution F allowed z a e u w I (by omega) hz3 available_mod hf).trans
    (mul_le_mul_of_nonneg_left (leak_mono (by positivity)
      (one_div_le_one_div_of_le (by norm_num [Z]) base) (by norm_num [Z])) (ordinary_nonneg _))

/-- Apply the canonical successor decompositions to the three classes. -/
theorem tail_of_predecessor_estimate {n z : ℕ} (B : Branch n z) (hz : 10000000≤z)
    (hz3 : z%3=2)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<2224 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (pred : ∀ (F P : Finset ℕ) (a e u w : ℕ → ℕ) (I J : ℕ → Finset ℕ),
      (∀ p∈P, p%3=1) → (∑ p∈P,1/(p:ℚ)) ≤ R →
      (∀ q∈F, q%3=1 ∧ 0<a q ∧ I q⊆allowed ∧ J q⊆P ∧ J q≠∅ ∧
        q+1=2^(a q)*3967^(u q)*22531^(w q)*z^(e q)*(∏ p∈I q,p)*∏ p∈J q,p) →
      (∑ q∈F,1/((q+1:ℕ):ℚ)) ≤ (2/3)*ordinaryProduct allowed/(1-1/Z)*(R/(1-R))) :
    (∑ q∈outside n z,1/(q:ℚ)) ≤ R := by
  classical
  let Q := outside n z
  have choices (q : ℕ) : ∃ (a u w e : ℕ) (I J : Finset ℕ), q∈Q →
      0<a ∧ I⊆allowed ∧ J⊆Q.filter (·<q) ∧
      q+1=2^a*3967^u*22531^w*z^e*(∏ p∈I,p)*∏ p∈J,p := by
    by_cases hq : q∈Q
    · obtain ⟨a,u,w,e,I,J,ha,hi,hj,_,h⟩ := successor_decomposition B hq
      exact ⟨a,u,w,e,I,J,fun _ => ⟨ha,hi,hj,h⟩⟩
    · exact ⟨0,0,0,0,∅,∅,fun h => (hq h).elim⟩
  choose a u w e I J facts using choices
  apply close_by_classes Q e J (fun q hq => (outside_size_mod_three B small hq).1)
  · intro F hF hclass
    apply real_smooth_class B F small hF a u w I
    intro q hq
    obtain ⟨ap,is,_,f⟩ := facts q (hF hq)
    obtain ⟨empty,zero⟩ := hclass q hq
    exact ⟨ap,is,by simpa [empty,zero,mul_assoc] using f⟩
  · intro F hF hclass
    apply real_exceptional_class hz hz3 F a e u w I
    intro q hq
    obtain ⟨ap,is,_,f⟩ := facts q (hF hq)
    obtain ⟨empty,ep⟩ := hclass q hq
    refine ⟨(outside_size_mod_three B small (hF hq)).2,ap,ep,is,?_⟩
    simpa [empty,mul_comm,mul_left_comm,mul_assoc] using f
  · intro k hT F hF hclass
    apply pred F (Q.filter (·<k)) a e u w I J
      (fun p hp => (outside_size_mod_three B small (Finset.mem_filter.mp hp).1).2) hT
    intro q hq
    obtain ⟨inQ,le⟩ := Finset.mem_filter.mp (hF hq)
    obtain ⟨ap,is,js,f⟩ := facts q inQ
    refine ⟨(outside_size_mod_three B small inQ).2,ap,is,?_,hclass q hq,f⟩
    intro p hp
    obtain ⟨hpQ,lt⟩ := Finset.mem_filter.mp (js hp)
    exact Finset.mem_filter.mpr ⟨hpQ,lt_of_lt_of_le lt le⟩

end UnitaryPerfectTail22531
