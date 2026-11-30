import SieveTail

/-! A stronger tail for Fiorenzo Parascandolo's finite sieve in reduction
#91026. The finite head estimate and the comparison with its exponent floors
below are from that reduction. The new bound comes from the four allowable
square residue classes of the infinite tail, proved in SieveTail. -/

namespace Erdos1052Progression
open OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2
private theorem cap_factor_le (p u v : ℕ) (hp : 1 ≤ p) (h : u ≤ v) :
    1 + ((p : ℚ) ^ v)⁻¹ ≤ 1 + ((p : ℚ) ^ u)⁻¹ := by
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  exact add_le_add_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp' h)) 1

private theorem cap_round_up (v d : ℕ) (hd : 0 < d) :
    ((v : ℚ) / 1000000000000) * (1 + (d : ℚ)⁻¹) ≤
    ((v + v / d + 1 : ℕ) : ℚ) / 1000000000000 := by
  have h := Nat.div_add_mod v d
  have hm := Nat.mod_lt v hd
  have hn : v ≤ (v / d + 1) * d := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (v / d) d]
    omega
  have hq : (v : ℚ) ≤ ((v / d : ℕ) + 1 : ℚ) * d := by exact_mod_cast hn
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  push_cast
  field_simp
  linarith

set_option maxHeartbeats 1200000 in
theorem refined_envelope (t : Finset ℕ) (e : ℕ → ℕ) (strong : Bool) (m : ℕ)
    (hm : (strong = false ∧ m ∈ ({29,31,41} : Finset ℕ)) ∨ (strong = true ∧ m = 0))
    (ht : ∀ p ∈ t, p.Prime ∧ 11 ≤ p ∧ p ≠ 13 ∧ 2 ≤ e p ∧ (p = m → e p ≠ 2) ∧
      ¬ 3 ∣ 1 + p ^ e p ∧ ¬ 5 ∣ 1 + p ^ e p ∧ ¬ 7 ∣ 1 + p ^ e p ∧
      (strong = true → (p ≠ 31 → ¬ 13 ∣ 1 + p ^ e p) ∧ (p ≠ 41 → ¬ 29 ∣ 1 + p ^ e p))) :
    (∏ p ∈ t, (1 + ((p : ℚ) ^ e p)⁻¹)) < (65 / 64 : ℚ) / (1 + (if strong then (269/100000000:ℚ) else ((2:ℚ)^13)⁻¹)) := by
  let eligible := fun p : ℕ => 11 ≤ p ∧ p ≠ 13 ∧
    (if p ≤ 512 then
      (1703806605896072823853452820875856471690324421502329734630516674131882609769400962334582631898191304282096542762193211716358712101421767999181276463114412 >>> p) % 2 = 1
    else Nat.Coprime p 31964081287196888554640742530273949712805599189441373009521636182430667982828077742788853029807931798207106885718293402541861369758591699412090677759187666930105491469725350718941073722934985042092154205321144030)
  let allowed := fun p u : ℕ =>
    ¬ 3 ∣ p ^ u + 1 ∧ ¬ 5 ∣ p ^ u + 1 ∧ ¬ 7 ∣ p ^ u + 1 ∧
    (strong = false ∨ p = 31 ∨ ¬ 13 ∣ p ^ u + 1) ∧
    (strong = false ∨ p = 41 ∨ ¬ 29 ∣ p ^ u + 1)
  let floorExp := fun p : ℕ => if p ≠ m ∧ allowed p 2 then 2 else if allowed p 3 then 3 else 4
  let numerator : ℕ → ℕ := Nat.rec 1000000000000 (fun p v =>
    if eligible p then v + v / p ^ floorExp p + 1 else v)
  let M : ℕ := if strong then 262145 else 4097
  let V : ℕ := if strong then 1015621750000 else 1015340000000
  have hc : (strong = true ∧ m = 0) ∨
      (strong = false ∧ (m = 29 ∨ m = 31 ∨ m = 41)) := by
    rcases hm with ⟨hf, hm⟩ | ⟨hh, hm⟩
    · exact Or.inr ⟨hf, by simpa only [Finset.mem_insert, Finset.mem_singleton] using hm⟩
    · exact Or.inl ⟨hh, hm⟩
  have hval : numerator M ≤ V := BinarySieve.head_value strong m hc
  classical
  let f := fun p : ℕ => if eligible p then 1 + ((p : ℚ) ^ floorExp p)⁻¹ else 1
  have hf1 (p : ℕ) : 1 ≤ f p := by
    unfold f
    split_ifs
    · exact le_add_of_nonneg_right (by positivity)
    · rfl
  have head (k : ℕ) : (∏ p ∈ Finset.range k, f p) ≤ (Nat.cast (numerator k) : ℚ) / 1000000000000 := by
    induction k with
    | zero => norm_num [numerator]
    | succ k ih =>
      rw [Finset.prod_range_succ]
      by_cases hk : eligible k
      · have hk0 : 0 < k := by have _ := hk.1; omega
        have he : numerator (k + 1) = numerator k + numerator k / k ^ floorExp k + 1 := by
          change (if eligible k then _ else _) = _
          rw [if_pos hk]
        rw [he, show f k = 1 + ((k : ℚ) ^ floorExp k)⁻¹ by simp [f,hk]]
        exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans (by
          simpa only [Nat.cast_pow] using cap_round_up (numerator k) (k ^ floorExp k) (pow_pos hk0 _))
      · have he : numerator (k + 1) = numerator k := by
          change (if eligible k then _ else _) = _
          rw [if_neg hk]
        simpa [he, f, hk] using ih
  have hlocal (p : ℕ) (hp : p ∈ t) : 1 + ((p : ℚ) ^ e p)⁻¹ ≤ f p := by
    obtain ⟨hp', h11, h13, h2, hm', h3', h5', h7', hs⟩ := ht p hp
    have hel : eligible p := BinarySieve.eligible_of_prime p hp' h11 h13
    have hal : allowed p (e p) := by
      simp only [allowed, ← Nat.add_comm 1]
      have hb : strong = false ∨ strong = true := by cases strong <;> simp
      rcases hb with hb | hb
      · exact ⟨h3',h5',h7',Or.inl hb,Or.inl hb⟩
      · obtain ⟨h13',h29'⟩ := hs hb
        refine ⟨h3',h5',h7',Or.inr ?_,Or.inr ?_⟩
        · by_cases hh : p = 31
          · exact Or.inl hh
          · exact Or.inr (h13' hh)
        · by_cases hh : p = 41
          · exact Or.inl hh
          · exact Or.inr (h29' hh)
    have hfloor : floorExp p ≤ e p := by
      unfold floorExp
      split_ifs with hc2 hc3
      · omega
      · by_contra! he
        have he' : e p = 2 := by omega
        rw [he'] at hal
        exact hc2 ⟨fun hh => hm' hh he', hal⟩
      · by_contra! he
        have he' : e p = 2 ∨ e p = 3 := by omega
        rcases he' with he' | he'
        · rw [he'] at hal
          exact hc2 ⟨fun hh => hm' hh he', hal⟩
        · rw [he'] at hal
          exact hc3 hal
    simpa only [f, if_pos hel] using cap_factor_le p _ _ hp'.one_le hfloor
  have hM : 2 ≤ M := by cases strong <;> decide
  have hhead : (∏ p ∈ t.filter (fun p => p < M), (1 + ((p : ℚ) ^ e p)⁻¹)) ≤
      (V : ℚ) / 1000000000000 := calc
    _ ≤ ∏ p ∈ t.filter (fun p => p < M), f p :=
      Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp => hlocal p (Finset.mem_filter.mp hp).1)
    _ ≤ ∏ p ∈ Finset.range M, f p := Finset.prod_le_prod_of_subset_of_one_le
      (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      (fun p _ => zero_le_one.trans (hf1 p)) (fun p _ _ => hf1 p)
    _ ≤ _ := (head M).trans (div_le_div_of_nonneg_right (by exact_mod_cast hval) (by norm_num))

  let hi := t.filter (fun p => ¬p<M)
  have large : 30<M := by cases strong <;> decide
  have tail := sieve_tail hi e M large (by
    intro p hp
    obtain ⟨hpt,cut⟩ := Finset.mem_filter.mp hp
    obtain ⟨pr,_,_,he,_,_,h5,_,_⟩ := ht p hpt
    exact ⟨by omega,pr,he,h5⟩)
  have hc' : 0≤(V:ℚ)/1000000000000 := by positivity
  have hh := mul_le_mul hhead tail (Finset.prod_nonneg (fun _ _ => by positivity)) hc'
  have decomp := Finset.prod_filter_mul_prod_filter_not t (fun p=>p<M) (fun p=>1+((p:ℚ)^e p)⁻¹)
  rw [←decomp]
  refine lt_of_le_of_lt hh ?_
  cases strong <;> norm_num [M,V]

end Erdos1052Progression
#print axioms Erdos1052Progression.refined_envelope
