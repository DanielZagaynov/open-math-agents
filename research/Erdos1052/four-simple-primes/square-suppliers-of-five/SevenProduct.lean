import SmallCore
import Suppliers14

/-! Product estimates for the low-gain case with four specified simple odd primes. -/

namespace Erdos1052Seven
open OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2

abbrev core : Finset ℕ := {3,5,7,13}
abbrev odds (n : ℕ) := n.primeFactors.erase 2
abbrev simples (n : ℕ) := (odds n).filter (fun p => n.factorization p=1)
abbrev repeats (n : ℕ) := (odds n).filter (fun p => 2≤n.factorization p)
abbrev factor (n p : ℕ) : ℚ := 1+((p:ℚ)^n.factorization p)⁻¹
abbrev bump (q : ℕ) : ℚ := 1+(q:ℚ)⁻¹
abbrev limit : ℚ := (1+((2:ℚ)^24)⁻¹)*(1+1/2000000)*(128/65)

structure Context (n : ℕ) : Prop where
  pos : 0<n
  balance : ∏ q∈n.primeFactors, (1+q^n.factorization q) = 2*n
  simple_core : core ⊆ simples n
  binary : 24≤n.factorization 2
  low : (∏ p∈simples n \ core, (1+(p:ℚ)⁻¹)) ≤ 1+1/2000000

theorem mem_repeat_of_exp {n p : ℕ} (hp : p.Prime) (h2 : p≠2) (e : 2≤n.factorization p) :
    p∈repeats n := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,?_⟩,e⟩
  exact Nat.mem_primeFactors.mpr ⟨hp,Nat.dvd_of_factorization_pos (by omega),by
    rintro rfl; simp at e⟩

theorem factor_bound {n p D : ℕ} (hD : 0<D) (h : D≤p^n.factorization p) :
    factor n p ≤ bump D := by
  have cast : (D:ℚ) ≤ (p:ℚ)^n.factorization p := by exact_mod_cast h
  exact add_le_add_right (inv_anti₀ (by exact_mod_cast hD) cast) 1

theorem degree_bound {n p x k : ℕ} (hx : 0<x) (hp : x≤p) (e : k≤n.factorization p) :
    factor n p ≤ bump (x^k) := by
  apply factor_bound (pow_pos hx _)
  exact (Nat.pow_le_pow_left hp k).trans (Nat.pow_le_pow_right (by omega) e)

private theorem normalized {n : ℕ} (h : Context n) :
    ∃ C : ℚ, 128/65 ≤ C ∧ C ≤ limit ∧ C*(∏ p∈repeats n, factor n p)=2 := by
  let E := ∏ p∈simples n \ core, (1+(p:ℚ)⁻¹)
  let B := 1+((2:ℚ)^n.factorization 2)⁻¹
  have hE : 1≤E := Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (by positivity))
  have hB : 1≤B := le_add_of_nonneg_right (by positivity)
  have bin : B ≤ 1+((2:ℚ)^24)⁻¹ := by
    exact add_le_add_right (inv_anti₀ (by norm_num) (pow_le_pow_right₀ (by norm_num) h.binary)) 1
  have ht : (odds n).filter (fun q => ¬n.factorization q=1) = repeats n := by
    ext q
    simp only [repeats,Finset.mem_filter]
    constructor
    · rintro ⟨qm,qe⟩
      have qm' := Finset.mem_of_mem_erase qm
      have pos := (Nat.prime_of_mem_primeFactors qm').factorization_pos_of_dvd h.pos.ne' (Nat.dvd_of_mem_primeFactors qm')
      exact ⟨qm,by omega⟩
    · rintro ⟨qm,qe⟩; exact ⟨qm,by omega⟩
  have hs := Finset.prod_filter_mul_prod_filter_not (odds n) (fun p => n.factorization p=1) (factor n)
  rw [ht] at hs
  have same : (∏ p∈simples n, factor n p) = ∏ p∈simples n, (1+(p:ℚ)⁻¹) := by
    apply Finset.prod_congr rfl
    intro p hp; simp only [factor,(Finset.mem_filter.mp hp).2,pow_one]
  have c : (∏ p∈core, (1+(p:ℚ)⁻¹))=128/65 := by norm_num [core,Finset.prod_insert]
  have split := Finset.prod_sdiff (f:=fun p : ℕ => 1+(p:ℚ)⁻¹) h.simple_core
  rw [c] at split
  have bal := UnitaryPerfect1052.normalized_odd_balance h.pos (by have := h.binary; omega) h.balance
  change B*(∏ p∈odds n, factor n p)=2 at bal
  change (∏ p∈simples n, factor n p) * _ = _ at hs
  rw [←hs,same,←split] at bal
  change B * ((E*(128/65)) * _) = _ at bal
  refine ⟨B*E*(128/65),?_,?_,?_⟩
  · nlinarith [mul_le_mul hB hE (by norm_num : (0:ℚ)≤1) (by linarith : (0:ℚ)≤B)]
  · have e : E ≤ 1+1/2000000 := h.low
    dsimp only [limit]; gcongr
  · linear_combination bal

theorem upper_packet {n : ℕ} (h : Context n) {A : Finset ℕ} (ha : A⊆repeats n)
    {C T : ℚ} {k : ℕ} (hc : (∏ p∈A, factor n p) ≤ C) (ht : 1≤T)
    (tail : ∀ p∈repeats n \ A, factor n p ≤ T) (cap : (repeats n \ A).card ≤ k) :
    2 ≤ limit * (C * T^k) := by
  obtain ⟨K,klo,khi,kbal⟩ := normalized h
  have nonneg (p : ℕ) : (0:ℚ) ≤ factor n p := by dsimp [factor]; positivity
  have bound : (∏ p∈repeats n \ A, factor n p) ≤ T^k := calc
    _ ≤ ∏ _p∈repeats n \ A, T := Finset.prod_le_prod (fun p _ => nonneg p) tail
    _ = T^(repeats n \ A).card := by simp
    _ ≤ T^k := pow_le_pow_right₀ ht cap
  have split := Finset.prod_sdiff (f:=factor n) ha
  rw [←kbal,←split,mul_comm (∏ p∈repeats n \ A, factor n p)]
  have a0 := Finset.prod_nonneg (s:=A) (fun p _ => nonneg p)
  have b0 := Finset.prod_nonneg (s:=repeats n \ A) (fun p _ => nonneg p)
  have c0 := a0.trans hc
  gcongr

theorem lower_packet {n : ℕ} (h : Context n) {A : Finset ℕ} (ha : A⊆repeats n) :
    (128/65:ℚ)*(∏ p∈A, factor n p) ≤ 2 := by
  obtain ⟨K,klo,khi,kbal⟩ := normalized h
  have mono : (∏ p∈A,factor n p) ≤ ∏ p∈repeats n,factor n p :=
    Finset.prod_le_prod_of_subset_of_one_le ha (fun p _ => by dsimp [factor]; positivity)
      (fun p _ _ => le_add_of_nonneg_right (by positivity))
  rw [←kbal]
  exact mul_le_mul klo mono (Finset.prod_nonneg (fun p _ => by dsimp [factor]; positivity)) (by linarith)

end Erdos1052Seven
