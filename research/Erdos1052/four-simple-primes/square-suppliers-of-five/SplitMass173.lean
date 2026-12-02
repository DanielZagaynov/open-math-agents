import SecondSplit173

/-! Forced inert squares give a quantitative lower bound on the shifted
product from split odd-exponent sources other than 37. -/
namespace Erdos1052Exterior
open Erdos1052Seven Erdos1052CubeData

private abbrev fixedInert : Finset ℕ := {11,19,31,59,71,79,131,139}

private theorem fixed_squares {n : ℕ} (h : Context n) (hr : 173∈odds n)
    (er : n.factorization 173=2) : ∀p∈fixedInert,n.factorization p=2 := by
  classical
  let omitted := fun p : ℕ => if n.factorization p=k p then 0 else weight p
  have upper : (slots.map omitted).sum < 31209000 :=
    Erdos1052Cost173.loss_bound h.pos h.balance h.simple_core h.binary h.low hr er
      slots k j weight basics.2.1 valid_slots
  have forced (p : ℕ) (hp : p∈expensive) : n.factorization p=k p := by
    by_contra ne
    have hlist : p∈expensiveList := hp
    have hslot : p∈slots := List.mem_append.mpr (Or.inr hlist)
    have term := List.le_sum_of_mem (List.mem_map_of_mem hslot (f:=omitted))
    have eq : omitted p=weight p := if_neg ne
    rw [eq] at term
    exact (not_lt_of_ge ((basics.2.2 p hp).trans term)) upper
  have five : 5∣1+173^n.factorization 173 := by rw [er]; decide
  have more := Erdos1052FixedCore.mandatory_three h.pos h.balance h.simple_core h.binary h.low hr er (by decide) five
  have exceptional : ∀p∈fixedInert,p=31 ∨ (p∈expensive ∧ k p=2) := by decide +kernel
  intro p pm
  rcases exceptional p pm with rfl|⟨ep,kv⟩
  · exact more 31 (by decide)
  · exact (forced p ep).trans kv

theorem split_mass_173 {n : ℕ} (h : Context n) (hr : 173∈odds n)
    (er : n.factorization 173=2) :
    60183758296346563700810 ≤
      ∏p∈(splitOdd n).erase 37, (1+p^n.factorization p)/2 := by
  classical
  have fixed := fixed_squares h hr er
  have finite : ∀p∈fixedInert,p.Prime ∧ p≠2 ∧ p∉core ∧ p%4=3 := by decide +kernel
  have sub : fixedInert⊆inertEven n := by
    intro p pm
    obtain ⟨pr,ne,out,pi⟩ := finite p pm
    have ep := fixed p pm
    have ext : p∈exterior n := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_filter.mp (mem_repeat_of_exp pr ne ep.ge)).1,out⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨ext,pi⟩,?_⟩
    intro inc
    have odd := (Finset.mem_filter.mp inc).2
    rw [ep] at odd
    exact (by decide : ¬Odd (2:ℕ)) odd
  let f := fun p => p^n.factorization p
  have pos : 0<∏p∈inertEven n,f p := Finset.prod_pos (fun p pm => by
    have ext := (Finset.mem_filter.mp (Finset.mem_sdiff.mp pm).1).1
    have pp := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp ext).1)).pos
    exact pow_pos pp _)
  have lower := Nat.le_of_dvd pos (Finset.prod_dvd_prod_of_subset _ _ f sub)
  have nums : (∏p∈fixedInert,f p)=1524274046371569418850414281 := by
    calc
      (∏p∈fixedInert,f p)=∏p∈fixedInert,p^2 := Finset.prod_congr rfl (fun p pm => by dsimp [f]; rw [fixed p pm])
      _ = _ := by decide +kernel
  rw [nums] at lower
  have upper := lower.trans (inert_even_budget h.pos h.balance h.simple_core)
  have e37 := (Erdos1052CubeData.forced_cubes h hr er).1
  have s37 : 37∈splitOdd n := by
    have eq : 2≤n.factorization 37 := by omega
    have oe : 37∈exterior n := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_filter.mp (mem_repeat_of_exp (by decide : Nat.Prime 37) (by decide) eq)).1,by decide⟩
    exact Finset.mem_filter.mpr ⟨oe,by decide,by rw [e37]; decide⟩
  rw [←Finset.mul_prod_erase _ (fun p => (1+p^n.factorization p)/2) s37,e37] at upper
  omega

theorem unique_extra_split_power_173 {n s : ℕ} (h : Context n) (hr : 173∈odds n)
    (er : n.factorization 173=2) (alone : (splitOdd n).erase 37={s}) :
    120367516592693127401619 ≤ s^n.factorization s := by
  have v := split_mass_173 h hr er
  rw [alone,Finset.prod_singleton] at v
  omega

#print axioms split_mass_173
#print axioms unique_extra_split_power_173
end Erdos1052Exterior
