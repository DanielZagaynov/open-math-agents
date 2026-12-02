import FourCoreSurplus
import CubeRepeatedShift

/-! Closing the singleton residual case of the 173-square branch by comparing
the unit identity modulo three with the total two-adic valuation. -/
namespace Erdos1052Exterior
open Erdos1052Seven Erdos1052GlobalTwoSquares Erdos1052CubeData

theorem further_inert173 {n : ℕ} (h : Context n) (hr : 173∈odds n) (er : n.factorization 173=2) :
    ∃q∈residual n,q%12=7 ∧ Odd (n.factorization q) ∧ Odd (bonus n q) := by
  obtain ⟨e37,e67⟩ := forced_cubes h hr er
  have m67 := mem_repeat_of_exp (by decide : Nat.Prime 67) (by decide) (show 2≤n.factorization 67 by omega)
  have ex67 : 67∈exterior n := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp m67).1,by decide⟩
  have b67 : Odd (bonus n 67) := by rw [bonus,dyadic,e67]; decide +kernel
  obtain ⟨q,qe,not67,bq⟩ := second_bonus h.pos h.balance h.simple_core h.binary ex67 b67
  obtain ⟨qi,qo⟩ := bonus_shape qe bq
  have q3 := exterior_mod_three h.pos h.balance h.simple_core qe qo
  have not37 : q≠37 := by
    intro eq
    subst q
    exact (by decide : ¬37%4=3) qi
  obtain ⟨qm,nc⟩ := Finset.mem_sdiff.mp qe
  have member : q∈residual n := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase qm,qo⟩,nc⟩,by simpa using And.intro not37 not67⟩
  exact ⟨q,member,by omega,qo,bq⟩

/-- There must be at least two separate residual odd-exponent components. -/
theorem at_least_two_residual173 {n : ℕ} (h : Context n) (hr : 173∈odds n) (er : n.factorization 173=2) :
    2≤(residual n).card := by
  obtain ⟨q,qm,qi,qo,_⟩ := further_inert173 h hr er
  by_contra small
  have pos := Finset.card_pos.mpr (show (residual n).Nonempty from ⟨q,qm⟩)
  obtain ⟨t,only⟩ := Finset.card_eq_one.mp (show (residual n).card=1 by omega)
  rw [only,Finset.mem_singleton] at qm
  subst t
  have split : q%8=5 := by
    by_cases simple : n.factorization q=1
    · exact (supplier173_return h hr er only simple).2.1
    · rw [Nat.odd_iff] at qo
      exact repeated_mod_eight h hr er only (by omega)
  omega

/-- With exactly the four simple odd primes, at least four different repeated
odd primes have odd exponent. -/
theorem four_repeated_odd_exponents173 {n : ℕ} (h : Context n) (hr : 173∈odds n) (er : n.factorization 173=2)
    (allSimple : simples n=core) : 4≤((repeats n).filter (fun q => Odd (n.factorization q))).card := by
  obtain ⟨a,am,b,bm,ab⟩ := Finset.one_lt_card.mp (at_least_two_residual173 h hr er)
  obtain ⟨e37,e67⟩ := forced_cubes h hr er
  let T := (repeats n).filter (fun q => Odd (n.factorization q))
  have cube (q : ℕ) (pq : q.Prime) (ne : q≠2) (eq : n.factorization q=3) : q∈T := by
    exact Finset.mem_filter.mpr ⟨mem_repeat_of_exp pq ne (by omega),by rw [eq]; decide⟩
  have remaining {p : ℕ} (pm : p∈residual n) : p∈T ∧ p≠37 ∧ p≠67 := by
    obtain ⟨out,ne⟩ := Finset.mem_sdiff.mp pm
    obtain ⟨member,nc⟩ := Finset.mem_sdiff.mp out
    obtain ⟨pn,od⟩ := Finset.mem_filter.mp member
    have not2 : p≠2 := by
      rintro rfl
      obtain ⟨k,eq⟩ := binary_four h hr er
      rw [Nat.odd_iff] at od
      omega
    have po : p∈odds n := Finset.mem_erase.mpr ⟨not2,pn⟩
    have nt : n.factorization p≠1 := by
      intro ep
      exact nc (allSimple ▸ (Finset.mem_filter.mpr ⟨po,ep⟩ : p∈simples n))
    have pos : n.factorization p≠0 := by rwa [←Finsupp.mem_support_iff,Nat.support_factorization]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨po,by omega⟩,od⟩,by simpa using ne⟩
  obtain ⟨ma,na,na'⟩ := remaining am
  obtain ⟨mb,nb,nb'⟩ := remaining bm
  have sub : ({a,b,37,67}:Finset ℕ)⊆T := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨ma,mb,cube 37 (by decide) (by decide) e37,cube 67 (by decide) (by decide) e67⟩
  have cnt : ({a,b,37,67}:Finset ℕ).card=4 := by simp [ab,na,na',nb,nb']
  exact cnt ▸ Finset.card_le_card sub

#print axioms further_inert173
#print axioms at_least_two_residual173
#print axioms four_repeated_odd_exponents173
end Erdos1052Exterior
