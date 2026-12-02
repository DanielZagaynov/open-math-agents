import CubeCost173
import CubeLegal173
import CubeTree173
import CubeReturn
import CubeBinary173

/-! Forced cubic components and their global return-source obligations for the 173-square branch. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

namespace Erdos1052CubeData
private theorem term_le_total {x : ℕ} (xs : List ℕ) (hx : x∈xs) : x≤xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|hm
    · omega
    · have := ih hm
      omega

theorem forced_cubes {n : ℕ} (h : Erdos1052Seven.Context n)
    (hr : 173∈Erdos1052Seven.odds n) (er : n.factorization 173=2) :
    n.factorization 37=3 ∧ n.factorization 67=3 := by
  classical
  have hn := h.pos; have hb := h.balance; have hcore := h.simple_core; have h24 := h.binary; have low := h.low
  by_contra missingBoth
  have missing : n.factorization 37≠3 ∨ n.factorization 67≠3 := by
    by_cases yes : n.factorization 37=3
    · exact Or.inr (fun second => missingBoth ⟨yes,second⟩)
    · exact Or.inl yes
  let omitted := fun p : ℕ => if n.factorization p=k p then 0 else weight p
  have upper : (slots.map omitted).sum < 31209000 :=
    Erdos1052Cost173.loss_bound hn hb hcore h24 low hr er slots k j weight basics.2.1 valid_slots
  have forced (p : ℕ) (hp : p∈expensive) : n.factorization p=k p := by
    by_contra ne
    have hlist : p∈expensiveList := hp
    have hslot : p∈slots := List.mem_append.mpr (Or.inr hlist)
    have term := term_le_total (slots.map omitted) (List.mem_map_of_mem hslot (f:=omitted))
    have equal : omitted p=weight p := if_neg ne
    rw [equal] at term
    exact (not_lt_of_ge ((basics.2.2 p hp).trans term)) upper
  have hr5 : 5∣1+173^n.factorization 173 := by rw [er]; decide
  have fixed := Erdos1052FixedCore.mandatory_three hn hb hcore h24 low hr er (by decide) hr5
  let S : Finset ℕ := {3,5,7,13}
  let Q : Finset ℕ := {29,31,41}
  have partition : ∀ p∈constants, p∈S ∨ p∈Q ∨ p=173 ∨ p∈expensive := by decide +kernel
  have sc : ∀ p∈S, k p=1 := by decide +kernel
  have qc : ∀ p∈Q, k p=2 := by decide +kernel
  have target : k 173=2 := by decide +kernel
  have allfixed (p : ℕ) (hp : p∈constants) : n.factorization p=k p := by
    rcases partition p hp with hs|hq|rfl|he
    · exact (Finset.mem_filter.mp (hcore hs)).2.trans (sc p hs).symm
    · exact (fixed p hq).trans (qc p hq).symm
    · exact er.trans target.symm
    · exact forced p he
  have lower : 31209000 ≤ (columnsList.map omitted).sum := failed_cubes_cost h allfixed missing
  have separated : (slots.map omitted).sum =
      (columnsList.map omitted).sum + (expensiveList.map omitted).sum := by
    rw [slots,List.map_append,List.sum_append]
  rw [separated] at upper
  exact (not_lt_of_ge (lower.trans (Nat.le_add_right _ _))) upper


/-- With 173 squared, five simultaneous odd valuation demands survive the two
cubic components, and the remaining set of odd-exponent components is nonempty. -/
theorem supplier173_residual {n : ℕ} (h : Erdos1052Seven.Context n)
    (hr : 173 ∈ Erdos1052Seven.odds n) (er : n.factorization 173=2) :
    (Erdos1052GlobalTwoSquares.residual n).Nonempty ∧
      ∀q∈({19,31,43,67,4423}:Finset ℕ), Odd ((∏p∈Erdos1052GlobalTwoSquares.residual n,
        Erdos1052GlobalTwoSquares.block n p).factorization q) := by
  obtain ⟨a,b⟩ := forced_cubes h hr er
  exact ⟨Erdos1052GlobalTwoSquares.third_odd_component h.pos h.balance h.simple_core a b,
    Erdos1052GlobalTwoSquares.cube_residual_odd h.pos h.balance h.simple_core a b⟩

/-- When the sole residual component is simple, it must pay the large shift
and receive its own prime from a separate power of exponent two modulo four. -/
theorem supplier173_return {n t : ℕ} (h : Erdos1052Seven.Context n)
    (hr : 173∈Erdos1052Seven.odds n) (er : n.factorization 173=2)
    (one : Erdos1052GlobalTwoSquares.residual n={t}) (et : n.factorization t=1) :
    67383737135846 ∣ 1+t ∧ t%8=5 ∧
    ∃p∈Erdos1052Seven.odds n,n.factorization p%4=2 ∧ t∣1+p^n.factorization p ∧
      2*t≤1+p^n.factorization p := by
  obtain ⟨a,b⟩ := forced_cubes h hr er
  exact ⟨Erdos1052GlobalTwoSquares.sole_simple_shift h a b one et,
    Erdos1052GlobalTwoSquares.sole_simple_mod_eight h a b one et,
    Erdos1052GlobalTwoSquares.return_power h (binary_four h hr er) a b one et⟩

/-- When the four simple odd primes are the complete list, there must be a
third repeated odd prime at odd exponent in addition to 37 and 67. -/
theorem supplier173_third_repeated {n : ℕ} (h : Erdos1052Seven.Context n)
    (hr : 173∈Erdos1052Seven.odds n) (er : n.factorization 173=2)
    (allSimple : Erdos1052Seven.simples n=Erdos1052Seven.core) :
    ∃p∈Erdos1052Seven.repeats n,p≠37 ∧ p≠67 ∧ Odd (n.factorization p) := by
  obtain ⟨p,hp⟩ := (supplier173_residual h hr er).1
  obtain ⟨outside,ne⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hasOdd,nc⟩ := Finset.mem_sdiff.mp outside
  obtain ⟨pm,od⟩ := Finset.mem_filter.mp hasOdd
  have not2 : p≠2 := by
    rintro rfl
    rw [Nat.odd_iff] at od
    obtain ⟨k,binary⟩ := binary_four h hr er
    omega
  have inOdd : p∈Erdos1052Seven.odds n := Finset.mem_erase.mpr ⟨not2,pm⟩
  have not1 : n.factorization p≠1 := by
    intro eq
    apply nc
    rw [←allSimple]
    exact Finset.mem_filter.mpr ⟨inOdd,eq⟩
  have pos : n.factorization p≠0 := by rwa [←Finsupp.mem_support_iff,Nat.support_factorization]
  have nonmem : p≠37 ∧ p≠67 := by simpa using ne
  exact ⟨p,Finset.mem_filter.mpr ⟨inOdd,by omega⟩,nonmem.1,nonmem.2,od⟩
#print axioms forced_cubes
#print axioms supplier173_residual
#print axioms supplier173_return
#print axioms supplier173_third_repeated

end Erdos1052CubeData
