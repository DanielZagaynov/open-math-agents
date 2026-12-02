import SeventeenDeficitCore
import SeventeenPrimeBlocks

/-! Assemble individually verified finite intervals into a universal deficit bound. -/

namespace Erdos1052SeventeenStates

theorem small_from_blocks {F A E : Finset ℕ} {k : ℕ→ℕ} {P D : ℕ} {N : List (ℕ×ℕ)}
    (h : D=1 ∨ pblocks.all (fun b => b.all (smallTest F k P N A E D))=true) :
    smallPrimes.all (smallTest F k P N A E D)=true := by
  apply List.all_eq_true.mpr
  intro p hm
  obtain ⟨ran,dec⟩ := List.mem_filter.mp hm
  obtain ⟨lo,pr⟩ := of_decide_eq_true dec
  rcases h with rfl | table
  · unfold smallTest
    split_ifs with exc
    · rfl
    · apply List.all_eq_true.mpr
      intro e _
      apply decide_eq_true
      intro _ tooSmall
      have pos : 0<p^e := pow_pos pr.pos e
      omega
  · obtain ⟨b,hb,mem⟩ := in_pblocks lo (List.mem_range.mp ran) pr
    exact List.all_eq_true.mp (List.all_eq_true.mp table b hb) p mem

end Erdos1052SeventeenStates
