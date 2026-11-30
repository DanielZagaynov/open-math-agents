import ForcingNumerics

/-! A finite product certificate for the 144909383383 alternative when w = 17839. -/

namespace Erdos1052LargeDonor.Fourth
open Erdos1052ForcedNumerics

def ordinaryProduct (P : Finset ℕ) : ℚ := ∏ p ∈ P, (1+1/(p:ℚ))

private theorem mono {P Q : Finset ℕ} (sub : P⊆Q) : ordinaryProduct P ≤ ordinaryProduct Q :=
  Finset.prod_le_prod_of_subset_of_one_le sub (fun _ _ => by positivity) (fun _ _ _ => le_add_of_nonneg_right (by positivity))

private theorem upper_bad {P D : Finset ℕ} (sub : P⊆L17839.toFinset) (absent : ∀ p∈D, p∉P)
    (cut : ordinaryProduct (L17839.toFinset \ D)*(1+215/10^9) < 4196191/4194304)
    (lower : 4196191/4194304 ≤ ordinaryProduct P*(1+215/10^9)) : False := by
  have hs : P⊆L17839.toFinset \ D := fun p hp => Finset.mem_sdiff.mpr ⟨sub hp,fun hd => absent p hd hp⟩
  exact (not_lt_of_ge lower) ((mul_le_mul_of_nonneg_right (mono hs) (by norm_num)).trans_lt cut)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cut1 : 4196191/4194304 < ordinaryProduct ({7933,8191,16381,19423,35677,63463,71353,126943,131071,142711,155383,285421,144909383383} : Finset ℕ) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cut2 : ordinaryProduct (L17839.toFinset \ ({155383,570841,1015423,7077127,8662657,15911941} : Finset ℕ))*(1+215/10^9) < 4196191/4194304 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cut3 : ordinaryProduct (L17839.toFinset \ ({155383,570841,1015423,1769281} : Finset ℕ))*(1+215/10^9) < 4196191/4194304 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cut4 : ordinaryProduct (L17839.toFinset \ ({155383,570841,1015423,1048573} : Finset ℕ))*(1+215/10^9) < 4196191/4194304 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cut5 : ordinaryProduct (L17839.toFinset \ ({155383,524287,570841,1015423} : Finset ℕ))*(1+215/10^9) < 4196191/4194304 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cut6 : ordinaryProduct (L17839.toFinset \ ({142711,570841,1015423} : Finset ℕ))*(1+215/10^9) < 4196191/4194304 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cut7 : ordinaryProduct (L17839.toFinset \ ({131071,570841,1015423} : Finset ℕ))*(1+215/10^9) < 4196191/4194304 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cut8 : ordinaryProduct (L17839.toFinset \ ({126943,570841,1015423} : Finset ℕ))*(1+215/10^9) < 4196191/4194304 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cut9 : ordinaryProduct (L17839.toFinset \ ({71353,570841,1015423} : Finset ℕ))*(1+215/10^9) < 4196191/4194304 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cut10 : ordinaryProduct (L17839.toFinset \ ({63463,570841} : Finset ℕ))*(1+215/10^9) < 4196191/4194304 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cut11 : ordinaryProduct (L17839.toFinset \ ({35677,570841} : Finset ℕ))*(1+215/10^9) < 4196191/4194304 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cut12 : ordinaryProduct (L17839.toFinset \ ({19423,570841} : Finset ℕ))*(1+215/10^9) < 4196191/4194304 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cut13 : ordinaryProduct (L17839.toFinset \ ({16381,570841} : Finset ℕ))*(1+215/10^9) < 4196191/4194304 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cut14 : ordinaryProduct (L17839.toFinset \ ({8191,570841} : Finset ℕ))*(1+215/10^9) < 4196191/4194304 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem cut15 : ordinaryProduct (L17839.toFinset \ ({7933,570841} : Finset ℕ))*(1+215/10^9) < 4196191/4194304 := by decide +kernel

theorem impossible (P : Finset ℕ) (sub : P⊆L17839.toFinset) (h285421 : 285421∈P)
    (h144909383383 : 144909383383∈P)
    (c63463_1015423 : 63463∈P → 1015423∈P → False)
    (c570841_144909383383 : 570841∈P → 144909383383∈P → False)
    (c1769281_7077127 : 1769281∈P → 7077127∈P → False)
    (c1769281_8662657 : 1769281∈P → 8662657∈P → False)
    (c1769281_15911941 : 1769281∈P → 15911941∈P → False)
    (upper : ordinaryProduct P ≤ 4196191/4194304)
    (lower : 4196191/4194304 ≤ ordinaryProduct P*(1+215/10^9)) : False := by
  have neg1015423 (h : 63463∈P) : 1015423∉P := c63463_1015423 h
  have rev63463_1015423 (h : 1015423∈P) : 63463∉P := fun v => c63463_1015423 v h
  have neg144909383383 (h : 570841∈P) : 144909383383∉P := c570841_144909383383 h
  have rev570841_144909383383 (h : 144909383383∈P) : 570841∉P := fun v => c570841_144909383383 v h
  have neg7077127 (h : 1769281∈P) : 7077127∉P := c1769281_7077127 h
  have rev1769281_7077127 (h : 7077127∈P) : 1769281∉P := fun v => c1769281_7077127 v h
  have neg8662657 (h : 1769281∈P) : 8662657∉P := c1769281_8662657 h
  have rev1769281_8662657 (h : 8662657∈P) : 1769281∉P := fun v => c1769281_8662657 v h
  have neg15911941 (h : 1769281∈P) : 15911941∉P := c1769281_15911941 h
  have rev1769281_15911941 (h : 15911941∈P) : 1769281∉P := fun v => c1769281_15911941 v h
  by_cases h7933 : 7933∈P
  · by_cases h8191 : 8191∈P
    · by_cases h16381 : 16381∈P
      · by_cases h19423 : 19423∈P
        · by_cases h35677 : 35677∈P
          · by_cases h63463 : 63463∈P
            · by_cases h71353 : 71353∈P
              · by_cases h126943 : 126943∈P
                · by_cases h131071 : 131071∈P
                  · by_cases h142711 : 142711∈P
                    · by_cases h155383 : 155383∈P
                      · have H : ({7933,8191,16381,19423,35677,63463,71353,126943,131071,142711,155383,285421,144909383383} : Finset ℕ) ⊆ P := by
                          intro p hp
                          simp only [Finset.mem_insert,Finset.mem_singleton] at hp
                          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
                        exact (not_lt_of_ge upper) (cut1.trans_le (mono H))
                      · by_cases h524287 : 524287∈P
                        · by_cases h1048573 : 1048573∈P
                          · by_cases h1769281 : 1769281∈P
                            · apply upper_bad (D:=({155383,570841,1015423,7077127,8662657,15911941} : Finset ℕ)) sub _ cut2 lower
                              intro p hp
                              simp only [Finset.mem_insert,Finset.mem_singleton] at hp
                              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
                              · exact h155383
                              · exact rev570841_144909383383 h144909383383
                              · exact neg1015423 h63463
                              · exact neg7077127 h1769281
                              · exact neg8662657 h1769281
                              · exact neg15911941 h1769281
                            · apply upper_bad (D:=({155383,570841,1015423,1769281} : Finset ℕ)) sub _ cut3 lower
                              intro p hp
                              simp only [Finset.mem_insert,Finset.mem_singleton] at hp
                              rcases hp with rfl | rfl | rfl | rfl
                              · exact h155383
                              · exact rev570841_144909383383 h144909383383
                              · exact neg1015423 h63463
                              · exact h1769281
                          · apply upper_bad (D:=({155383,570841,1015423,1048573} : Finset ℕ)) sub _ cut4 lower
                            intro p hp
                            simp only [Finset.mem_insert,Finset.mem_singleton] at hp
                            rcases hp with rfl | rfl | rfl | rfl
                            · exact h155383
                            · exact rev570841_144909383383 h144909383383
                            · exact neg1015423 h63463
                            · exact h1048573
                        · apply upper_bad (D:=({155383,524287,570841,1015423} : Finset ℕ)) sub _ cut5 lower
                          intro p hp
                          simp only [Finset.mem_insert,Finset.mem_singleton] at hp
                          rcases hp with rfl | rfl | rfl | rfl
                          · exact h155383
                          · exact h524287
                          · exact rev570841_144909383383 h144909383383
                          · exact neg1015423 h63463
                    · apply upper_bad (D:=({142711,570841,1015423} : Finset ℕ)) sub _ cut6 lower
                      intro p hp
                      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
                      rcases hp with rfl | rfl | rfl
                      · exact h142711
                      · exact rev570841_144909383383 h144909383383
                      · exact neg1015423 h63463
                  · apply upper_bad (D:=({131071,570841,1015423} : Finset ℕ)) sub _ cut7 lower
                    intro p hp
                    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
                    rcases hp with rfl | rfl | rfl
                    · exact h131071
                    · exact rev570841_144909383383 h144909383383
                    · exact neg1015423 h63463
                · apply upper_bad (D:=({126943,570841,1015423} : Finset ℕ)) sub _ cut8 lower
                  intro p hp
                  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
                  rcases hp with rfl | rfl | rfl
                  · exact h126943
                  · exact rev570841_144909383383 h144909383383
                  · exact neg1015423 h63463
              · apply upper_bad (D:=({71353,570841,1015423} : Finset ℕ)) sub _ cut9 lower
                intro p hp
                simp only [Finset.mem_insert,Finset.mem_singleton] at hp
                rcases hp with rfl | rfl | rfl
                · exact h71353
                · exact rev570841_144909383383 h144909383383
                · exact neg1015423 h63463
            · apply upper_bad (D:=({63463,570841} : Finset ℕ)) sub _ cut10 lower
              intro p hp
              simp only [Finset.mem_insert,Finset.mem_singleton] at hp
              rcases hp with rfl | rfl
              · exact h63463
              · exact rev570841_144909383383 h144909383383
          · apply upper_bad (D:=({35677,570841} : Finset ℕ)) sub _ cut11 lower
            intro p hp
            simp only [Finset.mem_insert,Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact h35677
            · exact rev570841_144909383383 h144909383383
        · apply upper_bad (D:=({19423,570841} : Finset ℕ)) sub _ cut12 lower
          intro p hp
          simp only [Finset.mem_insert,Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact h19423
          · exact rev570841_144909383383 h144909383383
      · apply upper_bad (D:=({16381,570841} : Finset ℕ)) sub _ cut13 lower
        intro p hp
        simp only [Finset.mem_insert,Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact h16381
        · exact rev570841_144909383383 h144909383383
    · apply upper_bad (D:=({8191,570841} : Finset ℕ)) sub _ cut14 lower
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact h8191
      · exact rev570841_144909383383 h144909383383
  · apply upper_bad (D:=({7933,570841} : Finset ℕ)) sub _ cut15 lower
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact h7933
    · exact rev570841_144909383383 h144909383383

end Erdos1052LargeDonor.Fourth

#print axioms Erdos1052LargeDonor.Fourth.impossible
