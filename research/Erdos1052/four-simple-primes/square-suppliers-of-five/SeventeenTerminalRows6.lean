import SeventeenTerminal
import SeventeenTerminalPrimes

/-! Finite terminal cases for the supplier 17 with a square at 19. -/

namespace Erdos1052SeventeenStates
open Erdos1052Seven

theorem count206 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed206) (_hx : Avoid n excluded206) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,389,461,2609,106261}
  · decide +kernel
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime11
    · exact prime17
    · exact prime19
    · exact prime29
    · exact prime31
    · exact prime37
    · exact prime61
    · exact prime181
    · exact prime389
    · exact prime461
    · exact prime2609
    · exact prime106261
  · decide +kernel
  · decide +kernel

theorem count208 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed208) (_hx : Avoid n excluded208) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,89,181,389,479,1289}
  · decide +kernel
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime11
    · exact prime17
    · exact prime19
    · exact prime29
    · exact prime31
    · exact prime37
    · exact prime61
    · exact prime89
    · exact prime181
    · exact prime389
    · exact prime479
    · exact prime1289
  · decide +kernel
  · decide +kernel

theorem count210 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed210) (_hx : Avoid n excluded210) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,149,181,389,491,809}
  · decide +kernel
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime11
    · exact prime17
    · exact prime19
    · exact prime29
    · exact prime31
    · exact prime37
    · exact prime61
    · exact prime149
    · exact prime181
    · exact prime389
    · exact prime491
    · exact prime809
  · decide +kernel
  · decide +kernel

theorem count212 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed212) (_hx : Avoid n excluded212) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,281,389,461,509}
  · decide +kernel
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime11
    · exact prime17
    · exact prime19
    · exact prime29
    · exact prime31
    · exact prime37
    · exact prime61
    · exact prime181
    · exact prime281
    · exact prime389
    · exact prime461
    · exact prime509
  · decide +kernel
  · decide +kernel

theorem count218 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed218) (_hx : Avoid n excluded218) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,41,61,181,409,419,2141}
  · decide +kernel
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime11
    · exact prime17
    · exact prime19
    · exact prime29
    · exact prime31
    · exact prime37
    · exact prime41
    · exact prime61
    · exact prime181
    · exact prime409
    · exact prime419
    · exact prime2141
  · decide +kernel
  · decide +kernel

theorem count220 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed220) (_hx : Avoid n excluded220) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,293,317,409,431}
  · decide +kernel
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime11
    · exact prime17
    · exact prime19
    · exact prime29
    · exact prime31
    · exact prime37
    · exact prime61
    · exact prime181
    · exact prime293
    · exact prime317
    · exact prime409
    · exact prime431
  · decide +kernel
  · decide +kernel

theorem count222 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed222) (_hx : Avoid n excluded222) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,173,181,409,439,557}
  · decide +kernel
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime11
    · exact prime17
    · exact prime19
    · exact prime29
    · exact prime31
    · exact prime37
    · exact prime61
    · exact prime173
    · exact prime181
    · exact prime409
    · exact prime439
    · exact prime557
  · decide +kernel
  · decide +kernel

theorem count224 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed224) (_hx : Avoid n excluded224) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,409,449,83641,100801}
  · decide +kernel
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime11
    · exact prime17
    · exact prime19
    · exact prime29
    · exact prime31
    · exact prime37
    · exact prime61
    · exact prime181
    · exact prime409
    · exact prime449
    · exact prime83641
    · exact prime100801
  · decide +kernel
  · decide +kernel

theorem count226 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed226) (_hx : Avoid n excluded226) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,409,461,83641,106261}
  · decide +kernel
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime11
    · exact prime17
    · exact prime19
    · exact prime29
    · exact prime31
    · exact prime37
    · exact prime61
    · exact prime181
    · exact prime409
    · exact prime461
    · exact prime83641
    · exact prime106261
  · decide +kernel
  · decide +kernel

theorem excess250 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed250) (_hx : Avoid n excluded250) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {61,59,41,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem excess252 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed252) (_hx : Avoid n excluded252) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {71,59,41,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem count255 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed255) (_hx : Avoid n excluded255) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,41,59,61,79,181,1741,3121,16381}
  · decide +kernel
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime11
    · exact prime17
    · exact prime19
    · exact prime29
    · exact prime41
    · exact prime59
    · exact prime61
    · exact prime79
    · exact prime181
    · exact prime1741
    · exact prime3121
    · exact prime16381
  · decide +kernel
  · decide +kernel

theorem excess266 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed266) (_hx : Avoid n excluded266) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {71,61,41,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem count269 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed269) (_hx : Avoid n excluded269) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,41,61,79,89,181,233,1861,3121}
  · decide +kernel
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime11
    · exact prime17
    · exact prime19
    · exact prime29
    · exact prime41
    · exact prime61
    · exact prime79
    · exact prime89
    · exact prime181
    · exact prime233
    · exact prime1861
    · exact prime3121
  · decide +kernel
  · decide +kernel

theorem count271 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed271) (_hx : Avoid n excluded271) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,41,61,79,101,181,1861,3121,5101}
  · decide +kernel
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime11
    · exact prime17
    · exact prime19
    · exact prime29
    · exact prime41
    · exact prime61
    · exact prime79
    · exact prime101
    · exact prime181
    · exact prime1861
    · exact prime3121
    · exact prime5101
  · decide +kernel
  · decide +kernel

theorem count273 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed273) (_hx : Avoid n excluded273) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,41,61,79,109,181,457,1861,3121}
  · decide +kernel
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime11
    · exact prime17
    · exact prime19
    · exact prime29
    · exact prime41
    · exact prime61
    · exact prime79
    · exact prime109
    · exact prime181
    · exact prime457
    · exact prime1861
    · exact prime3121
  · decide +kernel
  · decide +kernel


end Erdos1052SeventeenStates
