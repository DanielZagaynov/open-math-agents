import SeventeenTerminal
import SeventeenTerminalPrimes

/-! Finite terminal cases for the supplier 17 with a square at 19. -/

namespace Erdos1052SeventeenStates
open Erdos1052Seven

theorem count172 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed172) (_hx : Avoid n excluded172) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,379,409,71821,83641}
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
    · exact prime379
    · exact prime409
    · exact prime71821
    · exact prime83641
  · decide +kernel
  · decide +kernel

theorem count174 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed174) (_hx : Avoid n excluded174) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,41,61,181,379,419,2141}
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
    · exact prime379
    · exact prime419
    · exact prime2141
  · decide +kernel
  · decide +kernel

theorem count176 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed176) (_hx : Avoid n excluded176) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,293,317,379,431}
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
    · exact prime379
    · exact prime431
  · decide +kernel
  · decide +kernel

theorem count178 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed178) (_hx : Avoid n excluded178) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,173,181,379,439,557}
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
    · exact prime379
    · exact prime439
    · exact prime557
  · decide +kernel
  · decide +kernel

theorem count180 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed180) (_hx : Avoid n excluded180) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,379,449,71821,100801}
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
    · exact prime379
    · exact prime449
    · exact prime71821
    · exact prime100801
  · decide +kernel
  · decide +kernel

theorem count182 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed182) (_hx : Avoid n excluded182) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,379,461,71821,106261}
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
    · exact prime379
    · exact prime461
    · exact prime71821
    · exact prime106261
  · decide +kernel
  · decide +kernel

theorem count184 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed184) (_hx : Avoid n excluded184) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,89,181,379,479,1289}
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
    · exact prime379
    · exact prime479
    · exact prime1289
  · decide +kernel
  · decide +kernel

theorem count186 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed186) (_hx : Avoid n excluded186) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,149,181,379,491,809}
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
    · exact prime379
    · exact prime491
    · exact prime809
  · decide +kernel
  · decide +kernel

theorem count188 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed188) (_hx : Avoid n excluded188) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,281,379,461,509}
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
    · exact prime379
    · exact prime461
    · exact prime509
  · decide +kernel
  · decide +kernel

theorem count190 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed190) (_hx : Avoid n excluded190) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,379,521,71821,135721}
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
    · exact prime379
    · exact prime521
    · exact prime71821
    · exact prime135721
  · decide +kernel
  · decide +kernel

theorem count194 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed194) (_hx : Avoid n excluded194) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,41,53,61,181,389,401}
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
    · exact prime53
    · exact prime61
    · exact prime181
    · exact prime389
    · exact prime401
  · decide +kernel
  · decide +kernel

theorem count196 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed196) (_hx : Avoid n excluded196) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,389,409,2609,83641}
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
    · exact prime409
    · exact prime2609
    · exact prime83641
  · decide +kernel
  · decide +kernel

theorem count198 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed198) (_hx : Avoid n excluded198) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,41,61,181,389,419,2141}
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
    · exact prime389
    · exact prime419
    · exact prime2141
  · decide +kernel
  · decide +kernel

theorem count200 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed200) (_hx : Avoid n excluded200) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,293,317,389,431}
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
    · exact prime389
    · exact prime431
  · decide +kernel
  · decide +kernel

theorem count202 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed202) (_hx : Avoid n excluded202) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,173,181,389,439,557}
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
    · exact prime389
    · exact prime439
    · exact prime557
  · decide +kernel
  · decide +kernel

theorem count204 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed204) (_hx : Avoid n excluded204) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,389,449,2609,100801}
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
    · exact prime449
    · exact prime2609
    · exact prime100801
  · decide +kernel
  · decide +kernel


end Erdos1052SeventeenStates
