import SeventeenTerminal
import SeventeenTerminalPrimes

/-! Finite terminal cases for the supplier 17 with a square at 19. -/

namespace Erdos1052SeventeenStates
open Erdos1052Seven

theorem count102 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed102) (_hx : Avoid n excluded102) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,53,61,181,331,719,1889}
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
    · exact prime53
    · exact prime61
    · exact prime181
    · exact prime331
    · exact prime719
    · exact prime1889
  · decide +kernel
  · decide +kernel

theorem count104 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed104) (_hx : Avoid n excluded104) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,331,739,1889,273061}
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
    · exact prime331
    · exact prime739
    · exact prime1889
    · exact prime273061
  · decide +kernel
  · decide +kernel

theorem count106 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed106) (_hx : Avoid n excluded106) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,331,751,1889,282001}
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
    · exact prime331
    · exact prime751
    · exact prime1889
    · exact prime282001
  · decide +kernel
  · decide +kernel

theorem count108 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed108) (_hx : Avoid n excluded108) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,331,761,1889,17033}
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
    · exact prime331
    · exact prime761
    · exact prime1889
    · exact prime17033
  · decide +kernel
  · decide +kernel

theorem count110 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed110) (_hx : Avoid n excluded110) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,331,769,1889,17393}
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
    · exact prime331
    · exact prime769
    · exact prime1889
    · exact prime17393
  · decide +kernel
  · decide +kernel

theorem count112 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed112) (_hx : Avoid n excluded112) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,229,331,809,1429}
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
    · exact prime229
    · exact prime331
    · exact prime809
    · exact prime1429
  · decide +kernel
  · decide +kernel

theorem count114 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed114) (_hx : Avoid n excluded114) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,331,821,1889,337021}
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
    · exact prime331
    · exact prime821
    · exact prime1889
    · exact prime337021
  · decide +kernel
  · decide +kernel

theorem count116 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed116) (_hx : Avoid n excluded116) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,41,61,181,331,829,1889}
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
    · exact prime331
    · exact prime829
    · exact prime1889
  · decide +kernel
  · decide +kernel

theorem count118 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed118) (_hx : Avoid n excluded118) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,109,181,331,839,1889}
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
    · exact prime109
    · exact prime181
    · exact prime331
    · exact prime839
    · exact prime1889
  · decide +kernel
  · decide +kernel

theorem count124 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed124) (_hx : Avoid n excluded124) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,349,379,60901,71821}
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
    · exact prime349
    · exact prime379
    · exact prime60901
    · exact prime71821
  · decide +kernel
  · decide +kernel

theorem count126 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed126) (_hx : Avoid n excluded126) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,349,389,2609,60901}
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
    · exact prime349
    · exact prime389
    · exact prime2609
    · exact prime60901
  · decide +kernel
  · decide +kernel

theorem count128 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed128) (_hx : Avoid n excluded128) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,41,53,61,181,349,401}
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
    · exact prime349
    · exact prime401
  · decide +kernel
  · decide +kernel

theorem count130 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed130) (_hx : Avoid n excluded130) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,349,409,60901,83641}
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
    · exact prime349
    · exact prime409
    · exact prime60901
    · exact prime83641
  · decide +kernel
  · decide +kernel

theorem count132 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed132) (_hx : Avoid n excluded132) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,41,61,181,349,419,2141}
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
    · exact prime349
    · exact prime419
    · exact prime2141
  · decide +kernel
  · decide +kernel

theorem count134 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed134) (_hx : Avoid n excluded134) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,293,317,349,431}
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
    · exact prime349
    · exact prime431
  · decide +kernel
  · decide +kernel

theorem count136 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed136) (_hx : Avoid n excluded136) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,173,181,349,439,557}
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
    · exact prime349
    · exact prime439
    · exact prime557
  · decide +kernel
  · decide +kernel


end Erdos1052SeventeenStates
