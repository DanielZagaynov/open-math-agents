import SeventeenTerminal
import SeventeenTerminalPrimes

/-! Finite terminal cases for the supplier 17 with a square at 19. -/

namespace Erdos1052SeventeenStates
open Erdos1052Seven

theorem excess35 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed35) (_hx : Avoid n excluded35) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {37,31,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem excess37 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed37) (_hx : Avoid n excluded37) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {241,31,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem excess39 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed39) (_hx : Avoid n excluded39) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {251,31,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem excess41 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed41) (_hx : Avoid n excluded41) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {269,31,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem excess43 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed43) (_hx : Avoid n excluded43) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {271,31,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem count48 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed48) (_hx : Avoid n excluded48) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,331,349,1889,60901}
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
    · exact prime349
    · exact prime1889
    · exact prime60901
  · decide +kernel
  · decide +kernel

theorem count50 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed50) (_hx : Avoid n excluded50) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,331,379,1889,71821}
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
    · exact prime379
    · exact prime1889
    · exact prime71821
  · decide +kernel
  · decide +kernel

theorem count52 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed52) (_hx : Avoid n excluded52) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,331,389,1889,2609}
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
    · exact prime389
    · exact prime1889
    · exact prime2609
  · decide +kernel
  · decide +kernel

theorem count54 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed54) (_hx : Avoid n excluded54) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,41,53,61,181,331,401}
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
    · exact prime331
    · exact prime401
  · decide +kernel
  · decide +kernel

theorem count56 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed56) (_hx : Avoid n excluded56) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,331,409,1889,83641}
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
    · exact prime409
    · exact prime1889
    · exact prime83641
  · decide +kernel
  · decide +kernel

theorem count58 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed58) (_hx : Avoid n excluded58) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,41,61,181,331,419,1889}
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
    · exact prime419
    · exact prime1889
  · decide +kernel
  · decide +kernel

theorem count60 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed60) (_hx : Avoid n excluded60) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,293,317,331,431}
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
    · exact prime331
    · exact prime431
  · decide +kernel
  · decide +kernel

theorem count62 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed62) (_hx : Avoid n excluded62) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,173,181,331,439,557}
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
    · exact prime331
    · exact prime439
    · exact prime557
  · decide +kernel
  · decide +kernel

theorem count64 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed64) (_hx : Avoid n excluded64) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,331,449,1889,100801}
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
    · exact prime449
    · exact prime1889
    · exact prime100801
  · decide +kernel
  · decide +kernel

theorem count66 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed66) (_hx : Avoid n excluded66) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,331,461,1889,106261}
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
    · exact prime461
    · exact prime1889
    · exact prime106261
  · decide +kernel
  · decide +kernel

theorem count68 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed68) (_hx : Avoid n excluded68) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,89,181,331,479,1289}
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
    · exact prime331
    · exact prime479
    · exact prime1289
  · decide +kernel
  · decide +kernel


end Erdos1052SeventeenStates
