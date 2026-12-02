import SeventeenTerminal
import SeventeenTerminalPrimes

/-! Finite terminal cases for the supplier 17 with a square at 19. -/

namespace Erdos1052SeventeenStates
open Erdos1052Seven

theorem count275 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed275) (_hx : Avoid n excluded275) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,41,61,79,131,181,1861,3121,8581}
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
    · exact prime131
    · exact prime181
    · exact prime1861
    · exact prime3121
    · exact prime8581
  · decide +kernel
  · decide +kernel

theorem count277 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed277) (_hx : Avoid n excluded277) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,41,61,79,139,181,1861,3121,9661}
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
    · exact prime139
    · exact prime181
    · exact prime1861
    · exact prime3121
    · exact prime9661
  · decide +kernel
  · decide +kernel

theorem count279 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed279) (_hx : Avoid n excluded279) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,41,61,79,149,181,653,1861,3121}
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
    · exact prime149
    · exact prime181
    · exact prime653
    · exact prime1861
    · exact prime3121
  · decide +kernel
  · decide +kernel

theorem count281 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed281) (_hx : Avoid n excluded281) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,41,61,79,151,181,877,1861,3121}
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
    · exact prime151
    · exact prime181
    · exact prime877
    · exact prime1861
    · exact prime3121
  · decide +kernel
  · decide +kernel

theorem count283 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed283) (_hx : Avoid n excluded283) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,37,41,61,79,179,181,433,1861}
  · decide +kernel
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime11
    · exact prime17
    · exact prime19
    · exact prime29
    · exact prime37
    · exact prime41
    · exact prime61
    · exact prime79
    · exact prime179
    · exact prime181
    · exact prime433
    · exact prime1861
  · decide +kernel
  · decide +kernel

theorem excess285 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed285) (_hx : Avoid n excluded285) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {181,79,61,41,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem count287 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed287) (_hx : Avoid n excluded287) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,37,41,61,79,181,191,1861,3121}
  · decide +kernel
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime11
    · exact prime17
    · exact prime19
    · exact prime29
    · exact prime37
    · exact prime41
    · exact prime61
    · exact prime79
    · exact prime181
    · exact prime191
    · exact prime1861
    · exact prime3121
  · decide +kernel
  · decide +kernel

theorem count291 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed291) (_hx : Avoid n excluded291) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,41,61,89,101,181,233,1861,5101}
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
    · exact prime89
    · exact prime101
    · exact prime181
    · exact prime233
    · exact prime1861
    · exact prime5101
  · decide +kernel
  · decide +kernel

theorem count293 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed293) (_hx : Avoid n excluded293) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,41,61,89,109,181,233,457,1861}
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
    · exact prime89
    · exact prime109
    · exact prime181
    · exact prime233
    · exact prime457
    · exact prime1861
  · decide +kernel
  · decide +kernel

theorem count295 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed295) (_hx : Avoid n excluded295) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,41,61,89,131,181,233,1861,8581}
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
    · exact prime89
    · exact prime131
    · exact prime181
    · exact prime233
    · exact prime1861
    · exact prime8581
  · decide +kernel
  · decide +kernel

theorem count297 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed297) (_hx : Avoid n excluded297) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,41,61,89,139,181,233,1861,9661}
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
    · exact prime89
    · exact prime139
    · exact prime181
    · exact prime233
    · exact prime1861
    · exact prime9661
  · decide +kernel
  · decide +kernel

theorem count299 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed299) (_hx : Avoid n excluded299) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,41,61,89,149,181,233,653,1861}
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
    · exact prime89
    · exact prime149
    · exact prime181
    · exact prime233
    · exact prime653
    · exact prime1861
  · decide +kernel
  · decide +kernel

theorem count301 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed301) (_hx : Avoid n excluded301) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,41,61,89,151,181,233,877,1861}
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
    · exact prime89
    · exact prime151
    · exact prime181
    · exact prime233
    · exact prime877
    · exact prime1861
  · decide +kernel
  · decide +kernel

theorem count303 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed303) (_hx : Avoid n excluded303) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,37,41,61,89,179,181,233,433}
  · decide +kernel
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime11
    · exact prime17
    · exact prime19
    · exact prime29
    · exact prime37
    · exact prime41
    · exact prime61
    · exact prime89
    · exact prime179
    · exact prime181
    · exact prime233
    · exact prime433
  · decide +kernel
  · decide +kernel

theorem count307 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed307) (_hx : Avoid n excluded307) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,41,61,101,109,181,457,1861,5101}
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
    · exact prime101
    · exact prime109
    · exact prime181
    · exact prime457
    · exact prime1861
    · exact prime5101
  · decide +kernel
  · decide +kernel


end Erdos1052SeventeenStates
