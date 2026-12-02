import SeventeenTerminal
import SeventeenTerminalPrimes

/-! Finite terminal cases for the supplier 17 with a square at 19. -/

namespace Erdos1052SeventeenStates
open Erdos1052Seven

theorem count70 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed70) (_hx : Avoid n excluded70) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,149,181,331,491,809}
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
    · exact prime331
    · exact prime491
    · exact prime809
  · decide +kernel
  · decide +kernel

theorem count72 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed72) (_hx : Avoid n excluded72) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,281,331,461,509}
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
    · exact prime331
    · exact prime461
    · exact prime509
  · decide +kernel
  · decide +kernel

theorem count74 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed74) (_hx : Avoid n excluded74) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,331,521,1889,135721}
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
    · exact prime521
    · exact prime1889
    · exact prime135721
  · decide +kernel
  · decide +kernel

theorem count76 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed76) (_hx : Avoid n excluded76) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,23,29,31,37,61,181,331,1889,139921}
  · decide +kernel
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime11
    · exact prime17
    · exact prime19
    · exact prime23
    · exact prime29
    · exact prime31
    · exact prime37
    · exact prime61
    · exact prime181
    · exact prime331
    · exact prime1889
    · exact prime139921
  · decide +kernel
  · decide +kernel

theorem count78 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed78) (_hx : Avoid n excluded78) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,67,181,331,1889,4423}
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
    · exact prime67
    · exact prime181
    · exact prime331
    · exact prime1889
    · exact prime4423
  · decide +kernel
  · decide +kernel

theorem count80 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed80) (_hx : Avoid n excluded80) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,331,569,1889,161881}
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
    · exact prime569
    · exact prime1889
    · exact prime161881
  · decide +kernel
  · decide +kernel

theorem count82 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed82) (_hx : Avoid n excluded82) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,331,571,1889,163021}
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
    · exact prime571
    · exact prime1889
    · exact prime163021
  · decide +kernel
  · decide +kernel

theorem count84 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed84) (_hx : Avoid n excluded84) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,173,181,331,599,1889}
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
    · exact prime599
    · exact prime1889
  · decide +kernel
  · decide +kernel

theorem count86 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed86) (_hx : Avoid n excluded86) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,313,331,577,601}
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
    · exact prime313
    · exact prime331
    · exact prime577
    · exact prime601
  · decide +kernel
  · decide +kernel

theorem count88 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed88) (_hx : Avoid n excluded88) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,331,631,1889,199081}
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
    · exact prime631
    · exact prime1889
    · exact prime199081
  · decide +kernel
  · decide +kernel

theorem count90 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed90) (_hx : Avoid n excluded90) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,331,641,1889,205441}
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
    · exact prime641
    · exact prime1889
    · exact prime205441
  · decide +kernel
  · decide +kernel

theorem count92 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed92) (_hx : Avoid n excluded92) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,53,61,181,241,331,659}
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
    · exact prime241
    · exact prime331
    · exact prime659
  · decide +kernel
  · decide +kernel

theorem count94 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed94) (_hx : Avoid n excluded94) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,331,661,1889,218461}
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
    · exact prime661
    · exact prime1889
    · exact prime218461
  · decide +kernel
  · decide +kernel

theorem count96 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed96) (_hx : Avoid n excluded96) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,193,331,691,1237}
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
    · exact prime193
    · exact prime331
    · exact prime691
    · exact prime1237
  · decide +kernel
  · decide +kernel

theorem count98 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed98) (_hx : Avoid n excluded98) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,97,149,181,331,701}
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
    · exact prime97
    · exact prime149
    · exact prime181
    · exact prime331
    · exact prime701
  · decide +kernel
  · decide +kernel

theorem count100 {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed100) (_hx : Avoid n excluded100) : False := by
  apply Erdos1052SeventeenTerminal.count_leaf h cap hf {11,17,19,29,31,37,61,181,331,709,1889,6793}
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
    · exact prime709
    · exact prime1889
    · exact prime6793
  · decide +kernel
  · decide +kernel


end Erdos1052SeventeenStates
