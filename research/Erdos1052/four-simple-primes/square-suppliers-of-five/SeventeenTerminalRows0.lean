import SeventeenTerminal
import SeventeenTerminalPrimes

/-! Finite terminal cases for the supplier 17 with a square at 19. -/

namespace Erdos1052SeventeenStates
open Erdos1052Seven

theorem excess2 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed2) (_hx : Avoid n excluded2) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {29,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem excess5 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed5) (_hx : Avoid n excluded5) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {41,31,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem excess7 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed7) (_hx : Avoid n excluded7) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {59,31,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem excess9 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed9) (_hx : Avoid n excluded9) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {61,31,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem excess11 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed11) (_hx : Avoid n excluded11) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {71,31,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem excess13 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed13) (_hx : Avoid n excluded13) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {79,31,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem excess15 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed15) (_hx : Avoid n excluded15) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {89,31,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem excess17 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed17) (_hx : Avoid n excluded17) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {101,31,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem excess19 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed19) (_hx : Avoid n excluded19) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {131,31,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem excess21 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed21) (_hx : Avoid n excluded21) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {139,31,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem excess23 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed23) (_hx : Avoid n excluded23) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {149,31,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem excess25 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed25) (_hx : Avoid n excluded25) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {179,31,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem excess27 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed27) (_hx : Avoid n excluded27) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {181,31,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem excess29 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed29) (_hx : Avoid n excluded29) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {191,31,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem excess31 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed31) (_hx : Avoid n excluded31) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {199,31,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem excess33 {n : ℕ} (h : Context n) (_cap : (repeats n).card ≤ 11)
    (hf : Exact n fixed33) (_hx : Avoid n excluded33) : False := by
  apply Erdos1052SeventeenTerminal.excess_leaf h hf {211,31,19,17,11}
  · decide +kernel
  · decide +kernel
  · decide +kernel


end Erdos1052SeventeenStates
