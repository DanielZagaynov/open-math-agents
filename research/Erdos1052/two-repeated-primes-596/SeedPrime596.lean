import Mathlib

/-! The Lucas certificate and its recursively required factor proofs come from
lefttosolve2/open-math-agents at b76c3ee26003bffe11bf87f560a233f48dc311a1
reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H1.R2.lean. -/

namespace Erdos1052Seed596

private lemma factor_list {L : List (ℕ × ℕ)} {q : ℕ} (hq : q.Prime)
    (hp : ∀ t ∈ L, Nat.Prime t.1)
    (hd : q ∣ (L.map (fun t => t.1^t.2)).prod) : q ∈ L.map Prod.fst := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons t L ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hp t (by simp))).mp (hq.dvd_of_dvd_pow h)))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hp x (by simp [hx])) h))

private lemma digit_power (n g : ℕ) (digits : List ℕ) (a v : ℕ)
    (h : (v : ZMod n) = (g : ZMod n)^a) :
    ((digits.foldl (fun x d => (x^16*g^d)%n) v : ℕ) : ZMod n) =
      (g : ZMod n)^(digits.foldl (fun x d => x*16+d) a) := by
  induction digits generalizing a v with
  | nil => exact h
  | cons d t ih =>
    apply ih
    rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,h,pow_add,pow_mul]

private lemma hex_certificate {n g : ℕ} (top : List ℕ)
    (L : List ((ℕ × ℕ) × List ℕ))
    (eqn : n-1 = ((L.map Prod.fst).map (fun t => t.1^t.2)).prod)
    (primes : ∀ t ∈ L.map Prod.fst, Nat.Prime t.1)
    (one : top.foldl (fun x d => x*16+d) 0 = n-1 ∧ top.foldl (fun x d => (x^16*g^d)%n) 1 = 1)
    (rest : L.all (fun t => decide (t.2.foldl (fun x d => x*16+d) 0 = (n-1)/t.1.1 ∧
      t.2.foldl (fun x d => (x^16*g^d)%n) 1 % n ≠ 1 % n)) = true) : Nat.Prime n := by
  have dp (D : List ℕ) := digit_power n g D 0 1 (by simp)
  apply lucas_primality n (g : ZMod n)
  · have val := dp top
    rw [one.1,one.2,Nat.cast_one] at val
    exact val.symm
  · intro q qp qd bad
    rw [eqn] at qd
    obtain ⟨x,hx,ex⟩ := List.mem_map.mp (factor_list qp primes qd)
    obtain ⟨t,ht,et⟩ := List.mem_map.mp hx
    have vc := of_decide_eq_true (List.all_eq_true.mp rest t ht)
    have val := dp t.2
    have hq : t.1.1=q := et ▸ ex
    rw [vc.1,hq,bad] at val
    exact vc.2 ((ZMod.natCast_eq_natCast_iff _ 1 n).mp (by simpa using val))

/-- Generate the hexadecimal exponent digits for the larger Lucas certificates. -/
private def certificateDigits (n : ℕ) : List ℕ :=
  (List.range (n.log2/4+1)).reverse.map (fun i => (n >>> (4*i))%16)

private lemma compressed_certificate {n g : ℕ} (factors : List (ℕ × ℕ))
    (eqn : n-1=(factors.map (fun t => t.1^t.2)).prod)
    (primes : ∀ t ∈ factors, Nat.Prime t.1)
    (one : (certificateDigits (n-1)).foldl (fun x d => x*16+d) 0 = n-1 ∧
      (certificateDigits (n-1)).foldl (fun x d => (x^16*g^d)%n) 1=1)
    (rest : (factors.map (fun t => (t,certificateDigits ((n-1)/t.1)))).all
      (fun t => decide (t.2.foldl (fun x d => x*16+d) 0=(n-1)/t.1.1 ∧
       t.2.foldl (fun x d => (x^16*g^d)%n) 1 % n ≠ 1%n))=true) : n.Prime := by
  apply hex_certificate (g:=g) (certificateDigits (n-1))
    (factors.map (fun t => (t,certificateDigits ((n-1)/t.1)))) _ _ one rest
  · simpa [Function.comp_def] using eqn
  · simpa [Function.comp_def] using primes

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_28751 : Nat.Prime 28751 := by
  apply compressed_certificate (g := 14) [(2,1),(5,4),(23,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_36767 : Nat.Prime 36767 := by
  apply compressed_certificate (g := 5) [(2,1),(31,1),(593,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_38737 : Nat.Prime 38737 := by
  apply compressed_certificate (g := 5) [(2,4),(3,2),(269,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_63533 : Nat.Prime 63533 := by
  apply compressed_certificate (g := 3) [(2,2),(7,1),(2269,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_80513 : Nat.Prime 80513 := by
  apply compressed_certificate (g := 3) [(2,7),(17,1),(37,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_96497 : Nat.Prime 96497 := by
  apply compressed_certificate (g := 3) [(2,4),(37,1),(163,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_116131 : Nat.Prime 116131 := by
  apply compressed_certificate (g := 2) [(2,1),(3,1),(5,1),(7,2),(79,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_430139 : Nat.Prime 430139 := by
  apply compressed_certificate (g := 2) [(2,1),(431,1),(499,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_953431 : Nat.Prime 953431 := by
  apply compressed_certificate (g := 3) [(2,1),(3,1),(5,1),(61,1),(521,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_971851 : Nat.Prime 971851 := by
  apply compressed_certificate (g := 3) [(2,1),(3,1),(5,2),(11,1),(19,1),(31,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2894911 : Nat.Prime 2894911 := by
  apply compressed_certificate (g := 3) [(2,1),(3,1),(5,1),(96497,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_96497
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_17161759 : Nat.Prime 17161759 := by
  apply compressed_certificate (g := 3) [(2,1),(3,2),(953431,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_953431
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_25781083 : Nat.Prime 25781083 := by
  apply compressed_certificate (g := 5) [(2,1),(3,1),(37,1),(116131,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_116131
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_184481113 : Nat.Prime 184481113 := by
  apply compressed_certificate (g := 15) [(2,3),(3,1),(37,1),(83,1),(2503,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_231769777 : Nat.Prime 231769777 := by
  apply compressed_certificate (g := 5) [(2,4),(3,1),(7,1),(37,1),(103,1),(181,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_616318177 : Nat.Prime 616318177 := by
  apply compressed_certificate (g := 5) [(2,5),(3,1),(37,1),(167,1),(1039,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1406926747 : Nat.Prime 1406926747 := by
  apply compressed_certificate (g := 2) [(2,1),(3,5),(2894911,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2894911
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_2491255997 : Nat.Prime 2491255997 := by
  apply compressed_certificate (g := 2) [(2,2),(9803,1),(63533,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_63533
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_172186773197 : Nat.Prime 172186773197 := by
  apply compressed_certificate (g := 2) [(2,2),(139,1),(8423,1),(36767,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_36767
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_487824887233 : Nat.Prime 487824887233 := by
  apply compressed_certificate (g := 5) [(2,6),(3,5),(1091,1),(28751,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_28751
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1181818467481 : Nat.Prime 1181818467481 := by
  apply compressed_certificate (g := 13) [(2,3),(3,1),(5,1),(7,1),(1406926747,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1406926747
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_1515091275310643 : Nat.Prime 1515091275310643 := by
  apply compressed_certificate (g := 2) [(2,1),(641,1),(1181818467481,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1181818467481
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_12375752136761179 : Nat.Prime 12375752136761179 := by
  apply compressed_certificate (g := 3) [(2,1),(3,3),(11,3),(172186773197,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_172186773197
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_148509025641134149 : Nat.Prime 148509025641134149 := by
  apply compressed_certificate (g := 2) [(2,2),(3,1),(12375752136761179,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_12375752136761179
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_161570233917996756046751 : Nat.Prime 161570233917996756046751 := by
  apply compressed_certificate (g := 7) [(2,1),(5,3),(113,1),(137,1),(2503,1),(971851,1),(17161759,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_971851
    · exact prime_17161759
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_252859540275487731718277 : Nat.Prime 252859540275487731718277 := by
  apply compressed_certificate (g := 2) [(2,2),(97,1),(430139,1),(1515091275310643,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_430139
    · exact prime_1515091275310643
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_20988936657440586486151264256610222593863921 : Nat.Prime 20988936657440586486151264256610222593863921 := by
  apply compressed_certificate (g := 17) [(2,4),(3,3),(5,1),(7,1),(13,1),(19,1),(37,1),(73,1),(97,1),(109,1),(241,1),(257,1),(433,1),(577,1),(673,1),(38737,1),(487824887233,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_38737
    · exact prime_487824887233
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_302231429220543108236732017630881391885393600268795969 : Nat.Prime 302231429220543108236732017630881391885393600268795969 := by
  apply compressed_certificate (g := 3) [(2,6),(79,1),(2491255997,1),(148509025641134149,1),(161570233917996756046751,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2491255997
    · exact prime_148509025641134149
    · exact prime_161570233917996756046751
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_6152896135288560374679945371974689688835168151742564408104565373600581564260451457 : Nat.Prime 6152896135288560374679945371974689688835168151742564408104565373600581564260451457 := by
  apply compressed_certificate (g := 3) [(2,7),(17,1),(37,1),(252859540275487731718277,1),(302231429220543108236732017630881391885393600268795969,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_252859540275487731718277
    · exact prime_302231429220543108236732017630881391885393600268795969
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma prime_15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 : Nat.Prime 15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 := by
  apply compressed_certificate (g := 37) [(2,4),(3,1),(5,1),(149,1),(223,1),(257,1),(593,1),(1777,1),(80513,1),(25781083,1),(184481113,1),(231769777,1),(616318177,1),(20988936657440586486151264256610222593863921,1),(6152896135288560374679945371974689688835168151742564408104565373600581564260451457,1)] (by decide +kernel)
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_80513
    · exact prime_25781083
    · exact prime_184481113
    · exact prime_231769777
    · exact prime_616318177
    · exact prime_20988936657440586486151264256610222593863921
    · exact prime_6152896135288560374679945371974689688835168151742564408104565373600581564260451457
  · decide +kernel
  · decide +kernel

theorem seed_prime : Nat.Prime ((2^596+1)/17) := by
  rw [show ((2:ℕ)^596+1)/17=15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 by decide +kernel]
  exact prime_15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961

end Erdos1052Seed596

#print axioms Erdos1052Seed596.seed_prime
