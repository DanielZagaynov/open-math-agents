import CutNumerics

/-! Integer certificates for the cut rooted at the third repeated prime.
The prime 167772161 may be present in the numerator. The other calculation
applies to any exceptional seed that is absent from that numerator. -/
namespace WCutNumerics
open Seed23CutNumerics

private theorem index_eq {x p b : ℕ} (bp : 0<b) (pp : 0<p) (low : x<p*2^b)
    (high : p*2^b<2*x) : b=(x/p).log2+1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bp.ne'
  have small : p*2^k<x := by
    rw [pow_succ,mul_comm 2 x,←mul_assoc] at high
    exact (Nat.mul_lt_mul_right (by decide : 0<2)).mp high
  have big : 2^k≤x/p := (Nat.le_div_iff_mul_le pp).mpr (by simpa only [mul_comm] using small.le)
  have sm : x/p<2^(k+1) := (Nat.div_lt_iff_lt_mul pp).mpr (by simpa only [mul_comm] using low)
  have nz : x/p≠0 := (lt_of_lt_of_le (by positivity : 0<2^k) big).ne'
  rw [(Nat.log2_eq_iff nz).mpr ⟨big,sm⟩]

private def good (x p c : ℕ) : Bool :=
  if x=0 ∨ x≤p then true else
  let b := (x/p).log2+1
  let v := p*2^b
  !(boxes.any (allowed x v b c))



private def row (w : ℕ) (withSeed : Bool) (j c : ℕ) : Bool :=
  (List.range (if withSeed then 25 else 1)).all fun h =>
    good (w^j) (3967^c*167772161^h) c
private def block (w : ℕ) (withSeed : Bool) (j : ℕ) : Bool :=
  (List.range 55).all (row w withSeed j)
def threshold : ℕ → Bool → ℕ
  | 15391, seed => if seed then 13 else 14
  | 15619, seed => if seed then 11 else 27
  | 16651, seed => if seed then 24 else 29
  | 17029, seed => if seed then 22 else 45
  | 17839, seed => if seed then 18 else 45
  | 18121, seed => if seed then 20 else 20
  | _, _ => 0
private theorem row_15391_false_0 : block 15391 false 0=true := by decide +kernel
private theorem row_15391_false_1 : block 15391 false 1=true := by decide +kernel
private theorem row_15391_false_2 : block 15391 false 2=true := by decide +kernel
private theorem row_15391_false_3 : block 15391 false 3=true := by decide +kernel
private theorem row_15391_false_4 : block 15391 false 4=true := by decide +kernel
private theorem row_15391_false_5 : block 15391 false 5=true := by decide +kernel
private theorem row_15391_false_6 : block 15391 false 6=true := by decide +kernel
private theorem row_15391_false_7 : block 15391 false 7=true := by decide +kernel
private theorem row_15391_false_8 : block 15391 false 8=true := by decide +kernel
private theorem row_15391_false_9 : block 15391 false 9=true := by decide +kernel
private theorem row_15391_false_10 : block 15391 false 10=true := by decide +kernel
private theorem row_15391_false_11 : block 15391 false 11=true := by decide +kernel
private theorem row_15391_false_12 : block 15391 false 12=true := by decide +kernel
private theorem row_15391_false_13 : block 15391 false 13=true := by decide +kernel
private theorem row_15391_false (j : ℕ) (lt : j<14) : block 15391 false j=true := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_15391_false_0
  · exact row_15391_false_1
  · exact row_15391_false_2
  · exact row_15391_false_3
  · exact row_15391_false_4
  · exact row_15391_false_5
  · exact row_15391_false_6
  · exact row_15391_false_7
  · exact row_15391_false_8
  · exact row_15391_false_9
  · exact row_15391_false_10
  · exact row_15391_false_11
  · exact row_15391_false_12
  · exact row_15391_false_13
private theorem row_15619_false_0 : block 15619 false 0=true := by decide +kernel
private theorem row_15619_false_1 : block 15619 false 1=true := by decide +kernel
private theorem row_15619_false_2 : block 15619 false 2=true := by decide +kernel
private theorem row_15619_false_3 : block 15619 false 3=true := by decide +kernel
private theorem row_15619_false_4 : block 15619 false 4=true := by decide +kernel
private theorem row_15619_false_5 : block 15619 false 5=true := by decide +kernel
private theorem row_15619_false_6 : block 15619 false 6=true := by decide +kernel
private theorem row_15619_false_7 : block 15619 false 7=true := by decide +kernel
private theorem row_15619_false_8 : block 15619 false 8=true := by decide +kernel
private theorem row_15619_false_9 : block 15619 false 9=true := by decide +kernel
private theorem row_15619_false_10 : block 15619 false 10=true := by decide +kernel
private theorem row_15619_false_11 : block 15619 false 11=true := by decide +kernel
private theorem row_15619_false_12 : block 15619 false 12=true := by decide +kernel
private theorem row_15619_false_13 : block 15619 false 13=true := by decide +kernel
private theorem row_15619_false_14 : block 15619 false 14=true := by decide +kernel
private theorem row_15619_false_15 : block 15619 false 15=true := by decide +kernel
private theorem row_15619_false_16 : block 15619 false 16=true := by decide +kernel
private theorem row_15619_false_17 : block 15619 false 17=true := by decide +kernel
private theorem row_15619_false_18 : block 15619 false 18=true := by decide +kernel
private theorem row_15619_false_19 : block 15619 false 19=true := by decide +kernel
private theorem row_15619_false_20 : block 15619 false 20=true := by decide +kernel
private theorem row_15619_false_21 : block 15619 false 21=true := by decide +kernel
private theorem row_15619_false_22 : block 15619 false 22=true := by decide +kernel
private theorem row_15619_false_23 : block 15619 false 23=true := by decide +kernel
private theorem row_15619_false_24 : block 15619 false 24=true := by decide +kernel
private theorem row_15619_false_25 : block 15619 false 25=true := by decide +kernel
private theorem row_15619_false_26 : block 15619 false 26=true := by decide +kernel
private theorem row_15619_false (j : ℕ) (lt : j<27) : block 15619 false j=true := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_15619_false_0
  · exact row_15619_false_1
  · exact row_15619_false_2
  · exact row_15619_false_3
  · exact row_15619_false_4
  · exact row_15619_false_5
  · exact row_15619_false_6
  · exact row_15619_false_7
  · exact row_15619_false_8
  · exact row_15619_false_9
  · exact row_15619_false_10
  · exact row_15619_false_11
  · exact row_15619_false_12
  · exact row_15619_false_13
  · exact row_15619_false_14
  · exact row_15619_false_15
  · exact row_15619_false_16
  · exact row_15619_false_17
  · exact row_15619_false_18
  · exact row_15619_false_19
  · exact row_15619_false_20
  · exact row_15619_false_21
  · exact row_15619_false_22
  · exact row_15619_false_23
  · exact row_15619_false_24
  · exact row_15619_false_25
  · exact row_15619_false_26
private theorem row_16651_false_0 : block 16651 false 0=true := by decide +kernel
private theorem row_16651_false_1 : block 16651 false 1=true := by decide +kernel
private theorem row_16651_false_2 : block 16651 false 2=true := by decide +kernel
private theorem row_16651_false_3 : block 16651 false 3=true := by decide +kernel
private theorem row_16651_false_4 : block 16651 false 4=true := by decide +kernel
private theorem row_16651_false_5 : block 16651 false 5=true := by decide +kernel
private theorem row_16651_false_6 : block 16651 false 6=true := by decide +kernel
private theorem row_16651_false_7 : block 16651 false 7=true := by decide +kernel
private theorem row_16651_false_8 : block 16651 false 8=true := by decide +kernel
private theorem row_16651_false_9 : block 16651 false 9=true := by decide +kernel
private theorem row_16651_false_10 : block 16651 false 10=true := by decide +kernel
private theorem row_16651_false_11 : block 16651 false 11=true := by decide +kernel
private theorem row_16651_false_12 : block 16651 false 12=true := by decide +kernel
private theorem row_16651_false_13 : block 16651 false 13=true := by decide +kernel
private theorem row_16651_false_14 : block 16651 false 14=true := by decide +kernel
private theorem row_16651_false_15 : block 16651 false 15=true := by decide +kernel
private theorem row_16651_false_16 : block 16651 false 16=true := by decide +kernel
private theorem row_16651_false_17 : block 16651 false 17=true := by decide +kernel
private theorem row_16651_false_18 : block 16651 false 18=true := by decide +kernel
private theorem row_16651_false_19 : block 16651 false 19=true := by decide +kernel
private theorem row_16651_false_20 : block 16651 false 20=true := by decide +kernel
private theorem row_16651_false_21 : block 16651 false 21=true := by decide +kernel
private theorem row_16651_false_22 : block 16651 false 22=true := by decide +kernel
private theorem row_16651_false_23 : block 16651 false 23=true := by decide +kernel
private theorem row_16651_false_24 : block 16651 false 24=true := by decide +kernel
private theorem row_16651_false_25 : block 16651 false 25=true := by decide +kernel
private theorem row_16651_false_26 : block 16651 false 26=true := by decide +kernel
private theorem row_16651_false_27 : block 16651 false 27=true := by decide +kernel
private theorem row_16651_false_28 : block 16651 false 28=true := by decide +kernel
private theorem row_16651_false (j : ℕ) (lt : j<29) : block 16651 false j=true := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_16651_false_0
  · exact row_16651_false_1
  · exact row_16651_false_2
  · exact row_16651_false_3
  · exact row_16651_false_4
  · exact row_16651_false_5
  · exact row_16651_false_6
  · exact row_16651_false_7
  · exact row_16651_false_8
  · exact row_16651_false_9
  · exact row_16651_false_10
  · exact row_16651_false_11
  · exact row_16651_false_12
  · exact row_16651_false_13
  · exact row_16651_false_14
  · exact row_16651_false_15
  · exact row_16651_false_16
  · exact row_16651_false_17
  · exact row_16651_false_18
  · exact row_16651_false_19
  · exact row_16651_false_20
  · exact row_16651_false_21
  · exact row_16651_false_22
  · exact row_16651_false_23
  · exact row_16651_false_24
  · exact row_16651_false_25
  · exact row_16651_false_26
  · exact row_16651_false_27
  · exact row_16651_false_28
private theorem row_17029_false_0 : block 17029 false 0=true := by decide +kernel
private theorem row_17029_false_1 : block 17029 false 1=true := by decide +kernel
private theorem row_17029_false_2 : block 17029 false 2=true := by decide +kernel
private theorem row_17029_false_3 : block 17029 false 3=true := by decide +kernel
private theorem row_17029_false_4 : block 17029 false 4=true := by decide +kernel
private theorem row_17029_false_5 : block 17029 false 5=true := by decide +kernel
private theorem row_17029_false_6 : block 17029 false 6=true := by decide +kernel
private theorem row_17029_false_7 : block 17029 false 7=true := by decide +kernel
private theorem row_17029_false_8 : block 17029 false 8=true := by decide +kernel
private theorem row_17029_false_9 : block 17029 false 9=true := by decide +kernel
private theorem row_17029_false_10 : block 17029 false 10=true := by decide +kernel
private theorem row_17029_false_11 : block 17029 false 11=true := by decide +kernel
private theorem row_17029_false_12 : block 17029 false 12=true := by decide +kernel
private theorem row_17029_false_13 : block 17029 false 13=true := by decide +kernel
private theorem row_17029_false_14 : block 17029 false 14=true := by decide +kernel
private theorem row_17029_false_15 : block 17029 false 15=true := by decide +kernel
private theorem row_17029_false_16 : block 17029 false 16=true := by decide +kernel
private theorem row_17029_false_17 : block 17029 false 17=true := by decide +kernel
private theorem row_17029_false_18 : block 17029 false 18=true := by decide +kernel
private theorem row_17029_false_19 : block 17029 false 19=true := by decide +kernel
private theorem row_17029_false_20 : block 17029 false 20=true := by decide +kernel
private theorem row_17029_false_21 : block 17029 false 21=true := by decide +kernel
private theorem row_17029_false_22 : block 17029 false 22=true := by decide +kernel
private theorem row_17029_false_23 : block 17029 false 23=true := by decide +kernel
private theorem row_17029_false_24 : block 17029 false 24=true := by decide +kernel
private theorem row_17029_false_25 : block 17029 false 25=true := by decide +kernel
private theorem row_17029_false_26 : block 17029 false 26=true := by decide +kernel
private theorem row_17029_false_27 : block 17029 false 27=true := by decide +kernel
private theorem row_17029_false_28 : block 17029 false 28=true := by decide +kernel
private theorem row_17029_false_29 : block 17029 false 29=true := by decide +kernel
private theorem row_17029_false_30 : block 17029 false 30=true := by decide +kernel
private theorem row_17029_false_31 : block 17029 false 31=true := by decide +kernel
private theorem row_17029_false_32 : block 17029 false 32=true := by decide +kernel
private theorem row_17029_false_33 : block 17029 false 33=true := by decide +kernel
private theorem row_17029_false_34 : block 17029 false 34=true := by decide +kernel
private theorem row_17029_false_35 : block 17029 false 35=true := by decide +kernel
private theorem row_17029_false_36 : block 17029 false 36=true := by decide +kernel
private theorem row_17029_false_37 : block 17029 false 37=true := by decide +kernel
private theorem row_17029_false_38 : block 17029 false 38=true := by decide +kernel
private theorem row_17029_false_39 : block 17029 false 39=true := by decide +kernel
private theorem row_17029_false_40 : block 17029 false 40=true := by decide +kernel
private theorem row_17029_false_41 : block 17029 false 41=true := by decide +kernel
private theorem row_17029_false_42 : block 17029 false 42=true := by decide +kernel
private theorem row_17029_false_43 : block 17029 false 43=true := by decide +kernel
private theorem row_17029_false_44 : block 17029 false 44=true := by decide +kernel
private theorem row_17029_false (j : ℕ) (lt : j<45) : block 17029 false j=true := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29 ∨ j=30 ∨ j=31 ∨ j=32 ∨ j=33 ∨ j=34 ∨ j=35 ∨ j=36 ∨ j=37 ∨ j=38 ∨ j=39 ∨ j=40 ∨ j=41 ∨ j=42 ∨ j=43 ∨ j=44 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_17029_false_0
  · exact row_17029_false_1
  · exact row_17029_false_2
  · exact row_17029_false_3
  · exact row_17029_false_4
  · exact row_17029_false_5
  · exact row_17029_false_6
  · exact row_17029_false_7
  · exact row_17029_false_8
  · exact row_17029_false_9
  · exact row_17029_false_10
  · exact row_17029_false_11
  · exact row_17029_false_12
  · exact row_17029_false_13
  · exact row_17029_false_14
  · exact row_17029_false_15
  · exact row_17029_false_16
  · exact row_17029_false_17
  · exact row_17029_false_18
  · exact row_17029_false_19
  · exact row_17029_false_20
  · exact row_17029_false_21
  · exact row_17029_false_22
  · exact row_17029_false_23
  · exact row_17029_false_24
  · exact row_17029_false_25
  · exact row_17029_false_26
  · exact row_17029_false_27
  · exact row_17029_false_28
  · exact row_17029_false_29
  · exact row_17029_false_30
  · exact row_17029_false_31
  · exact row_17029_false_32
  · exact row_17029_false_33
  · exact row_17029_false_34
  · exact row_17029_false_35
  · exact row_17029_false_36
  · exact row_17029_false_37
  · exact row_17029_false_38
  · exact row_17029_false_39
  · exact row_17029_false_40
  · exact row_17029_false_41
  · exact row_17029_false_42
  · exact row_17029_false_43
  · exact row_17029_false_44
private theorem row_17839_false_0 : block 17839 false 0=true := by decide +kernel
private theorem row_17839_false_1 : block 17839 false 1=true := by decide +kernel
private theorem row_17839_false_2 : block 17839 false 2=true := by decide +kernel
private theorem row_17839_false_3 : block 17839 false 3=true := by decide +kernel
private theorem row_17839_false_4 : block 17839 false 4=true := by decide +kernel
private theorem row_17839_false_5 : block 17839 false 5=true := by decide +kernel
private theorem row_17839_false_6 : block 17839 false 6=true := by decide +kernel
private theorem row_17839_false_7 : block 17839 false 7=true := by decide +kernel
private theorem row_17839_false_8 : block 17839 false 8=true := by decide +kernel
private theorem row_17839_false_9 : block 17839 false 9=true := by decide +kernel
private theorem row_17839_false_10 : block 17839 false 10=true := by decide +kernel
private theorem row_17839_false_11 : block 17839 false 11=true := by decide +kernel
private theorem row_17839_false_12 : block 17839 false 12=true := by decide +kernel
private theorem row_17839_false_13 : block 17839 false 13=true := by decide +kernel
private theorem row_17839_false_14 : block 17839 false 14=true := by decide +kernel
private theorem row_17839_false_15 : block 17839 false 15=true := by decide +kernel
private theorem row_17839_false_16 : block 17839 false 16=true := by decide +kernel
private theorem row_17839_false_17 : block 17839 false 17=true := by decide +kernel
private theorem row_17839_false_18 : block 17839 false 18=true := by decide +kernel
private theorem row_17839_false_19 : block 17839 false 19=true := by decide +kernel
private theorem row_17839_false_20 : block 17839 false 20=true := by decide +kernel
private theorem row_17839_false_21 : block 17839 false 21=true := by decide +kernel
private theorem row_17839_false_22 : block 17839 false 22=true := by decide +kernel
private theorem row_17839_false_23 : block 17839 false 23=true := by decide +kernel
private theorem row_17839_false_24 : block 17839 false 24=true := by decide +kernel
private theorem row_17839_false_25 : block 17839 false 25=true := by decide +kernel
private theorem row_17839_false_26 : block 17839 false 26=true := by decide +kernel
private theorem row_17839_false_27 : block 17839 false 27=true := by decide +kernel
private theorem row_17839_false_28 : block 17839 false 28=true := by decide +kernel
private theorem row_17839_false_29 : block 17839 false 29=true := by decide +kernel
private theorem row_17839_false_30 : block 17839 false 30=true := by decide +kernel
private theorem row_17839_false_31 : block 17839 false 31=true := by decide +kernel
private theorem row_17839_false_32 : block 17839 false 32=true := by decide +kernel
private theorem row_17839_false_33 : block 17839 false 33=true := by decide +kernel
private theorem row_17839_false_34 : block 17839 false 34=true := by decide +kernel
private theorem row_17839_false_35 : block 17839 false 35=true := by decide +kernel
private theorem row_17839_false_36 : block 17839 false 36=true := by decide +kernel
private theorem row_17839_false_37 : block 17839 false 37=true := by decide +kernel
private theorem row_17839_false_38 : block 17839 false 38=true := by decide +kernel
private theorem row_17839_false_39 : block 17839 false 39=true := by decide +kernel
private theorem row_17839_false_40 : block 17839 false 40=true := by decide +kernel
private theorem row_17839_false_41 : block 17839 false 41=true := by decide +kernel
private theorem row_17839_false_42 : block 17839 false 42=true := by decide +kernel
private theorem row_17839_false_43 : block 17839 false 43=true := by decide +kernel
private theorem row_17839_false_44 : block 17839 false 44=true := by decide +kernel
private theorem row_17839_false (j : ℕ) (lt : j<45) : block 17839 false j=true := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29 ∨ j=30 ∨ j=31 ∨ j=32 ∨ j=33 ∨ j=34 ∨ j=35 ∨ j=36 ∨ j=37 ∨ j=38 ∨ j=39 ∨ j=40 ∨ j=41 ∨ j=42 ∨ j=43 ∨ j=44 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_17839_false_0
  · exact row_17839_false_1
  · exact row_17839_false_2
  · exact row_17839_false_3
  · exact row_17839_false_4
  · exact row_17839_false_5
  · exact row_17839_false_6
  · exact row_17839_false_7
  · exact row_17839_false_8
  · exact row_17839_false_9
  · exact row_17839_false_10
  · exact row_17839_false_11
  · exact row_17839_false_12
  · exact row_17839_false_13
  · exact row_17839_false_14
  · exact row_17839_false_15
  · exact row_17839_false_16
  · exact row_17839_false_17
  · exact row_17839_false_18
  · exact row_17839_false_19
  · exact row_17839_false_20
  · exact row_17839_false_21
  · exact row_17839_false_22
  · exact row_17839_false_23
  · exact row_17839_false_24
  · exact row_17839_false_25
  · exact row_17839_false_26
  · exact row_17839_false_27
  · exact row_17839_false_28
  · exact row_17839_false_29
  · exact row_17839_false_30
  · exact row_17839_false_31
  · exact row_17839_false_32
  · exact row_17839_false_33
  · exact row_17839_false_34
  · exact row_17839_false_35
  · exact row_17839_false_36
  · exact row_17839_false_37
  · exact row_17839_false_38
  · exact row_17839_false_39
  · exact row_17839_false_40
  · exact row_17839_false_41
  · exact row_17839_false_42
  · exact row_17839_false_43
  · exact row_17839_false_44
private theorem row_18121_false_0 : block 18121 false 0=true := by decide +kernel
private theorem row_18121_false_1 : block 18121 false 1=true := by decide +kernel
private theorem row_18121_false_2 : block 18121 false 2=true := by decide +kernel
private theorem row_18121_false_3 : block 18121 false 3=true := by decide +kernel
private theorem row_18121_false_4 : block 18121 false 4=true := by decide +kernel
private theorem row_18121_false_5 : block 18121 false 5=true := by decide +kernel
private theorem row_18121_false_6 : block 18121 false 6=true := by decide +kernel
private theorem row_18121_false_7 : block 18121 false 7=true := by decide +kernel
private theorem row_18121_false_8 : block 18121 false 8=true := by decide +kernel
private theorem row_18121_false_9 : block 18121 false 9=true := by decide +kernel
private theorem row_18121_false_10 : block 18121 false 10=true := by decide +kernel
private theorem row_18121_false_11 : block 18121 false 11=true := by decide +kernel
private theorem row_18121_false_12 : block 18121 false 12=true := by decide +kernel
private theorem row_18121_false_13 : block 18121 false 13=true := by decide +kernel
private theorem row_18121_false_14 : block 18121 false 14=true := by decide +kernel
private theorem row_18121_false_15 : block 18121 false 15=true := by decide +kernel
private theorem row_18121_false_16 : block 18121 false 16=true := by decide +kernel
private theorem row_18121_false_17 : block 18121 false 17=true := by decide +kernel
private theorem row_18121_false_18 : block 18121 false 18=true := by decide +kernel
private theorem row_18121_false_19 : block 18121 false 19=true := by decide +kernel
private theorem row_18121_false (j : ℕ) (lt : j<20) : block 18121 false j=true := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_18121_false_0
  · exact row_18121_false_1
  · exact row_18121_false_2
  · exact row_18121_false_3
  · exact row_18121_false_4
  · exact row_18121_false_5
  · exact row_18121_false_6
  · exact row_18121_false_7
  · exact row_18121_false_8
  · exact row_18121_false_9
  · exact row_18121_false_10
  · exact row_18121_false_11
  · exact row_18121_false_12
  · exact row_18121_false_13
  · exact row_18121_false_14
  · exact row_18121_false_15
  · exact row_18121_false_16
  · exact row_18121_false_17
  · exact row_18121_false_18
  · exact row_18121_false_19
private theorem row_15391_true_0 : block 15391 true 0=true := by decide +kernel
private theorem row_15391_true_1 : block 15391 true 1=true := by decide +kernel
private theorem row_15391_true_2 : block 15391 true 2=true := by decide +kernel
private theorem row_15391_true_3 : block 15391 true 3=true := by decide +kernel
private theorem row_15391_true_4 : block 15391 true 4=true := by decide +kernel
private theorem row_15391_true_5 : block 15391 true 5=true := by decide +kernel
private theorem row_15391_true_6 : block 15391 true 6=true := by decide +kernel
private theorem row_15391_true_7 : block 15391 true 7=true := by decide +kernel
private theorem row_15391_true_8 : block 15391 true 8=true := by decide +kernel
private theorem row_15391_true_9 : block 15391 true 9=true := by decide +kernel
private theorem row_15391_true_10 : block 15391 true 10=true := by decide +kernel
private theorem row_15391_true_11 : block 15391 true 11=true := by decide +kernel
private theorem row_15391_true_12 : block 15391 true 12=true := by decide +kernel
private theorem row_15391_true (j : ℕ) (lt : j<13) : block 15391 true j=true := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_15391_true_0
  · exact row_15391_true_1
  · exact row_15391_true_2
  · exact row_15391_true_3
  · exact row_15391_true_4
  · exact row_15391_true_5
  · exact row_15391_true_6
  · exact row_15391_true_7
  · exact row_15391_true_8
  · exact row_15391_true_9
  · exact row_15391_true_10
  · exact row_15391_true_11
  · exact row_15391_true_12
private theorem row_15619_true_0 : block 15619 true 0=true := by decide +kernel
private theorem row_15619_true_1 : block 15619 true 1=true := by decide +kernel
private theorem row_15619_true_2 : block 15619 true 2=true := by decide +kernel
private theorem row_15619_true_3 : block 15619 true 3=true := by decide +kernel
private theorem row_15619_true_4 : block 15619 true 4=true := by decide +kernel
private theorem row_15619_true_5 : block 15619 true 5=true := by decide +kernel
private theorem row_15619_true_6 : block 15619 true 6=true := by decide +kernel
private theorem row_15619_true_7 : block 15619 true 7=true := by decide +kernel
private theorem row_15619_true_8 : block 15619 true 8=true := by decide +kernel
private theorem row_15619_true_9 : block 15619 true 9=true := by decide +kernel
private theorem row_15619_true_10 : block 15619 true 10=true := by decide +kernel
private theorem row_15619_true (j : ℕ) (lt : j<11) : block 15619 true j=true := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_15619_true_0
  · exact row_15619_true_1
  · exact row_15619_true_2
  · exact row_15619_true_3
  · exact row_15619_true_4
  · exact row_15619_true_5
  · exact row_15619_true_6
  · exact row_15619_true_7
  · exact row_15619_true_8
  · exact row_15619_true_9
  · exact row_15619_true_10
private theorem row_16651_true_0 : block 16651 true 0=true := by decide +kernel
private theorem row_16651_true_1 : block 16651 true 1=true := by decide +kernel
private theorem row_16651_true_2 : block 16651 true 2=true := by decide +kernel
private theorem row_16651_true_3 : block 16651 true 3=true := by decide +kernel
private theorem row_16651_true_4 : block 16651 true 4=true := by decide +kernel
private theorem row_16651_true_5 : block 16651 true 5=true := by decide +kernel
private theorem row_16651_true_6 : block 16651 true 6=true := by decide +kernel
private theorem row_16651_true_7 : block 16651 true 7=true := by decide +kernel
private theorem row_16651_true_8 : block 16651 true 8=true := by decide +kernel
private theorem row_16651_true_9 : block 16651 true 9=true := by decide +kernel
private theorem row_16651_true_10 : block 16651 true 10=true := by decide +kernel
private theorem row_16651_true_11 : block 16651 true 11=true := by decide +kernel
private theorem row_16651_true_12 : block 16651 true 12=true := by decide +kernel
private theorem row_16651_true_13 : block 16651 true 13=true := by decide +kernel
private theorem row_16651_true_14 : block 16651 true 14=true := by decide +kernel
private theorem row_16651_true_15 : block 16651 true 15=true := by decide +kernel
private theorem row_16651_true_16 : block 16651 true 16=true := by decide +kernel
private theorem row_16651_true_17 : block 16651 true 17=true := by decide +kernel
private theorem row_16651_true_18 : block 16651 true 18=true := by decide +kernel
private theorem row_16651_true_19 : block 16651 true 19=true := by decide +kernel
private theorem row_16651_true_20 : block 16651 true 20=true := by decide +kernel
private theorem row_16651_true_21 : block 16651 true 21=true := by decide +kernel
private theorem row_16651_true_22 : block 16651 true 22=true := by decide +kernel
private theorem row_16651_true_23 : block 16651 true 23=true := by decide +kernel
private theorem row_16651_true (j : ℕ) (lt : j<24) : block 16651 true j=true := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_16651_true_0
  · exact row_16651_true_1
  · exact row_16651_true_2
  · exact row_16651_true_3
  · exact row_16651_true_4
  · exact row_16651_true_5
  · exact row_16651_true_6
  · exact row_16651_true_7
  · exact row_16651_true_8
  · exact row_16651_true_9
  · exact row_16651_true_10
  · exact row_16651_true_11
  · exact row_16651_true_12
  · exact row_16651_true_13
  · exact row_16651_true_14
  · exact row_16651_true_15
  · exact row_16651_true_16
  · exact row_16651_true_17
  · exact row_16651_true_18
  · exact row_16651_true_19
  · exact row_16651_true_20
  · exact row_16651_true_21
  · exact row_16651_true_22
  · exact row_16651_true_23
private theorem row_17029_true_0 : block 17029 true 0=true := by decide +kernel
private theorem row_17029_true_1 : block 17029 true 1=true := by decide +kernel
private theorem row_17029_true_2 : block 17029 true 2=true := by decide +kernel
private theorem row_17029_true_3 : block 17029 true 3=true := by decide +kernel
private theorem row_17029_true_4 : block 17029 true 4=true := by decide +kernel
private theorem row_17029_true_5 : block 17029 true 5=true := by decide +kernel
private theorem row_17029_true_6 : block 17029 true 6=true := by decide +kernel
private theorem row_17029_true_7 : block 17029 true 7=true := by decide +kernel
private theorem row_17029_true_8 : block 17029 true 8=true := by decide +kernel
private theorem row_17029_true_9 : block 17029 true 9=true := by decide +kernel
private theorem row_17029_true_10 : block 17029 true 10=true := by decide +kernel
private theorem row_17029_true_11 : block 17029 true 11=true := by decide +kernel
private theorem row_17029_true_12 : block 17029 true 12=true := by decide +kernel
private theorem row_17029_true_13 : block 17029 true 13=true := by decide +kernel
private theorem row_17029_true_14 : block 17029 true 14=true := by decide +kernel
private theorem row_17029_true_15 : block 17029 true 15=true := by decide +kernel
private theorem row_17029_true_16 : block 17029 true 16=true := by decide +kernel
private theorem row_17029_true_17 : block 17029 true 17=true := by decide +kernel
private theorem row_17029_true_18 : block 17029 true 18=true := by decide +kernel
private theorem row_17029_true_19 : block 17029 true 19=true := by decide +kernel
private theorem row_17029_true_20 : block 17029 true 20=true := by decide +kernel
private theorem row_17029_true_21 : block 17029 true 21=true := by decide +kernel
private theorem row_17029_true (j : ℕ) (lt : j<22) : block 17029 true j=true := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_17029_true_0
  · exact row_17029_true_1
  · exact row_17029_true_2
  · exact row_17029_true_3
  · exact row_17029_true_4
  · exact row_17029_true_5
  · exact row_17029_true_6
  · exact row_17029_true_7
  · exact row_17029_true_8
  · exact row_17029_true_9
  · exact row_17029_true_10
  · exact row_17029_true_11
  · exact row_17029_true_12
  · exact row_17029_true_13
  · exact row_17029_true_14
  · exact row_17029_true_15
  · exact row_17029_true_16
  · exact row_17029_true_17
  · exact row_17029_true_18
  · exact row_17029_true_19
  · exact row_17029_true_20
  · exact row_17029_true_21
private theorem row_17839_true_0 : block 17839 true 0=true := by decide +kernel
private theorem row_17839_true_1 : block 17839 true 1=true := by decide +kernel
private theorem row_17839_true_2 : block 17839 true 2=true := by decide +kernel
private theorem row_17839_true_3 : block 17839 true 3=true := by decide +kernel
private theorem row_17839_true_4 : block 17839 true 4=true := by decide +kernel
private theorem row_17839_true_5 : block 17839 true 5=true := by decide +kernel
private theorem row_17839_true_6 : block 17839 true 6=true := by decide +kernel
private theorem row_17839_true_7 : block 17839 true 7=true := by decide +kernel
private theorem row_17839_true_8 : block 17839 true 8=true := by decide +kernel
private theorem row_17839_true_9 : block 17839 true 9=true := by decide +kernel
private theorem row_17839_true_10 : block 17839 true 10=true := by decide +kernel
private theorem row_17839_true_11 : block 17839 true 11=true := by decide +kernel
private theorem row_17839_true_12 : block 17839 true 12=true := by decide +kernel
private theorem row_17839_true_13 : block 17839 true 13=true := by decide +kernel
private theorem row_17839_true_14 : block 17839 true 14=true := by decide +kernel
private theorem row_17839_true_15 : block 17839 true 15=true := by decide +kernel
private theorem row_17839_true_16 : block 17839 true 16=true := by decide +kernel
private theorem row_17839_true_17 : block 17839 true 17=true := by decide +kernel
private theorem row_17839_true (j : ℕ) (lt : j<18) : block 17839 true j=true := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_17839_true_0
  · exact row_17839_true_1
  · exact row_17839_true_2
  · exact row_17839_true_3
  · exact row_17839_true_4
  · exact row_17839_true_5
  · exact row_17839_true_6
  · exact row_17839_true_7
  · exact row_17839_true_8
  · exact row_17839_true_9
  · exact row_17839_true_10
  · exact row_17839_true_11
  · exact row_17839_true_12
  · exact row_17839_true_13
  · exact row_17839_true_14
  · exact row_17839_true_15
  · exact row_17839_true_16
  · exact row_17839_true_17
private theorem row_18121_true_0 : block 18121 true 0=true := by decide +kernel
private theorem row_18121_true_1 : block 18121 true 1=true := by decide +kernel
private theorem row_18121_true_2 : block 18121 true 2=true := by decide +kernel
private theorem row_18121_true_3 : block 18121 true 3=true := by decide +kernel
private theorem row_18121_true_4 : block 18121 true 4=true := by decide +kernel
private theorem row_18121_true_5 : block 18121 true 5=true := by decide +kernel
private theorem row_18121_true_6 : block 18121 true 6=true := by decide +kernel
private theorem row_18121_true_7 : block 18121 true 7=true := by decide +kernel
private theorem row_18121_true_8 : block 18121 true 8=true := by decide +kernel
private theorem row_18121_true_9 : block 18121 true 9=true := by decide +kernel
private theorem row_18121_true_10 : block 18121 true 10=true := by decide +kernel
private theorem row_18121_true_11 : block 18121 true 11=true := by decide +kernel
private theorem row_18121_true_12 : block 18121 true 12=true := by decide +kernel
private theorem row_18121_true_13 : block 18121 true 13=true := by decide +kernel
private theorem row_18121_true_14 : block 18121 true 14=true := by decide +kernel
private theorem row_18121_true_15 : block 18121 true 15=true := by decide +kernel
private theorem row_18121_true_16 : block 18121 true 16=true := by decide +kernel
private theorem row_18121_true_17 : block 18121 true 17=true := by decide +kernel
private theorem row_18121_true_18 : block 18121 true 18=true := by decide +kernel
private theorem row_18121_true_19 : block 18121 true 19=true := by decide +kernel
private theorem row_18121_true (j : ℕ) (lt : j<20) : block 18121 true j=true := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_18121_true_0
  · exact row_18121_true_1
  · exact row_18121_true_2
  · exact row_18121_true_3
  · exact row_18121_true_4
  · exact row_18121_true_5
  · exact row_18121_true_6
  · exact row_18121_true_7
  · exact row_18121_true_8
  · exact row_18121_true_9
  · exact row_18121_true_10
  · exact row_18121_true_11
  · exact row_18121_true_12
  · exact row_18121_true_13
  · exact row_18121_true_14
  · exact row_18121_true_15
  · exact row_18121_true_16
  · exact row_18121_true_17
  · exact row_18121_true_18
  · exact row_18121_true_19

theorem bound {w j b c h : ℕ} (seed : Bool) (inactive : seed=false → h=0)
    (ws : w∈({15391,15619,16651,17029,17839,18121}:Finset ℕ)) (bp : 0<b)
    (low : w^j<(3967^c*167772161^h)*2^b)
    (high : (3967^c*167772161^h)*2^b<2*w^j)
    (valid : ∃ A∈boxes, allowed (w^j) ((3967^c*167772161^h)*2^b) b c A=true) :
    threshold w seed ≤ j := by
  by_contra! small
  have ws' := ws
  simp only [Finset.mem_insert,Finset.mem_singleton] at ws'
  have okblock : block w seed j=true := by
    cases seed <;> rcases ws' with rfl|rfl|rfl|rfl|rfl|rfl
    · exact row_15391_false j (by simpa [threshold] using small)
    · exact row_15619_false j (by simpa [threshold] using small)
    · exact row_16651_false j (by simpa [threshold] using small)
    · exact row_17029_false j (by simpa [threshold] using small)
    · exact row_17839_false j (by simpa [threshold] using small)
    · exact row_18121_false j (by simpa [threshold] using small)
    · exact row_15391_true j (by simpa [threshold] using small)
    · exact row_15619_true j (by simpa [threshold] using small)
    · exact row_16651_true j (by simpa [threshold] using small)
    · exact row_17029_true j (by simpa [threshold] using small)
    · exact row_17839_true j (by simpa [threshold] using small)
    · exact row_18121_true j (by simpa [threshold] using small)

  have jl : j≤44 := by
    cases seed <;> rcases ws' with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [threshold] at small <;> omega
  have wl : 0<w ∧ w≤18121 := by rcases ws' with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have xmax := (Nat.pow_le_pow_left wl.2 j).trans (Nat.pow_le_pow_right (by decide : 0<18121) jl)
  have power : 0<3967^c*167772161^h := by positivity
  have smallp : 3967^c*167772161^h < w^j := by
    have t := Nat.mul_le_mul_left (3967^c*167772161^h) (Nat.pow_le_pow_right (by decide : 0<2) bp)
    clear * - high t
    omega
  have cl : c<55 := by
    by_contra! hc
    have l := Nat.pow_le_pow_right (by decide : 0<3967) hc
    have u := Nat.le_mul_of_pos_right (3967^c) (by positivity : 0<167772161^h)
    have t : 18121^44≤3967^55 := by decide +kernel
    clear * - l u smallp xmax t
    omega
  have hl : h<(if seed then 25 else 1) := by
    cases seed
    · simp [inactive rfl]
    · change h<25
      by_contra! hh
      have l := Nat.pow_le_pow_right (by decide : 0<167772161) hh
      have u := Nat.le_mul_of_pos_left (167772161^h) (by positivity : 0<3967^c)
      have t : 18121^44≤167772161^25 := by decide +kernel
      clear * - l u smallp xmax t
      omega
  have ix := index_eq bp power low high
  have xne := pow_ne_zero j wl.1.ne'
  have first := (List.all_eq_true.mp okblock) c (List.mem_range.mpr cl)
  have ok := (List.all_eq_true.mp first) h (List.mem_range.mpr hl)
  change good (w^j) (3967^c*167772161^h) c=true at ok
  simp only [good,if_neg (not_or.mpr ⟨xne,not_le_of_gt smallp⟩),←ix,Bool.not_eq_true'] at ok
  obtain ⟨A,hm,va⟩ := valid
  have yes := List.any_eq_true.mpr ⟨A,hm,va⟩
  rw [ok] at yes
  contradiction

end WCutNumerics
#print axioms WCutNumerics.bound
