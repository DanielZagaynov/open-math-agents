import FormalConjectures.ErdosProblems.«393»

/-! A modular image condition ruling out all factorizations of bounded span. -/

open Finset
open scoped BigOperators

namespace FactorialPattern

private theorem minimizer {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ Erdos393.f n ∧ ∃ a : ℕ, ∃ S ⊆ Icc a (a + Erdos393.f n),
      a ∈ S ∧ a + Erdos393.f n ∈ S ∧ ∏ i ∈ S, i = n.factorial := by
  apply Nat.sInf_mem (s := {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ S ⊆ Icc a (a+m),
    a ∈ S ∧ a+m ∈ S ∧ ∏ i ∈ S, i = n.factorial})
  refine ⟨n - 1, by omega, 1, Ico 1 (n+1), ?_, ?_, ?_, prod_Ico_id_eq_factorial n⟩
  · intro i hi
    obtain ⟨_, _⟩ := mem_Ico.mp hi
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · exact mem_Ico.mpr ⟨by omega, by omega⟩
  · exact mem_Ico.mpr ⟨by omega, by omega⟩

theorem possible_pattern {n w : ℕ} (hn : 2 ≤ n) (hw : Erdos393.f n ≤ w) :
    ∃ D : Finset ℕ, D.Nonempty ∧ D ⊆ Icc 1 w ∧
      ∃ a : ℕ, n.factorial = a * ∏ d ∈ D, (a + d) := by
  obtain ⟨hm, a, S, hS, ha, hb, hprod⟩ := minimizer hn
  let D := (S.erase a).image (fun i => i - a)
  have hge (i : ℕ) (hi : i ∈ S.erase a) : a < i := by
    obtain ⟨hne, hi'⟩ := mem_erase.mp hi
    have := (mem_Icc.mp (hS hi')).1
    omega
  refine ⟨D, ⟨(a + Erdos393.f n) - a, mem_image.mpr ⟨_, mem_erase.mpr ⟨by omega, hb⟩, rfl⟩⟩, ?_, a, ?_⟩
  · intro d hd
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
    have := hge i hi
    have := (mem_Icc.mp (hS (mem_erase.mp hi).2)).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [← hprod, ← Finset.mul_prod_erase S (fun x => x) ha]
    congr 1
    dsimp [D]
    rw [Finset.prod_image]
    · apply prod_congr rfl
      intro i hi
      have := hge i hi
      omega
    · intro i hi j hj heq
      have := hge i hi
      have := hge j hj
      change i-a = j-a at heq
      omega

theorem modular_exclusion {n w : ℕ} (hn : 2 ≤ n)
    (impossible : ∀ D : Finset ℕ, D.Nonempty → D ⊆ Icc 1 w →
      ∃ (p : ℕ) (_ : NeZero p), ∀ r : ZMod p,
        (n.factorial : ZMod p) ≠ r * ∏ d ∈ D, (r + (d : ZMod p))) :
    w < Erdos393.f n := by
  by_contra! h
  obtain ⟨D, hD, hDw, a, heq⟩ := possible_pattern hn h
  obtain ⟨p, hp, hcut⟩ := impossible D hD hDw
  apply hcut (a : ZMod p)
  simp [heq]

#print axioms modular_exclusion

end FactorialPattern

namespace FactorialWindow

private def refineRoot (N k : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | fuel+1, r =>
    let s := ((k-1)*r + N / r^(k-1)) / k
    if s < r then refineRoot N k fuel s else r

private def trialRoot (N k : ℕ) : ℕ :=
  refineRoot N k (N.log2.log2+12) (2 ^ (N.log2 / k + 1))

private def verified (N k : ℕ) : Bool :=
  let r := trialRoot N k
  decide (r^k ≤ N ∧ N < (r+1)^k) &&
    (List.range 7).all fun d => N % (r-d) != 0

private theorem window {n : ℕ} (hn : 2 ≤ n)
    (hchecks : ∀ k ∈ Icc 2 7, verified n.factorial k = true) :
    6 < Erdos393.f n := by
  by_contra! hw
  have hex : ∃ m : ℕ, 1 ≤ m ∧ ∃ a : ℕ, ∃ S ⊆ Icc a (a+m),
      a ∈ S ∧ a+m ∈ S ∧ ∏ i ∈ S, i = n.factorial := by
    refine ⟨n-1, by omega, 1, Ico 1 (n+1), ?_, ?_, ?_, prod_Ico_id_eq_factorial n⟩
    · intro i hi
      obtain ⟨_, _⟩ := mem_Ico.mp hi
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · exact mem_Ico.mpr ⟨by omega, by omega⟩
    · exact mem_Ico.mpr ⟨by omega, by omega⟩
  obtain ⟨hm, a, S, hS, ha, hb, hprod⟩ := Nat.sInf_mem
    (s := {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ S ⊆ Icc a (a+m),
      a ∈ S ∧ a+m ∈ S ∧ ∏ i ∈ S, i = n.factorial}) hex
  change 1 ≤ Erdos393.f n at hm
  change S ⊆ Icc a (a+Erdos393.f n) at hS
  change a+Erdos393.f n ∈ S at hb
  have h2 : 2 ≤ S.card := by
    apply Finset.one_lt_card.mpr
    exact ⟨a, ha, a+Erdos393.f n, hb, by omega⟩
  have h7 : S.card ≤ 7 := by
    have h := card_le_card hS
    rw [Nat.card_Icc] at h
    omega
  let r := trialRoot n.factorial S.card
  have hv := hchecks S.card (mem_Icc.mpr ⟨h2,h7⟩)
  change (decide (r^S.card ≤ n.factorial ∧ n.factorial < (r+1)^S.card) &&
    (List.range 7).all fun d => n.factorial % (r-d) != 0) = true at hv
  obtain ⟨hr, hmod⟩ := Bool.and_eq_true_iff.mp hv
  obtain ⟨hl, hu⟩ := of_decide_eq_true hr
  have hlow : a^S.card ≤ n.factorial := by
    rw [← hprod, ← Finset.prod_const]
    exact Finset.prod_le_prod' (fun i hi => (mem_Icc.mp (hS hi)).1)
  have hhigh : n.factorial ≤ (a+6)^S.card := by
    rw [← hprod, ← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro i hi
    have := (mem_Icc.mp (hS hi)).2
    omega
  have har : a ≤ r := by
    by_contra! no
    exact (not_le.mpr hu) ((Nat.pow_le_pow_left (by omega : r+1 ≤ a) _).trans hlow)
  have hra : r ≤ a+6 := by
    by_contra! no
    exact (not_lt.mpr (hl.trans hhigh)) (Nat.pow_lt_pow_left no (by omega))
  have c := List.all_eq_true.mp hmod (r-a) (List.mem_range.mpr (by omega))
  have he : r-(r-a)=a := by omega
  rw [he] at c
  have hd : a ∣ n.factorial := hprod ▸ Finset.dvd_prod_of_mem (fun i => i) ha
  simp [Nat.mod_eq_zero_of_dvd hd] at c

private def rows : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | count+1, n, N => ([2,3,4,5,6,7] : List ℕ).all (verified N) &&
      rows count (n+1) ((n+1)*N)

private theorem rows_sound {count n : ℕ} (h : rows count n n.factorial = true)
    {m k : ℕ} (hm : n ≤ m) (hu : m < n+count) (hk : k ∈ Icc 2 7) :
    verified m.factorial k = true := by
  induction count generalizing n with
  | zero => omega
  | succ count ih =>
    obtain ⟨hb,hs⟩ := Bool.and_eq_true_iff.mp h
    rcases eq_or_lt_of_le hm with rfl | hh
    · apply List.all_eq_true.mp hb
      obtain ⟨_,_⟩ := mem_Icc.mp hk
      interval_cases k <;> decide
    · exact ih (n := n+1) (by simpa [Nat.factorial_succ] using hs) (by omega) (by omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem kernel_rows_33 : rows 48 33 (Nat.factorial 33) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem kernel_rows_81 : rows 48 81 (Nat.factorial 81) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem kernel_rows_129 : rows 48 129 (Nat.factorial 129) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem kernel_rows_177 : rows 48 177 (Nat.factorial 177) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem kernel_rows_225 : rows 48 225 (Nat.factorial 225) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem kernel_rows_273 : rows 48 273 (Nat.factorial 273) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem kernel_rows_321 : rows 48 321 (Nat.factorial 321) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem kernel_rows_369 : rows 48 369 (Nat.factorial 369) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem kernel_rows_417 : rows 48 417 (Nat.factorial 417) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem kernel_rows_465 : rows 48 465 (Nat.factorial 465) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem kernel_rows_513 : rows 48 513 (Nat.factorial 513) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem kernel_rows_561 : rows 48 561 (Nat.factorial 561) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem kernel_rows_609 : rows 48 609 (Nat.factorial 609) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem kernel_rows_657 : rows 48 657 (Nat.factorial 657) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem kernel_rows_705 : rows 48 705 (Nat.factorial 705) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem kernel_rows_753 : rows 48 753 (Nat.factorial 753) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem kernel_rows_801 : rows 48 801 (Nat.factorial 801) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem kernel_rows_849 : rows 48 849 (Nat.factorial 849) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem kernel_rows_897 : rows 48 897 (Nat.factorial 897) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem kernel_rows_945 : rows 48 945 (Nat.factorial 945) = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem kernel_rows_993 : rows 8 993 (Nat.factorial 993) = true := by
  decide +kernel

theorem width_six_33_1000 {n : ℕ} (hlo : 33 ≤ n) (hhi : n ≤ 1000) :
    6 < Erdos393.f n := by
  apply window (by omega)
  intro k hk

  by_cases h80 : n ≤ 80
  · exact rows_sound kernel_rows_33 (by omega) (by omega) hk

  by_cases h128 : n ≤ 128
  · exact rows_sound kernel_rows_81 (by omega) (by omega) hk

  by_cases h176 : n ≤ 176
  · exact rows_sound kernel_rows_129 (by omega) (by omega) hk

  by_cases h224 : n ≤ 224
  · exact rows_sound kernel_rows_177 (by omega) (by omega) hk

  by_cases h272 : n ≤ 272
  · exact rows_sound kernel_rows_225 (by omega) (by omega) hk

  by_cases h320 : n ≤ 320
  · exact rows_sound kernel_rows_273 (by omega) (by omega) hk

  by_cases h368 : n ≤ 368
  · exact rows_sound kernel_rows_321 (by omega) (by omega) hk

  by_cases h416 : n ≤ 416
  · exact rows_sound kernel_rows_369 (by omega) (by omega) hk

  by_cases h464 : n ≤ 464
  · exact rows_sound kernel_rows_417 (by omega) (by omega) hk

  by_cases h512 : n ≤ 512
  · exact rows_sound kernel_rows_465 (by omega) (by omega) hk

  by_cases h560 : n ≤ 560
  · exact rows_sound kernel_rows_513 (by omega) (by omega) hk

  by_cases h608 : n ≤ 608
  · exact rows_sound kernel_rows_561 (by omega) (by omega) hk

  by_cases h656 : n ≤ 656
  · exact rows_sound kernel_rows_609 (by omega) (by omega) hk

  by_cases h704 : n ≤ 704
  · exact rows_sound kernel_rows_657 (by omega) (by omega) hk

  by_cases h752 : n ≤ 752
  · exact rows_sound kernel_rows_705 (by omega) (by omega) hk

  by_cases h800 : n ≤ 800
  · exact rows_sound kernel_rows_753 (by omega) (by omega) hk

  by_cases h848 : n ≤ 848
  · exact rows_sound kernel_rows_801 (by omega) (by omega) hk

  by_cases h896 : n ≤ 896
  · exact rows_sound kernel_rows_849 (by omega) (by omega) hk

  by_cases h944 : n ≤ 944
  · exact rows_sound kernel_rows_897 (by omega) (by omega) hk

  by_cases h992 : n ≤ 992
  · exact rows_sound kernel_rows_945 (by omega) (by omega) hk

  exact rows_sound kernel_rows_993 (by omega) (by omega) hk

#print axioms width_six_33_1000

end FactorialWindow


namespace FactorialWindow

private def atCandidate (n w : ℕ) (D : Finset ℕ) : Bool :=
  let N := n.factorial
  let k := D.card+1
  let r := trialRoot N k
  decide (r^k ≤ N ∧ N < (r+1)^k) &&
    (List.range (w+1)).all fun i =>
      let a := r-i
      N != a * ∏ d ∈ D, (a+d)

private theorem excludeSmall {n w : ℕ} (hn : 2 ≤ n)
    (checks : ∀ D ∈ (Icc 1 w).powerset, D.Nonempty → atCandidate n w D = true) :
    w < Erdos393.f n := by
  by_contra! h
  obtain ⟨D, hnon, hdw, a, he⟩ := FactorialPattern.possible_pattern hn h
  let r := trialRoot n.factorial (D.card+1)
  have hv := checks D (mem_powerset.mpr hdw) hnon
  change (decide (r^(D.card+1) ≤ n.factorial ∧ n.factorial < (r+1)^(D.card+1)) &&
    (List.range (w+1)).all fun i =>
      n.factorial != (r-i)*(∏ d ∈ D, (r-i+d))) = true at hv
  obtain ⟨hpow, hlist⟩ := Bool.and_eq_true_iff.mp hv
  obtain ⟨hl,hu⟩ := of_decide_eq_true hpow
  have hlow : a^(D.card+1) ≤ n.factorial := by
    rw [he, pow_succ', ← Finset.prod_const]
    exact Nat.mul_le_mul_left a (Finset.prod_le_prod' (fun _ _ => Nat.le_add_right _ _))
  have hhigh : n.factorial ≤ (a+w)^(D.card+1) := by
    rw [he, pow_succ', ← Finset.prod_const]
    apply Nat.mul_le_mul (Nat.le_add_right _ _)
    apply Finset.prod_le_prod'
    exact fun _ hd => Nat.add_le_add_left (mem_Icc.mp (hdw hd)).2 _
  have har : a ≤ r := by
    by_contra! no
    exact (not_le.mpr hu) ((Nat.pow_le_pow_left (by omega : r+1 ≤ a) _).trans hlow)
  have hra : r ≤ a+w := by
    by_contra! no
    exact (not_lt.mpr (hl.trans hhigh)) (Nat.pow_lt_pow_left no (by omega))
  have hx := List.all_eq_true.mp hlist (r-a) (List.mem_range.mpr (by omega))
  have hr : r-(r-a)=a := by omega
  simp [hr, he] at hx

private def exceptions : Finset ℕ := {2,3,4,5,6,7,8,9,11}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem exact_low : ∀ n ∈ Icc 2 32, n ∉ exceptions →
    ∀ D ∈ (Icc 1 6).powerset, D.Nonempty → atCandidate n 6 D = true := by decide +kernel

private theorem low_exclusion {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 32) (he : n ∉ exceptions) :
    6 < Erdos393.f n := excludeSmall hn (exact_low n (mem_Icc.mpr ⟨hn,hu⟩) he)

end FactorialWindow

namespace FactorialWindow

private theorem upper {n m a : ℕ} (S : Finset ℕ) (hm : 1 ≤ m)
    (hS : S ⊆ Icc a (a+m)) (ha : a ∈ S) (hb : a+m ∈ S)
    (hprod : ∏ x ∈ S, x = n.factorial) : Erdos393.f n ≤ m :=
  Nat.sInf_le ⟨hm, a, S, hS, ha, hb, hprod⟩

private theorem low_attained {n : ℕ} (hn : n ∈ exceptions) : Erdos393.f n ≤ 6 := by
  simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (upper (n := 2) (m := 1) (a := 1) {1, 2} (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by decide)
  · exact (upper (n := 3) (m := 1) (a := 2) {2, 3} (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by decide)
  · exact (upper (n := 4) (m := 2) (a := 2) {2, 3, 4} (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by decide)
  · exact (upper (n := 5) (m := 2) (a := 4) {4, 5, 6} (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by decide)
  · exact (upper (n := 6) (m := 2) (a := 8) {8, 9, 10} (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by decide)
  · exact (upper (n := 7) (m := 2) (a := 70) {70, 72} (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by decide)
  · exact (upper (n := 8) (m := 4) (a := 12) {12, 14, 15, 16} (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by decide)
  · exact (upper (n := 9) (m := 6) (a := 6) {6, 7, 8, 9, 10, 12} (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by decide)
  · exact (upper (n := 11) (m := 6) (a := 30) {30, 32, 33, 35, 36} (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by decide)

/-- Complete small-width classification in the kernel-checked range. -/
theorem classification {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 1000) :
    Erdos393.f n ≤ 6 ↔ n ∈ ({2,3,4,5,6,7,8,9,11} : Finset ℕ) := by
  change Erdos393.f n ≤ 6 ↔ n ∈ exceptions
  refine ⟨fun h => ?_, low_attained⟩
  by_contra he
  by_cases hs : n ≤ 32
  · exact (not_lt.mpr h) (low_exclusion hn hs he)
  · exact (not_lt.mpr h) (width_six_33_1000 (by omega) hu)

#print axioms classification

end FactorialWindow
