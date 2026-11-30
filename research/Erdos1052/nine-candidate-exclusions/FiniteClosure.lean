import NumericalBounds

namespace UnitaryPerfectCandidateBounds

def cutoff : ℕ := 10^12

def available (nodes : List ℕ) : List ℕ :=
  let closed : List ℕ := [3,5,7,19,31,607,8191]
  (223::nodes).filter fun p => !closed.contains p

def extendParts (ns : List ℕ) (p : ℕ) : List ℕ :=
  ns ++ ((ns.map (·*p)).filter fun n => 2*n ≤ cutoff+1)

/-- Odd parts up to the search bound. The powers 3967⁴, w⁴ exceed the cutoff. -/
def oddParts (w : ℕ) (nodes : List ℕ) : List ℕ :=
  let start := ((List.range 4).flatMap fun i =>
    (List.range 4).map fun j => 3967^i*w^j).filter fun n => 2*n ≤ cutoff+1
  (available nodes).foldl extendParts start

private def allowedCandidate (q w : ℕ) : Bool :=
  2224 ≤ q && q ≤ cutoff && q%3 == 1 && q != w && q != 3967

private def covers (nodes divisors : List ℕ) (q : ℕ) : Bool :=
  nodes.contains q || divisors.any (fun e => 1 < e && e < q && q%e == 0)

def covered (w : ℕ) (nodes divisors : List ℕ) : Bool :=
  (oddParts w nodes).all fun y => (List.range 41).all fun i =>
    let q := 2^(i+1)*y-1
    !allowedCandidate q w || covers nodes divisors q

theorem covered_sound (w : ℕ) (nodes divisors : List ℕ) (h : covered w nodes divisors = true)
    (y : ℕ) (hy : y ∈ oddParts w nodes) (i : ℕ) (hi : i < 41)
    (q : ℕ) (hq : q=2^(i+1)*y-1) (hp : q.Prime) (hlo : 2224 ≤ q)
    (hle : q ≤ cutoff) (hthree : q%3=1) (hw : q ≠ w) (h3967 : q ≠ 3967) : q ∈ nodes := by
  have a := List.all_eq_true.mp h y hy
  have b := List.all_eq_true.mp a i (List.mem_range.mpr hi)
  change (!allowedCandidate (2^(i+1)*y-1) w || covers nodes divisors (2^(i+1)*y-1)) = true at b
  rw [← hq] at b
  have selected : allowedCandidate q w = true := by
    simp [allowedCandidate, hlo, hle, hthree, hw, h3967]
  rw [selected] at b
  simp only [Bool.not_true, Bool.false_or, covers, Bool.or_eq_true] at b
  rcases b with hmem | hd
  · simpa using hmem
  · obtain ⟨e, _, he⟩ := List.any_eq_true.mp hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
    exact (Nat.not_prime_of_dvd_of_lt (Nat.dvd_iff_mod_eq_zero.mpr he.2) he.1.1 he.1.2 hp).elim

def divisors16519 : List ℕ := [
    5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
    47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
    103, 107, 109, 113, 127, 131, 137, 139, 149, 157, 163, 167,
    173, 179, 181, 191, 193, 197, 199, 211, 223, 229, 233, 239,
    241, 251, 263, 271, 277, 281, 283, 307, 313, 317, 331, 337,
    349, 353, 373, 379, 383, 389, 397, 401, 421, 431, 439, 449,
    461, 467, 487, 499, 563, 569, 631, 643, 653, 673, 677, 701,
    733, 743, 761, 773, 797, 809, 811, 827, 859, 883, 907, 929,
    937, 991, 1009, 1031, 1049, 1069, 1087, 1091, 1201, 1223, 1297, 1327,
    1381, 1429, 1433, 1483, 1511, 1567, 1583, 1601, 1697, 1811, 1847, 1879,
    1913, 2063, 2089, 2141, 2239, 2251, 2297, 2377, 2423, 2609, 2693, 2711,
    2753, 2797, 2927, 3041, 3187, 3329, 3433, 3593, 3623, 3631, 3697, 3911,
    4021, 5009, 5101, 5783, 5813, 5849, 6131, 6329, 6373, 6553, 6569, 6791,
    6917, 7247, 8059, 8681, 8941, 9241, 9439, 11083, 11437, 11483, 11903, 12967,
    13477, 13513, 14821, 15187, 15497, 15817, 16061, 16703, 17569, 18583, 18719, 19181,
    19379, 20479, 20627, 20897, 22349, 22433, 23057, 23609, 24733, 26591, 26597, 26833,
    27271, 27823, 28201, 28537, 30241, 31729, 33601, 33773, 34607, 34819, 35747, 37019,
    40591, 50459, 50923, 51361, 55381, 55819, 68699, 69383, 80651, 80909, 83903, 89519,
    90841, 93241, 96589, 98773, 114217, 115831, 119297, 123433, 127481, 133447, 150889, 156139,
    159707, 172199, 182453, 191621, 200383, 207037, 229153, 269141, 274223, 297629, 347401, 390119,
    397073, 440717, 587381]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem covered_16519 : covered 16519 b16519 divisors16519 = true := by decide +kernel

def divisors21031 : List ℕ := [
    5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
    47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
    103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
    167, 173, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
    239, 241, 251, 263, 269, 271, 277, 281, 283, 313, 317, 331,
    347, 349, 353, 367, 373, 379, 383, 389, 397, 421, 431, 433,
    439, 443, 449, 461, 467, 487, 499, 509, 521, 563, 569, 571,
    593, 599, 619, 641, 643, 673, 677, 701, 733, 739, 761, 827,
    859, 883, 907, 911, 937, 947, 991, 1009, 1013, 1019, 1031, 1049,
    1063, 1091, 1213, 1249, 1289, 1301, 1319, 1321, 1381, 1433, 1481, 1483,
    1511, 1601, 1607, 1663, 1697, 1823, 1847, 1879, 2069, 2089, 2099, 2207,
    2239, 2251, 2267, 2281, 2297, 2447, 2693, 2713, 2753, 2797, 2887, 2927,
    3041, 3623, 3631, 3697, 3779, 3911, 4021, 4129, 4139, 4297, 4481, 4513,
    4889, 5417, 5783, 5813, 5849, 5861, 6131, 6329, 6373, 6619, 6791, 6917,
    7247, 8053, 8941, 9013, 9241, 9439, 10799, 11083, 11287, 11903, 11959, 12107,
    13477, 13691, 15937, 16607, 17497, 17579, 18433, 18583, 18719, 19211, 19379, 20149,
    20479, 20897, 21169, 22433, 23057, 23609, 24733, 25523, 26591, 26597, 26833, 26849,
    27823, 28201, 28537, 30011, 30241, 30757, 31081, 32971, 33773, 34721, 34819, 37871,
    42499, 51361, 53849, 55381, 64439, 65761, 68699, 69383, 73571, 76771, 80909, 83903,
    89519, 90841, 96589, 115831, 127481, 128749, 133447, 139759, 145031, 150889, 156139, 172199,
    187471, 191621, 207037, 209201, 209771, 229153, 274201, 274223, 304069, 390119, 440717, 464381,
    587381, 613267]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem covered_21031 : covered 21031 b21031 divisors21031 = true := by decide +kernel

end UnitaryPerfectCandidateBounds


#print axioms UnitaryPerfectCandidateBounds.covered_16519
#print axioms UnitaryPerfectCandidateBounds.covered_21031



namespace UnitaryPerfectCandidateBounds

private theorem fold_contains_sublist {a b : List ℕ} (h : a.Sublist b) (xs : List ℕ)
    (v : ℕ) (hv : v ∈ xs) (hpos : 0 < a.prod) (hcap : 2*(v*a.prod) ≤ cutoff+1) :
    v*a.prod ∈ b.foldl extendParts xs := by
  induction h generalizing xs v with
  | slnil => simpa using hv
  | cons p h ih =>
    apply ih (extendParts xs p) v _ hpos hcap
    exact List.mem_append_left _ hv
  | @cons_cons a b p h ih =>
    have hpos' : 0 < a.prod := by
      by_contra he
      simp [Nat.eq_zero_of_not_pos he] at hpos
    have hcap' : 2*(v*p) ≤ cutoff+1 := by
      apply le_trans (Nat.le_mul_of_pos_right _ hpos')
      simpa [Nat.mul_assoc] using hcap
    have hm : v*p ∈ extendParts xs p := by
      apply List.mem_append_right
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨v,hv,rfl⟩, decide_eq_true hcap'⟩
    have hi := ih (extendParts xs p) (v*p) hm hpos' (by simpa [Nat.mul_assoc] using hcap)
    simpa [Nat.mul_assoc] using hi

/-- Arbitrary subsets of the available simple factors are all generated,
along with the two repeatable factors to any power below four. -/
theorem oddParts_complete (w : ℕ) (nodes l : List ℕ) (i j : ℕ)
    (hi : i<4) (hj : j<4) (hl : l.Sublist (available nodes)) (hp : 0 < l.prod)
    (hcap : 2*(3967^i*w^j*l.prod) ≤ cutoff+1) : 3967^i*w^j*l.prod ∈ oddParts w nodes := by
  apply fold_contains_sublist hl _ _ _ hp hcap
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
  · apply decide_eq_true
    exact (Nat.le_mul_of_pos_right _ hp).trans (by simpa [Nat.mul_assoc] using hcap)

private theorem three_special_parts (k w : ℕ) (hk : k ≠ 0) (hw : 3967 < w)
    (nodes : List ℕ) (hd : (available nodes).Nodup)
    (hf : ∀ r ∈ k.primeFactors, r ≠ 2 → r ≠ 3967 → r ≠ w →
      r ∈ available nodes ∧ k.factorization r = 1) :
    ∃ l : List ℕ, l.Sublist (available nodes) ∧ 0 < l.prod ∧
      k = 2^(k.factorization 2) * (3967^(k.factorization 3967) * w^(k.factorization w)*l.prod) := by
  classical
  let rest := k.primeFactors \ ({2,3967,w} : Finset ℕ)
  let l := (available nodes).filter fun r => r ∈ rest
  have hf' (r : ℕ) (hr : r ∈ rest) : r ∈ available nodes ∧ k.factorization r = 1 := by
    have hr' := Finset.mem_sdiff.mp hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr'
    exact hf _ hr'.1 hr'.2.1 hr'.2.2.1 hr'.2.2.2
  have heq : l.toFinset = rest := by
    ext r
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨(hf' _ h).1,h⟩⟩
  have pl : (∏ r ∈ rest, r ^ k.factorization r) = l.prod := by
    calc
      _ = ∏ r ∈ rest, r := Finset.prod_congr rfl fun r h => by simp [(hf' _ h).2]
      _ = l.prod := by
        rw [← heq]
        have nodup : l.Nodup := hd.filter _
        simpa using List.prod_toFinset id nodup
  have S : k.primeFactors ⊆ insert 2 (insert 3967 (insert w rest)) := by
    intro r hr
    simp only [Finset.mem_insert]
    by_cases h2 : r=2
    · exact Or.inl h2
    by_cases h3 : r=3967
    · exact Or.inr (Or.inl h3)
    by_cases h4 : r=w
    · exact Or.inr (Or.inr (Or.inl h4))
    exact Or.inr (Or.inr (Or.inr (by simp [rest,hr,h2,h3,h4])))
  have expand := Finset.prod_subset (f := fun r => r ^ k.factorization r) S
    (by
      intro r _ hr
      have eq : k.factorization r = 0 := Finsupp.notMem_support_iff.mp
        (by simpa only [Nat.support_factorization] using hr)
      simp [eq])
  have h2 : 2 ∉ insert 3967 (insert w rest) := by simp [rest, show 2≠w by omega]
  have h3 : 3967 ∉ insert w rest := by simp [rest, show 3967≠w by omega]
  have h4 : w ∉ rest := by simp [rest]
  rw [Finset.prod_insert h2, Finset.prod_insert h3, Finset.prod_insert h4, pl] at expand
  refine ⟨l,List.filter_sublist,?_,?_⟩
  · rw [← pl]
    apply Finset.prod_pos
    intro r hr
    exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1).pos _
  · simpa [Nat.mul_assoc] using (Nat.prod_primeFactors_pow_factorization hk).trans expand

/-- A prime at most the cutoff is captured whenever every ordinary prime
factor of its successor is available and occurs with multiplicity one. -/
theorem captures_prime (w : ℕ) (nodes divisors : List ℕ)
    (hcover : covered w nodes divisors = true) (hd : (available nodes).Nodup)
    (hw : 3967<w) (q : ℕ) (hp : q.Prime) (hlo : 2224≤q) (hle : q≤cutoff)
    (h3 : q%3=1) (hnw : q≠w) (hn3967 : q≠3967)
    (hf : ∀ r ∈ (q+1).primeFactors, r ≠ 2 → r ≠ 3967 → r ≠ w →
      r ∈ available nodes ∧ (q+1).factorization r = 1) : q ∈ nodes := by
  let k := q+1
  have hk : k ≠ 0 := Nat.succ_ne_zero _
  obtain ⟨l,hl,hlpos,e⟩ := three_special_parts k w hk hw nodes hd hf
  have high (p a : ℕ) (hp' : 1 ≤ p) (hg : cutoff+1 < p^a) : k.factorization p < a := by
    by_contra! hbad
    have ee := (Nat.pow_le_pow_right hp' hbad).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) (Nat.ordProj_dvd k p))
    dsimp [k] at ee
    omega
  have h2 := high 2 42 (by decide) (by decide)
  have h3967 := high 3967 4 (by decide) (by decide)
  have hw4 := high w 4 (by omega) ((by decide : cutoff+1 < 3967^4).trans_le (Nat.pow_le_pow_left (by omega) _))
  obtain ⟨v,hv⟩ := hp.odd_of_ne_two (by omega)
  have hd2 : 2 ∣ k := ⟨v+1, by dsimp [k]; omega⟩
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.prime_two.factorization_pos_of_dvd hk hd2).ne'
  let y := 3967^(k.factorization 3967)*w^(k.factorization w)*l.prod
  change k = 2^(k.factorization 2)*y at e
  rw [ha] at e
  have hcap : 2*y ≤ cutoff+1 := by
    have pow2 : 2 ≤ 2^(a+1) := by rw [pow_succ]; have := Nat.two_pow_pos a; omega
    have le := (Nat.mul_le_mul_right y pow2).trans e.ge
    change 2*y ≤ q+1 at le
    omega
  have hy := oddParts_complete w nodes l _ _ h3967 hw4 hl hlpos hcap
  apply covered_sound w nodes divisors hcover y hy a (by omega) q _ hp hlo hle h3 hnw hn3967
  dsimp [k] at e
  omega

end UnitaryPerfectCandidateBounds

#print axioms UnitaryPerfectCandidateBounds.oddParts_complete
#print axioms UnitaryPerfectCandidateBounds.captures_prime

namespace UnitaryPerfectCandidateBounds

/-- Closure of the finite search under all eligible prime successors. -/
def successorClosed (w : ℕ) (nodes : List ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → 2224 ≤ q → q ≤ cutoff → q%3=1 → q≠w → q≠3967 →
    (∀ r ∈ (q+1).primeFactors, r ≠ 2 → r ≠ 3967 → r ≠ w →
      r ∈ available nodes ∧ (q+1).factorization r = 1) → q ∈ nodes

set_option maxRecDepth 4096 in
theorem successorClosed16519 : successorClosed 16519 b16519 := by
  exact captures_prime 16519 b16519 divisors16519 covered_16519 (by decide +kernel) (by decide)

set_option maxRecDepth 4096 in
theorem successorClosed21031 : successorClosed 21031 b21031 := by
  exact captures_prime 21031 b21031 divisors21031 covered_21031 (by decide +kernel) (by decide)

end UnitaryPerfectCandidateBounds

#print axioms UnitaryPerfectCandidateBounds.successorClosed16519
#print axioms UnitaryPerfectCandidateBounds.successorClosed21031
