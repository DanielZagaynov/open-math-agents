import FiniteClosure
import Candidate22531Data

namespace UnitaryPerfectCandidateBounds

def divisors22531 : List ℕ := [
    5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
    47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
    103, 107, 109, 113, 127, 131, 137, 139, 151, 157, 163, 167,
    173, 179, 181, 191, 197, 199, 211, 223, 229, 233, 239, 241,
    251, 263, 271, 277, 281, 283, 311, 313, 317, 331, 337, 353,
    359, 367, 373, 379, 383, 389, 397, 409, 421, 431, 439, 449,
    461, 463, 487, 557, 563, 571, 607, 643, 647, 661, 673, 677,
    701, 727, 733, 739, 743, 751, 761, 821, 827, 859, 877, 883,
    907, 911, 937, 991, 1009, 1021, 1031, 1049, 1091, 1277, 1307, 1361,
    1381, 1409, 1429, 1433, 1447, 1453, 1459, 1471, 1483, 1511, 1601, 1697,
    1753, 1847, 1879, 2029, 2089, 2141, 2207, 2239, 2251, 2297, 2371, 2579,
    2693, 2753, 2797, 2801, 2927, 2953, 2969, 3019, 3041, 3469, 3517, 3623,
    3631, 3697, 3793, 3911, 4021, 4091, 4271, 4721, 4789, 4951, 5399, 5507,
    5783, 5813, 5849, 6073, 6101, 6131, 6269, 6329, 6373, 6791, 6917, 7247,
    7507, 8111, 8233, 8681, 8941, 9241, 9433, 9439, 9973, 10973, 11083, 11903,
    12781, 12973, 13477, 14051, 14653, 15569, 15787, 17551, 18583, 18719, 18917, 19379,
    20479, 20897, 21313, 21521, 22433, 23057, 23609, 23873, 24733, 25349, 26183, 26591,
    26597, 26833, 27823, 28201, 28537, 30241, 30431, 30467, 33773, 34171, 34819, 37691,
    43093, 51361, 52067, 55057, 55381, 60013, 68699, 69383, 80909, 81283, 83903, 85213,
    89519, 89909, 90841, 96589, 115831, 119929, 122819, 127481, 133447, 150889, 152461, 156139,
    172199, 174989, 191621, 195709, 200927, 207037, 229153, 274223, 367453, 390119, 440717, 587381]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem successorClosed22531 : successorClosed 22531 b22531 := by
  apply captures_prime 22531 b22531 divisors22531
  · decide +kernel
  · decide +kernel
  · decide

/-- Numerical induction for reciprocals outside the enumerated set and
the resulting allowance for their product and the repeated prime powers. -/
def bounds22531 : Prop :=
  let J := available b22531
  let repeated : List ℕ := [3967,22531]
  let U := fun (f : ℕ → ℕ) =>
    (J.map fun p => 1+1/(f p : ℚ)).prod *
      (repeated.map fun p => 1/(1-1/(f p : ℚ))).prod
  let z : ℚ := 10000000
  let r : ℚ := 185/10^9
  let u := U id
  let v := U fun p => p.sqrt.sqrt
  let leak := u*(1/(3*z)+2/(3*z^2))/(1-1/z^2)
  let step := (2225/2224:ℚ)*(3*v/10^9+leak+(2/3)*u/(1-1/z)*r/(1-r))
  let rep := (1+1/(2:ℚ)^64)*(1+1/(3967:ℚ)^7)*(1+1/(22531:ℚ)^2)*(1+1/z^2)
  step < r ∧ rep/(1-r) ≤ 1 + 190/10^9

set_option maxRecDepth 4096 in
theorem exactBounds22531 : bounds22531 := by
  unfold bounds22531
  decide +kernel

end UnitaryPerfectCandidateBounds

#print axioms UnitaryPerfectCandidateBounds.successorClosed22531
#print axioms UnitaryPerfectCandidateBounds.exactBounds22531
