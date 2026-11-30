import LargeDonorCore
import Analytic15391
import Analytic15619
import Analytic16651
import Analytic17029
import Analytic17839
import Analytic18121

/-! Complete prime-source lists below one trillion for the six repeated-prime cases. -/

namespace Erdos1052LargeDonor.Full15391
open Finset Erdos1052Outside15391 UnitaryPerfectCandidateBounds

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem menu {n z q : ℕ} (B : Branch n z) (hz : 10000000≤z)
    (small : ∀ p : ℕ, p.Prime → p∣n → p<2224 →
      p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607)
    (hq : q ∈ n.primeFactors) (simple : n.factorization q=1)
    (pays : 63463∣q+1) (cap : q<10^12) : q ∈ ([16112367217, 28983805951, 31254765943, 31255146721, 62509404961, 125017540663, 463740895231] : List ℕ) := by
  have ze : z∈repeated z := by simp [repeated]
  apply localize (Q:=outside n z) (L:=b15391)
    (fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp h).1)
    ((B.support z).mp ze).1 hz _
    (listed_or_outside _ B.perfect.2.ne' hq simple pays B.support)
    (Nat.prime_of_mem_primeFactors hq) pays cap (by decide +kernel)
  intro t ht
  apply split_source (successor_decomposition B ht)
  obtain ⟨hm,extra⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨lo,mod3⟩ := outside_size_mod_three B small ht
  intro a u v I ha hi repr
  exact Erdos1052ForcedSmooth15391.smooth_cutoff (Nat.prime_of_mem_primeFactors hm) lo mod3
    (fun he => extra (Finset.mem_union_left _ (Finset.mem_union_right _ (he ▸ by simp [repeated]))))
    (fun he => extra (Finset.mem_union_left _ (Finset.mem_union_right _ (he ▸ by simp [repeated]))))
    (fun h => extra (Finset.mem_union_right _ (List.mem_toFinset.mpr h))) ha hi repr

end Erdos1052LargeDonor.Full15391
#print axioms Erdos1052LargeDonor.Full15391.menu

namespace Erdos1052LargeDonor.Full15619
open Finset Erdos1052Outside15619 UnitaryPerfectCandidateBounds

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem menu {n z q : ℕ} (B : Branch n z) (hz : 10000000≤z)
    (small : ∀ p : ℕ, p.Prime → p∣n → p<2224 →
      p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607)
    (hq : q ∈ n.primeFactors) (simple : n.factorization q=1)
    (pays : 63463∣q+1) (cap : q<10^12) : q ∈ ([15859149847, 16112367217, 28983805951, 463740895231] : List ℕ) := by
  have ze : z∈repeated z := by simp [repeated]
  apply localize (Q:=outside n z) (L:=b15619)
    (fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp h).1)
    ((B.support z).mp ze).1 hz _
    (listed_or_outside _ B.perfect.2.ne' hq simple pays B.support)
    (Nat.prime_of_mem_primeFactors hq) pays cap (by decide +kernel)
  intro t ht
  apply split_source (successor_decomposition B ht)
  obtain ⟨hm,extra⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨lo,mod3⟩ := outside_size_mod_three B small ht
  intro a u v I ha hi repr
  exact Erdos1052ForcedSmooth15619.smooth_cutoff (Nat.prime_of_mem_primeFactors hm) lo mod3
    (fun he => extra (Finset.mem_union_left _ (Finset.mem_union_right _ (he ▸ by simp [repeated]))))
    (fun he => extra (Finset.mem_union_left _ (Finset.mem_union_right _ (he ▸ by simp [repeated]))))
    (fun h => extra (Finset.mem_union_right _ (List.mem_toFinset.mpr h))) ha hi repr

end Erdos1052LargeDonor.Full15619
#print axioms Erdos1052LargeDonor.Full15619.menu

namespace Erdos1052LargeDonor.Full16651
open Finset Erdos1052Outside16651 UnitaryPerfectCandidateBounds

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem menu {n z q : ℕ} (B : Branch n z) (hz : 10000000≤z)
    (small : ∀ p : ℕ, p.Prime → p∣n → p<2224 →
      p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607)
    (hq : q ∈ n.primeFactors) (simple : n.factorization q=1)
    (pays : 63463∣q+1) (cap : q<10^12) : q ∈ ([16112367217, 16907050903, 28983805951, 463740895231] : List ℕ) := by
  have ze : z∈repeated z := by simp [repeated]
  apply localize (Q:=outside n z) (L:=b16651)
    (fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp h).1)
    ((B.support z).mp ze).1 hz _
    (listed_or_outside _ B.perfect.2.ne' hq simple pays B.support)
    (Nat.prime_of_mem_primeFactors hq) pays cap (by decide +kernel)
  intro t ht
  apply split_source (successor_decomposition B ht)
  obtain ⟨hm,extra⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨lo,mod3⟩ := outside_size_mod_three B small ht
  intro a u v I ha hi repr
  exact Erdos1052ForcedSmooth16651.smooth_cutoff (Nat.prime_of_mem_primeFactors hm) lo mod3
    (fun he => extra (Finset.mem_union_left _ (Finset.mem_union_right _ (he ▸ by simp [repeated]))))
    (fun he => extra (Finset.mem_union_left _ (Finset.mem_union_right _ (he ▸ by simp [repeated]))))
    (fun h => extra (Finset.mem_union_right _ (List.mem_toFinset.mpr h))) ha hi repr

end Erdos1052LargeDonor.Full16651
#print axioms Erdos1052LargeDonor.Full16651.menu

namespace Erdos1052LargeDonor.Full17029
open Finset Erdos1052Outside17029 UnitaryPerfectCandidateBounds

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem menu {n z q : ℕ} (B : Branch n z) (hz : 10000000≤z)
    (small : ∀ p : ℕ, p.Prime → p∣n → p<2224 →
      p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607)
    (hq : q ∈ n.primeFactors) (simple : n.factorization q=1)
    (pays : 63463∣q+1) (cap : q<10^12) : q ∈ ([2161422853, 4322718781, 16112367217, 28983805951, 463740895231, 553324250623] : List ℕ) := by
  have ze : z∈repeated z := by simp [repeated]
  apply localize (Q:=outside n z) (L:=b17029)
    (fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp h).1)
    ((B.support z).mp ze).1 hz _
    (listed_or_outside _ B.perfect.2.ne' hq simple pays B.support)
    (Nat.prime_of_mem_primeFactors hq) pays cap (by decide +kernel)
  intro t ht
  apply split_source (successor_decomposition B ht)
  obtain ⟨hm,extra⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨lo,mod3⟩ := outside_size_mod_three B small ht
  intro a u v I ha hi repr
  exact Erdos1052ForcedSmooth17029.smooth_cutoff (Nat.prime_of_mem_primeFactors hm) lo mod3
    (fun he => extra (Finset.mem_union_left _ (Finset.mem_union_right _ (he ▸ by simp [repeated]))))
    (fun he => extra (Finset.mem_union_left _ (Finset.mem_union_right _ (he ▸ by simp [repeated]))))
    (fun h => extra (Finset.mem_union_right _ (List.mem_toFinset.mpr h))) ha hi repr

end Erdos1052LargeDonor.Full17029
#print axioms Erdos1052LargeDonor.Full17029.menu

namespace Erdos1052LargeDonor.Full17839
open Finset Erdos1052Outside17839 UnitaryPerfectCandidateBounds

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem menu {n z q : ℕ} (B : Branch n z) (hz : 10000000≤z)
    (small : ∀ p : ℕ, p.Prime → p∣n → p<2224 →
      p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607)
    (hq : q ∈ n.primeFactors) (simple : n.factorization q=1)
    (pays : 63463∣q+1) (cap : q<10^12) : q ∈ ([16112367217, 28983805951, 36226203511, 72454945543, 144909383383, 463740895231] : List ℕ) := by
  have ze : z∈repeated z := by simp [repeated]
  apply localize (Q:=outside n z) (L:=b17839)
    (fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp h).1)
    ((B.support z).mp ze).1 hz _
    (listed_or_outside _ B.perfect.2.ne' hq simple pays B.support)
    (Nat.prime_of_mem_primeFactors hq) pays cap (by decide +kernel)
  intro t ht
  apply split_source (successor_decomposition B ht)
  obtain ⟨hm,extra⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨lo,mod3⟩ := outside_size_mod_three B small ht
  intro a u v I ha hi repr
  exact Erdos1052ForcedSmooth17839.smooth_cutoff (Nat.prime_of_mem_primeFactors hm) lo mod3
    (fun he => extra (Finset.mem_union_left _ (Finset.mem_union_right _ (he ▸ by simp [repeated]))))
    (fun he => extra (Finset.mem_union_left _ (Finset.mem_union_right _ (he ▸ by simp [repeated]))))
    (fun h => extra (Finset.mem_union_right _ (List.mem_toFinset.mpr h))) ha hi repr

end Erdos1052LargeDonor.Full17839
#print axioms Erdos1052LargeDonor.Full17839.menu

namespace Erdos1052LargeDonor.Full18121
open Finset Erdos1052Outside18121 UnitaryPerfectCandidateBounds

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem menu {n z q : ℕ} (B : Branch n z) (hz : 10000000≤z)
    (small : ∀ p : ℕ, p.Prime → p∣n → p<2224 →
      p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607)
    (hq : q ∈ n.primeFactors) (simple : n.factorization q=1)
    (pays : 63463∣q+1) (cap : q<10^12) : q ∈ ([16112367217, 28983805951, 294401303071, 294403206961, 463740895231] : List ℕ) := by
  have ze : z∈repeated z := by simp [repeated]
  apply localize (Q:=outside n z) (L:=b18121)
    (fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp h).1)
    ((B.support z).mp ze).1 hz _
    (listed_or_outside _ B.perfect.2.ne' hq simple pays B.support)
    (Nat.prime_of_mem_primeFactors hq) pays cap (by decide +kernel)
  intro t ht
  apply split_source (successor_decomposition B ht)
  obtain ⟨hm,extra⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨lo,mod3⟩ := outside_size_mod_three B small ht
  intro a u v I ha hi repr
  exact Erdos1052ForcedSmooth18121.smooth_cutoff (Nat.prime_of_mem_primeFactors hm) lo mod3
    (fun he => extra (Finset.mem_union_left _ (Finset.mem_union_right _ (he ▸ by simp [repeated]))))
    (fun he => extra (Finset.mem_union_left _ (Finset.mem_union_right _ (he ▸ by simp [repeated]))))
    (fun h => extra (Finset.mem_union_right _ (List.mem_toFinset.mpr h))) ha hi repr

end Erdos1052LargeDonor.Full18121
#print axioms Erdos1052LargeDonor.Full18121.menu
