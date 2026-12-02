import Mathlib
/-! Linear-time checking of duplicate-free increasing integer tables. -/
namespace Erdos1052Data197
theorem nodup_of_increasing {s : List ℕ} (h : s.IsChain (·<·)) : s.Nodup :=
  (List.isChain_iff_pairwise.mp h).imp (fun e => Nat.ne_of_lt e)
end Erdos1052Data197
