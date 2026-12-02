import SeventeenLeafStates

/-! Soundness of the counting and lower-product terminal cases. -/
namespace Erdos1052SeventeenTerminal
open Erdos1052Seven Erdos1052SeventeenLedger Erdos1052SeventeenStates

def keys (F : List (ℕ × ℕ)) : Finset ℕ := (F.map Prod.fst).toFinset
def degree (F : List (ℕ × ℕ)) (p : ℕ) : ℕ := (F.lookup p).getD 0

def Consistent (F : List (ℕ × ℕ)) : Prop := ∀ z ∈ F, 0 < z.2 ∧ degree F z.1 = z.2

instance (F : List (ℕ × ℕ)) : Decidable (Consistent F) := by unfold Consistent; infer_instance

theorem agreement {n : ℕ} {F : List (ℕ × ℕ)} (hf : Exact n F) (valid : Consistent F) :
    Agrees n (keys F) (degree F) := by
  intro p hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  rw [(valid z hz).2]
  exact ⟨(valid z hz).1,hf z hz⟩

theorem count_leaf {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    {F : List (ℕ × ℕ)} (hf : Exact n F) (A : Finset ℕ) (valid : Consistent F)
    (prime : ∀ p ∈ A, p.Prime)
    (forced : ∀ p ∈ A, p ≠ 2 ∧ p ∉ core ∧ p < 2000000 ∧
      ((p ∈ keys F ∧ 2 ≤ degree F p) ∨ p ∣ components (keys F) (degree F)))
    (many : 12 ≤ A.card) : False := by
  have agree := agreement hf valid
  have sub : A ⊆ repeats n := by
    intro p hp
    have pr := prime p hp
    obtain ⟨odd,out,small,known|dv⟩ := forced p hp
    · exact mem_repeat_of_exp pr odd ((agree p known.1).2.symm ▸ known.2)
    · have contribution := component_contribution h agree pr odd (v := 1) (by simpa using dv)
      exact Erdos1052RepeatCertificate.forced_repeat h pr odd out contribution (by decide) (Or.inl small)
  have := Finset.card_le_card sub
  omega

theorem excess_leaf {n : ℕ} (h : Context n) {F : List (ℕ × ℕ)} (hf : Exact n F)
    (A : Finset ℕ) (valid : Consistent F)
    (known : ∀ p ∈ A, p ∈ keys F ∧ p ≠ 2 ∧ 2 ≤ degree F p)
    (excess : 2 < (128/65 : ℚ) * ∏ p ∈ A, bump (p^(degree F p))) : False := by
  have agree := agreement hf valid
  have sub : A ⊆ repeats n := by
    intro p hp
    obtain ⟨mem,odd,exp⟩ := known p hp
    exact mem_repeat_of_exp (Nat.prime_of_mem_primeFactors (fixed_subset agree mem)) odd
      ((agree p mem).2.symm ▸ exp)
  have same : (∏ p ∈ A, factor n p) = ∏ p ∈ A, bump (p^(degree F p)) := by
    apply Finset.prod_congr rfl
    intro p hp
    simp only [factor,bump,Nat.cast_pow,(agree p (known p hp).1).2]
  exact excess.not_ge (same ▸ lower_packet h sub)

end Erdos1052SeventeenTerminal
