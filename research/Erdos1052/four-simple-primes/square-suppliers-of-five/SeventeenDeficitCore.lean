import SeventeenStates

/-! Exact finite upper-product tests for branches with at most eleven repeated primes. -/
namespace Erdos1052SeventeenStates
open Erdos1052Seven Erdos1052SeventeenLedger

def keys (l : List (ℕ×ℕ)) : Finset ℕ := (l.map Prod.fst).toFinset
def exponent (l : List (ℕ×ℕ)) (p : ℕ) : ℕ :=
  ((l.find? fun z => z.1 == p).map Prod.snd).getD 0

def blocked (F : Finset ℕ) (k : ℕ→ℕ) (P : ℕ) (N : List (ℕ×ℕ)) (p e : ℕ) : Prop :=
  if p∈F then e≠k p else
  (p,e)∈N ∨ p^(e+1)∣P ∨ ∃ q∈F, q^(k q+1)∣(1+p^e)*P

instance (F : Finset ℕ) (k : ℕ→ℕ) (P : ℕ) (N : List (ℕ×ℕ)) (p e : ℕ) :
    Decidable (blocked F k P N p e) := by unfold blocked; infer_instance

private theorem not_blocked {n : ℕ} (ctx : Context n) {F : Finset ℕ} {k : ℕ→ℕ}
    (fixed : Agrees n F k) (primes : ∀q∈F, q.Prime ∧ q≠2)
    {N : List (ℕ×ℕ)} (avoid : Avoid n N) {p : ℕ} (pm : p∈repeats n) :
    ¬blocked F k (components F k) N p (n.factorization p) := by
  unfold blocked
  split_ifs with mem
  · exact not_ne_iff.mpr (fixed p mem).2
  · rintro (past | incoming | ⟨q,hq,excess⟩)
    · exact avoid _ past rfl
    · have po := (Finset.mem_filter.mp pm).1
      have pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase po)
      have v := component_contribution ctx fixed pr (Finset.mem_erase.mp po).1 incoming
      omega
    · exact forbidden_exponent ctx fixed mem (by have := (Finset.mem_filter.mp pm).2; omega)
        hq (primes q hq).1 (primes q hq).2 excess rfl

def validFixed (f : List (ℕ×ℕ)) : Prop :=
  ∀ p∈keys f, (p,exponent f p)∈f ∧ 0<exponent f p ∧ p.Prime ∧ p≠2
instance (f) : Decidable (validFixed f) := by unfold validFixed; infer_instance

def required (F : Finset ℕ) (k : ℕ→ℕ) (P : ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ p≠2 ∧ p∉core ∧
    ((p∈F ∧ 2≤k p) ∨ (p<2000000 ∧ p∣P) ∨ p^2∣P)
instance (F k P p) : Decidable (required F k P p) := by unfold required; infer_instance

def canBound (F : Finset ℕ) (k : ℕ→ℕ) (P : ℕ) (N : List (ℕ×ℕ)) (p b : ℕ) : Prop :=
  ∀ e∈Finset.range b, 2≤e → blocked F k P N p e
instance (F k P N p b) : Decidable (canBound F k P N p b) := by unfold canBound; infer_instance

def smallPrimes : List ℕ := (List.range 1001).filter fun p => decide (11≤p ∧ p.Prime)

private theorem small_prime_mem (p : ℕ) (hm : p∈Finset.range 1001) (lo : 11≤p) (pr : p.Prime) :
    p∈smallPrimes := List.mem_filter.mpr ⟨List.mem_range.mpr (Finset.mem_range.mp hm),by simp [lo,pr]⟩

private theorem minimum_prime : ∀ p∈Finset.range 11, p.Prime → p≠2 → p∈core := by decide

def smallTest (F : Finset ℕ) (k : ℕ→ℕ) (P : ℕ) (N : List (ℕ×ℕ))
    (A E : Finset ℕ) (D : ℕ) (p : ℕ) : Bool :=
  if p∈A ∨ p∈E then true else (List.range 6).all fun e =>
    decide (2≤e → p^e<D → blocked F k P N p e)

theorem small_unit {F A E : Finset ℕ} {k : ℕ→ℕ} {P : ℕ} {N : List (ℕ×ℕ)} :
    smallPrimes.all (smallTest F k P N A E 1)=true := by
  apply List.all_eq_true.mpr
  intro p hm
  obtain ⟨_,dec⟩ := List.mem_filter.mp hm
  obtain ⟨_,pr⟩ := of_decide_eq_true dec
  unfold smallTest
  split_ifs with exc
  · rfl
  · apply List.all_eq_true.mpr
    intro e _
    apply decide_eq_true
    intro _ tooSmall
    have pos : 0<p^e := pow_pos pr.pos e
    omega

theorem deficit_of_tables {n : ℕ} (h : Context n) (cap : (repeats n).card≤11)
    {f N : List (ℕ×ℕ)} (hf : Exact n f) (hx : Avoid n N)
    (ma ex : List (ℕ×ℕ)) (D P : ℕ)
    (fp : validFixed f) (pEq : components (keys f) (exponent f)=P)
    (req : ∀p∈keys ma, required (keys f) (exponent f) P p)
    (known : ∀p∈keys ma, canBound (keys f) (exponent f) P N p (exponent ma p))
    (extra : ∀p∈keys ex, 0<p^(exponent ex p) ∧ p^(exponent ex p)≤D ∧
      canBound (keys f) (exponent f) P N p (exponent ex p))
    (bounded : 0<D ∧ D≤1001^2)
    (small : smallPrimes.all (smallTest (keys f) (exponent f) P N (keys ma) (keys ex) D) = true)
    (arithmetic : limit * ((∏p∈keys ma, bump (p^(exponent ma p))) *
      ((bump D)^(11-(keys ma).card) * ∏p∈keys ex, bump (p^(exponent ex p))/bump D)) < 2) :
    False := by
  have agree : Agrees n (keys f) (exponent f) :=
    fun p hp => ⟨(fp p hp).2.1,hf _ (fp p hp).1⟩
  have primes : ∀p∈keys f, p.Prime ∧ p≠2 := fun p hp => (fp p hp).2.2
  
  have fresh {p : ℕ} (pm : p∈repeats n) :
      ¬blocked (keys f) (exponent f) P N p (n.factorization p) := by rw [←pEq]; exact not_blocked h agree primes hx pm
  have sub : keys ma ⊆ repeats n := by
    intro p hp
    obtain ⟨pr,odd,out,why⟩ := req p hp
    rcases why with ⟨hm,deg⟩ | ⟨sm,dv⟩ | dv
    · apply mem_repeat_of_exp pr odd
      rwa [(agree p hm).2]
    · have pow1 : p^1∣components (keys f) (exponent f) := by simpa [pEq] using dv
      exact Erdos1052RepeatCertificate.forced_repeat h pr odd out
        (component_contribution h agree pr odd pow1) (by decide) (Or.inl sm)
    · rw [←pEq] at dv
      exact mem_repeat_of_exp pr odd (component_contribution h agree pr odd dv)
  have floor {p e : ℕ} (pm : p∈repeats n)
      (bc : canBound (keys f) (exponent f) P N p e) : e≤n.factorization p := by
    by_contra! lt
    exact fresh pm (bc _ (Finset.mem_range.mpr lt) (Finset.mem_filter.mp pm).2)
  have pos {p : ℕ} (pm : p∈repeats n) : 0<p := (Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_filter.mp pm).1)).pos
  have estimate : (∏p∈keys ma, factor n p) ≤ ∏p∈keys ma,bump (p^(exponent ma p)) := by
    apply Finset.prod_le_prod (fun p _ => by dsimp [factor]; positivity)
    intro p hp
    exact degree_bound (pos (sub hp)) le_rfl (floor (sub hp) (known p hp))
  have count : (repeats n \ keys ma).card ≤ 11-(keys ma).card := by
    rw [Finset.card_sdiff_of_subset sub]; omega
  apply arithmetic.not_ge
  apply Erdos1052RepeatBonus.upper_packet_denominators h sub bounded.1 estimate count
  · exact fun p hp => ⟨(extra p hp).1,(extra p hp).2.1⟩
  · intro p hp he
    have pm := (Finset.mem_sdiff.mp hp).1
    exact Nat.pow_le_pow_right (pos pm) (floor pm (extra p he).2.2)
  · intro p hp exnot
    obtain ⟨pm,anot⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨po,degree⟩ := Finset.mem_filter.mp pm
    have prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase po)
    have smallBase : 11≤p := by
      by_contra! le
      have inc := minimum_prime p (Finset.mem_range.mpr le) prime (Finset.mem_erase.mp po).1
      have := (Finset.mem_filter.mp (h.simple_core inc)).2
      omega
    have limitD := bounded.2
    by_contra! lt
    have boundP : p<1001 := by
      by_contra! big
      have lb := (Nat.pow_le_pow_left big 2).trans (Nat.pow_le_pow_right prime.pos degree)
      omega
    have boundE : n.factorization p<6 := by
      by_contra! big
      have lb := (Nat.pow_le_pow_left smallBase 6).trans (Nat.pow_le_pow_right prime.pos big)
      have num : 1001^2 ≤ 11^6 := by decide
      omega
    have entry := List.all_eq_true.mp small p (small_prime_mem p (Finset.mem_range.mpr boundP) smallBase prime)
    simp only [smallTest,anot,exnot,or_self,if_false] at entry
    have bl := of_decide_eq_true (List.all_eq_true.mp entry _ (List.mem_range.mpr boundE))
    exact fresh pm (bl degree lt)

end Erdos1052SeventeenStates
#print axioms Erdos1052SeventeenStates.deficit_of_tables
