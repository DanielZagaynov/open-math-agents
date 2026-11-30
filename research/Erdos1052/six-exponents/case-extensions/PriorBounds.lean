import OMAReductions.R_Erdos1052_erdos_1052_R1

/-!
# The previously established valuation bounds in the six-candidate branch

The certificate tables and `NineValuations` argument through `valuation_bound`
come from KevinBigham and The HOMIES BOARD in PR #110002. Their original
credit includes Kevin, Neon, Fable, KimiK and Codex, and acknowledges proxical's
upstream reductions. The source attributes the original seven rows to The
HOMIES BOARD. The two theorems below that argument specialize those existing
bounds to the witnesses of H2 in PR #147041, before any choice of supplier.

Original source at its submitted commit:
https://github.com/lefttosolve2/open-math-agents/blob/4ce4473b9cdeaeeaef37962bae3159999c517135/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.lean
-/

namespace Erdos1052PriorBounds

/-- Previously certified divisor for each of the six values admitted below. -/
def priorFloor (w : ℕ) : ℕ :=
  if w = 15391 ∨ w = 15619 then 256
  else if w = 16651 ∨ w = 18121 then 512
  else if w = 17029 then 64
  else 32

/- Valuation certificates for the nine candidates in the mixed child of
reduction 81044. The original seven rows are due to The HOMIES BOARD.
Here the 2224 cutoff also handles 16519 and 21031. -/
namespace NineValuations

open Finset OMA.R_Erdos1052_erdos_1052_R1

theorem cast_minus_one {p e q : ℕ} :
    q ∣ 1+p^e ↔ (p : ZMod q)^e = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination h

private def mpow (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, b, e =>
    let t := mpow m k (b*b%m) (e/2)
    if e%2=0 then t else b*t%m

theorem mpow_cast {m : ℕ} (k b e : ℕ) (bound : e<2^k) :
    ((mpow m k b e : ℕ) : ZMod m)=(b : ZMod m)^e := by
  induction k generalizing b e with
  | zero => simp_all [mpow]
  | succ k ih =>
    rw [pow_succ] at bound
    simp only [mpow]
    split_ifs with even
    · rw [ih _ _ (by omega),ZMod.natCast_mod,Nat.cast_mul,←pow_two,←pow_mul]
      congr 1
      omega
    · rw [ZMod.natCast_mod,Nat.cast_mul,ih _ _ (by omega),ZMod.natCast_mod,Nat.cast_mul,←pow_two,←pow_mul]
      rw [←pow_succ']
      congr 1
      omega

theorem component {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r∈n.primeFactors) : (1+r^n.factorization r)∣2*n :=
  (prod_eq_two_mul hn) ▸ Finset.dvd_prod_of_mem (fun i : ℕ => 1+i^n.factorization i) hr

theorem distinct_source {n q p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (q2 : q≠2) (eq1 : n.factorization q=1) (ne : p≠r)
    (hp : p∈n.primeFactors) (hr : r∈n.primeFactors)
    (pays : q∣1+r^n.factorization r) : ¬q∣1+p^n.factorization p := by
  intro div
  have sub : ({p,r} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hr)
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun i : ℕ => 1+i^n.factorization i) sub
  rw [Finset.prod_pair ne,prod_eq_two_mul hn] at both
  have square : q^2∣2*n := (pow_two q ▸ Nat.mul_dvd_mul div pays).trans both
  have paid := (((Nat.coprime_primes hq Nat.prime_two).mpr q2).pow_left 2).dvd_of_dvd_mul_left square
  have := (hq.pow_dvd_iff_le_factorization hn.2.ne').mp paid
  omega


theorem seed_divisor_128 {p a : ℕ} (hp : p.Prime) (p2 : p≠2) (ha : 64∣a)
    (seed : p∣2^a+1) : 128∣p-1 := by
  obtain ⟨j,rfl⟩ := ha
  let : Fact p.Prime := ⟨hp⟩
  let x := (2 : ZMod p)^j
  have half : x^64 = -1 := by
    have eq := cast_minus_one.mp (show p∣1+2^(64*j) by simpa [Nat.add_comm] using seed)
    simpa [x,←pow_mul,Nat.mul_comm] using eq
  have nz : (2 : ZMod p) ≠ 0 := fun eq => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp eq))
  have top : x^128=1 := by rw [show 128=64*2 by decide,pow_mul,half]; ring
  have ord := orderOf_eq_of_pow_and_pow_div_prime (by decide : 0<128) top (by
    intro r hr dr
    have eq := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow (show r∣2^7 from dr))
    subst r
    change x^64 ≠ 1
    rw [half]
    intro h
    exact nz (by linear_combination -h))
  rw [←ord]
  exact ZMod.orderOf_dvd_card_sub_one (pow_ne_zero _ nz)



private def primeTable : List (ℕ × ℕ × List ℕ) :=
  [(2,0,[]), (3,0,[]), (5,0,[]),
   (7,0,[]), (11,0,[]), (13,0,[]),
   (17,0,[]), (19,0,[]), (23,0,[]),
   (29,0,[]), (31,0,[]), (37,0,[]),
   (41,0,[]), (43,0,[]), (53,0,[]),
   (59,0,[]), (67,0,[]), (73,0,[]),
   (79,0,[]), (83,0,[]), (89,0,[]),
   (97,0,[]), (103,5,[2,3,17]), (107,2,[2,53]),
   (113,3,[2,2,2,2,7]), (137,3,[2,2,2,17]), (139,2,[2,3,23]),
   (149,2,[2,2,37]), (163,2,[2,3,3,3,3]), (179,2,[2,89]),
   (191,19,[2,5,19]), (193,5,[2,2,2,2,2,2,3]), (199,3,[2,3,3,11]),
   (223,3,[2,3,37]), (241,7,[2,2,2,2,3,5]), (257,3,[2,2,2,2,2,2,2,2]),
   (269,2,[2,2,67]), (271,6,[2,3,3,3,5]), (281,3,[2,2,2,5,7]),
   (331,3,[2,3,5,11]), (337,10,[2,2,2,2,3,7]), (359,7,[2,179]),
   (383,5,[2,191]), (443,2,[2,13,17]), (593,3,[2,2,2,2,37]),
   (599,7,[2,13,23]), (631,3,[2,3,3,5,7]), (653,2,[2,2,163]),
   (709,2,[2,2,3,59]), (719,11,[2,359]), (769,11,[2,2,2,2,2,2,2,2,3]),
   (797,2,[2,2,199]), (821,2,[2,2,5,41]), (881,3,[2,2,2,2,5,11]),
   (997,7,[2,2,3,83]), (1327,3,[2,3,13,17]), (1373,2,[2,2,7,7,7]),
   (2293,2,[2,2,3,191]), (2687,5,[2,17,79]), (2689,19,[2,2,2,2,2,2,2,3,7]),
   (2753,3,[2,2,2,2,2,2,43]), (3137,3,[2,2,2,2,2,2,7,7]), (3329,3,[2,2,2,2,2,2,2,2,13]),
   (5297,3,[2,2,2,2,331]), (5309,2,[2,2,1327]), (5791,6,[2,3,5,193]),
   (7229,2,[2,2,13,139]), (7297,5,[2,2,2,2,2,2,2,3,19]), (7573,2,[2,2,3,631]),
   (9857,5,[2,2,2,2,2,2,2,7,11]), (13681,22,[2,2,2,2,3,3,5,19]), (14593,5,[2,2,2,2,2,2,2,2,3,19]),
   (19777,11,[2,2,2,2,2,2,3,103]), (24107,2,[2,17,709]), (34747,2,[2,3,5791]),
   (40591,13,[2,3,3,5,11,41]), (45569,3,[2,2,2,2,2,2,2,2,2,89]), (93281,3,[2,2,2,2,2,5,11,53]),
   (121169,3,[2,2,2,2,7573]), (136811,2,[2,5,13681]), (859841,3,[2,2,2,2,2,2,5,2687]),
   (938881,7,[2,2,2,2,2,2,2,3,3,5,163]), (2108929,17,[2,2,2,2,2,2,2,2,2,3,1373]), (4886593,5,[2,2,2,2,2,2,3,31,821]),
   (9188353,5,[2,2,2,2,2,2,2,2,2,2,3,3,997]), (12312991,3,[2,3,3,5,136811]), (68219341,2,[2,2,3,5,7,59,2753]),
   (136438681,26,[2,2,2,3,5,7,59,2753]), (147593647,6,[2,3,3,79,271,383]), (763405441,11,[2,2,2,2,2,2,2,3,5,7,79,719]),
   (1526810881,11,[2,2,2,2,2,2,2,2,3,5,7,79,719]), (3053621761,19,[2,2,2,2,2,2,2,2,2,3,5,7,79,719]), (122207539717,2,[2,2,3,3,23,147593647]),
   (10194426321539,2,[2,29,599,7229,40591]), (90955385312569,11,[2,2,2,3,7,107,223,653,34747]), (2283551496024737,3,[2,2,2,2,2,7,10194426321539]),
   (2962780356874321,37,[2,2,2,2,3,3,3,5,41,53,269,443,5297]), (5821144660004417,3,[2,2,2,2,2,2,90955385312569]), (547054927227072258531947,2,[2,19,24107,4886593,122207539717]),
   (2788142024302585555724262358081,14,[2,2,2,2,2,2,3,5,5309,547054927227072258531947])]

private abbrev PrimeEntry := ℕ × ℕ × List ℕ
private def recordedPrimes := primeTable.map Prod.fst

private def primeEntryOK (row : PrimeEntry) : Prop :=
  let p := row.1
  let g := row.2.1
  let fs := row.2.2
  if p≤100 then p.Prime else
    p-1<2^102 ∧ fs.prod=p-1 ∧ mpow p 102 g (p-1)=1 ∧
    ∀ f ∈ fs, f<p ∧ f∈recordedPrimes ∧ mpow p 102 g ((p-1)/f)%p ≠ 1%p

private instance (row : PrimeEntry) : Decidable (primeEntryOK row) := by
  unfold primeEntryOK; dsimp only; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in
private theorem primes_checked : ∀ t ∈ primeTable, primeEntryOK t := by decide +kernel

theorem prime_from_table (p : ℕ) (mem : p∈recordedPrimes) : p.Prime := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    obtain ⟨⟨x,g,fs⟩,row,eq⟩ := List.mem_map.mp mem
    change x=p at eq
    subst x
    have valid := primes_checked _ row
    unfold primeEntryOK at valid
    dsimp only at valid
    split_ifs at valid with small
    · exact valid
    obtain ⟨lim,fac,one,less⟩ := valid
    apply lucas_primality p (g : ZMod p)
    · have calc₁ := mpow_cast (m:=p) 102 g (p-1) lim
      rw [one] at calc₁
      simpa using calc₁.symm
    · intro f hf hd eq
      rw [←fac] at hd
      obtain ⟨v,hv,fv⟩ := hf.prime.dvd_prod_iff.mp hd
      obtain ⟨lt,member,ne⟩ := less v hv
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hf (ih v lt member)).mp fv
      have le := Nat.div_le_self (p-1) f
      have val := mpow_cast (m:=p) 102 g ((p-1)/f) (by omega)
      rw [eq] at val
      apply ne
      simpa [ZMod.val_one_eq_one_mod] using congrArg ZMod.val val

private def terminal (x q : ℕ) : Prop :=
  (q<2224 ∧ q∉([2,3,5,7,19,31,223,607] : List ℕ)) ∨ q=433 ∨
    (q=3 ∧ x≠5) ∨ (q=5 ∧ x≠19) ∨ (q=7 ∧ x≠223) ∨ (q=19 ∧ x≠607)

private def outside (w q : ℕ) : Prop :=
  q≠3967 ∧ q≠w ∧ (q%3≠2 ∨ q%128≠1 ∨ q≤1500000)

private instance (x q : ℕ) : Decidable (terminal x q) := by unfold terminal; infer_instance
private instance (w q : ℕ) : Decidable (outside w q) := by unfold outside; infer_instance

private def pathOK (w x q : ℕ) : List ℕ → Bool
  | [] => decide (terminal x q)
  | y::ys => decide (outside w q ∧ y∈recordedPrimes ∧ 2<y ∧ y∣1+q) && pathOK w q y ys

theorem chain_contradiction {n w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (simple : ∀ q, q.Prime → q∣n → outside w q → 2<q → n.factorization q=1)
    (endcase : ∀ x q, x∈n.primeFactors → q.Prime → 2<q → q∣n →
      terminal x q → ¬q∣1+x^n.factorization x)
    {x q : ℕ} (xp : x∈n.primeFactors) (hq : q.Prime) (q2 : 2<q)
    (div : q∣1+x^n.factorization x) (pa : List ℕ) (ok : pathOK w x q pa=true) : False := by
  have qn : q∣n := ((Nat.coprime_primes hq Nat.prime_two).mpr (by omega)).dvd_of_dvd_mul_left
    (div.trans (component hn xp))
  induction pa generalizing x q with
  | nil =>
    have flag : terminal x q := of_decide_eq_true ok
    exact endcase x q xp hq q2 qn flag div
  | cons r rs ih =>
    simp only [pathOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨out,mem,r2,rd⟩,tailOK⟩ := ok
    have hr := prime_from_table r mem
    have qmem := Nat.mem_primeFactors.mpr ⟨hq,qn,hn.2.ne'⟩
    have pays : r∣1+q^n.factorization q := by rw [simple q hq qn out q2,pow_one]; exact rd
    have rn : r∣n := ((Nat.coprime_primes hr Nat.prime_two).mpr (by omega)).dvd_of_dvd_mul_left
      (pays.trans (component hn qmem))
    exact ih qmem hr r2 pays tailOK rn



private def evidence : List ((ℕ × ℕ) × List ℕ) :=
  [((15391,1),[13]), ((15391,2),[149]), ((15391,4),[337]),
   ((15391,8),[17]), ((15391,16),[93281,3]), ((15391,32),[5821144660004417,3]),
   ((15391,64),[257]), ((15391,128),[14593,7297,41]), ((15619,1),[5]),
   ((15619,2),[17]), ((15619,4),[593]), ((15619,8),[2962780356874321,29]),
   ((15619,16),[193]), ((15619,32),[19777,11]), ((15619,64),[257]),
   ((15619,128),[769]), ((16519,1),[5]), ((16519,2),[136438681,68219341,37]),
   ((16519,4),[281]), ((16519,8),[17]), ((16519,16),[9857,3]),
   ((16651,1),[23]), ((16651,2),[2293,37]), ((16651,4),[17]),
   ((16651,8),[113]), ((16651,16),[2283551496024737,3]), ((16651,32),[3137,3]),
   ((16651,64),[938881,7]), ((16651,128),[257]), ((16651,256),[3053621761,1526810881,763405441,12312991,67]),
   ((17029,1),[5]), ((17029,2),[269]), ((17029,4),[41]),
   ((17029,8),[17]), ((17029,16),[45569,3]), ((17029,32),[257]),
   ((17839,1),[5]), ((17839,2),[73]), ((17839,4),[881]),
   ((17839,8),[17]), ((17839,16),[2788142024302585555724262358081,7]), ((18121,1),[13]),
   ((18121,2),[137]), ((18121,4),[121169,3]), ((18121,8),[97]),
   ((18121,16),[2108929,5]), ((18121,32),[3329,3]), ((18121,64),[2689,5]),
   ((18121,128),[257]), ((18121,256),[9188353,7]), ((21031,1),[11]),
   ((21031,2),[241]), ((21031,4),[17]), ((21031,8),[97]),
   ((22531,1),[43]), ((22531,2),[797]), ((22531,4),[113]),
   ((22531,8),[17]), ((22531,16),[859841,3])]

private def excluded : List (ℕ × ℕ) := evidence.map Prod.fst

private def valid (w d : ℕ) (path : List ℕ) : Prop :=
  match path with
  | [] => False
  | q::rest => q∈recordedPrimes ∧ 2<q ∧ d<4096 ∧ mpow q 12 w d=q-1 ∧ pathOK w w q rest=true

private instance (w d : ℕ) (path : List ℕ) : Decidable (valid w d path) := by
  cases path <;> unfold valid <;> infer_instance

set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem evidence_valid : ∀ t ∈ evidence, valid t.1.1 t.1.2 t.2 := by decide +kernel

set_option maxHeartbeats 2000000 in
/-- Each listed d excludes every valuation of the form d times an odd number. -/
theorem valuation_exclusions {n a z w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ r, r∈({3967,z,w} : Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (zlo : 1500000<z) (z3 : z%3=2) (ha : 64∣a) (seed : z∣2^a+1)
    (wlo : 15292≤w) (three : 3∣n) (five : 5∣n) (seven : 7∣n) (nineteen : 19∣n)
    (d223 : 223∣n) (d607 : 607∣n) (no433 : ¬433∣n)
    (low : ∀ q : ℕ, q.Prime → q∣n → q<2224 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607) :
    ∀ d, (w,d)∈excluded → ∀ t, n.factorization w ≠ d*(2*t+1) := by
  obtain ⟨hz,z2,_⟩ := (supp z).mp (by simp)
  obtain ⟨hw,_,wsq⟩ := (supp w).mp (by simp)
  have wm := Nat.mem_primeFactors.mpr ⟨hw,(dvd_pow_self w (by decide : 2≠0)).trans wsq,hn.2.ne'⟩
  have z128 := seed_divisor_128 hz z2 ha seed
  have zmod : z%128=1 := by
    obtain ⟨u,hu⟩ := z128
    have ez : z=1+128*u := by clear * - hu zlo; omega
    rw [ez,Nat.add_mul_mod_self_left]
  have simpFact {r : ℕ} (hr : r.Prime) (r2 : r≠2) (rd : r∣n) (ne : r≠3967 ∧ r≠z ∧ r≠w) :
      n.factorization r = 1 := by
    have pos := hr.factorization_pos_of_dvd hn.2.ne' rd
    by_contra h
    have inside := (supp r).mpr ⟨hr,r2,(hr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by clear * - pos h; omega)⟩
    simp [ne.1,ne.2.1,ne.2.2] at inside
  have simple (q : ℕ) (hq : q.Prime) (qn : q∣n) (out : outside w q) (q2 : 2<q) :
      n.factorization q=1 := by
    obtain ⟨base,ne,res⟩ := out
    apply simpFact hq (Ne.symm (ne_of_lt q2)) qn
    refine ⟨base,?_,ne⟩
    rintro rfl
    exact res.elim (fun h => h z3) (fun h => h.elim (fun a => a zmod) (Nat.not_le_of_gt zlo))
  have small {q : ℕ} (hq : q.Prime) (q2 : q≠2) (qn : q∣n) (bound : q<3967) :
      n.factorization q=1 := simpFact hq q2 qn (by clear * - bound wlo zlo; omega)
  have uniquePay {x q parent : ℕ} (xp : x∈n.primeFactors)
      (hq : q.Prime) (q2 : q≠2) (qn : q∣n) (ql : q<3967)
      (hp : parent.Prime) (p2 : parent≠2) (pn : parent∣n) (pl : parent<3967)
      (unlike : x≠parent) (pays : q∣1+parent) : ¬q∣1+x^n.factorization x := by
    apply distinct_source hn hq q2 (small hq q2 qn ql) unlike xp
      (Nat.mem_primeFactors.mpr ⟨hp,pn,hn.2.ne'⟩)
    simpa [small hp p2 pn pl] using pays
  have endcase (x q : ℕ) (xp : x∈n.primeFactors) (hq : q.Prime) (q2 : 2<q) (qn : q∣n)
      (terminalCase : terminal x q) : ¬q∣1+x^n.factorization x := by
    rcases terminalCase with ⟨lt,out⟩|rfl|⟨rfl,ne⟩|⟨rfl,ne⟩|⟨rfl,ne⟩|⟨rfl,ne⟩
    · rcases low q hq qn lt with h|h|h|h|h|h|h|h <;> simp [h] at out
    · exact (no433 qn).elim
    · exact uniquePay xp hq (by decide) three (by decide) (by norm_num) (by decide) five (by decide) ne (by decide)
    · exact uniquePay xp hq (by decide) five (by decide) (by norm_num) (by decide) nineteen (by decide) ne (by decide)
    · exact uniquePay xp hq (by decide) seven (by decide) (by norm_num) (by decide) d223 (by decide) ne (by decide)
    · exact uniquePay xp hq (by decide) nineteen (by decide) (by norm_num) (by decide) d607 (by decide) ne (by decide)
  intro d hrow t exp
  obtain ⟨⟨key,pa⟩,row,eq⟩ := List.mem_map.mp hrow
  change key=(w,d) at eq
  subst key
  have good := evidence_valid _ row
  cases pa with
  | nil => exact good
  | cons q rest =>
    obtain ⟨mem,q2,bound,mval,path⟩ := good
    have hq := prime_from_table q mem
    have modval := mpow_cast (m:=q) 12 w d bound
    rw [mval,Nat.cast_sub (Nat.le_of_lt hq.one_lt),ZMod.natCast_self,Nat.cast_one,zero_sub] at modval
    have pay : q∣1+w^n.factorization w := by
      apply cast_minus_one.mpr
      rw [exp,pow_mul,←modval]
      exact (show Odd (2*t+1) from ⟨t,by omega⟩).neg_one_pow
    exact chain_contradiction hn simple endcase wm hq q2 pay rest path

private theorem double_dvd {e d : ℕ} (div : d∣e) (forbidden : ∀ t, e≠d*(2*t+1)) : 2*d∣e := by
  obtain ⟨k,rfl⟩ := div
  have even : k%2=0 := by
    by_contra h
    exact forbidden (k/2) (congrArg (fun i => d*i) (by omega))
  refine ⟨k/2,?_⟩
  calc
    d*k = d*(2*(k/2)) := congrArg (fun i => d*i) (by omega)
    _ = (2*d)*(k/2) := by ring

private theorem power_dvd {w e : ℕ} (reject : ∀ d, (w,d)∈excluded → ∀ t, e≠d*(2*t+1))
    (k : ℕ) (covered : ∀ j<k, (w,2^j)∈excluded) : 2^k∣e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_comm]
    exact double_dvd (ih (fun j hj => covered j (by omega))) (reject _ (covered k (by omega)))

/-- Pairs of w and the guaranteed minimum exponent of 2 in its valuation. -/
private def bounds : List (ℕ × ℕ) :=
  [(15391,8), (15619,8), (16519,5),
   (16651,9), (17029,6), (17839,5),
   (18121,9), (21031,4), (22531,5)]

private theorem coverage : ∀ row ∈ bounds, ∀ j : Fin row.2, (row.1,2^j.val)∈excluded := by
  decide +kernel

/-- Apply this to valuation_exclusions for the original support at n. -/
theorem valuation_bound {w e k : ℕ} (row : (w,k)∈bounds)
    (reject : ∀ d, (w,d)∈excluded → ∀ t, e≠d*(2*t+1)) : 2^k∣e :=
  power_dvd reject k (fun j hj => coverage (w,k) row ⟨j,hj⟩)




set_option maxHeartbeats 2000000 in
/-- The casewise exponent floors follow from the H2 assumptions displayed here. -/
theorem case_bounds {n z w : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ q, q ∈ ({3967, z, w} : Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hz : 2097153 ≤ z) (hz3 : z % 3 = 2)
    (ha : 64 ∣ padicValNat 2 n) (hd : z ∣ 2^(padicValNat 2 n) + 1)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (low : ∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
       q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hw : w ∈ ({15391, 15619, 16651, 17029, 17839, 18121} : Finset ℕ)) :
    priorFloor w ∣ n.factorization w := by
  have table : ∀ x ∈ ({15391,15619,16651,17029,17839,18121} : Finset ℕ),
      let k := if x=15391 ∨ x=15619 then 8 else if x=16651 ∨ x=18121 then 9
               else if x=17029 then 6 else 5
      15292 ≤ x ∧ (x,k) ∈ bounds ∧ priorFloor x = 2^k := by decide +kernel
  obtain ⟨wlo,row,power⟩ := table w hw
  have no433 : ¬433 ∣ n := by
    intro dvd
    have h := low 433 (by norm_num1) dvd (by decide)
    clear * - h
    omega
  have reject := valuation_exclusions hu supp (by clear * - hz; omega) hz3 ha hd wlo h3 h5 h7 h19
    h223 h607 no433 low
  rw [power]
  exact valuation_bound row reject

end NineValuations

/-- Projection from the actual H2 binders of PR #147041 to the prior casewise bound. -/
theorem case_bounds_of_witness : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q) →
    n.factorization 3967 % 2 = 1 → 7 ≤ n.factorization 3967 →
    (∀ d ∈ ({3, 5, 11, 13, 17, 23, 29, 31, 41, 47, 53, 137, 173, 193, 233, 281, 443, 491} : Finset ℕ),
      ¬ d ∣ n.factorization 3967) →
    (∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) →
    64 ∣ padicValNat 2 n → padicValNat 2 n % 4096 ≠ 2048 → padicValNat 2 n % 8192 ≠ 4096 →
    S.card = 3 → 7933 ∣ n → 8191 ∣ n → 16381 ∣ n → 19423 ∣ n →
    n.factorization 7933 = 1 → n.factorization 8191 = 1 → n.factorization 16381 = 1 →
    n.factorization 19423 = 1 →
    ∀ z0 w : ℕ, (S = {3967, z0, w} ∧ z0 % 3 = 2 ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
      Even (n.factorization z0) ∧ 2097153 ≤ z0 ∧
      w ∈ ({15391, 15619, 16651, 17029, 17839, 18121} : Finset ℕ)) → priorFloor w ∣ n.factorization w := by
  intro n hu hn S hS hcap h3 h5 h7 h19 h31 h223 h607 hin hsmall hres hodd hpow
    hforbid hnocross ha h4096 h8192 hcard h7933 h8191 h16381 h19423 e7933 e8191
    e16381 e19423 z w witness
  obtain ⟨hs, hz3, hd, he, hz, hw⟩ := witness
  exact NineValuations.case_bounds hu (hs ▸ hS) hz hz3 ha hd h3 h5 h7 h19 h223 h607 hsmall hw

end Erdos1052PriorBounds

#print axioms Erdos1052PriorBounds.NineValuations.case_bounds
#print axioms Erdos1052PriorBounds.case_bounds_of_witness
