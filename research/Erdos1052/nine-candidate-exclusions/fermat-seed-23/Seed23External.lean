import Seed23Donor
import Seed23Outgoing

/-! An odd-multiplicity source for the exceptional component lies outside its
own shift. The prime-extraction argument is reused from Seed23Donor. -/
namespace Seed23External

private theorem prime_two (m : ℕ) (hm : m%3=2) : ∃q, q.Prime ∧ q%3=2 ∧ q∣m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show m≠1 by omega)
    by_cases h : p%3=2
    · exact ⟨p,hp,h,hd⟩
    obtain ⟨u,hu⟩ := hd
    have prod : (p%3*(u%3))%3=2 := by rwa [hu,Nat.mul_mod] at hm
    have one : p%3=1 := by
      by_contra h1
      have : p%3=0 := by omega
      simp [this] at prod
    have u2 : u%3=2 := by simpa [one] using prod
    have lt : u < m := by rw [hu]; exact lt_mul_of_one_lt_left (show 0<u by omega) hp.one_lt
    obtain ⟨q,hq,h2,d⟩ := ih u lt u2
    exact ⟨q,hq,h2,hu ▸ d.trans (dvd_mul_left u p)⟩

private theorem avoid_one_mod_four {n z p : ℕ} (hz : z.Prime) (z2 : z≠2) (z3 : z%3=2)
    (p3 : p%3=1) (pz : Odd ((p+1).factorization z))
    (five : ¬5∣p+1) (shift : p+1∣2*n)
    (uniq : ∀q, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q=z) : p%4≠1 := by
  intro p4
  let u := (p+1)/2
  have ue : p+1=2*u := by dsimp [u]; omega
  have u2 : ¬2∣u := by dsimp [u]; omega
  have u3 : u%3=1 := by omega
  have un : u≠0 := by omega
  have zd2 : ¬z∣2 := fun h => z2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp h)
  have val : (p+1).factorization z=u.factorization z := by
    rw [ue,Nat.factorization_mul (by decide : 2≠0) un,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd zd2,zero_add]
  rw [val] at pz
  let v := u / z^(u.factorization z)
  have dec : z^(u.factorization z)*v=u := Nat.ordProj_mul_ordCompl_eq_self u z
  have zv : ¬z∣v := Nat.not_dvd_ordCompl hz un
  have vd : v∣u := ⟨_,dec.symm.trans (Nat.mul_comm _ _)⟩
  have pow3 : z^(u.factorization z)%3=2 := by
    obtain ⟨a,ha⟩ := pz
    rw [ha, pow_succ, pow_mul, Nat.mul_mod]
    have h : (z^2)%3=1 := by rw [Nat.pow_mod,z3]
    rw [Nat.pow_mod (z^2) a, h,one_pow,z3]
    decide
  have v3 : v%3=2 := by
    have d := congrArg (fun x : ℕ => x%3) dec
    change (z^_*v)%3=u%3 at d
    rw [Nat.mul_mod,pow3,u3] at d
    omega
  obtain ⟨q,hq,q3,d⟩ := prime_two v v3
  have du := d.trans vd
  have ds : q∣p+1 := ue ▸ du.trans (dvd_mul_left u 2)
  have q2 : q≠2 := fun h => u2 (h ▸ du)
  have q5 : q≠5 := fun h => five (h ▸ ds)
  have dn := (hq.dvd_mul.mp (ds.trans shift)).resolve_left
    (fun h => q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
  exact zv ((uniq q hq q2 q5 q3 dn) ▸ d)

/-- A simple supplier with odd multiplicity cannot come from any even power. -/
theorem external_supplier {n w : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ q, q∈({3967,167772161,w}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (ws : w∈({15391,15619,16651,17029,17839,18121}:Finset ℕ))
    (e4 : 4∣n.factorization w) (a4 : 4∣n.factorization 2)
    (bin : 167772161∣2^n.factorization 2+1)
    (evenZ : Even (n.factorization 167772161)) (odd3967 : Odd (n.factorization 3967))
    (uniq : ∀q,q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q=167772161)
    (h19 : 19∣n) :
    ∃ p∈n.primeFactors, n.factorization p=1 ∧ p%4=3 ∧
      Odd ((p+1).factorization 167772161) ∧
      ¬p ∣ (1+167772161^n.factorization 167772161)/2 := by
  classical
  let z : ℕ := 167772161
  let S := (n.primeFactors.erase 2).filter (fun p => n.factorization p=1)
  obtain ⟨sum,_⟩ := Seed23Donor.simple_total hu supp ws e4 a4 bin evenZ odd3967 uniq
  change (∑p∈S,(p+1).factorization z)+1=n.factorization z at sum
  have ex : ∃ p∈S, Odd ((p+1).factorization z) := by
    by_contra! all
    have ev : Even (∑p∈S,(p+1).factorization z) := by
      apply Finset.even_sum
      intro p h
      simpa using all p h
    obtain ⟨a,ha⟩ := evenZ
    change n.factorization z=_ at ha
    obtain ⟨b,hb⟩ := ev
    omega
  obtain ⟨p,pm,odd⟩ := ex
  obtain ⟨pm,simple⟩ := Finset.mem_filter.mp pm
  obtain ⟨p2,pn⟩ := Finset.mem_erase.mp pm
  have zprime := ((supp z).mp (by simp [z])).1
  have pprime := Nat.prime_of_mem_primeFactors pn
  have positive : 0<(p+1).factorization z := by obtain ⟨b,hb⟩ := odd; omega
  have zd := (Nat.Prime.dvd_iff_one_le_factorization zprime (by omega : p+1≠0)).mpr positive
  have big : 167772161≤p+1 := Nat.le_of_dvd (by omega) zd
  have wz : 20<w := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at ws
    rcases ws with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have pz : p≠z := by
    intro eq
    subst p
    exact zprime.not_dvd_one ((Nat.dvd_add_right (dvd_refl z)).mp zd)
  have p3 : p%3=1 := by
    have ntwo : p%3≠2 := fun h => pz (uniq p pprime p2 (by omega) h (Nat.dvd_of_mem_primeFactors pn))
    have nzero : p%3≠0 := fun h => (show p≠3 by omega)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pprime).mp (Nat.dvd_iff_mod_eq_zero.mpr h)).symm
    omega
  obtain ⟨hn,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.ne'] at bal
  have shift : p+1∣2*n := by
    have h := Finset.dvd_prod_of_mem (fun i : ℕ => 1+i^n.factorization i) pn
    simpa [bal,simple,add_comm 1 p] using h
  have exclude (q : ℕ) (hq : q.Prime) (q2 : q≠2) (small : q≤19) : ¬q^2∣n := by
    intro d
    have h := (supp q).mpr ⟨hq,q2,d⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    omega
  have n19 := Nat.mem_primeFactors.mpr ⟨(by norm_num1 : Nat.Prime 19),h19,hn.ne'⟩
  have e19 : n.factorization 19=1 := by
    have hp : Nat.Prime 19 := by norm_num1
    have pos := hp.factorization_pos_of_dvd hn.ne' h19
    have cap := mt (hp.pow_dvd_iff_le_factorization hn.ne').mpr (exclude 19 hp (by decide) (by decide))
    omega
  have five : ¬5∣p+1 := by
    intro d
    have both := Finset.prod_dvd_prod_of_subset _ _ (fun i : ℕ => 1+i^n.factorization i)
      (show ({p,19}:Finset ℕ) ⊆ n.primeFactors from Finset.insert_subset pn (Finset.singleton_subset_iff.mpr n19))
    rw [Finset.prod_pair (by omega : p≠19),bal,e19,simple,pow_one,pow_one,add_comm 1 p] at both
    have sq := (Nat.mul_dvd_mul d (by decide : 5∣1+19)).trans both
    exact exclude 5 (by decide) (by decide) (by decide)
      (((by decide : Nat.Coprime 25 2)).dvd_of_dvd_mul_left sq)
  have none := avoid_one_mod_four zprime (by decide) (by decide) p3 odd five shift uniq
  have po := pprime.odd_of_ne_two p2
  have p4 : p%4=3 := by obtain ⟨v,hv⟩ := po; omega
  refine ⟨p,pn,simple,p4,odd,?_⟩
  intro inM
  obtain ⟨_,_,_,all⟩ := Seed23Outgoing.outgoing hu supp ws uniq evenZ
  have h := (all p pprime inM).2.1
  omega

end Seed23External
#print axioms Seed23External.external_supplier
