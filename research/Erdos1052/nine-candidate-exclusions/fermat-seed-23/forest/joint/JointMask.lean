import JointForest

/-! Relate the four bits of a six-candidate forest mask to the corresponding
numerical interval and the other forest's mask. -/
namespace Seed23JointMask
open Seed23CutGroups Seed23CutNumerics Seed23CutAccounting UnitaryCut

structure Flag where
  a : Bool
  b : Bool
  c : Bool
  e : Bool
deriving DecidableEq, Fintype

def Flag.idx (m : Flag) := 8*m.a.toNat + 4*m.b.toNat + 2*m.c.toNat + m.e.toNat
def Flag.primes (m : Flag) := choices m.a m.b m.c m.e
def Flag.tab (m : Flag) := boxAt m.a m.b m.c m.e
theorem idx_small : ∀ m : Flag, m.idx<16 := by decide +kernel
theorem bits_apart : ∀ m h : Flag, Disjoint m.primes h.primes → (m.idx &&& h.idx)=0 := by
  decide +kernel
def g (L : Finset ℕ) : ℚ := ∏q∈L,(1+1/(q:ℚ))

private def plist (m : Flag) : List ℕ :=
  (if m.a then [3,5,19,607,19423] else [])++(if m.b then [7,223] else [])++
  (if m.c then [8191,16381] else [])++(if m.e then [7933] else [])
private def allList : List ℕ := [3,5,7,19,31,223,607,7933,8191,16381,19423]
private theorem allD : allList.Nodup := by decide +kernel
private theorem allH : H=allList.toFinset := by decide +kernel

theorem totals : (17448605820327127:ℚ) * g H = 2*17447050509549568 := by
  rw [g,allH,List.prod_toFinset _ allD]
  norm_num [allList]

theorem weights (m : Flag) :
    0 < m.tab.lowerDen ∧ 0 < m.tab.upperDen ∧
    (m.tab.lowerNum:ℚ)/m.tab.lowerDen=g m.primes ∧
    (m.tab.upperNum:ℚ)/m.tab.upperDen=2*g m.primes/g H := by
  have sets : ∀f : Flag, f.primes=(plist f).toFinset ∧ (plist f).Nodup := by decide +kernel
  rw [g,g,allH,List.prod_toFinset _ allD,(sets m).1,List.prod_toFinset _ (sets m).2]
  rcases m with ⟨a,b,c,e⟩
  cases a <;> cases b <;> cases c <;> cases e
  all_goals exact ⟨by decide +kernel,by decide +kernel,by norm_num [Flag.tab,boxAt,boxes,plist],by norm_num [Flag.tab,boxAt,boxes,plist,allList]⟩

private def twoTag (q : ℕ) : ℕ :=
  if q=3 ∨ q=19 then 2 else if q=7 then 3 else if q=31 ∨ q=223 ∨ q=607 ∨ q=19423 then 5
  else if q=8191 then 13 else 1
private def fixedTag (q : ℕ) : ℕ := if q=7933 then 1 else 0

private theorem val_from_powers {p m k : ℕ} (hp : p.Prime) (mp : m≠0)
    (lo : p^k∣m) (hi : ¬p^(k+1)∣m) : m.factorization p=k := by
  rw [hp.pow_dvd_iff_le_factorization mp] at lo hi
  omega

private theorem tags (q : ℕ) (qm : q∈H) :
    (1+q).factorization 2=twoTag q ∧ (1+q).factorization 3967=fixedTag q := by
  simp only [H,Finset.mem_insert,Finset.mem_singleton] at qm
  rcases qm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals constructor <;> apply val_from_powers (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel)

theorem budgets (m : Flag) :
    m.tab.minTwo=1+∑q∈m.primes,(1+q).factorization 2 ∧
    m.tab.min3967=∑q∈m.primes,(1+q).factorization 3967 := by
  have sub : ∀m : Flag,m.primes⊆H := by decide +kernel
  have b : (∑q∈m.primes,(1+q).factorization 2)=∑q∈m.primes,twoTag q :=
    Finset.sum_congr rfl fun q qm => (tags q (sub m qm)).1
  have c : (∑q∈m.primes,(1+q).factorization 3967)=∑q∈m.primes,fixedTag q :=
    Finset.sum_congr rfl fun q qm => (tags q (sub m qm)).2
  rw [b,c]
  exact (by decide +kernel : ∀m : Flag,m.tab.minTwo=1+∑q∈m.primes,twoTag q ∧ m.tab.min3967=∑q∈m.primes,fixedTag q) m

end Seed23JointMask
#print axioms Seed23JointMask.weights
#print axioms Seed23JointMask.budgets
