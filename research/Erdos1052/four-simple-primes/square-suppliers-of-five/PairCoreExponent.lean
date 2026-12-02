import PairDyadic
import CubeClose173

/-! Apply the dyadic square-norm identity to the full 173-square hypotheses. -/

namespace PairDyadic
open Erdos1052CubeData Erdos1052Seven Erdos1052GlobalTwoSquares

/-- In the 173-square case with exactly the two residual bases, the inert
exponent is fixed modulo four by the two bases. -/
theorem pair_exponent {n u s : ℕ} (h : Context n) (hr : 173∈odds n)
    (er : n.factorization 173=2) (pair : residual n={s,u}) (hui : u%4=3) (hss : s%12=1) :
    n.factorization u % 4 =
      ((ordCompl[2] (u+1)) * ((s+1)/2))%4 := by
  have ne : s≠u := by omega
  have od {p : ℕ} (hp : p∈residual n) : Odd (n.factorization p) :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1).2
  have ou := od (p:=u) (by rw [pair]; simp)
  have os := od (p:=s) (by rw [pair]; simp)
  have hn := Nat.not_dvd_ordCompl Nat.prime_two (by omega : u+1≠0)
  have ow : Odd (ordCompl[2] (u+1)) := Nat.not_even_iff_odd.mp fun even =>
    hn (even_iff_two_dvd.mp even)
  have he := forced_cubes h hr er
  have hnorm := cube_residual_norm h.pos h.balance h.simple_core he.1 he.2
  rw [pair, Finset.prod_insert (by simpa using ne), Finset.prod_singleton] at hnorm
  obtain ⟨x,y,hxy⟩ := hnorm
  apply exponent_mod_four hui (by omega) ou os ow
    (Nat.ordProj_mul_ordCompl_eq_self (u+1) 2).symm
  refine ⟨x,y,?_⟩
  change 37767316247224 * (s*(1+s^n.factorization s)*(u*(1+u^n.factorization u))) = _ at hxy
  rw [←hxy]; ring

end PairDyadic

#print axioms PairDyadic.pair_exponent
