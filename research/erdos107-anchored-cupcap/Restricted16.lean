import Mathlib

/-!
An anchored sixteen-label cup-cap obstruction. Only the input clauses occurring
in this certificate are required. Each comes from a four-label packet, from
the exclusion of an explicit witness, or from a specified sign. Reverse unit
propagation is checked one derived clause at a time. The theorem below uses
a certificate for the left negative chain and the central 1000 packet. It uses
109 clauses on 91 distinct quadruples, 252 cups, 139 caps, 399 joined
configurations and five fixed signs. The 839 derivations below check the contradiction.

The general 17-point signature theorem is due to Szekeres and Peters
(doi:10.1017/S144618110000300X). Project PR #106479 by @i-kacba uses a
different propagation certificate for the two-positive-turn sibling. The
restricted clause family and derivation here were generated independently.

Credit: @DanielZagaynov
-/

open Std.Sat
namespace AnchoredSignature16

abbrev Coloring := Fin 16 → Fin 16 → Fin 16 → Bool
-- Four hexadecimal digits encode the four zero-based labels.
def tested : List Nat := [
  0x123, 0x459, 0x467, 0x469, 0x49a, 0x49b, 0x49c, 0x567,
  0x56b, 0x1236, 0x127a, 0x2356, 0x237a, 0x2569, 0x2678, 0x2679,
  0x2689, 0x269a, 0x3569, 0x3579, 0x3678, 0x3679, 0x367a, 0x3689,
  0x39ab, 0x39ad, 0x39bd, 0x39cd, 0x459a, 0x459b, 0x4679, 0x467b,
  0x49ab, 0x49ac, 0x49ad, 0x49bc, 0x49bd, 0x49cd, 0x4abc, 0x5678,
  0x5679, 0x579a, 0x6789, 0x678a, 0x678b, 0x67ab, 0x68ab, 0x68bc,
  0x68bd, 0x68cd, 0x6acd, 0x6bcd, 0x789a, 0x789b, 0x789c, 0x789d,
  0x789e, 0x789f, 0x78ab, 0x78bc, 0x79ab, 0x79ac, 0x79bc, 0x79bd,
  0x79cd, 0x79de, 0x7abc, 0x7abd, 0x7acd, 0x7ade, 0x7bcd, 0x89ab,
  0x89bd, 0x89cd, 0x89de, 0x8abc, 0x8abd, 0x8acd, 0x8bcd, 0x9abc,
  0x9abd, 0x9acd, 0x9ace, 0x9ade, 0x9bcd, 0x9bde, 0xabcd, 0xabde,
  0xacde, 0xbcde, 0xbcef]

def code (a b c d : Fin 16) : Nat := 4096*a.val+256*b.val+16*c.val+d.val

/-- Monotonicity is required on the 91 listed quadruples only. -/
def PacketOn (h : Coloring) : Prop := ∀ a b c d, code a b c d ∈ tested → a<b → b<c → c<d →
  (h a b c = h a b d ∧ h a b d = h a c d) ∨
  (h a b c = h a b d ∧ h a c d = h b c d) ∨
  (h a b d = h a c d ∧ h a c d = h b c d)
def Shape (h : Coloring) : Prop :=
  (∃ a b c d e, a<b ∧ b<c ∧ c<d ∧ d<e ∧
     h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
  (∃ a b c d e f, a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f ∧
     h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
  (∃ a b x y u v, a<x ∧ x<y ∧ y<b ∧ a<u ∧ u<v ∧ v<b ∧
     h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
  (∃ a b x u v w, a<x ∧ x<b ∧ a<u ∧ u<v ∧ v<w ∧ w<b ∧
     h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)

private def ix (a b c : Fin 16) : Nat := 256*a.val+16*b.val+c.val
private def unpack (n : Nat) : Fin 16 := ⟨n%16,Nat.mod_lt _ (by decide)⟩
private def assignment (h : Coloring) (n : Nat) : Bool :=
  h (unpack (n/256)) (unpack (n/16)) (unpack n)
@[simp] private theorem assignment_ix (h : Coloring) (a b c : Fin 16) :
    assignment h (ix a b c) = h a b c := by
  unfold assignment
  congr 1 <;> apply Fin.ext <;> simp only [unpack,ix] <;> omega

private inductive Rule where
  | p00 (a b c d : Fin 16)
  | p01 (a b c d : Fin 16)
  | p10 (a b c d : Fin 16)
  | p11 (a b c d : Fin 16)
  | p20 (a b c d : Fin 16)
  | p21 (a b c d : Fin 16)
  | p30 (a b c d : Fin 16)
  | p31 (a b c d : Fin 16)
  | cu (a b c d e : Fin 16)
  | ca (a b c d e f : Fin 16)
  | jj (a b x y u v : Fin 16)
  | jk (a b x u v w : Fin 16)
  | f0
  | f1
  | f2
  | f3
  | f4
  | f5

private def fallback : CNF.Clause Nat := [(0,true),(0,false)]
private theorem fallback_ok (v : Nat → Bool) : fallback.eval v = true := by
  cases hv : v 0 <;> simp [fallback, CNF.Clause.eval, hv]
private def clause : Rule → CNF.Clause Nat
  | .p00 a b c d => if code a b c d ∈ tested ∧ a<b ∧ b<c ∧ c<d then [((ix a b c), false), ((ix a b d), true), ((ix a c d), false)] else fallback
  | .p01 a b c d => if code a b c d ∈ tested ∧ a<b ∧ b<c ∧ c<d then [((ix a b c), true), ((ix a b d), false), ((ix a c d), true)] else fallback
  | .p10 a b c d => if code a b c d ∈ tested ∧ a<b ∧ b<c ∧ c<d then [((ix a b c), false), ((ix a b d), true), ((ix b c d), false)] else fallback
  | .p11 a b c d => if code a b c d ∈ tested ∧ a<b ∧ b<c ∧ c<d then [((ix a b c), true), ((ix a b d), false), ((ix b c d), true)] else fallback
  | .p20 a b c d => if code a b c d ∈ tested ∧ a<b ∧ b<c ∧ c<d then [((ix a b c), false), ((ix a c d), true), ((ix b c d), false)] else fallback
  | .p21 a b c d => if code a b c d ∈ tested ∧ a<b ∧ b<c ∧ c<d then [((ix a b c), true), ((ix a c d), false), ((ix b c d), true)] else fallback
  | .p30 a b c d => if code a b c d ∈ tested ∧ a<b ∧ b<c ∧ c<d then [((ix a b d), false), ((ix a c d), true), ((ix b c d), false)] else fallback
  | .p31 a b c d => if code a b c d ∈ tested ∧ a<b ∧ b<c ∧ c<d then [((ix a b d), true), ((ix a c d), false), ((ix b c d), true)] else fallback
  | .cu a b c d e => if a<b ∧ b<c ∧ c<d ∧ d<e then [((ix a b c), false), ((ix b c d), false), ((ix c d e), false)] else fallback
  | .ca a b c d e f => if a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f then [((ix a b c), true), ((ix b c d), true), ((ix c d e), true), ((ix d e f), true)] else fallback
  | .jj a b x y u v => if a<x ∧ x<y ∧ y<b ∧ a<u ∧ u<v ∧ v<b then [((ix a x y), false), ((ix x y b), false), ((ix a u v), true), ((ix u v b), true)] else fallback
  | .jk a b x u v w => if a<x ∧ x<b ∧ a<u ∧ u<v ∧ v<w ∧ w<b then [((ix a x b), false), ((ix a u v), true), ((ix u v w), true), ((ix v w b), true)] else fallback
  | .f0 => [((ix 6 7 8), true)]
  | .f1 => [((ix 6 7 9), false)]
  | .f2 => [((ix 7 8 9), false)]
  | .f3 => [((ix 0 1 2), false)]
  | .f4 => [((ix 1 2 3), false)]
  | .f5 => [((ix 2 3 4), false)]

private theorem clauses_sound (h : Coloring) (hp : PacketOn h) (hn : ¬ Shape h)
    (f0 : h 6 7 8 = true)
    (f1 : h 6 7 9 = false)
    (f2 : h 7 8 9 = false)
    (f3 : h 0 1 2 = false)
    (f4 : h 1 2 3 = false)
    (f5 : h 2 3 4 = false)
    (r : Rule) : (clause r).eval (assignment h) = true := by
  cases r with
  | p00 a b c d =>
    simp only [clause]
    split
    next hg =>
      obtain ⟨hm, o0, o1, o2⟩ := hg
      have hh := hp a b c d hm o0 o1 o2
      simp only [CNF.Clause.eval_cons, CNF.Clause.eval_nil, assignment_ix, Bool.or_false]
      grind
    next => exact fallback_ok _
  | p01 a b c d =>
    simp only [clause]
    split
    next hg =>
      obtain ⟨hm, o0, o1, o2⟩ := hg
      have hh := hp a b c d hm o0 o1 o2
      simp only [CNF.Clause.eval_cons, CNF.Clause.eval_nil, assignment_ix, Bool.or_false]
      grind
    next => exact fallback_ok _
  | p10 a b c d =>
    simp only [clause]
    split
    next hg =>
      obtain ⟨hm, o0, o1, o2⟩ := hg
      have hh := hp a b c d hm o0 o1 o2
      simp only [CNF.Clause.eval_cons, CNF.Clause.eval_nil, assignment_ix, Bool.or_false]
      grind
    next => exact fallback_ok _
  | p11 a b c d =>
    simp only [clause]
    split
    next hg =>
      obtain ⟨hm, o0, o1, o2⟩ := hg
      have hh := hp a b c d hm o0 o1 o2
      simp only [CNF.Clause.eval_cons, CNF.Clause.eval_nil, assignment_ix, Bool.or_false]
      grind
    next => exact fallback_ok _
  | p20 a b c d =>
    simp only [clause]
    split
    next hg =>
      obtain ⟨hm, o0, o1, o2⟩ := hg
      have hh := hp a b c d hm o0 o1 o2
      simp only [CNF.Clause.eval_cons, CNF.Clause.eval_nil, assignment_ix, Bool.or_false]
      grind
    next => exact fallback_ok _
  | p21 a b c d =>
    simp only [clause]
    split
    next hg =>
      obtain ⟨hm, o0, o1, o2⟩ := hg
      have hh := hp a b c d hm o0 o1 o2
      simp only [CNF.Clause.eval_cons, CNF.Clause.eval_nil, assignment_ix, Bool.or_false]
      grind
    next => exact fallback_ok _
  | p30 a b c d =>
    simp only [clause]
    split
    next hg =>
      obtain ⟨hm, o0, o1, o2⟩ := hg
      have hh := hp a b c d hm o0 o1 o2
      simp only [CNF.Clause.eval_cons, CNF.Clause.eval_nil, assignment_ix, Bool.or_false]
      grind
    next => exact fallback_ok _
  | p31 a b c d =>
    simp only [clause]
    split
    next hg =>
      obtain ⟨hm, o0, o1, o2⟩ := hg
      have hh := hp a b c d hm o0 o1 o2
      simp only [CNF.Clause.eval_cons, CNF.Clause.eval_nil, assignment_ix, Bool.or_false]
      grind
    next => exact fallback_ok _
  | cu a b c d e =>
    simp only [clause]
    split
    next hg =>
      obtain ⟨o0, o1, o2, o3⟩ := hg
      have hh : ¬ (h a b c = true ∧ h b c d = true ∧ h c d e = true) := by
        intro hbad
        apply hn
        left
        exact ⟨a, b, c, d, e, o0, o1, o2, o3, hbad⟩
      simp only [CNF.Clause.eval_cons, CNF.Clause.eval_nil, assignment_ix, Bool.or_false]
      grind
    next => exact fallback_ok _
  | ca a b c d e f =>
    simp only [clause]
    split
    next hg =>
      obtain ⟨o0, o1, o2, o3, o4⟩ := hg
      have hh : ¬ (h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) := by
        intro hbad
        apply hn
        right
        left
        exact ⟨a, b, c, d, e, f, o0, o1, o2, o3, o4, hbad⟩
      simp only [CNF.Clause.eval_cons, CNF.Clause.eval_nil, assignment_ix, Bool.or_false]
      grind
    next => exact fallback_ok _
  | jj a b x y u v =>
    simp only [clause]
    split
    next hg =>
      obtain ⟨o0, o1, o2, o3, o4, o5⟩ := hg
      have hh : ¬ (h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) := by
        intro hbad
        apply hn
        right
        right
        left
        exact ⟨a, b, x, y, u, v, o0, o1, o2, o3, o4, o5, hbad⟩
      simp only [CNF.Clause.eval_cons, CNF.Clause.eval_nil, assignment_ix, Bool.or_false]
      grind
    next => exact fallback_ok _
  | jk a b x u v w =>
    simp only [clause]
    split
    next hg =>
      obtain ⟨o0, o1, o2, o3, o4, o5⟩ := hg
      have hh : ¬ (h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false) := by
        intro hbad
        apply hn
        right
        right
        right
        exact ⟨a, b, x, u, v, w, o0, o1, o2, o3, o4, o5, hbad⟩
      simp only [CNF.Clause.eval_cons, CNF.Clause.eval_nil, assignment_ix, Bool.or_false]
      grind
    next => exact fallback_ok _
  | f0 =>
    simp [clause, CNF.Clause.eval, f0]
  | f1 =>
    simp [clause, CNF.Clause.eval, f1]
  | f2 =>
    simp [clause, CNF.Clause.eval, f2]
  | f3 =>
    simp [clause, CNF.Clause.eval, f3]
  | f4 =>
    simp [clause, CNF.Clause.eval, f4]
  | f5 =>
    simp [clause, CNF.Clause.eval, f5]


private abbrev Lit := Nat × Bool
private abbrev Cl := List Lit

private def isConflict (known : Cl) (hints : List Cl) : Bool :=
  match hints with
  | [] => false
  | c :: tail =>
    match c.filter (fun t => !known.contains t) with
    | [] => true
    | [lit] => isConflict ((lit.1, !lit.2) :: known) tail
    | _ => false

private inductive Verified (v : Nat → Bool) : List Cl → Prop where
  | nil : Verified v []
  | cons {c cs} : CNF.Clause.eval v c = true → Verified v cs → Verified v (c :: cs)

private theorem contradiction_of_conflict {v : Nat → Bool} {hints : List Cl}
    (hh : Verified v hints) (known : Cl) (hk : ∀ l ∈ known, v l.1 ≠ l.2)
    (hok : isConflict known hints = true) : False := by
  induction hh generalizing known with
  | nil => simp [isConflict] at hok
  | @cons c cs hc _ ih =>
    obtain ⟨⟨a,b⟩, hl, hval⟩ := List.any_eq_true.mp hc
    have hval' : v a = b := by simpa using hval
    let rest := c.filter (fun t => !known.contains t)
    have hmem : (a,b) ∈ rest := by
      apply List.mem_filter.mpr
      exact ⟨hl, by simpa using (show (a,b) ∉ known from fun h => hk _ h hval')⟩
    cases he : rest with
    | nil => simp [he] at hmem
    | cons head tail =>
      cases tail with
      | nil =>
        have heq : (a,b) = head := by simpa [he] using hmem
        subst head
        apply ih (((a,!b) : Lit) :: known)
        · intro l hl
          rcases List.mem_cons.mp hl with h | h
          · subst l
            simp [hval']
          · exact hk _ h
        · change c.filter (fun t => !known.contains t) = _ at he
          simpa only [isConflict, he] using hok
      | cons x xs =>
        change c.filter (fun t => !known.contains t) = _ at he
        simp only [isConflict,he, Bool.false_eq_true] at hok

private theorem infer_clause {v : Nat → Bool} {hints : List Cl} {c : Cl}
    (hh : Verified v hints) (ok : isConflict c hints = true) : CNF.Clause.eval v c = true := by
  by_contra hf
  apply contradiction_of_conflict hh c _ ok
  intro l hl h
  apply hf
  exact List.any_eq_true.mpr ⟨l, hl, by simp [h]⟩


section Certificate
variable (v : Nat → Bool) (basis : ∀ r : Rule, (clause r).eval v = true)
include basis
private theorem derived0 : CNF.Clause.eval v [(1930,false),(2219,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.cu 6 7 8 10 11)) .nil))
    (by decide +kernel)

private theorem derived1 : CNF.Clause.eval v [(1932,false),(2254,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.cu 6 7 8 12 14)) .nil))
    (by decide +kernel)

private theorem derived2 : CNF.Clause.eval v [(1658,true),(1930,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.p10 6 7 8 10)) .nil))
    (by decide +kernel)

private theorem derived3 : CNF.Clause.eval v [(615,false),(1931,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.cu 2 6 7 8 11)) .nil))
    (by decide +kernel)

private theorem derived4 : CNF.Clause.eval v [(871,false),(1930,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.cu 3 6 7 8 10)) .nil))
    (by decide +kernel)

private theorem derived5 : CNF.Clause.eval v [(1931,false),(2238,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.cu 6 7 8 11 14)) .nil))
    (by decide +kernel)

private theorem derived6 : CNF.Clause.eval v [(1657,true),(1929,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.p10 6 7 8 9)) .nil))
    (by decide +kernel)

private theorem derived7 : CNF.Clause.eval v [(871,false),(1932,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.cu 3 6 7 8 12)) .nil))
    (by decide +kernel)

private theorem derived8 : CNF.Clause.eval v [(1929,false)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (derived6 v basis) .nil))
    (by decide +kernel)

private theorem derived9 : CNF.Clause.eval v [(1673,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.f1)) (.cons (basis (.p00 6 7 8 9)) .nil)))
    (by decide +kernel)

private theorem derived10 : CNF.Clause.eval v [(615,false),(1930,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.cu 2 6 7 8 10)) .nil))
    (by decide +kernel)

private theorem derived11 : CNF.Clause.eval v [(70,true),(1127,true),(1950,true)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (basis (.ca 0 4 6 7 9 14)) .nil))
    (by decide +kernel)

private theorem derived12 : CNF.Clause.eval v [(615,false),(1932,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.cu 2 6 7 8 12)) .nil))
    (by decide +kernel)

private theorem derived13 : CNF.Clause.eval v [(310,false),(871,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.cu 1 3 6 7 8)) .nil))
    (by decide +kernel)

private theorem derived14 : CNF.Clause.eval v [(1933,false),(2270,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.cu 6 7 8 13 14)) .nil))
    (by decide +kernel)

private theorem derived15 : CNF.Clause.eval v [(70,true),(1127,true),(1948,true)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (basis (.ca 0 4 6 7 9 12)) .nil))
    (by decide +kernel)

private theorem derived16 : CNF.Clause.eval v [(1659,true),(1931,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.p10 6 7 8 11)) .nil))
    (by decide +kernel)

private theorem derived17 : CNF.Clause.eval v [(566,false),(871,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.cu 2 3 6 7 8)) .nil))
    (by decide +kernel)

private theorem derived18 : CNF.Clause.eval v [(1930,false),(2220,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.cu 6 7 8 10 12)) .nil))
    (by decide +kernel)

private theorem derived19 : CNF.Clause.eval v [(294,false),(615,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.cu 1 2 6 7 8)) .nil))
    (by decide +kernel)

private theorem derived20 : CNF.Clause.eval v [(291,true),(568,true),(905,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.ca 0 1 2 3 8 9)) .nil))
    (by decide +kernel)

private theorem derived21 : CNF.Clause.eval v [(598,false),(1383,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.cu 2 5 6 7 8)) .nil))
    (by decide +kernel)

private theorem derived22 : CNF.Clause.eval v [(871,true),(873,false)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (basis (.p11 3 6 7 9)) .nil))
    (by decide +kernel)

private theorem derived23 : CNF.Clause.eval v [(291,true),(842,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f5)) (.cons (basis (.ca 0 1 2 3 4 10)) .nil)))
    (by decide +kernel)

private theorem derived24 : CNF.Clause.eval v [(291,true),(565,true),(854,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.ca 0 1 2 3 5 6)) .nil))
    (by decide +kernel)

private theorem derived25 : CNF.Clause.eval v [(291,true),(845,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f5)) (.cons (basis (.ca 0 1 2 3 4 13)) .nil)))
    (by decide +kernel)

private theorem derived26 : CNF.Clause.eval v [(35,false),(291,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.p21 0 1 2 3)) .nil))
    (by decide +kernel)

private theorem derived27 : CNF.Clause.eval v [(20,false),(291,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f5)) (.cons (basis (.jk 0 4 1 1 2 3)) .nil)))
    (by decide +kernel)

private theorem derived28 : CNF.Clause.eval v [(844,false),(871,true),(1948,true)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (basis (.jk 3 12 4 6 7 9)) .nil))
    (by decide +kernel)

private theorem derived29 : CNF.Clause.eval v [(291,true),(838,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f5)) (.cons (basis (.ca 0 1 2 3 4 6)) .nil)))
    (by decide +kernel)

private theorem derived30 : CNF.Clause.eval v [(1930,false),(2221,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.cu 6 7 8 10 13)) .nil))
    (by decide +kernel)

private theorem derived31 : CNF.Clause.eval v [(291,true),(566,true),(875,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.ca 0 1 2 3 6 11)) .nil))
    (by decide +kernel)

private theorem derived32 : CNF.Clause.eval v [(294,true),(616,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (derived9 v basis) (.cons (basis (.ca 0 1 2 6 8 9)) .nil)))
    (by decide +kernel)

private theorem derived33 : CNF.Clause.eval v [(1949,false),(2205,true)] = true :=
  infer_clause
    (.cons (derived8 v basis) (.cons (basis (.p21 7 8 9 13)) .nil))
    (by decide +kernel)

private theorem derived34 : CNF.Clause.eval v [(73,false),(296,true),(649,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.jk 0 9 4 1 2 8)) .nil))
    (by decide +kernel)

private theorem derived35 : CNF.Clause.eval v [(615,false),(616,true)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.p10 2 6 7 8)) .nil))
    (by decide +kernel)

private theorem derived36 : CNF.Clause.eval v [(1950,false),(2206,true)] = true :=
  infer_clause
    (.cons (derived8 v basis) (.cons (basis (.p21 7 8 9 14)) .nil))
    (by decide +kernel)

private theorem derived37 : CNF.Clause.eval v [(841,false),(854,true),(1383,true)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (basis (.jk 3 9 4 5 6 7)) .nil))
    (by decide +kernel)

private theorem derived38 : CNF.Clause.eval v [(871,true),(889,false)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (basis (.p21 3 6 7 9)) .nil))
    (by decide +kernel)

private theorem derived39 : CNF.Clause.eval v [(291,true),(566,true),(874,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.ca 0 1 2 3 6 10)) .nil))
    (by decide +kernel)

private theorem derived40 : CNF.Clause.eval v [(871,false),(1931,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.cu 3 6 7 8 11)) .nil))
    (by decide +kernel)

private theorem derived41 : CNF.Clause.eval v [(54,false),(874,false),(298,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.jj 0 10 3 6 1 2)) .nil))
    (by decide +kernel)

private theorem derived42 : CNF.Clause.eval v [(617,true),(633,false)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (basis (.p31 2 6 7 9)) .nil))
    (by decide +kernel)

private theorem derived43 : CNF.Clause.eval v [(846,false),(871,true),(1950,true)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (basis (.jk 3 14 4 6 7 9)) .nil))
    (by decide +kernel)

private theorem derived44 : CNF.Clause.eval v [(70,false),(291,true),(566,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.jk 0 6 4 1 2 3)) .nil))
    (by decide +kernel)

private theorem derived45 : CNF.Clause.eval v [(1931,false),(2237,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.cu 6 7 8 11 13)) .nil))
    (by decide +kernel)

private theorem derived46 : CNF.Clause.eval v [(1951,false),(2207,true)] = true :=
  infer_clause
    (.cons (derived8 v basis) (.cons (basis (.p21 7 8 9 15)) .nil))
    (by decide +kernel)

private theorem derived47 : CNF.Clause.eval v [(617,true),(649,false)] = true :=
  infer_clause
    (.cons (derived9 v basis) (.cons (basis (.p31 2 6 8 9)) .nil))
    (by decide +kernel)

private theorem derived48 : CNF.Clause.eval v [(291,true),(843,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f5)) (.cons (basis (.ca 0 1 2 3 4 11)) .nil)))
    (by decide +kernel)

private theorem derived49 : CNF.Clause.eval v [(69,true),(1111,true),(1400,true)] = true :=
  infer_clause
    (.cons (derived8 v basis) (.cons (basis (.ca 0 4 5 7 8 9)) .nil))
    (by decide +kernel)

private theorem derived50 : CNF.Clause.eval v [(843,false),(871,true),(1947,true)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (basis (.jk 3 11 4 6 7 9)) .nil))
    (by decide +kernel)

private theorem derived51 : CNF.Clause.eval v [(75,false),(291,true),(571,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.jk 0 11 4 1 2 3)) .nil))
    (by decide +kernel)

private theorem derived52 : CNF.Clause.eval v [(871,false),(872,true)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.p10 3 6 7 8)) .nil))
    (by decide +kernel)

private theorem derived53 : CNF.Clause.eval v [(1383,false),(1400,true)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.p20 5 6 7 8)) .nil))
    (by decide +kernel)

private theorem derived54 : CNF.Clause.eval v [(615,true),(633,false)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (basis (.p21 2 6 7 9)) .nil))
    (by decide +kernel)

private theorem derived55 : CNF.Clause.eval v [(1383,true),(1401,false)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (basis (.p21 5 6 7 9)) .nil))
    (by decide +kernel)

private theorem derived56 : CNF.Clause.eval v [(73,false),(54,true),(871,true)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (basis (.jk 0 9 4 3 6 7)) .nil))
    (by decide +kernel)

private theorem derived57 : CNF.Clause.eval v [(70,true),(1127,true),(1951,true)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (basis (.ca 0 4 6 7 9 15)) .nil))
    (by decide +kernel)

private theorem derived58 : CNF.Clause.eval v [(73,false),(295,true),(633,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.jk 0 9 4 1 2 7)) .nil))
    (by decide +kernel)

private theorem derived59 : CNF.Clause.eval v [(1383,false),(1931,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.cu 5 6 7 8 11)) .nil))
    (by decide +kernel)

private theorem derived60 : CNF.Clause.eval v [(53,false),(854,false),(294,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.jj 0 6 3 5 1 2)) .nil))
    (by decide +kernel)

private theorem derived61 : CNF.Clause.eval v [(54,false),(872,false),(296,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.jj 0 8 3 6 1 2)) .nil))
    (by decide +kernel)

private theorem derived62 : CNF.Clause.eval v [(89,false),(70,true),(1127,true)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (basis (.jk 0 9 5 4 6 7)) .nil))
    (by decide +kernel)

private theorem derived63 : CNF.Clause.eval v [(70,true),(1127,true),(1949,true)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (basis (.ca 0 4 6 7 9 13)) .nil))
    (by decide +kernel)

private theorem derived64 : CNF.Clause.eval v [(291,true),(841,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f5)) (.cons (basis (.ca 0 1 2 3 4 9)) .nil)))
    (by decide +kernel)

private theorem derived65 : CNF.Clause.eval v [(70,true),(1127,true),(1947,true)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (basis (.ca 0 4 6 7 9 11)) .nil))
    (by decide +kernel)

private theorem derived66 : CNF.Clause.eval v [(837,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (basis (.f5)) (.cons (basis (.f3)) (.cons (basis (.ca 0 1 2 3 4 5)) .nil))))
    (by decide +kernel)

private theorem derived67 : CNF.Clause.eval v [(846,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (basis (.f5)) (.cons (basis (.f3)) (.cons (basis (.ca 0 1 2 3 4 14)) .nil))))
    (by decide +kernel)

private theorem derived68 : CNF.Clause.eval v [(847,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (basis (.f5)) (.cons (basis (.f3)) (.cons (basis (.ca 0 1 2 3 4 15)) .nil))))
    (by decide +kernel)

private theorem derived69 : CNF.Clause.eval v [(842,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (derived23 v basis) .nil))
    (by decide +kernel)

private theorem derived70 : CNF.Clause.eval v [(845,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (derived25 v basis) .nil))
    (by decide +kernel)

private theorem derived71 : CNF.Clause.eval v [(35,false)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (derived26 v basis) .nil))
    (by decide +kernel)

private theorem derived72 : CNF.Clause.eval v [(20,false)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (derived27 v basis) .nil))
    (by decide +kernel)

private theorem derived73 : CNF.Clause.eval v [(838,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (derived29 v basis) .nil))
    (by decide +kernel)

private theorem derived74 : CNF.Clause.eval v [(843,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (derived48 v basis) .nil))
    (by decide +kernel)

private theorem derived75 : CNF.Clause.eval v [(841,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (derived64 v basis) .nil))
    (by decide +kernel)

private theorem derived76 : CNF.Clause.eval v [(1127,false)] = true :=
  infer_clause
    (.cons (derived73 v basis) (.cons (basis (.f0)) (.cons (basis (.cu 3 4 6 7 8)) .nil)))
    (by decide +kernel)

private theorem derived77 : CNF.Clause.eval v [(1129,false)] = true :=
  infer_clause
    (.cons (derived76 v basis) (.cons (basis (.f1)) (.cons (basis (.p11 4 6 7 9)) .nil)))
    (by decide +kernel)

private theorem derived78 : CNF.Clause.eval v [(326,true)] = true :=
  infer_clause
    (.cons (derived76 v basis) (.cons (derived72 v basis) (.cons (basis (.f1)) (.cons (basis (.ca 0 1 4 6 7 9)) .nil))))
    (by decide +kernel)

private theorem derived79 : CNF.Clause.eval v [(888,true),(1930,true),(2222,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.jk 3 14 4 7 8 10)) .nil))
    (by decide +kernel)

private theorem derived80 : CNF.Clause.eval v [(1195,false),(888,true),(1931,true)] = true :=
  infer_clause
    (.cons (derived69 v basis) (.cons (basis (.jj 3 11 4 10 7 8)) .nil))
    (by decide +kernel)

private theorem derived81 : CNF.Clause.eval v [(73,false),(294,true),(617,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.jk 0 9 4 1 2 6)) .nil))
    (by decide +kernel)

private theorem derived82 : CNF.Clause.eval v [(890,true),(1963,true),(2749,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (basis (.jk 3 13 4 7 10 11)) .nil))
    (by decide +kernel)

private theorem derived83 : CNF.Clause.eval v [(839,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f4)) (.cons (basis (.f5)) (.cons (basis (.ca 0 1 2 3 4 7)) .nil))))
    (by decide +kernel)

private theorem derived84 : CNF.Clause.eval v [(922,true),(2476,true),(2765,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (basis (.jk 3 13 4 9 10 12)) .nil))
    (by decide +kernel)

private theorem derived85 : CNF.Clause.eval v [(844,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f4)) (.cons (basis (.f5)) (.cons (basis (.ca 0 1 2 3 4 12)) .nil))))
    (by decide +kernel)

private theorem derived86 : CNF.Clause.eval v [(1932,false),(2253,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.cu 6 7 8 12 13)) .nil))
    (by decide +kernel)

private theorem derived87 : CNF.Clause.eval v [(857,true),(1434,true),(2478,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.jk 3 14 4 5 9 10)) .nil))
    (by decide +kernel)

private theorem derived88 : CNF.Clause.eval v [(73,false),(569,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f4)) (.cons (basis (.jk 0 9 4 1 2 3)) .nil)))
    (by decide +kernel)

private theorem derived89 : CNF.Clause.eval v [(566,true),(873,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f4)) (.cons (basis (.ca 0 1 2 3 6 9)) .nil)))
    (by decide +kernel)

private theorem derived90 : CNF.Clause.eval v [(1197,false),(891,true),(1981,true)] = true :=
  infer_clause
    (.cons (derived69 v basis) (.cons (basis (.jj 3 13 4 10 7 11)) .nil))
    (by decide +kernel)

private theorem derived91 : CNF.Clause.eval v [(70,true),(1659,true),(1980,true)] = true :=
  infer_clause
    (.cons (derived76 v basis) (.cons (basis (.ca 0 4 6 7 11 12)) .nil))
    (by decide +kernel)

private theorem derived92 : CNF.Clause.eval v [(1383,false),(1930,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.cu 5 6 7 8 10)) .nil))
    (by decide +kernel)

private theorem derived93 : CNF.Clause.eval v [(567,true),(889,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f4)) (.cons (basis (.ca 0 1 2 3 7 9)) .nil)))
    (by decide +kernel)

private theorem derived94 : CNF.Clause.eval v [(566,true),(871,true)] = true :=
  infer_clause
    (.cons (derived71 v basis) (.cons (basis (.f1)) (.cons (basis (.ca 0 2 3 6 7 9)) .nil)))
    (by decide +kernel)

private theorem derived95 : CNF.Clause.eval v [(69,false),(1110,false),(294,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.jj 0 6 4 5 1 2)) .nil))
    (by decide +kernel)

private theorem derived96 : CNF.Clause.eval v [(1213,false),(3038,false)] = true :=
  infer_clause
    (.cons (derived74 v basis) (.cons (basis (.cu 3 4 11 13 14)) .nil))
    (by decide +kernel)

private theorem derived97 : CNF.Clause.eval v [(1229,false),(888,true),(1933,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (basis (.jj 3 13 4 12 7 8)) .nil))
    (by decide +kernel)

private theorem derived98 : CNF.Clause.eval v [(70,true),(1658,true),(1963,true)] = true :=
  infer_clause
    (.cons (derived76 v basis) (.cons (basis (.ca 0 4 6 7 10 11)) .nil))
    (by decide +kernel)

private theorem derived99 : CNF.Clause.eval v [(857,true),(1435,true),(2495,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (basis (.jk 3 15 4 5 9 11)) .nil))
    (by decide +kernel)

private theorem derived100 : CNF.Clause.eval v [(1180,false),(871,true),(1660,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 12 4 9 6 7)) .nil))
    (by decide +kernel)

private theorem derived101 : CNF.Clause.eval v [(873,true),(1692,true),(2509,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (basis (.jk 3 13 4 6 9 12)) .nil))
    (by decide +kernel)

private theorem derived102 : CNF.Clause.eval v [(973,true),(3294,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (basis (.jk 3 15 4 12 13 14)) .nil))
    (by decide +kernel)

private theorem derived103 : CNF.Clause.eval v [(922,true),(2475,true),(2750,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.jk 3 14 4 9 10 11)) .nil))
    (by decide +kernel)

private theorem derived104 : CNF.Clause.eval v [(1111,false),(1403,false)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.cu 3 4 5 7 11)) .nil))
    (by decide +kernel)

private theorem derived105 : CNF.Clause.eval v [(939,true),(2749,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.jk 3 14 4 10 11 13)) .nil))
    (by decide +kernel)

private theorem derived106 : CNF.Clause.eval v [(156,false),(70,true),(1660,true)] = true :=
  infer_clause
    (.cons (derived76 v basis) (.cons (basis (.jk 0 12 9 4 6 7)) .nil))
    (by decide +kernel)

private theorem derived107 : CNF.Clause.eval v [(1195,false),(871,true),(1659,true)] = true :=
  infer_clause
    (.cons (derived69 v basis) (.cons (basis (.jj 3 11 4 10 6 7)) .nil))
    (by decide +kernel)

private theorem derived108 : CNF.Clause.eval v [(1931,false),(2236,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.cu 6 7 8 11 12)) .nil))
    (by decide +kernel)

private theorem derived109 : CNF.Clause.eval v [(1110,false),(1387,false)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.cu 3 4 5 6 11)) .nil))
    (by decide +kernel)

private theorem derived110 : CNF.Clause.eval v [(872,true),(1675,true),(2237,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (basis (.jk 3 13 4 6 8 11)) .nil))
    (by decide +kernel)

private theorem derived111 : CNF.Clause.eval v [(873,true),(1690,true),(2476,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (basis (.jk 3 12 4 6 9 10)) .nil))
    (by decide +kernel)

private theorem derived112 : CNF.Clause.eval v [(70,true),(1692,true),(2509,true)] = true :=
  infer_clause
    (.cons (derived77 v basis) (.cons (basis (.ca 0 4 6 9 12 13)) .nil))
    (by decide +kernel)

private theorem derived113 : CNF.Clause.eval v [(855,true),(1400,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (derived8 v basis) (.cons (basis (.jk 3 9 4 5 7 8)) .nil)))
    (by decide +kernel)

private theorem derived114 : CNF.Clause.eval v [(854,true),(1384,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (derived9 v basis) (.cons (basis (.jk 3 9 4 5 6 8)) .nil)))
    (by decide +kernel)

private theorem derived115 : CNF.Clause.eval v [(1181,false),(891,true),(1981,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 13 4 9 7 11)) .nil))
    (by decide +kernel)

private theorem derived116 : CNF.Clause.eval v [(1949,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (basis (.f1)) (.cons (derived76 v basis) (.cons (basis (.f4)) (.cons (basis (.jk 3 13 4 6 7 9)) (.cons (derived63 v basis) (.cons (derived17 v basis) (.cons (derived44 v basis) .nil))))))))
    (by decide +kernel)

private theorem derived117 : CNF.Clause.eval v [(2205,true)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (derived33 v basis) .nil))
    (by decide +kernel)

private theorem derived118 : CNF.Clause.eval v [(2475,false),(2477,true),(2782,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (derived75 v basis) (.cons (basis (.jk 3 14 4 9 10 13)) (.cons (basis (.cu 3 4 9 10 11)) (.cons (basis (.cu 2 3 9 10 11)) (.cons (basis (.ca 0 4 9 10 13 14)) (.cons (derived88 v basis) .nil)))))))
    (by decide +kernel)

private theorem derived119 : CNF.Clause.eval v [(1931,false),(888,false)] = true :=
  infer_clause
    (.cons (derived40 v basis) (.cons (basis (.cu 2 3 7 8 11)) (.cons (derived38 v basis) (.cons (derived93 v basis) .nil))))
    (by decide +kernel)

private theorem derived120 : CNF.Clause.eval v [(871,false),(154,false),(1963,false)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (derived76 v basis) (.cons (derived17 v basis) (.cons (basis (.cu 3 6 7 10 11)) (.cons (derived44 v basis) (.cons (basis (.jk 0 10 9 4 6 7)) .nil))))))
    (by decide +kernel)

private theorem derived121 : CNF.Clause.eval v [(1946,true)] = true :=
  infer_clause
    (.cons (derived69 v basis) (.cons (derived76 v basis) (.cons (basis (.f1)) (.cons (basis (.f4)) (.cons (basis (.jk 3 10 4 6 7 9)) (.cons (basis (.ca 0 4 6 7 9 10)) (.cons (derived17 v basis) (.cons (derived44 v basis) .nil))))))))
    (by decide +kernel)

private theorem derived122 : CNF.Clause.eval v [(2202,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (derived8 v basis) (.cons (basis (.p21 7 8 9 10)) .nil)))
    (by decide +kernel)

private theorem derived123 : CNF.Clause.eval v [(2477,false),(2237,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (derived122 v basis) (.cons (basis (.jj 7 13 9 10 8 11)) (.cons (basis (.jj 8 13 9 10 11 12)) (.cons (derived108 v basis) .nil)))))
    (by decide +kernel)

private theorem derived124 : CNF.Clause.eval v [(69,true),(1113,true),(1383,true),(1707,true),(2749,true),(2526,true)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (derived66 v basis) (.cons (basis (.ca 0 4 5 6 7 9)) (.cons (basis (.ca 0 4 5 9 13 14)) (.cons (basis (.cu 3 4 5 6 10)) (.cons (basis (.jk 5 13 9 6 10 11)) .nil))))))
    (by decide +kernel)

private theorem derived125 : CNF.Clause.eval v [(2748,false),(3023,false),(2749,true),(2526,true)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (derived66 v basis) (.cons (derived75 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.f1)) (.cons (derived67 v basis) (.cons (basis (.cu 6 10 11 12 15)) (.cons (basis (.cu 8 10 11 12 15)) (.cons (basis (.jk 7 13 9 8 10 11)) (.cons (derived4 v basis) (.cons (derived10 v basis) (.cons (derived92 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (derived37 v basis) (.cons (derived124 v basis) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (basis (.cu 2 3 5 6 10)) (.cons (basis (.jk 3 14 4 5 9 13)) (.cons (basis (.jk 5 13 9 6 10 11)) .nil)))))))))))))))))))))
    (by decide +kernel)

private theorem derived126 : CNF.Clause.eval v [(888,true),(2748,true),(2477,true),(3021,true),(3567,false)] = true :=
  infer_clause
    (.cons (derived117 v basis) (.cons (derived70 v basis) (.cons (derived75 v basis) (.cons (basis (.jk 8 13 9 10 11 12)) (.cons (derived0 v basis) (.cons (basis (.jk 3 13 4 7 8 10)) (.cons (basis (.jj 3 10 4 9 7 8)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (basis (.ca 4 9 10 11 12 13)) (.cons (derived118 v basis) .nil))))))))))
    (by decide +kernel)

private theorem derived127 : CNF.Clause.eval v [(871,true),(1383,false),(2766,true),(2748,true),(2477,true),(3021,true),(3567,false)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (derived67 v basis) (.cons (derived70 v basis) (.cons (derived75 v basis) (.cons (basis (.jk 7 13 9 10 11 12)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 2 3 7 10 11)) (.cons (basis (.jk 3 14 4 7 10 12)) (.cons (basis (.cu 5 6 7 10 12)) (.cons (basis (.jk 3 13 4 6 7 10)) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (basis (.cu 7 10 13 14 15)) (.cons (basis (.ca 4 9 10 11 12 13)) (.cons (derived118 v basis) .nil)))))))))))))))
    (by decide +kernel)

private theorem derived128 : CNF.Clause.eval v [(871,false),(2748,true),(2477,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (basis (.f4)) (.cons (derived77 v basis) (.cons (basis (.jk 7 13 9 10 11 12)) (.cons (derived17 v basis) (.cons (derived120 v basis) (.cons (derived44 v basis) (.cons (derived89 v basis) (.cons (basis (.ca 0 9 10 11 12 13)) (.cons (basis (.ca 0 4 6 9 10 13)) (.cons (basis (.cu 3 6 9 10 11)) .nil)))))))))))
    (by decide +kernel)

private theorem derived129 : CNF.Clause.eval v [(565,false),(1113,true),(854,false),(1659,false),(1947,false),(1675,true),(2237,true),(3021,true),(2526,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.f1)) (.cons (basis (.cu 2 3 5 6 8)) (.cons (basis (.jk 5 13 9 6 8 11)) (.cons (basis (.jk 3 14 4 5 9 13)) (.cons (basis (.cu 2 3 5 9 11)) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (basis (.cu 2 6 7 11 12)) (.cons (basis (.p20 7 9 11 12)) (.cons (basis (.ca 4 5 9 11 12 13)) .nil))))))))))
    (by decide +kernel)

private theorem derived130 : CNF.Clause.eval v [(565,true),(871,true),(3038,false),(3021,true),(3567,false)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (derived9 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (derived116 v basis) (.cons (derived66 v basis) (.cons (derived22 v basis) (.cons (basis (.p31 3 6 8 9)) (.cons (derived20 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.cu 8 11 13 14 15)) (.cons (derived123 v basis) (.cons (basis (.cu 10 11 13 14 15)) (.cons (basis (.cu 7 9 13 14 15)) (.cons (basis (.ca 0 1 2 3 5 7)) (.cons (basis (.ca 0 1 2 3 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.ca 0 4 5 9 10 13)) (.cons (basis (.ca 0 4 5 9 13 14)) (.cons (basis (.jj 3 10 5 9 6 7)) (.cons (basis (.jj 3 13 5 9 8 11)) (.cons (basis (.cu 2 3 8 11 12)) (.cons (basis (.jk 7 13 9 8 11 12)) (.cons (basis (.cu 2 3 7 8 11)) (.cons (basis (.cu 3 5 7 8 11)) (.cons (derived126 v basis) (.cons (derived49 v basis) (.cons (basis (.cu 6 7 10 11 12)) (.cons (basis (.cu 3 4 5 7 10)) (.cons (basis (.jk 5 13 9 7 10 11)) .nil))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived131 : CNF.Clause.eval v [(2236,true),(1437,false),(1388,true),(565,false),(871,true),(3023,true),(2477,true),(2749,true),(3294,false),(3567,false)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (derived67 v basis) (.cons (derived121 v basis) (.cons (derived70 v basis) (.cons (derived75 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 6 12 13 14 15)) (.cons (basis (.cu 11 12 13 14 15)) (.cons (basis (.jj 8 15 13 14 11 12)) (.cons (basis (.jk 7 13 9 8 11 12)) (.cons (derived3 v basis) (.cons (basis (.cu 2 3 7 8 11)) (.cons (derived126 v basis) (.cons (basis (.jk 3 14 4 7 8 13)) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.jj 5 13 7 8 6 12)) (.cons (basis (.jk 3 13 4 9 10 11)) (.cons (derived113 v basis) (.cons (basis (.cu 2 3 5 7 10)) (.cons (basis (.jk 5 13 9 7 10 11)) (.cons (basis (.cu 6 7 10 11 12)) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (basis (.jj 2 10 3 9 6 7)) (.cons (basis (.ca 0 4 9 10 11 13)) (.cons (derived88 v basis) .nil))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived132 : CNF.Clause.eval v [(2748,false),(2219,false),(1707,false),(872,true),(1675,false),(1690,false),(2749,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (derived70 v basis) (.cons (derived75 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.cu 2 6 10 11 12)) (.cons (basis (.cu 6 8 10 11 12)) (.cons (basis (.jk 3 13 4 9 10 11)) (.cons (basis (.p10 2 6 9 10)) (.cons (basis (.jj 3 10 4 9 6 8)) (.cons (basis (.ca 0 4 9 10 11 13)) (.cons (derived88 v basis) (.cons (derived81 v basis) (.cons (basis (.jj 2 10 3 9 6 8)) (.cons (basis (.cu 1 2 6 8 11)) .nil))))))))))))))
    (by decide +kernel)

private theorem derived133 : CNF.Clause.eval v [(1437,false),(1386,true),(1388,true),(1675,false),(565,false),(871,true),(3023,true),(2749,true),(2237,true),(3294,false),(3567,false)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (derived116 v basis) (.cons (derived67 v basis) (.cons (derived75 v basis) (.cons (derived94 v basis) (.cons (basis (.cu 2 3 6 8 11)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 11 12 13 14 15)) (.cons (derived123 v basis) (.cons (derived22 v basis) (.cons (basis (.jk 3 13 4 6 9 10)) (.cons (basis (.cu 8 12 13 14 15)) (.cons (basis (.cu 6 12 13 14 15)) (.cons (basis (.jk 5 13 9 6 10 11)) (.cons (derived131 v basis) (.cons (derived108 v basis) (.cons (basis (.jk 3 13 4 7 8 11)) (.cons (basis (.cu 2 3 7 8 10)) (.cons (basis (.cu 2 3 7 8 12)) (.cons (basis (.jk 7 13 9 8 10 11)) (.cons (basis (.jk 5 13 9 7 8 12)) (.cons (basis (.cu 2 3 5 7 8)) (.cons (derived132 v basis) (.cons (basis (.jj 10 15 13 14 11 12)) (.cons (basis (.jk 7 13 9 10 11 12)) (.cons (derived118 v basis) (.cons (basis (.cu 2 3 7 10 11)) (.cons (basis (.ca 4 9 10 11 12 13)) (.cons (basis (.jk 3 14 4 7 10 13)) (.cons (basis (.jj 3 10 4 9 5 7)) (.cons (basis (.jj 5 13 7 10 6 12)) .nil))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived134 : CNF.Clause.eval v [(857,false),(565,false),(1659,false),(1113,true),(1947,false),(3021,true)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (basis (.cu 2 3 5 9 11)) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (basis (.ca 4 5 9 11 12 13)) (.cons (basis (.cu 2 6 7 11 12)) (.cons (basis (.p20 7 9 11 12)) .nil))))))
    (by decide +kernel)

private theorem derived135 : CNF.Clause.eval v [(1178,false),(1418,true),(1661,false),(1674,true),(565,false),(1659,false),(566,false),(1113,true),(1947,false),(2237,true),(2253,true),(3021,true),(2526,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 10 4 9 6 8)) (.cons (basis (.jj 3 10 4 9 5 8)) (.cons (basis (.cu 2 3 6 8 11)) (.cons (basis (.cu 2 3 5 8 12)) (.cons (derived129 v basis) (.cons (basis (.jj 5 13 6 7 8 12)) (.cons (derived37 v basis) .nil))))))))
    (by decide +kernel)

private theorem derived136 : CNF.Clause.eval v [(1383,false),(73,false),(2748,false),(1659,false),(871,true),(3023,true),(2749,true),(2253,true),(3567,false)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (derived70 v basis) (.cons (derived77 v basis) (.cons (basis (.f3)) (.cons (derived116 v basis) (.cons (derived67 v basis) (.cons (derived88 v basis) (.cons (basis (.p11 0 4 6 9)) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.jk 3 13 4 9 10 11)) (.cons (derived21 v basis) (.cons (derived92 v basis) (.cons (basis (.cu 5 6 7 11 12)) (.cons (basis (.jk 0 6 4 1 2 5)) (.cons (basis (.jk 7 13 9 8 10 11)) (.cons (basis (.jj 7 15 13 14 11 12)) (.cons (basis (.cu 5 8 10 11 12)) (.cons (basis (.jk 3 14 4 6 7 13)) (.cons (basis (.jj 2 10 3 9 5 8)) (.cons (basis (.jj 5 13 6 7 8 12)) (.cons (basis (.cu 1 2 5 8 12)) .nil)))))))))))))))))))))
    (by decide +kernel)

private theorem derived137 : CNF.Clause.eval v [(854,false),(565,false),(1659,false),(871,true),(3023,true),(2749,true),(2237,true),(3294,false),(3567,false)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (derived74 v basis) (.cons (derived67 v basis) (.cons (derived116 v basis) (.cons (basis (.cu 7 9 13 14 15)) (.cons (basis (.cu 11 12 13 14 15)) (.cons (derived50 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (derived134 v basis) (.cons (basis (.jk 3 14 4 5 9 13)) (.cons (derived129 v basis) (.cons (basis (.cu 2 3 5 6 12)) (.cons (basis (.cu 2 3 5 6 10)) (.cons (derived133 v basis) .nil)))))))))))))))
    (by decide +kernel)

private theorem derived138 : CNF.Clause.eval v [(2748,false),(565,false),(1659,false),(871,true),(3023,true),(2749,true),(2237,true),(3294,false),(3567,false)] = true :=
  infer_clause
    (.cons (derived74 v basis) (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (derived116 v basis) (.cons (derived75 v basis) (.cons (derived67 v basis) (.cons (derived121 v basis) (.cons (derived137 v basis) (.cons (derived37 v basis) (.cons (basis (.cu 5 6 7 11 12)) (.cons (basis (.jj 7 15 13 14 11 12)) (.cons (basis (.jk 3 14 4 6 7 13)) (.cons (derived92 v basis) (.cons (basis (.jk 7 13 9 8 10 11)) (.cons (derived94 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (derived50 v basis) (.cons (basis (.cu 8 12 13 14 15)) (.cons (basis (.cu 11 12 13 14 15)) (.cons (basis (.cu 7 9 13 14 15)) (.cons (basis (.cu 7 9 10 11 12)) (.cons (derived136 v basis) (.cons (basis (.ca 0 4 9 10 11 13)) (.cons (basis (.cu 5 8 10 11 12)) (.cons (basis (.cu 6 8 10 11 12)) (.cons (derived135 v basis) .nil))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived139 : CNF.Clause.eval v [(854,true),(856,false),(1693,false),(873,false),(2253,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (derived24 v basis) (.cons (basis (.p21 3 5 6 9)) (.cons (basis (.cu 2 3 5 8 12)) (.cons (basis (.jj 5 13 6 9 8 12)) .nil)))))
    (by decide +kernel)

private theorem derived140 : CNF.Clause.eval v [(566,true),(1110,false),(1401,true),(2253,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f4)) (.cons (derived76 v basis) (.cons (derived72 v basis) (.cons (derived66 v basis) (.cons (basis (.jk 0 6 5 1 2 3)) (.cons (derived44 v basis) (.cons (derived94 v basis) (.cons (basis (.jj 1 6 4 5 2 3)) (.cons (basis (.p21 0 4 6 7)) (.cons (derived7 v basis) (.cons (basis (.ca 0 1 4 5 7 9)) (.cons (basis (.p01 0 5 6 7)) (.cons (basis (.cu 3 4 5 7 8)) (.cons (basis (.ca 0 5 7 8 12 13)) .nil)))))))))))))))
    (by decide +kernel)

private theorem derived141 : CNF.Clause.eval v [(1400,true),(1434,false),(1658,false),(2477,true),(1437,false),(73,true),(2203,false),(567,false),(69,true),(857,false),(3038,true),(3294,false),(3567,false)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (derived75 v basis) (.cons (basis (.cu 8 12 13 14 15)) (.cons (basis (.cu 10 12 13 14 15)) (.cons (basis (.cu 11 12 13 14 15)) (.cons (basis (.jk 5 13 9 7 8 12)) (.cons (derived49 v basis) (.cons (basis (.cu 2 3 7 8 12)) (.cons (basis (.cu 3 4 5 7 10)) (.cons (derived126 v basis) (.cons (basis (.jj 3 10 5 9 7 8)) (.cons (basis (.jk 5 13 9 7 10 12)) (.cons (basis (.cu 6 7 10 11 12)) (.cons (derived18 v basis) (.cons (basis (.cu 2 3 7 10 12)) (.cons (basis (.jj 8 13 9 11 10 12)) (.cons (basis (.jj 3 11 4 9 7 10)) (.cons (basis (.ca 0 4 9 11 13 14)) .nil))))))))))))))))))
    (by decide +kernel)

private theorem derived142 : CNF.Clause.eval v [(1178,false),(872,true),(871,true),(69,true),(857,false),(855,false),(3039,false),(3038,true),(3294,false),(3567,false)] = true :=
  infer_clause
    (.cons (derived117 v basis) (.cons (derived67 v basis) (.cons (derived74 v basis) (.cons (derived8 v basis) (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (derived116 v basis) (.cons (derived75 v basis) (.cons (basis (.cu 7 9 13 14 15)) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.ca 0 4 5 9 13 14)) (.cons (basis (.p11 0 4 5 9)) (.cons (derived50 v basis) (.cons (basis (.p21 7 8 9 11)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived43 v basis) (.cons (basis (.cu 8 12 13 14 15)) (.cons (basis (.p30 8 9 12 13)) (.cons (basis (.cu 3 4 9 10 12)) (.cons (basis (.p01 9 10 12 13)) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (basis (.ca 0 4 5 9 10 13)) (.cons (derived141 v basis) (.cons (basis (.cu 3 5 7 8 11)) (.cons (basis (.cu 3 5 7 8 10)) (.cons (basis (.jk 7 14 9 8 11 13)) (.cons (basis (.jj 3 10 4 9 7 8)) (.cons (basis (.cu 6 8 11 13 15)) (.cons (basis (.cu 2 3 7 8 12)) (.cons (basis (.jj 3 11 4 9 6 8)) (.cons (basis (.jj 7 13 9 11 8 12)) (.cons (basis (.ca 0 4 9 11 13 14)) .nil)))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived143 : CNF.Clause.eval v [(565,true),(1383,true),(3039,false),(3038,true),(3294,false),(3567,false)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.f1)) (.cons (derived66 v basis) (.cons (derived121 v basis) (.cons (derived69 v basis) (.cons (derived55 v basis) (.cons (basis (.cu 8 12 13 14 15)) (.cons (basis (.cu 10 12 13 14 15)) (.cons (basis (.cu 11 12 13 14 15)) (.cons (basis (.cu 7 9 13 14 15)) (.cons (basis (.ca 0 1 2 3 5 7)) (.cons (basis (.ca 0 1 2 3 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.ca 0 4 5 6 7 9)) (.cons (basis (.cu 3 4 5 6 8)) (.cons (derived140 v basis) (.cons (derived17 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.p11 0 4 5 9)) (.cons (basis (.ca 0 4 5 9 13 14)) (.cons (basis (.jk 5 13 9 6 8 12)) (.cons (basis (.cu 2 3 6 8 12)) (.cons (derived142 v basis) (.cons (basis (.ca 0 4 9 10 12 13)) (.cons (basis (.p11 0 4 9 10)) (.cons (basis (.cu 3 5 9 10 12)) (.cons (basis (.ca 0 4 5 9 10 13)) (.cons (basis (.ca 0 4 5 9 10 11)) (.cons (derived123 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.cu 6 8 11 13 15)) (.cons (basis (.ca 0 4 10 11 12 13)) (.cons (basis (.jj 3 11 4 10 6 8)) .nil)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived144 : CNF.Clause.eval v [(1930,false),(1658,false),(1437,false),(73,true),(2203,false),(2206,false),(567,false),(1386,true),(565,false),(3039,false),(3038,true),(2765,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (derived0 v basis) (.cons (derived18 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (basis (.jk 8 14 9 10 11 13)) (.cons (basis (.jj 8 13 9 11 10 12)) (.cons (basis (.cu 6 10 11 13 15)) (.cons (basis (.cu 6 7 10 11 13)) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (basis (.jj 3 11 4 9 7 8)) (.cons (basis (.jj 3 11 4 9 7 10)) (.cons (basis (.jj 5 11 7 8 6 10)) (.cons (basis (.cu 2 3 7 10 12)) (.cons (derived113 v basis) (.cons (basis (.jk 5 13 9 7 10 12)) (.cons (basis (.cu 2 3 5 7 10)) .nil))))))))))))))))
    (by decide +kernel)

private theorem derived145 : CNF.Clause.eval v [(73,true),(872,true),(1437,false),(1658,false),(1178,false),(567,false),(1947,false),(1950,false),(1386,true),(565,false),(3039,false),(3038,true),(2253,true),(2765,true)] = true :=
  infer_clause
    (.cons (derived8 v basis) (.cons (derived75 v basis) (.cons (basis (.p21 7 8 9 11)) (.cons (derived36 v basis) (.cons (derived144 v basis) (.cons (basis (.jj 3 10 4 9 7 8)) (.cons (derived119 v basis) (.cons (basis (.cu 2 3 7 8 12)) (.cons (basis (.jk 7 14 9 8 11 13)) (.cons (basis (.jj 7 13 9 11 8 12)) (.cons (basis (.cu 6 8 11 13 15)) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (basis (.jj 3 11 4 9 6 8)) .nil)))))))))))))
    (by decide +kernel)

private theorem derived146 : CNF.Clause.eval v [(1930,true),(569,false),(1674,false),(1178,false),(871,true),(3039,false),(3038,true),(2253,true),(2765,true)] = true :=
  infer_clause
    (.cons (derived74 v basis) (.cons (derived116 v basis) (.cons (derived75 v basis) (.cons (derived67 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived50 v basis) (.cons (derived43 v basis) (.cons (basis (.jk 7 13 9 8 10 12)) (.cons (basis (.jj 3 10 4 9 7 8)) (.cons (basis (.cu 2 6 8 10 12)) (.cons (derived119 v basis) (.cons (basis (.cu 2 3 7 8 12)) (.cons (basis (.jk 7 14 9 8 11 13)) (.cons (basis (.jj 7 13 9 11 8 12)) (.cons (basis (.cu 6 8 11 13 15)) (.cons (basis (.jk 3 14 4 9 11 13)) (.cons (basis (.jj 2 11 3 9 6 8)) .nil))))))))))))))))))
    (by decide +kernel)

private theorem derived147 : CNF.Clause.eval v [(1178,false),(1386,true),(1384,true),(566,false),(565,false),(3039,false),(3038,true),(2253,true),(2765,true),(2526,true)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (derived74 v basis) (.cons (derived8 v basis) (.cons (derived75 v basis) (.cons (derived70 v basis) (.cons (derived67 v basis) (.cons (derived17 v basis) (.cons (derived50 v basis) (.cons (basis (.p21 7 8 9 11)) (.cons (derived43 v basis) (.cons (derived36 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (basis (.p21 4 5 9 10)) (.cons (basis (.cu 2 3 5 9 10)) (.cons (basis (.jk 3 14 4 5 9 13)) (.cons (basis (.jk 5 13 9 6 8 12)) (.cons (basis (.cu 2 3 6 8 12)) (.cons (basis (.jj 3 10 4 9 6 8)) (.cons (derived145 v basis) (.cons (derived88 v basis) (.cons (derived146 v basis) (.cons (derived0 v basis) (.cons (derived10 v basis) (.cons (derived18 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (basis (.jk 8 14 9 10 11 13)) (.cons (derived54 v basis) (.cons (basis (.jj 8 13 9 11 10 12)) (.cons (basis (.jk 3 13 4 7 8 12)) (.cons (basis (.cu 6 10 11 13 15)) (.cons (basis (.cu 6 7 10 11 13)) (.cons (derived58 v basis) (.cons (basis (.jk 3 14 4 9 11 13)) (.cons (basis (.cu 1 2 7 8 12)) (.cons (basis (.jj 2 11 3 9 7 10)) (.cons (basis (.jj 2 11 3 9 7 8)) (.cons (basis (.cu 1 2 7 10 12)) (.cons (basis (.jj 5 11 7 8 6 10)) (.cons (basis (.jk 5 13 9 7 10 12)) (.cons (derived113 v basis) (.cons (basis (.cu 2 3 5 7 10)) .nil)))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived148 : CNF.Clause.eval v [(1930,false),(73,false),(2203,false),(2206,false),(567,false),(1386,true),(565,false),(3039,false),(3038,true),(2253,true),(2765,true),(2526,true)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (derived70 v basis) (.cons (derived67 v basis) (.cons (derived88 v basis) (.cons (derived0 v basis) (.cons (derived2 v basis) (.cons (derived10 v basis) (.cons (derived18 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (basis (.jk 8 14 9 10 11 13)) (.cons (derived54 v basis) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (basis (.jj 8 13 9 11 10 12)) (.cons (basis (.jk 3 13 4 7 8 12)) (.cons (basis (.cu 6 10 11 13 15)) (.cons (basis (.cu 6 7 10 11 13)) (.cons (derived58 v basis) (.cons (basis (.jk 3 14 4 5 9 13)) (.cons (basis (.jk 3 14 4 9 11 13)) (.cons (basis (.cu 1 2 7 8 12)) (.cons (basis (.jj 2 11 3 9 7 10)) (.cons (basis (.jj 2 11 3 9 7 8)) (.cons (basis (.cu 1 2 7 10 12)) (.cons (basis (.jj 5 11 7 8 6 10)) (.cons (basis (.jk 5 13 9 7 10 12)) (.cons (derived113 v basis) (.cons (basis (.cu 2 3 5 7 10)) .nil)))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived149 : CNF.Clause.eval v [(888,true),(1676,false),(923,false),(1930,true),(569,false),(1178,true),(3039,false),(3038,true),(3294,false),(3567,false)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (derived74 v basis) (.cons (basis (.f1)) (.cons (basis (.f3)) (.cons (basis (.cu 8 12 13 14 15)) (.cons (basis (.cu 11 12 13 14 15)) (.cons (basis (.jk 3 13 4 7 8 12)) (.cons (basis (.jk 3 13 4 7 8 10)) (.cons (basis (.jk 3 11 4 7 8 10)) (.cons (derived12 v basis) (.cons (basis (.cu 8 10 13 14 15)) (.cons (basis (.cu 8 10 11 13 15)) (.cons (basis (.ca 0 1 2 6 7 9)) (.cons (basis (.ca 4 9 10 11 13 14)) (.cons (basis (.cu 1 2 6 8 12)) (.cons (derived118 v basis) (.cons (basis (.jj 2 11 3 9 6 8)) (.cons (derived123 v basis) (.cons (basis (.cu 6 8 11 13 15)) .nil)))))))))))))))))))
    (by decide +kernel)

private theorem derived150 : CNF.Clause.eval v [(2493,true),(73,false),(1383,true),(3039,false),(3038,true),(3294,false),(3567,false)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (derived74 v basis) (.cons (derived8 v basis) (.cons (derived75 v basis) (.cons (derived116 v basis) (.cons (derived67 v basis) (.cons (basis (.cu 7 9 13 14 15)) (.cons (basis (.cu 10 12 13 14 15)) (.cons (basis (.cu 8 12 13 14 15)) (.cons (derived143 v basis) (.cons (derived37 v basis) (.cons (basis (.cu 2 3 5 6 10)) (.cons (basis (.p10 2 3 5 6)) (.cons (derived17 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived43 v basis) (.cons (derived36 v basis) (.cons (derived50 v basis) (.cons (basis (.p21 7 8 9 11)) (.cons (derived148 v basis) (.cons (derived88 v basis) (.cons (basis (.cu 2 3 5 6 8)) (.cons (derived147 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (derived55 v basis) (.cons (basis (.jk 3 14 4 9 11 13)) (.cons (basis (.ca 4 5 9 11 13 14)) (.cons (basis (.cu 2 3 5 9 11)) (.cons (basis (.jk 3 14 4 5 9 13)) (.cons (basis (.jk 5 13 9 6 8 12)) (.cons (derived149 v basis) (.cons (derived119 v basis) (.cons (basis (.cu 2 3 7 8 12)) (.cons (basis (.jk 7 14 9 8 11 13)) (.cons (basis (.jk 5 13 9 7 8 12)) (.cons (basis (.cu 6 8 11 13 15)) (.cons (basis (.cu 2 3 5 7 8)) (.cons (basis (.jj 2 11 3 9 6 8)) (.cons (basis (.jk 0 9 4 3 5 7)) (.cons (basis (.cu 1 2 6 8 12)) (.cons (derived60 v basis) .nil)))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived151 : CNF.Clause.eval v [(73,false),(1383,true),(3039,false),(3038,true),(3294,false),(3567,false)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (derived67 v basis) (.cons (derived75 v basis) (.cons (derived8 v basis) (.cons (derived117 v basis) (.cons (derived74 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (derived37 v basis) (.cons (derived143 v basis) (.cons (basis (.p10 2 3 5 6)) (.cons (derived17 v basis) (.cons (derived50 v basis) (.cons (basis (.p21 7 8 9 11)) (.cons (derived43 v basis) (.cons (derived36 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 2 3 5 6 10)) (.cons (basis (.cu 8 12 13 14 15)) (.cons (basis (.cu 10 12 13 14 15)) (.cons (basis (.cu 7 9 13 14 15)) (.cons (derived148 v basis) (.cons (derived150 v basis) (.cons (basis (.jj 7 13 9 11 8 12)) (.cons (basis (.p30 8 9 11 13)) (.cons (basis (.cu 2 7 9 11 13)) (.cons (basis (.cu 2 3 7 8 12)) (.cons (derived45 v basis) (.cons (derived58 v basis) (.cons (basis (.jk 3 11 4 7 8 10)) (.cons (derived80 v basis) (.cons (basis (.cu 1 2 7 8 12)) (.cons (basis (.cu 8 10 11 13 15)) (.cons (derived105 v basis) (.cons (basis (.ca 0 4 10 11 13 14)) (.cons (basis (.jj 2 11 3 10 7 8)) (.cons (basis (.jk 0 10 4 1 2 3)) .nil))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived152 : CNF.Clause.eval v [(1947,true)] = true :=
  infer_clause
    (.cons (derived74 v basis) (.cons (derived76 v basis) (.cons (basis (.f4)) (.cons (derived50 v basis) (.cons (derived65 v basis) (.cons (derived17 v basis) (.cons (derived44 v basis) .nil)))))))
    (by decide +kernel)

private theorem derived153 : CNF.Clause.eval v [(2203,true)] = true :=
  infer_clause
    (.cons (derived152 v basis) (.cons (derived8 v basis) (.cons (basis (.p21 7 8 9 11)) .nil)))
    (by decide +kernel)

private theorem derived154 : CNF.Clause.eval v [(1932,false),(888,false)] = true :=
  infer_clause
    (.cons (derived7 v basis) (.cons (basis (.cu 2 3 7 8 12)) (.cons (derived38 v basis) (.cons (derived93 v basis) .nil))))
    (by decide +kernel)

private theorem derived155 : CNF.Clause.eval v [(2219,true),(871,false),(1179,false),(2220,false)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (derived78 v basis) (.cons (basis (.f4)) (.cons (derived13 v basis) (.cons (basis (.p01 1 2 3 6)) (.cons (derived32 v basis) (.cons (basis (.cu 2 6 8 10 12)) (.cons (derived17 v basis) (.cons (derived44 v basis) (.cons (basis (.jj 3 11 4 9 8 10)) (.cons (basis (.ca 0 4 6 8 10 11)) (.cons (basis (.cu 2 3 8 10 12)) (.cons (basis (.jj 1 8 4 6 2 3)) .nil)))))))))))))
    (by decide +kernel)

private theorem derived156 : CNF.Clause.eval v [(1950,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (derived76 v basis) (.cons (basis (.f4)) (.cons (derived43 v basis) (.cons (derived11 v basis) (.cons (derived17 v basis) (.cons (derived44 v basis) .nil)))))))
    (by decide +kernel)

private theorem derived157 : CNF.Clause.eval v [(2206,true)] = true :=
  infer_clause
    (.cons (derived156 v basis) (.cons (derived36 v basis) .nil))
    (by decide +kernel)

private theorem derived158 : CNF.Clause.eval v [(871,false),(2220,false),(3038,true),(73,true),(2253,true),(3021,true),(2526,true)] = true :=
  infer_clause
    (.cons (derived152 v basis) (.cons (derived121 v basis) (.cons (derived77 v basis) (.cons (derived69 v basis) (.cons (derived75 v basis) (.cons (basis (.f0)) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.f1)) (.cons (derived7 v basis) (.cons (derived17 v basis) (.cons (basis (.jj 7 13 9 11 8 12)) (.cons (basis (.jj 7 13 9 10 8 12)) (.cons (derived44 v basis) (.cons (derived89 v basis) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (derived128 v basis) (.cons (basis (.ca 0 4 6 9 13 14)) (.cons (derived155 v basis) (.cons (basis (.cu 3 4 10 11 12)) (.cons (basis (.cu 5 8 10 11 12)) (.cons (basis (.p01 4 9 10 11)) (.cons (basis (.jj 3 10 4 9 5 8)) (.cons (derived139 v basis) (.cons (basis (.cu 3 5 6 7 8)) (.cons (basis (.p10 2 3 5 6)) (.cons (derived55 v basis) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (derived140 v basis) (.cons (basis (.ca 0 4 5 6 7 9)) .nil))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived159 : CNF.Clause.eval v [(565,true),(1676,true),(1113,true),(2253,true),(2526,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.f0)) (.cons (basis (.f1)) (.cons (derived66 v basis) (.cons (derived24 v basis) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.cu 3 5 6 7 8)) (.cons (basis (.ca 0 4 5 6 7 9)) (.cons (basis (.ca 0 4 5 9 13 14)) (.cons (basis (.cu 3 4 5 6 8)) (.cons (basis (.jk 5 13 9 6 8 12)) .nil))))))))))))
    (by decide +kernel)

private theorem derived160 : CNF.Clause.eval v [(2748,false),(2782,true),(2219,false),(1435,false),(1179,false),(1178,false),(871,true),(2253,true),(2526,true)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (derived67 v basis) (.cons (derived75 v basis) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived94 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.cu 6 8 10 11 12)) (.cons (basis (.cu 5 8 10 11 12)) (.cons (basis (.cu 6 7 10 11 12)) (.cons (basis (.jj 3 10 4 9 6 8)) (.cons (basis (.jj 3 10 4 9 5 8)) (.cons (basis (.jj 3 11 4 9 7 10)) (.cons (basis (.cu 2 3 6 8 12)) (.cons (basis (.cu 2 3 7 10 13)) (.cons (basis (.p21 7 10 13 14)) (.cons (basis (.jk 3 14 4 6 7 13)) (.cons (derived159 v basis) (.cons (basis (.cu 2 3 5 9 11)) (.cons (basis (.cu 2 3 5 8 12)) (.cons (basis (.jk 3 14 4 5 9 13)) (.cons (basis (.jj 5 13 6 7 8 12)) (.cons (basis (.jk 5 13 9 6 8 12)) (.cons (derived37 v basis) (.cons (basis (.cu 2 3 5 6 8)) .nil)))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived161 : CNF.Clause.eval v [(565,false),(1965,false),(854,false),(1435,false),(1932,true),(1178,false),(2253,true),(1741,true),(2526,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (derived75 v basis) (.cons (basis (.cu 2 3 5 9 11)) (.cons (basis (.cu 2 3 5 6 12)) (.cons (basis (.jk 3 14 4 5 9 13)) (.cons (basis (.jj 5 13 7 10 6 12)) (.cons (basis (.jk 5 13 9 7 8 12)) (.cons (basis (.jj 3 10 4 9 5 7)) (.cons (basis (.cu 2 3 5 7 8)) .nil)))))))))
    (by decide +kernel)

private theorem derived162 : CNF.Clause.eval v [(1178,false),(2766,true),(1930,true),(3038,true),(73,true),(3294,false),(3567,false)] = true :=
  infer_clause
    (.cons (derived117 v basis) (.cons (basis (.f1)) (.cons (derived9 v basis) (.cons (derived156 v basis) (.cons (derived152 v basis) (.cons (derived116 v basis) (.cons (derived75 v basis) (.cons (derived67 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (derived66 v basis) (.cons (basis (.cu 10 12 13 14 15)) (.cons (basis (.jk 7 13 9 8 10 12)) (.cons (basis (.cu 7 9 13 14 15)) (.cons (basis (.cu 11 12 13 14 15)) (.cons (basis (.cu 8 12 13 14 15)) (.cons (derived158 v basis) (.cons (derived22 v basis) (.cons (basis (.p31 3 6 8 9)) (.cons (derived20 v basis) (.cons (basis (.cu 2 3 8 10 12)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.p30 8 9 12 13)) (.cons (basis (.cu 6 12 13 14 15)) (.cons (basis (.cu 3 4 9 10 11)) (.cons (basis (.cu 3 4 9 10 12)) (.cons (basis (.jj 3 10 4 9 7 8)) (.cons (basis (.p01 9 10 12 13)) (.cons (derived119 v basis) (.cons (derived154 v basis) (.cons (basis (.jk 7 14 9 8 11 13)) (.cons (basis (.jj 7 13 9 11 8 12)) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (basis (.ca 4 5 9 11 13 14)) (.cons (basis (.jj 3 11 4 9 8 10)) (.cons (basis (.p00 8 10 11 13)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (derived160 v basis) (.cons (basis (.jk 7 13 9 10 11 12)) (.cons (derived127 v basis) (.cons (basis (.ca 0 9 10 11 12 13)) (.cons (basis (.cu 2 3 7 10 11)) (.cons (derived37 v basis) (.cons (basis (.jk 3 14 4 7 10 13)) (.cons (derived161 v basis) (.cons (basis (.ca 0 1 2 3 5 7)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.cu 3 5 7 10 11)) (.cons (basis (.ca 0 4 5 9 13 14)) (.cons (basis (.jk 0 10 9 4 5 7)) (.cons (basis (.jk 5 13 9 7 8 12)) (.cons (basis (.cu 3 4 5 7 8)) .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived163 : CNF.Clause.eval v [(565,true),(74,true),(2476,false),(567,false),(1113,true),(2253,true),(3021,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (derived121 v basis) (.cons (basis (.ca 0 1 2 3 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.cu 3 5 9 10 12)) (.cons (basis (.ca 0 4 5 9 10 13)) (.cons (basis (.ca 0 4 5 9 10 11)) (.cons (derived123 v basis) (.cons (basis (.jj 7 13 9 10 8 12)) (.cons (basis (.cu 7 9 10 11 12)) (.cons (derived45 v basis) (.cons (basis (.cu 2 3 7 8 12)) (.cons (basis (.ca 0 4 10 11 12 13)) (.cons (derived80 v basis) .nil)))))))))))))))
    (by decide +kernel)

private theorem derived164 : CNF.Clause.eval v [(1932,false),(565,false),(1178,true),(567,false),(1930,true),(73,true),(3294,false),(3567,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (derived75 v basis) (.cons (basis (.f1)) (.cons (derived70 v basis) (.cons (derived74 v basis) (.cons (derived121 v basis) (.cons (basis (.p11 0 4 9 10)) (.cons (basis (.cu 6 12 13 14 15)) (.cons (basis (.cu 11 12 13 14 15)) (.cons (basis (.cu 5 6 7 8 12)) (.cons (derived12 v basis) (.cons (basis (.cu 2 3 7 8 12)) (.cons (derived37 v basis) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (basis (.jk 3 13 4 7 8 10)) (.cons (basis (.cu 2 3 5 6 12)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (basis (.ca 0 4 9 10 13 14)) (.cons (derived123 v basis) (.cons (basis (.jj 5 13 9 10 6 12)) (.cons (derived45 v basis) (.cons (basis (.jk 3 11 4 5 9 10)) (.cons (derived80 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.ca 0 4 10 11 12 13)) .nil)))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived165 : CNF.Clause.eval v [(565,false),(1964,true),(1931,false),(888,true),(854,false),(2748,false),(615,true),(3294,false),(3567,false)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (basis (.f1)) (.cons (derived67 v basis) (.cons (derived108 v basis) (.cons (basis (.cu 10 12 13 14 15)) (.cons (basis (.cu 6 12 13 14 15)) (.cons (basis (.cu 7 9 13 14 15)) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (basis (.cu 2 3 5 6 12)) (.cons (basis (.cu 2 3 5 6 10)) (.cons (basis (.jk 3 14 4 5 9 13)) (.cons (basis (.jk 5 13 9 7 10 12)) (.cons (basis (.cu 2 3 5 7 10)) (.cons (derived113 v basis) (.cons (basis (.jj 5 11 7 8 6 10)) (.cons (basis (.jj 5 13 7 8 6 12)) (.cons (basis (.cu 6 10 11 12 15)) (.cons (basis (.jk 3 14 4 7 8 13)) (.cons (basis (.jj 8 15 13 14 11 12)) .nil)))))))))))))))))))
    (by decide +kernel)

private theorem derived166 : CNF.Clause.eval v [(1931,false),(295,false),(888,true),(565,false),(3038,true),(569,false),(3294,false),(3567,false)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (basis (.f0)) (.cons (derived75 v basis) (.cons (derived117 v basis) (.cons (derived67 v basis) (.cons (derived121 v basis) (.cons (basis (.cu 8 12 13 14 15)) (.cons (basis (.jk 3 13 4 7 8 12)) (.cons (basis (.cu 5 6 7 8 12)) (.cons (derived37 v basis) (.cons (derived12 v basis) (.cons (basis (.cu 11 12 13 14 15)) (.cons (derived45 v basis) (.cons (basis (.p30 8 9 11 13)) (.cons (derived123 v basis) (.cons (basis (.jk 3 14 4 9 11 13)) (.cons (derived126 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (derived165 v basis) (.cons (basis (.p11 3 9 10 11)) (.cons (basis (.cu 1 2 7 10 12)) (.cons (basis (.jj 2 10 3 9 6 7)) (.cons (basis (.jj 2 11 3 9 7 10)) (.cons (basis (.cu 6 7 10 11 12)) .nil))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived167 : CNF.Clause.eval v [(888,true),(3038,true),(73,false),(3294,false),(3567,false)] = true :=
  infer_clause
    (.cons (derived77 v basis) (.cons (derived66 v basis) (.cons (basis (.f0)) (.cons (derived75 v basis) (.cons (basis (.f1)) (.cons (derived68 v basis) (.cons (derived153 v basis) (.cons (derived67 v basis) (.cons (derived74 v basis) (.cons (derived121 v basis) (.cons (derived70 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.p11 0 4 6 9)) (.cons (derived44 v basis) (.cons (derived17 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.p11 0 4 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (derived88 v basis) (.cons (basis (.cu 8 12 13 14 15)) (.cons (basis (.cu 10 12 13 14 15)) (.cons (basis (.cu 6 12 13 14 15)) (.cons (basis (.cu 11 12 13 14 15)) (.cons (basis (.jk 3 13 4 7 8 12)) (.cons (basis (.cu 5 6 7 8 12)) (.cons (derived12 v basis) (.cons (derived37 v basis) (.cons (derived151 v basis) (.cons (derived54 v basis) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (basis (.cu 2 3 5 6 12)) (.cons (derived58 v basis) (.cons (basis (.cu 1 2 7 8 12)) (.cons (derived166 v basis) (.cons (derived80 v basis) (.cons (basis (.jj 2 11 3 9 7 8)) (.cons (basis (.jk 3 15 4 9 11 13)) (.cons (basis (.jj 8 13 9 11 10 12)) (.cons (derived18 v basis) (.cons (basis (.jk 3 13 4 7 8 10)) (.cons (basis (.jj 2 10 3 9 7 8)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (basis (.jk 3 14 4 9 10 13)) (.cons (basis (.jj 5 13 9 10 6 12)) (.cons (basis (.jk 3 11 4 5 9 10)) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.jk 3 13 4 10 11 12)) (.cons (basis (.ca 0 4 10 11 12 13)) (.cons (basis (.jj 2 11 3 10 7 8)) (.cons (basis (.jk 0 10 4 1 2 3)) .nil)))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived168 : CNF.Clause.eval v [(2748,true),(2766,true),(1932,true),(565,false),(3038,true),(871,true),(2253,true),(1741,true),(3021,true),(3567,false)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (derived152 v basis) (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (derived116 v basis) (.cons (derived75 v basis) (.cons (derived67 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.jj 7 13 9 11 8 12)) (.cons (basis (.ca 4 5 9 11 13 14)) (.cons (basis (.jj 7 13 9 10 8 12)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 7 9 13 14 15)) (.cons (basis (.p11 10 11 12 13)) (.cons (basis (.jk 7 13 9 10 11 12)) (.cons (derived127 v basis) (.cons (basis (.p21 10 11 13 14)) (.cons (basis (.cu 2 3 7 10 11)) (.cons (derived37 v basis) (.cons (basis (.jk 3 14 4 7 10 13)) (.cons (derived118 v basis) (.cons (derived161 v basis) (.cons (basis (.ca 4 9 10 11 12 13)) .nil))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived169 : CNF.Clause.eval v [(854,false),(2748,false),(855,true),(1437,false),(1691,false),(923,false),(2220,false),(73,false),(2253,true)] = true :=
  infer_clause
    (.cons (derived77 v basis) (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (basis (.f3)) (.cons (basis (.f4)) (.cons (derived121 v basis) (.cons (basis (.f0)) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.p11 3 9 10 11)) (.cons (basis (.p11 0 4 6 9)) (.cons (derived44 v basis) (.cons (derived17 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.p11 0 4 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (derived88 v basis) (.cons (basis (.cu 3 5 6 7 8)) (.cons (basis (.cu 2 3 5 6 8)) (.cons (derived55 v basis) (.cons (basis (.jk 5 13 9 6 8 12)) (.cons (basis (.jk 0 9 4 3 5 7)) (.cons (derived60 v basis) (.cons (basis (.cu 1 2 6 9 11)) (.cons (basis (.cu 1 2 6 8 12)) (.cons (derived47 v basis) (.cons (basis (.jj 2 10 3 9 6 8)) (.cons (derived34 v basis) (.cons (basis (.cu 6 8 10 11 12)) (.cons (basis (.cu 1 2 8 10 12)) (.cons (basis (.jj 2 11 3 9 8 10)) .nil))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived170 : CNF.Clause.eval v [(2219,true),(1674,true),(923,false),(2220,false),(54,false),(569,false)] = true :=
  infer_clause
    (.cons (derived74 v basis) (.cons (basis (.jj 2 11 3 9 8 10)) (.cons (basis (.jk 3 11 4 6 8 10)) (.cons (basis (.cu 1 2 8 10 12)) (.cons (derived61 v basis) .nil)))))
    (by decide +kernel)

private theorem derived171 : CNF.Clause.eval v [(3021,true),(616,false),(890,true),(857,true),(923,false),(73,false),(871,true),(3294,true)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.f4)) (.cons (derived156 v basis) (.cons (derived75 v basis) (.cons (basis (.f1)) (.cons (basis (.f3)) (.cons (derived88 v basis) (.cons (basis (.cu 2 3 9 11 12)) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.p11 0 4 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.jk 7 14 9 11 12 13)) (.cons (basis (.ca 4 9 11 12 13 14)) (.cons (basis (.jk 9 14 10 11 12 13)) (.cons (basis (.jj 3 11 4 9 6 7)) (.cons (basis (.jj 3 11 4 9 7 10)) (.cons (derived87 v basis) (.cons (basis (.cu 5 6 7 11 12)) (.cons (basis (.cu 2 6 7 11 12)) (.cons (derived37 v basis) (.cons (basis (.ca 0 1 2 6 7 9)) (.cons (basis (.cu 2 3 5 6 8)) (.cons (basis (.cu 1 2 6 8 11)) (.cons (basis (.jj 5 11 9 10 6 8)) (.cons (basis (.ca 9 10 11 12 13 14)) (.cons (basis (.p11 3 9 10 11)) (.cons (basis (.cu 6 7 10 11 12)) (.cons (basis (.jj 2 10 3 9 6 7)) .nil))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived172 : CNF.Clause.eval v [(2476,true),(1384,true),(1963,false),(3021,false),(1674,true),(2765,true),(857,true),(73,false),(871,true),(3038,true),(3294,true)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (basis (.f3)) (.cons (basis (.f4)) (.cons (derived67 v basis) (.cons (derived75 v basis) (.cons (derived68 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.p11 0 4 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (derived88 v basis) (.cons (derived94 v basis) (.cons (basis (.ca 4 9 10 12 13 14)) (.cons (basis (.p21 9 10 12 13)) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (basis (.jj 3 10 4 9 6 8)) (.cons (basis (.jk 3 14 4 9 12 13)) (.cons (basis (.ca 4 5 9 12 13 14)) (.cons (basis (.p10 6 7 10 11)) (.cons (basis (.cu 2 6 7 10 11)) (.cons (basis (.cu 2 3 6 8 11)) (.cons (basis (.cu 6 7 11 12 13)) (.cons (derived54 v basis) (.cons (basis (.jk 5 12 9 6 8 11)) (.cons (basis (.jj 5 11 7 10 6 8)) (.cons (basis (.jj 2 12 3 9 7 11)) (.cons (derived58 v basis) (.cons (basis (.cu 8 11 12 13 15)) (.cons (basis (.jj 3 10 4 9 5 7)) (.cons (basis (.cu 1 2 7 11 13)) (.cons (basis (.jk 9 15 14 10 12 13)) (.cons (basis (.cu 2 3 5 7 11)) (.cons (basis (.jk 5 14 9 7 11 13)) (.cons (basis (.jk 3 15 4 5 9 14)) .nil))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived173 : CNF.Clause.eval v [(615,true),(295,false),(2476,false),(1384,true),(3021,false),(616,false),(2765,true),(857,true),(923,false),(569,false),(567,false),(3038,true),(3294,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.f1)) (.cons (derived121 v basis) (.cons (derived69 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.jk 3 14 4 10 12 13)) (.cons (basis (.ca 0 1 2 6 7 9)) (.cons (basis (.jj 2 11 3 9 6 7)) (.cons (basis (.cu 1 2 6 8 12)) (.cons (basis (.cu 6 7 11 12 13)) (.cons (basis (.jj 5 12 9 10 6 8)) (.cons (derived87 v basis) (.cons (basis (.jj 7 14 9 10 11 13)) (.cons (basis (.cu 2 3 7 11 13)) (.cons (basis (.cu 1 2 7 11 13)) (.cons (basis (.jj 3 12 4 10 7 11)) (.cons (basis (.jj 2 12 3 10 7 11)) (.cons (basis (.ca 0 4 10 12 13 14)) (.cons (basis (.jk 0 10 4 1 2 3)) .nil))))))))))))))))))))
    (by decide +kernel)

private theorem derived174 : CNF.Clause.eval v [(854,false),(1963,false),(616,false),(1674,true),(2765,true),(2493,true),(73,false),(871,true),(3038,true),(3294,true)] = true :=
  infer_clause
    (.cons (derived156 v basis) (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (basis (.f3)) (.cons (basis (.f4)) (.cons (derived67 v basis) (.cons (derived121 v basis) (.cons (basis (.jk 3 14 4 9 11 13)) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.p11 0 4 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.ca 4 5 9 11 13 14)) (.cons (basis (.cu 2 3 5 9 11)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.jk 7 14 9 10 12 13)) (.cons (basis (.cu 2 3 7 10 12)) (.cons (derived171 v basis) (.cons (derived88 v basis) (.cons (basis (.cu 2 3 9 11 12)) (.cons (derived22 v basis) (.cons (basis (.cu 2 3 5 6 8)) (.cons (derived172 v basis) (.cons (basis (.p01 9 10 11 12)) (.cons (basis (.cu 7 9 10 11 13)) (.cons (basis (.cu 2 7 9 10 11)) (.cons (derived58 v basis) (.cons (derived173 v basis) (.cons (derived3 v basis) (.cons (derived19 v basis) (.cons (basis (.jj 7 12 9 10 8 11)) (.cons (derived81 v basis) (.cons (derived60 v basis) (.cons (basis (.cu 6 8 11 12 13)) (.cons (basis (.cu 2 6 9 10 11)) (.cons (basis (.jj 5 11 9 10 6 8)) (.cons (basis (.jk 3 14 4 6 9 10)) (.cons (basis (.jk 0 10 4 3 5 9)) (.cons (basis (.jj 7 14 9 10 11 13)) (.cons (basis (.ca 0 4 10 11 13 14)) (.cons (basis (.cu 2 6 7 11 13)) (.cons (derived107 v basis) .nil))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived175 : CNF.Clause.eval v [(616,false),(1674,true),(2219,false),(2765,true),(2493,true),(73,false),(871,true),(3038,true),(3294,true)] = true :=
  infer_clause
    (.cons (derived77 v basis) (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (derived156 v basis) (.cons (derived75 v basis) (.cons (derived85 v basis) (.cons (derived121 v basis) (.cons (derived67 v basis) (.cons (derived68 v basis) (.cons (derived69 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.jk 7 14 9 10 12 13)) (.cons (basis (.cu 2 3 7 10 12)) (.cons (basis (.jk 3 14 4 10 12 13)) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.p11 0 4 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.ca 4 5 9 11 13 14)) (.cons (basis (.cu 2 3 5 9 11)) (.cons (basis (.jk 3 14 4 9 11 13)) (.cons (derived88 v basis) (.cons (basis (.p11 0 4 6 9)) (.cons (derived22 v basis) (.cons (derived171 v basis) (.cons (basis (.cu 8 10 11 12 13)) (.cons (basis (.p11 7 10 11 12)) (.cons (derived174 v basis) (.cons (derived37 v basis) (.cons (derived21 v basis) (.cons (derived53 v basis) (.cons (derived59 v basis) (.cons (basis (.cu 5 6 7 10 12)) (.cons (basis (.jk 0 6 4 1 2 5)) (.cons (basis (.jk 3 14 4 6 7 10)) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (basis (.cu 1 2 5 7 8)) (.cons (basis (.ca 4 9 10 12 13 14)) (.cons (basis (.jj 2 11 3 9 5 7)) (.cons (basis (.cu 2 3 9 10 12)) (.cons (basis (.jj 7 12 9 10 8 11)) (.cons (basis (.cu 5 7 11 12 13)) (.cons (basis (.cu 8 11 12 13 15)) (.cons (basis (.jk 3 12 4 6 7 11)) (.cons (basis (.cu 5 6 7 11 13)) (.cons (basis (.jj 7 14 9 10 11 13)) (.cons (basis (.jk 3 14 4 6 9 10)) (.cons (basis (.jk 3 15 4 9 10 14)) (.cons (basis (.cu 2 6 9 10 12)) (.cons (basis (.jj 7 15 10 14 12 13)) (.cons (derived81 v basis) (.cons (basis (.cu 5 6 7 12 13)) (.cons (derived19 v basis) (.cons (basis (.jj 3 12 4 10 6 7)) (.cons (basis (.jj 2 12 3 10 6 7)) (.cons (basis (.ca 0 4 10 12 13 14)) (.cons (basis (.jk 0 10 4 1 2 3)) .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived176 : CNF.Clause.eval v [(2478,true),(1387,true),(1384,true),(2222,false),(888,true),(3021,false),(2476,false),(922,true),(857,true),(3311,false)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (derived67 v basis) (.cons (derived87 v basis) (.cons (basis (.jk 3 15 4 9 10 14)) (.cons (basis (.jj 5 12 9 10 6 8)) (.cons (basis (.jj 5 12 9 10 6 11)) (.cons (basis (.cu 6 8 12 14 15)) (.cons (basis (.cu 6 11 12 13 15)) (.cons (basis (.jk 3 14 4 7 8 12)) (.cons (basis (.jj 8 15 10 14 12 13)) (.cons (derived86 v basis) .nil)))))))))))
    (by decide +kernel)

private theorem derived177 : CNF.Clause.eval v [(3021,false),(295,false),(2476,false),(1659,false),(922,true),(1675,false),(2765,true),(857,true),(565,false),(1930,true),(567,false),(3038,true),(3294,true),(3311,false)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (derived75 v basis) (.cons (derived121 v basis) (.cons (derived69 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.jk 3 14 4 10 12 13)) (.cons (basis (.cu 6 8 11 12 13)) (.cons (basis (.cu 6 7 11 12 13)) (.cons (basis (.jj 7 12 9 10 8 11)) (.cons (derived59 v basis) (.cons (basis (.cu 2 3 7 8 11)) (.cons (derived37 v basis) (.cons (derived79 v basis) (.cons (basis (.cu 2 3 5 6 8)) (.cons (basis (.cu 2 3 5 6 11)) (.cons (derived176 v basis) (.cons (basis (.jj 7 14 9 10 11 13)) (.cons (basis (.cu 2 3 7 11 13)) (.cons (basis (.cu 1 2 7 11 13)) (.cons (basis (.jj 3 12 4 10 7 11)) (.cons (basis (.jj 2 12 3 10 7 11)) (.cons (basis (.ca 0 4 10 12 13 14)) (.cons (basis (.jk 0 10 4 1 2 3)) .nil))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived178 : CNF.Clause.eval v [(1195,false),(1676,true),(2492,false),(1981,false),(857,true),(565,false),(871,true)] = true :=
  infer_clause
    (.cons (derived69 v basis) (.cons (derived75 v basis) (.cons (derived107 v basis) (.cons (basis (.jj 3 11 4 10 5 9)) (.cons (basis (.cu 5 6 7 11 13)) (.cons (basis (.jj 5 12 9 11 6 8)) (.cons (derived37 v basis) (.cons (basis (.cu 2 3 5 6 8)) .nil))))))))
    (by decide +kernel)

private theorem derived179 : CNF.Clause.eval v [(2253,false),(2492,false),(3295,false),(1981,false),(2749,true),(2748,true),(857,true),(565,false),(3021,true),(871,true),(3038,true)] = true :=
  infer_clause
    (.cons (basis (.cu 6 8 12 13 15)) (.cons (derived178 v basis) (.cons (basis (.ca 4 10 11 12 13 14)) (.cons (basis (.ca 4 10 11 13 14 15)) (.cons (basis (.cu 8 12 13 14 15)) .nil)))))
    (by decide +kernel)

private theorem derived180 : CNF.Clause.eval v [(3567,true),(1981,false),(2493,true),(871,true),(1676,true),(857,true),(565,false),(2476,false),(3038,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (derived75 v basis) (.cons (basis (.ca 4 9 11 13 14 15)) (.cons (basis (.jk 9 15 10 11 13 14)) (.cons (basis (.jj 3 11 4 9 6 7)) (.cons (basis (.jk 3 15 4 5 9 10)) (.cons (basis (.cu 5 6 7 11 13)) (.cons (basis (.jj 5 12 9 10 6 8)) (.cons (derived37 v basis) (.cons (basis (.cu 2 3 5 6 8)) .nil))))))))))
    (by decide +kernel)

private theorem derived181 : CNF.Clause.eval v [(1981,false),(2492,true),(871,true),(1676,true),(2253,false),(857,true),(565,false),(2476,false),(3021,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.p11 9 11 12 13)) (.cons (derived180 v basis) (.cons (basis (.cu 8 12 13 14 15)) (.cons (basis (.ca 4 9 11 12 13 14)) (.cons (basis (.jk 9 14 10 11 12 13)) (.cons (basis (.jj 3 11 4 9 6 7)) (.cons (derived87 v basis) (.cons (basis (.cu 5 6 7 11 13)) (.cons (basis (.jj 5 12 9 10 6 8)) (.cons (derived37 v basis) (.cons (basis (.cu 2 3 5 6 8)) .nil))))))))))))
    (by decide +kernel)

private theorem derived182 : CNF.Clause.eval v [(1981,true),(871,true),(1676,true),(1980,false),(857,true),(565,false),(2476,false),(3038,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (derived70 v basis) (.cons (derived75 v basis) (.cons (basis (.jj 7 14 9 10 11 13)) (.cons (basis (.jk 3 13 4 6 7 11)) (.cons (derived87 v basis) (.cons (basis (.cu 5 6 7 11 12)) (.cons (basis (.jj 5 12 9 10 6 8)) (.cons (derived37 v basis) (.cons (basis (.cu 2 3 5 6 8)) .nil))))))))))
    (by decide +kernel)

private theorem derived183 : CNF.Clause.eval v [(871,true),(3295,false),(2749,true),(2253,false),(857,true),(565,false),(2476,false),(3021,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (derived121 v basis) (.cons (basis (.cu 6 8 12 13 15)) (.cons (basis (.cu 3 4 9 10 12)) (.cons (basis (.ca 4 9 10 11 13 14)) (.cons (basis (.p21 10 11 13 14)) (.cons (derived118 v basis) (.cons (basis (.jj 7 13 9 10 11 12)) (.cons (basis (.cu 7 9 10 11 12)) (.cons (derived182 v basis) (.cons (derived179 v basis) (.cons (derived181 v basis) .nil))))))))))))
    (by decide +kernel)

private theorem derived184 : CNF.Clause.eval v [(171,true),(2748,true),(2749,true),(2253,false),(3021,true),(3038,true)] = true :=
  infer_clause
    (.cons (basis (.ca 0 10 11 13 14 15)) (.cons (basis (.ca 0 10 11 12 13 14)) (.cons (basis (.cu 8 12 13 14 15)) .nil)))
    (by decide +kernel)

private theorem derived185 : CNF.Clause.eval v [(1195,true),(2748,true),(2749,true),(2253,false),(3021,true),(3038,true)] = true :=
  infer_clause
    (.cons (basis (.ca 4 10 11 12 13 14)) (.cons (basis (.ca 4 10 11 13 14 15)) (.cons (basis (.cu 8 12 13 14 15)) .nil)))
    (by decide +kernel)

private theorem derived186 : CNF.Clause.eval v [(871,false),(1659,false),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (basis (.cu 3 6 7 11 12)) (.cons (derived128 v basis) (.cons (basis (.jj 7 13 9 10 11 12)) .nil))))
    (by decide +kernel)

private theorem derived187 : CNF.Clause.eval v [(3038,true),(1980,true),(871,true),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived117 v basis) (.cons (derived68 v basis) (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (derived116 v basis) (.cons (derived70 v basis) (.cons (derived121 v basis) (.cons (derived156 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.jk 7 14 9 11 12 13)) (.cons (basis (.jj 7 13 9 10 11 12)) (.cons (basis (.p11 7 11 12 13)) (.cons (basis (.p21 10 11 12 13)) (.cons (basis (.jk 7 13 9 10 11 12)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 2 3 7 10 11)) (.cons (basis (.jk 3 13 4 7 10 12)) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.jk 3 15 4 6 7 9)) (.cons (basis (.jk 8 13 9 10 11 12)) (.cons (derived0 v basis) (.cons (basis (.p11 10 11 12 13)) (.cons (basis (.p21 10 11 13 14)) (.cons (basis (.jk 7 15 9 11 13 14)) (.cons (basis (.jj 7 14 10 12 11 13)) (.cons (derived118 v basis) (.cons (basis (.cu 8 12 13 14 15)) (.cons (derived126 v basis) (.cons (basis (.cu 6 12 13 14 15)) (.cons (basis (.ca 4 9 10 11 12 13)) (.cons (derived154 v basis) (.cons (derived162 v basis) (.cons (derived168 v basis) (.cons (basis (.p11 0 4 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) .nil)))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived188 : CNF.Clause.eval v [(854,false),(2236,false),(565,false),(2237,true),(3567,false),(3294,false),(871,true),(1659,false),(2749,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (derived116 v basis) (.cons (derived152 v basis) (.cons (basis (.cu 7 9 13 14 15)) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (derived137 v basis) (.cons (derived129 v basis) (.cons (basis (.cu 6 8 11 12 15)) .nil)))))))))
    (by decide +kernel)

private theorem derived189 : CNF.Clause.eval v [(3567,false),(1980,true),(1659,false),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (derived156 v basis) (.cons (derived116 v basis) (.cons (derived70 v basis) (.cons (derived75 v basis) (.cons (derived186 v basis) (.cons (derived187 v basis) (.cons (basis (.jk 7 14 9 11 12 13)) (.cons (basis (.jj 7 13 9 10 11 12)) (.cons (basis (.p21 10 11 12 13)) (.cons (basis (.jk 7 13 9 10 11 12)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 2 3 7 10 11)) (.cons (basis (.jk 3 13 4 7 10 12)) (.cons (basis (.p11 10 11 12 13)) (.cons (derived126 v basis) (.cons (basis (.cu 8 11 13 14 15)) (.cons (derived130 v basis) (.cons (derived119 v basis) (.cons (basis (.jk 7 13 9 8 11 12)) (.cons (derived188 v basis) (.cons (derived37 v basis) (.cons (basis (.cu 5 6 7 10 12)) (.cons (basis (.jk 3 13 4 6 7 10)) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (basis (.cu 7 10 13 14 15)) (.cons (basis (.ca 4 9 10 11 12 13)) (.cons (derived118 v basis) .nil)))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived190 : CNF.Clause.eval v [(2526,true),(1181,true),(2475,false),(3567,true),(2477,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (basis (.jk 3 15 4 9 13 14)) (.cons (basis (.ca 0 4 9 13 14 15)) (.cons (basis (.p11 3 9 10 13)) (.cons (derived88 v basis) (.cons (basis (.cu 2 3 9 10 11)) .nil))))))
    (by decide +kernel)

private theorem derived191 : CNF.Clause.eval v [(1383,false),(3567,true),(1980,true),(871,true),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (derived70 v basis) (.cons (derived75 v basis) (.cons (derived116 v basis) (.cons (derived68 v basis) (.cons (basis (.p11 7 11 12 13)) (.cons (basis (.p31 7 11 12 13)) (.cons (basis (.jk 3 13 4 6 7 12)) (.cons (basis (.jj 7 13 9 10 11 12)) (.cons (basis (.p21 10 11 12 13)) (.cons (basis (.jk 7 13 9 10 11 12)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 2 3 7 10 11)) (.cons (basis (.jk 3 13 4 7 10 12)) (.cons (derived59 v basis) (.cons (basis (.cu 5 6 7 10 12)) (.cons (basis (.cu 5 6 7 12 14)) (.cons (basis (.jk 7 13 9 8 11 12)) (.cons (basis (.jk 3 13 4 6 7 10)) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (basis (.ca 4 9 10 11 12 13)) (.cons (basis (.p11 4 9 10 13)) (.cons (derived190 v basis) (.cons (basis (.jj 7 14 9 13 11 12)) (.cons (basis (.cu 8 11 12 14 15)) (.cons (basis (.jj 7 15 10 13 12 14)) (.cons (basis (.jk 3 15 4 9 10 13)) (.cons (basis (.ca 0 4 9 10 13 15)) (.cons (basis (.cu 2 3 9 10 11)) (.cons (derived88 v basis) .nil)))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived192 : CNF.Clause.eval v [(922,true),(2254,true),(2221,false),(3022,false),(1387,true),(1434,false),(2477,true),(2765,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (derived84 v basis) (.cons (basis (.jk 3 15 4 9 10 13)) (.cons (basis (.jj 5 12 9 10 6 11)) (.cons (basis (.jj 8 15 10 13 12 14)) (.cons (basis (.cu 6 11 12 14 15)) .nil))))))
    (by decide +kernel)

private theorem derived193 : CNF.Clause.eval v [(2475,false),(1387,true),(1384,true),(1434,false),(3567,true),(3038,false),(1980,true),(567,false),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived117 v basis) (.cons (derived121 v basis) (.cons (derived75 v basis) (.cons (derived116 v basis) (.cons (derived70 v basis) (.cons (basis (.jj 7 13 9 10 11 12)) (.cons (basis (.jk 8 13 9 10 11 12)) (.cons (derived0 v basis) (.cons (basis (.p21 10 11 12 13)) (.cons (basis (.cu 3 4 9 10 11)) (.cons (basis (.jj 5 11 9 10 6 8)) (.cons (basis (.p11 4 9 10 13)) (.cons (basis (.cu 6 8 11 13 14)) (.cons (derived190 v basis) (.cons (basis (.p31 8 11 12 13)) (.cons (basis (.jj 7 14 9 13 11 12)) (.cons (basis (.cu 6 8 11 12 14)) (.cons (basis (.jk 7 13 9 8 11 12)) (.cons (basis (.cu 2 3 7 8 11)) (.cons (basis (.jk 3 13 4 7 8 10)) (.cons (basis (.jk 3 13 4 7 8 12)) (.cons (derived1 v basis) (.cons (derived192 v basis) (.cons (basis (.cu 2 3 9 10 11)) (.cons (derived88 v basis) (.cons (basis (.ca 0 4 9 10 12 13)) (.cons (basis (.ca 0 4 9 10 13 15)) (.cons (basis (.jj 5 12 9 10 6 11)) (.cons (basis (.jj 8 15 10 13 12 14)) (.cons (basis (.cu 6 11 12 14 15)) .nil))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived194 : CNF.Clause.eval v [(565,false),(1678,true),(2527,true),(2526,false),(854,false),(1659,false),(1113,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived152 v basis) (.cons (derived68 v basis) (.cons (derived134 v basis) (.cons (basis (.cu 2 3 5 6 8)) (.cons (basis (.jk 3 15 4 5 9 13)) (.cons (basis (.jj 5 14 9 13 6 8)) .nil))))))
    (by decide +kernel)

private theorem derived195 : CNF.Clause.eval v [(1678,true),(2527,true),(3021,true),(2526,false),(854,false),(1659,false),(1113,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f4)) (.cons (derived194 v basis) (.cons (basis (.ca 0 1 2 3 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.cu 3 5 9 13 14)) (.cons (basis (.ca 0 4 5 9 13 15)) .nil)))))))
    (by decide +kernel)

private theorem derived196 : CNF.Clause.eval v [(2526,false),(2766,true),(2476,true),(1178,false),(854,false),(1659,false),(566,false),(1113,true),(1980,true),(2219,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (derived75 v basis) (.cons (derived0 v basis) (.cons (basis (.jj 3 10 4 9 7 8)) (.cons (derived119 v basis) (.cons (basis (.jk 7 13 9 8 11 12)) (.cons (basis (.jj 7 14 9 13 11 12)) (.cons (basis (.cu 6 8 11 12 14)) (.cons (basis (.cu 8 11 12 14 15)) (.cons (basis (.p10 6 8 10 11)) (.cons (basis (.jk 9 15 13 10 12 14)) (.cons (basis (.jj 3 10 4 9 6 8)) (.cons (basis (.cu 2 3 6 8 14)) (.cons (derived195 v basis) .nil))))))))))))))
    (by decide +kernel)

private theorem derived197 : CNF.Clause.eval v [(565,true),(1111,true),(154,false),(1963,false)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.ca 0 1 2 3 5 7)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.cu 3 5 7 10 11)) (.cons (basis (.jk 0 10 9 4 5 7)) .nil))))))
    (by decide +kernel)

private theorem derived198 : CNF.Clause.eval v [(2475,true),(1980,true),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived117 v basis) (.cons (derived152 v basis) (.cons (derived66 v basis) (.cons (derived9 v basis) (.cons (basis (.f4)) (.cons (derived70 v basis) (.cons (derived121 v basis) (.cons (derived116 v basis) (.cons (basis (.f1)) (.cons (derived68 v basis) (.cons (derived75 v basis) (.cons (basis (.jj 7 13 9 10 11 12)) (.cons (derived128 v basis) (.cons (basis (.p11 7 11 12 13)) (.cons (basis (.jk 3 13 4 6 7 11)) (.cons (derived189 v basis) (.cons (derived191 v basis) (.cons (derived37 v basis) (.cons (basis (.p21 10 11 12 13)) (.cons (basis (.jk 7 13 9 10 11 12)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 2 3 7 10 11)) (.cons (basis (.jk 3 13 4 7 10 12)) (.cons (derived22 v basis) (.cons (basis (.p31 3 6 8 9)) (.cons (derived20 v basis) (.cons (derived187 v basis) (.cons (derived94 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.p20 7 9 11 12)) (.cons (basis (.jk 8 13 9 10 11 12)) (.cons (derived0 v basis) (.cons (basis (.ca 4 9 10 11 12 13)) (.cons (basis (.p01 9 10 11 12)) (.cons (basis (.ca 0 9 10 11 12 13)) (.cons (basis (.jj 3 10 4 9 7 8)) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (derived119 v basis) (.cons (basis (.cu 6 7 10 12 14)) (.cons (basis (.cu 2 6 7 10 11)) (.cons (basis (.jk 7 13 9 8 11 12)) (.cons (basis (.p11 2 6 7 9)) (.cons (basis (.cu 2 3 8 11 12)) (.cons (derived47 v basis) (.cons (derived196 v basis) (.cons (basis (.ca 4 5 9 13 14 15)) (.cons (basis (.jk 3 15 4 9 13 14)) (.cons (basis (.jk 5 13 9 7 11 12)) (.cons (derived104 v basis) (.cons (derived197 v basis) (.cons (basis (.cu 2 3 5 6 8)) (.cons (basis (.cu 2 3 5 7 11)) (.cons (basis (.jj 3 10 4 9 5 7)) (.cons (basis (.jj 5 11 7 10 6 8)) (.cons (basis (.cu 6 8 11 13 14)) (.cons (basis (.jj 3 13 4 9 8 11)) (.cons (basis (.ca 0 4 9 13 14 15)) (.cons (derived88 v basis) (.cons (derived34 v basis) (.cons (basis (.jj 2 13 3 9 8 11)) (.cons (basis (.cu 1 2 8 11 12)) .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived199 : CNF.Clause.eval v [(565,false),(1980,true),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (derived121 v basis) (.cons (derived75 v basis) (.cons (derived152 v basis) (.cons (derived70 v basis) (.cons (derived198 v basis) (.cons (basis (.jj 7 13 9 10 11 12)) (.cons (derived128 v basis) (.cons (basis (.p11 7 11 12 13)) (.cons (basis (.jk 3 13 4 6 7 11)) (.cons (derived189 v basis) (.cons (derived191 v basis) (.cons (derived37 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived187 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (derived134 v basis) (.cons (basis (.cu 2 3 5 6 8)) (.cons (basis (.cu 2 3 5 6 11)) (.cons (basis (.jk 3 13 4 5 9 10)) (.cons (derived193 v basis) .nil)))))))))))))))))))))))
    (by decide +kernel)

private theorem derived200 : CNF.Clause.eval v [(1980,true),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (basis (.f1)) (.cons (derived66 v basis) (.cons (derived75 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.p21 10 11 12 13)) (.cons (basis (.jj 7 13 9 10 11 12)) (.cons (derived128 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (derived198 v basis) (.cons (basis (.cu 3 4 9 10 11)) (.cons (derived199 v basis) (.cons (basis (.ca 0 1 2 3 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.p11 0 4 5 9)) (.cons (basis (.ca 0 4 5 9 10 13)) (.cons (basis (.ca 0 4 9 10 12 13)) (.cons (basis (.cu 3 5 9 10 12)) .nil)))))))))))))))))))
    (by decide +kernel)

private theorem derived201 : CNF.Clause.eval v [(3567,true),(2253,false),(891,true),(1659,false),(2782,true),(2479,false),(74,true),(1113,true),(565,true),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f4)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.ca 0 1 2 3 5 9)) (.cons (basis (.p11 10 11 12 13)) (.cons (basis (.ca 0 4 10 13 14 15)) (.cons (derived90 v basis) (.cons (basis (.cu 6 7 11 13 14)) (.cons (basis (.jk 9 15 10 11 13 14)) (.cons (derived184 v basis) (.cons (basis (.cu 3 5 9 11 13)) (.cons (basis (.jk 0 11 10 4 5 9)) .nil))))))))))))
    (by decide +kernel)

private theorem derived202 : CNF.Clause.eval v [(1113,true),(565,true),(1178,true),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f0)) (.cons (basis (.f1)) (.cons (derived72 v basis) (.cons (basis (.f4)) (.cons (derived121 v basis) (.cons (derived24 v basis) (.cons (basis (.cu 3 5 6 7 8)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.ca 0 4 5 6 7 9)) (.cons (basis (.ca 0 1 2 3 5 9)) (.cons (derived200 v basis) (.cons (basis (.p21 10 11 12 13)) (.cons (basis (.p11 0 4 5 9)) (.cons (basis (.p11 0 4 9 10)) (.cons (basis (.ca 0 4 9 10 12 13)) (.cons (basis (.ca 0 4 10 11 12 13)) (.cons (basis (.cu 3 5 9 10 12)) (.cons (basis (.ca 0 1 4 5 9 10)) (.cons (basis (.ca 0 4 5 9 10 13)) (.cons (basis (.ca 0 4 5 9 10 15)) (.cons (basis (.ca 0 4 5 9 10 14)) (.cons (basis (.jj 1 6 4 5 2 3)) (.cons (basis (.cu 7 9 10 13 14)) (.cons (derived17 v basis) (.cons (derived38 v basis) (.cons (derived107 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 2 3 7 11 12)) (.cons (derived163 v basis) (.cons (derived201 v basis) (.cons (basis (.cu 8 12 13 14 15)) (.cons (basis (.ca 0 10 11 12 13 14)) (.cons (basis (.jk 9 14 10 11 12 13)) (.cons (basis (.jk 0 11 10 4 5 9)) (.cons (basis (.cu 3 5 9 11 12)) .nil))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived203 : CNF.Clause.eval v [(1113,false),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived83 v basis) (.cons (basis (.f1)) (.cons (derived66 v basis) (.cons (derived121 v basis) (.cons (basis (.f4)) (.cons (derived76 v basis) (.cons (derived152 v basis) (.cons (derived77 v basis) (.cons (derived200 v basis) (.cons (basis (.cu 3 4 7 11 12)) (.cons (basis (.p01 4 6 7 11)) (.cons (basis (.p11 10 11 12 13)) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.cu 3 4 5 9 11)) (.cons (derived7 v basis) (.cons (derived17 v basis) (.cons (basis (.cu 3 6 7 11 12)) (.cons (derived128 v basis) (.cons (basis (.jj 7 13 9 10 8 12)) (.cons (derived31 v basis) (.cons (derived44 v basis) (.cons (derived89 v basis) (.cons (derived62 v basis) (.cons (basis (.ca 0 4 6 11 12 13)) (.cons (basis (.jk 0 11 10 4 6 7)) (.cons (basis (.cu 3 6 11 12 14)) (.cons (derived184 v basis) (.cons (basis (.ca 0 5 9 11 12 14)) (.cons (basis (.cu 7 9 11 13 14)) (.cons (basis (.cu 3 6 9 11 12)) (.cons (basis (.ca 0 4 6 9 11 13)) .nil)))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived204 : CNF.Clause.eval v [(871,false),(2477,false),(565,false),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (basis (.f4)) (.cons (derived76 v basis) (.cons (derived75 v basis) (.cons (derived152 v basis) (.cons (derived77 v basis) (.cons (derived200 v basis) (.cons (basis (.p11 10 11 12 13)) (.cons (derived7 v basis) (.cons (derived17 v basis) (.cons (basis (.cu 3 6 7 11 12)) (.cons (basis (.jj 7 13 9 10 8 12)) (.cons (derived44 v basis) (.cons (derived89 v basis) (.cons (basis (.p10 2 3 5 6)) (.cons (basis (.jk 0 11 10 4 6 7)) (.cons (basis (.ca 0 4 6 7 11 13)) (.cons (derived37 v basis) (.cons (derived184 v basis) (.cons (basis (.cu 5 7 11 13 14)) (.cons (derived53 v basis) (.cons (basis (.cu 7 9 11 13 14)) (.cons (basis (.cu 2 3 5 7 8)) (.cons (basis (.ca 0 4 6 9 11 13)) (.cons (basis (.jj 3 11 6 9 5 7)) .nil)))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived205 : CNF.Clause.eval v [(1383,false),(599,false),(70,false)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (derived21 v basis) (.cons (derived53 v basis) (.cons (basis (.jk 0 6 4 1 2 5)) (.cons (basis (.cu 1 2 5 7 8)) .nil)))))
    (by decide +kernel)

private theorem derived206 : CNF.Clause.eval v [(1659,true),(2477,false),(1178,true),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (derived77 v basis) (.cons (derived121 v basis) (.cons (derived152 v basis) (.cons (derived70 v basis) (.cons (derived75 v basis) (.cons (derived203 v basis) (.cons (derived202 v basis) (.cons (derived204 v basis) (.cons (derived28 v basis) (.cons (derived22 v basis) (.cons (basis (.jk 3 13 4 10 11 12)) (.cons (basis (.p11 10 11 12 13)) (.cons (derived107 v basis) (.cons (basis (.jk 3 13 4 6 7 11)) (.cons (basis (.ca 4 10 11 12 13 14)) (.cons (basis (.ca 0 4 10 11 12 13)) (.cons (basis (.cu 7 9 12 13 14)) (.cons (basis (.jk 0 10 4 1 2 3)) (.cons (basis (.p11 0 4 9 10)) (.cons (basis (.p01 9 10 12 13)) (.cons (basis (.jj 2 11 3 10 6 7)) (.cons (basis (.p11 0 4 6 9)) (.cons (derived12 v basis) (.cons (derived19 v basis) (.cons (derived35 v basis) (.cons (basis (.jj 7 13 9 10 8 12)) (.cons (derived81 v basis) (.cons (basis (.cu 2 6 8 12 13)) (.cons (derived185 v basis) (.cons (basis (.cu 7 9 11 13 14)) (.cons (basis (.cu 5 7 11 13 14)) (.cons (basis (.jk 3 13 4 6 9 11)) (.cons (basis (.jj 2 11 3 10 5 7)) (.cons (basis (.cu 2 6 9 11 12)) (.cons (basis (.ca 4 5 9 11 12 13)) (.cons (basis (.jj 3 11 5 9 6 7)) (.cons (derived205 v basis) (.cons (derived37 v basis) (.cons (basis (.cu 2 3 5 6 8)) (.cons (derived60 v basis) (.cons (basis (.jj 5 12 9 10 6 8)) (.cons (basis (.jk 0 10 4 3 5 9)) .nil)))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived207 : CNF.Clause.eval v [(3038,false),(570,false),(635,true),(1659,false),(2237,false),(2782,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (basis (.cu 6 7 11 13 14)) (.cons (basis (.cu 8 11 13 14 15)) (.cons (basis (.jj 2 13 3 10 7 11)) (.cons (basis (.jk 3 15 4 10 13 14)) .nil)))))
    (by decide +kernel)

private theorem derived208 : CNF.Clause.eval v [(1676,true),(1981,false),(1195,false),(3038,true),(2253,false),(2476,false),(857,true),(871,true),(565,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived178 v basis) (.cons (derived181 v basis) .nil))
    (by decide +kernel)

private theorem derived209 : CNF.Clause.eval v [(570,false),(922,true),(295,false),(1659,false),(2477,false),(565,false),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (derived152 v basis) (.cons (derived68 v basis) (.cons (derived121 v basis) (.cons (basis (.p21 10 11 12 13)) (.cons (derived84 v basis) (.cons (derived200 v basis) (.cons (basis (.cu 1 2 7 11 12)) (.cons (derived203 v basis) (.cons (derived134 v basis) (.cons (derived204 v basis) (.cons (derived123 v basis) (.cons (derived45 v basis) (.cons (basis (.cu 7 9 10 13 14)) (.cons (basis (.jk 3 13 4 10 11 12)) (.cons (basis (.p11 10 11 12 13)) (.cons (basis (.jj 2 11 3 10 7 8)) (.cons (basis (.cu 1 2 7 8 13)) (.cons (basis (.cu 1 2 7 8 12)) (.cons (basis (.jj 7 13 9 10 8 12)) (.cons (derived207 v basis) (.cons (derived183 v basis) (.cons (derived185 v basis) (.cons (basis (.jk 10 15 14 11 12 13)) (.cons (basis (.jk 3 15 4 9 10 14)) (.cons (basis (.jj 7 14 9 10 8 13)) (.cons (basis (.jj 7 14 9 10 11 13)) (.cons (derived208 v basis) (.cons (basis (.p10 6 8 12 13)) (.cons (basis (.cu 6 8 12 13 14)) (.cons (basis (.cu 6 8 13 14 15)) (.cons (basis (.ca 10 11 12 13 14 15)) .nil))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived210 : CNF.Clause.eval v [(3038,true),(2253,false),(1933,true),(1195,false),(922,true),(857,true),(871,true),(565,false),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (derived121 v basis) (.cons (basis (.p21 10 11 12 13)) (.cons (derived84 v basis) (.cons (basis (.p11 10 11 12 13)) (.cons (derived183 v basis) (.cons (basis (.jk 10 15 14 11 12 13)) (.cons (basis (.jk 3 15 4 9 10 14)) (.cons (basis (.jj 7 14 9 10 8 13)) (.cons (basis (.jj 7 14 9 10 11 13)) (.cons (derived208 v basis) (.cons (basis (.p10 6 8 12 13)) (.cons (basis (.cu 6 8 12 13 14)) (.cons (basis (.cu 6 8 13 14 15)) (.cons (basis (.ca 10 11 12 13 14 15)) .nil)))))))))))))))
    (by decide +kernel)

private theorem derived211 : CNF.Clause.eval v [(73,false),(2477,false),(2475,false),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (derived152 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (derived121 v basis) (.cons (derived203 v basis) (.cons (basis (.cu 3 4 9 10 11)) (.cons (derived202 v basis) (.cons (derived206 v basis) (.cons (derived134 v basis) (.cons (derived200 v basis) (.cons (derived204 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 2 3 7 11 12)) (.cons (derived123 v basis) (.cons (derived45 v basis) (.cons (basis (.cu 7 9 10 13 14)) (.cons (basis (.cu 2 7 9 10 11)) (.cons (derived88 v basis) (.cons (derived58 v basis) (.cons (basis (.cu 2 3 9 10 11)) (.cons (derived209 v basis) (.cons (basis (.jk 0 10 4 1 2 3)) (.cons (basis (.ca 0 4 10 11 12 13)) (.cons (derived80 v basis) (.cons (derived154 v basis) (.cons (basis (.cu 2 3 7 8 13)) (.cons (basis (.jj 7 13 9 10 8 12)) (.cons (derived210 v basis) (.cons (basis (.cu 6 7 11 13 14)) (.cons (basis (.cu 8 11 13 14 15)) (.cons (derived90 v basis) (.cons (basis (.ca 0 4 10 13 14 15)) .nil))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived212 : CNF.Clause.eval v [(3038,false),(74,true),(1659,false),(891,true),(2237,false),(2782,true)] = true :=
  infer_clause
    (.cons (basis (.cu 6 7 11 13 14)) (.cons (basis (.cu 8 11 13 14 15)) (.cons (derived90 v basis) (.cons (basis (.ca 0 4 10 13 14 15)) .nil))))
    (by decide +kernel)

private theorem derived213 : CNF.Clause.eval v [(2477,false),(2475,false),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (derived152 v basis) (.cons (derived121 v basis) (.cons (basis (.cu 3 4 9 10 11)) (.cons (derived203 v basis) (.cons (derived202 v basis) (.cons (derived200 v basis) (.cons (basis (.p11 10 11 12 13)) (.cons (basis (.p21 10 11 12 13)) (.cons (basis (.cu 7 9 10 13 14)) (.cons (derived123 v basis) (.cons (derived45 v basis) (.cons (derived204 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 2 3 7 11 12)) (.cons (derived206 v basis) (.cons (derived134 v basis) (.cons (derived211 v basis) (.cons (basis (.p11 0 4 9 10)) (.cons (basis (.ca 0 4 9 10 12 13)) (.cons (basis (.ca 0 4 10 11 12 13)) (.cons (derived80 v basis) (.cons (derived154 v basis) (.cons (basis (.cu 2 3 7 8 13)) (.cons (basis (.jj 7 13 9 10 8 12)) (.cons (derived212 v basis) (.cons (derived183 v basis) (.cons (basis (.jk 10 15 14 11 12 13)) (.cons (basis (.ca 0 4 9 10 14 15)) (.cons (basis (.jj 7 14 9 10 8 13)) (.cons (basis (.jj 7 14 9 10 11 13)) (.cons (derived208 v basis) (.cons (basis (.p10 6 8 12 13)) (.cons (basis (.cu 6 8 12 13 14)) (.cons (basis (.cu 6 8 13 14 15)) (.cons (basis (.ca 10 11 12 13 14 15)) .nil)))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived214 : CNF.Clause.eval v [(1932,true),(1676,false),(2783,false),(2526,false),(2253,true),(1675,false),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (derived116 v basis) (.cons (basis (.jk 3 13 4 7 8 12)) (.cons (basis (.jj 7 14 9 13 8 12)) (.cons (derived119 v basis) (.cons (basis (.cu 6 8 12 14 15)) (.cons (basis (.jk 7 13 9 8 11 12)) (.cons (basis (.jk 10 15 13 11 12 14)) (.cons (basis (.cu 6 8 11 12 14)) .nil)))))))))
    (by decide +kernel)

private theorem derived215 : CNF.Clause.eval v [(73,true),(2526,false),(1659,false),(2475,false),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived152 v basis) (.cons (derived75 v basis) (.cons (derived70 v basis) (.cons (derived117 v basis) (.cons (basis (.p11 10 11 12 13)) (.cons (derived213 v basis) (.cons (derived118 v basis) (.cons (basis (.p21 10 11 13 14)) (.cons (basis (.cu 3 4 9 10 11)) (.cons (derived203 v basis) (.cons (derived202 v basis) (.cons (derived200 v basis) (.cons (basis (.cu 5 6 7 11 12)) (.cons (derived37 v basis) (.cons (basis (.cu 2 3 5 6 8)) (.cons (derived134 v basis) (.cons (basis (.jk 3 13 4 5 9 10)) (.cons (basis (.jj 5 11 9 10 6 8)) (.cons (basis (.cu 6 8 11 13 14)) (.cons (basis (.p31 8 11 12 13)) (.cons (basis (.cu 2 3 5 6 11)) (.cons (derived128 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.jk 8 13 9 10 11 12)) (.cons (derived0 v basis) (.cons (basis (.p21 10 11 12 13)) (.cons (basis (.ca 0 4 9 10 12 13)) (.cons (basis (.ca 0 4 9 10 13 15)) (.cons (basis (.jj 5 12 9 10 6 8)) (.cons (basis (.jj 5 12 9 10 6 11)) (.cons (derived214 v basis) (.cons (derived1 v basis) (.cons (basis (.cu 2 3 7 8 12)) (.cons (basis (.jk 3 13 4 7 8 10)) (.cons (basis (.jk 3 13 4 7 8 11)) (.cons (basis (.jj 8 15 10 13 12 14)) (.cons (derived108 v basis) (.cons (basis (.cu 6 11 12 14 15)) (.cons (basis (.jj 8 14 9 13 11 12)) .nil))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived216 : CNF.Clause.eval v [(2526,false),(1659,false),(2475,false),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived152 v basis) (.cons (derived75 v basis) (.cons (derived68 v basis) (.cons (derived70 v basis) (.cons (derived117 v basis) (.cons (basis (.p11 10 11 12 13)) (.cons (derived213 v basis) (.cons (derived118 v basis) (.cons (basis (.p21 10 11 13 14)) (.cons (basis (.cu 3 4 9 10 11)) (.cons (derived203 v basis) (.cons (derived202 v basis) (.cons (derived200 v basis) (.cons (basis (.cu 5 6 7 11 12)) (.cons (derived37 v basis) (.cons (basis (.cu 2 3 5 6 8)) (.cons (derived134 v basis) (.cons (basis (.jk 3 13 4 5 9 10)) (.cons (basis (.jj 5 11 9 10 6 8)) (.cons (basis (.cu 6 8 11 13 14)) (.cons (basis (.p31 8 11 12 13)) (.cons (basis (.cu 2 3 5 6 11)) (.cons (derived128 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.jk 8 13 9 10 11 12)) (.cons (derived0 v basis) (.cons (basis (.p21 10 11 12 13)) (.cons (derived215 v basis) (.cons (derived88 v basis) (.cons (basis (.cu 2 3 9 10 11)) (.cons (derived84 v basis) (.cons (basis (.jk 3 15 4 9 10 13)) (.cons (basis (.jj 5 12 9 10 6 8)) (.cons (derived214 v basis) (.cons (derived1 v basis) (.cons (basis (.cu 2 3 7 8 12)) (.cons (basis (.jk 3 13 4 7 8 10)) (.cons (basis (.jk 3 13 4 7 8 11)) (.cons (derived192 v basis) (.cons (derived108 v basis) (.cons (basis (.jj 8 14 9 13 11 12)) .nil))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived217 : CNF.Clause.eval v [(1659,false),(2475,false),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived152 v basis) (.cons (derived75 v basis) (.cons (derived70 v basis) (.cons (derived116 v basis) (.cons (basis (.p21 10 11 12 13)) (.cons (derived213 v basis) (.cons (derived118 v basis) (.cons (basis (.p21 10 12 13 14)) (.cons (basis (.p11 10 11 12 13)) (.cons (basis (.p21 10 11 13 14)) (.cons (basis (.cu 3 4 9 10 11)) (.cons (basis (.p11 4 9 10 13)) (.cons (derived128 v basis) (.cons (derived203 v basis) (.cons (derived202 v basis) (.cons (derived200 v basis) (.cons (basis (.cu 5 6 7 11 12)) (.cons (derived134 v basis) (.cons (derived37 v basis) (.cons (basis (.jk 3 13 4 5 9 10)) (.cons (basis (.cu 2 3 5 6 8)) (.cons (basis (.jj 5 11 9 10 6 8)) (.cons (basis (.cu 6 8 11 13 14)) (.cons (derived216 v basis) (.cons (derived190 v basis) (.cons (derived126 v basis) (.cons (derived188 v basis) (.cons (derived119 v basis) (.cons (basis (.jk 7 13 9 8 11 12)) .nil)))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived218 : CNF.Clause.eval v [(2475,false),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (derived70 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.jk 3 13 4 10 11 12)) (.cons (basis (.cu 3 4 9 10 11)) (.cons (derived213 v basis) (.cons (derived128 v basis) (.cons (derived22 v basis) (.cons (basis (.jk 3 13 4 6 9 10)) (.cons (basis (.cu 2 6 9 10 11)) (.cons (derived217 v basis) (.cons (derived107 v basis) (.cons (basis (.ca 0 4 10 11 12 13)) (.cons (basis (.jk 0 10 4 1 2 3)) (.cons (basis (.p11 0 4 9 10)) (.cons (basis (.jj 2 11 3 10 6 7)) (.cons (derived81 v basis) (.cons (derived19 v basis) .nil)))))))))))))))))))
    (by decide +kernel)

private theorem derived219 : CNF.Clause.eval v [(2526,false),(569,false),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived117 v basis) (.cons (basis (.f3)) (.cons (basis (.f1)) (.cons (derived70 v basis) (.cons (derived116 v basis) (.cons (derived75 v basis) (.cons (derived218 v basis) (.cons (basis (.ca 4 9 10 11 12 13)) (.cons (basis (.jk 7 13 9 10 11 12)) (.cons (basis (.ca 0 9 10 11 12 13)) (.cons (derived120 v basis) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (basis (.p21 10 11 12 13)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 2 3 7 10 11)) (.cons (basis (.jk 3 13 4 7 10 12)) (.cons (basis (.cu 6 7 10 12 14)) (.cons (basis (.cu 5 6 7 10 11)) (.cons (derived37 v basis) (.cons (basis (.cu 2 6 7 10 11)) (.cons (basis (.ca 0 1 2 6 7 9)) (.cons (basis (.p10 6 7 10 11)) (.cons (basis (.jk 8 13 9 10 11 12)) (.cons (derived0 v basis) (.cons (basis (.jj 3 10 4 9 7 8)) (.cons (derived119 v basis) (.cons (basis (.jk 7 13 9 8 11 12)) (.cons (basis (.p21 9 10 11 12)) (.cons (basis (.jk 3 13 4 9 11 12)) (.cons (basis (.p01 9 10 11 12)) (.cons (derived203 v basis) (.cons (basis (.jk 9 14 13 10 11 12)) (.cons (basis (.cu 6 8 11 12 14)) (.cons (basis (.cu 8 11 12 14 15)) (.cons (basis (.jj 2 11 3 9 6 8)) (.cons (basis (.jk 9 15 13 10 12 14)) (.cons (basis (.cu 1 2 6 8 14)) (.cons (derived195 v basis) .nil)))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived220 : CNF.Clause.eval v [(3567,false),(565,false),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived117 v basis) (.cons (derived70 v basis) (.cons (derived116 v basis) (.cons (derived75 v basis) (.cons (derived218 v basis) (.cons (basis (.ca 4 9 10 11 12 13)) (.cons (basis (.jk 7 13 9 10 11 12)) (.cons (basis (.ca 0 9 10 11 12 13)) (.cons (derived120 v basis) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (basis (.p21 10 11 12 13)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 2 3 7 10 11)) (.cons (basis (.jk 3 13 4 7 10 12)) (.cons (basis (.cu 6 7 10 12 14)) (.cons (basis (.cu 5 6 7 10 11)) (.cons (derived37 v basis) (.cons (basis (.p10 6 7 10 11)) (.cons (basis (.jk 8 13 9 10 11 12)) (.cons (derived0 v basis) (.cons (basis (.jj 3 10 4 9 7 8)) (.cons (derived119 v basis) (.cons (basis (.jk 7 13 9 8 11 12)) (.cons (derived154 v basis) (.cons (basis (.ca 9 10 11 12 13 14)) (.cons (basis (.p11 10 11 12 13)) (.cons (basis (.cu 8 12 13 14 15)) (.cons (basis (.cu 6 12 13 14 15)) (.cons (derived188 v basis) (.cons (derived168 v basis) (.cons (basis (.cu 8 11 13 14 15)) .nil))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived221 : CNF.Clause.eval v [(73,false),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (derived116 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (derived68 v basis) (.cons (basis (.jk 7 13 9 10 11 12)) (.cons (derived218 v basis) (.cons (basis (.ca 4 9 10 11 12 13)) (.cons (basis (.ca 0 9 10 11 12 13)) (.cons (derived120 v basis) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (basis (.cu 2 6 7 10 11)) (.cons (derived54 v basis) (.cons (basis (.p10 6 7 10 11)) (.cons (derived203 v basis) (.cons (derived200 v basis) (.cons (basis (.p11 10 11 12 13)) (.cons (derived88 v basis) (.cons (basis (.p11 0 4 5 9)) (.cons (derived58 v basis) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.cu 1 2 7 11 12)) (.cons (derived219 v basis) (.cons (derived220 v basis) (.cons (basis (.ca 9 10 11 13 14 15)) (.cons (basis (.jk 3 15 4 9 13 14)) (.cons (basis (.cu 6 7 11 13 14)) (.cons (basis (.jj 2 13 3 9 7 11)) .nil))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived222 : CNF.Clause.eval v [(2526,false),(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived117 v basis) (.cons (derived70 v basis) (.cons (derived116 v basis) (.cons (derived75 v basis) (.cons (derived218 v basis) (.cons (basis (.p21 9 10 11 12)) (.cons (derived221 v basis) (.cons (basis (.ca 0 4 9 11 12 13)) (.cons (basis (.ca 4 9 10 11 12 13)) (.cons (basis (.jk 7 13 9 10 11 12)) (.cons (basis (.ca 0 9 10 11 12 13)) (.cons (derived120 v basis) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (basis (.p21 10 11 12 13)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 2 3 7 10 11)) (.cons (basis (.jk 3 13 4 7 10 12)) (.cons (basis (.cu 6 7 10 12 14)) (.cons (basis (.cu 5 6 7 10 11)) (.cons (derived37 v basis) (.cons (basis (.p10 6 7 10 11)) (.cons (basis (.jk 8 13 9 10 11 12)) (.cons (derived0 v basis) (.cons (basis (.jj 3 10 4 9 7 8)) (.cons (derived119 v basis) (.cons (basis (.jk 7 13 9 8 11 12)) (.cons (derived94 v basis) (.cons (basis (.p01 9 10 11 12)) (.cons (derived203 v basis) (.cons (basis (.jk 9 14 13 10 11 12)) (.cons (basis (.cu 6 8 11 12 14)) (.cons (basis (.cu 8 11 12 14 15)) (.cons (basis (.jj 3 11 4 9 6 8)) (.cons (basis (.jk 9 15 13 10 12 14)) (.cons (basis (.cu 2 3 6 8 14)) (.cons (derived195 v basis) .nil)))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived223 : CNF.Clause.eval v [(3567,true),(2526,true),(73,true),(891,true),(1659,false),(2475,true),(2749,true)] = true :=
  infer_clause
    (.cons (basis (.ca 9 10 11 13 14 15)) (.cons (basis (.ca 0 4 9 13 14 15)) (.cons (basis (.cu 6 7 11 13 14)) (.cons (derived115 v basis) .nil))))
    (by decide +kernel)

private theorem derived224 : CNF.Clause.eval v [(2748,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (derived75 v basis) (.cons (derived116 v basis) (.cons (derived117 v basis) (.cons (basis (.p21 10 11 12 13)) (.cons (basis (.p11 10 11 12 13)) (.cons (basis (.jk 8 13 9 10 11 12)) (.cons (basis (.jk 7 13 9 10 11 12)) (.cons (derived0 v basis) (.cons (derived200 v basis) (.cons (derived218 v basis) (.cons (basis (.ca 9 10 11 12 13 14)) (.cons (basis (.ca 4 9 10 11 12 13)) (.cons (basis (.ca 0 9 10 11 12 13)) (.cons (derived120 v basis) (.cons (derived38 v basis) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (derived93 v basis) (.cons (basis (.p10 6 7 10 11)) (.cons (basis (.cu 2 3 7 10 11)) (.cons (basis (.cu 2 3 7 11 12)) (.cons (basis (.jk 3 13 4 7 10 12)) (.cons (basis (.cu 6 7 10 12 14)) (.cons (derived221 v basis) (.cons (derived222 v basis) (.cons (derived223 v basis) (.cons (derived162 v basis) (.cons (derived220 v basis) (.cons (derived130 v basis) .nil)))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived225 : CNF.Clause.eval v [(871,true),(3038,false),(3567,false),(1659,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (basis (.cu 7 9 13 14 15)) (.cons (derived224 v basis) (.cons (basis (.cu 10 11 13 14 15)) (.cons (derived125 v basis) (.cons (basis (.cu 8 11 13 14 15)) (.cons (basis (.p21 11 12 13 14)) (.cons (derived130 v basis) (.cons (derived138 v basis) .nil)))))))))
    (by decide +kernel)

private theorem derived226 : CNF.Clause.eval v [(3038,false),(73,true),(3567,false),(1659,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (derived116 v basis) (.cons (derived152 v basis) (.cons (derived76 v basis) (.cons (derived77 v basis) (.cons (derived75 v basis) (.cons (derived66 v basis) (.cons (basis (.f0)) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.cu 7 9 13 14 15)) (.cons (derived224 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.cu 10 11 13 14 15)) (.cons (basis (.p21 11 12 13 14)) (.cons (basis (.ca 0 4 9 10 11 13)) (.cons (basis (.cu 8 12 13 14 15)) (.cons (derived225 v basis) (.cons (derived4 v basis) (.cons (derived17 v basis) (.cons (basis (.cu 3 6 7 11 12)) (.cons (basis (.jk 7 13 9 8 10 11)) (.cons (derived39 v basis) (.cons (derived44 v basis) (.cons (derived89 v basis) (.cons (basis (.p20 7 9 11 12)) (.cons (basis (.cu 8 10 11 12 14)) (.cons (basis (.cu 5 8 10 11 12)) (.cons (basis (.cu 3 6 10 11 12)) (.cons (derived62 v basis) (.cons (basis (.ca 0 4 6 9 13 14)) (.cons (basis (.ca 0 5 9 11 12 14)) (.cons (basis (.jj 3 10 4 9 5 8)) (.cons (basis (.cu 3 4 5 9 11)) (.cons (derived139 v basis) (.cons (basis (.cu 3 5 6 7 8)) (.cons (basis (.p10 2 3 5 6)) (.cons (derived124 v basis) (.cons (basis (.jk 0 5 4 1 2 3)) .nil)))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived227 : CNF.Clause.eval v [(2749,true),(3038,true),(2748,false)] = true :=
  infer_clause
    (.cons (derived69 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.cu 3 4 10 11 12)) (.cons (derived105 v basis) (.cons (basis (.ca 0 4 10 11 13 14)) (.cons (basis (.cu 2 3 10 11 12)) (.cons (basis (.jk 0 10 4 1 2 3)) .nil))))))))
    (by decide +kernel)

private theorem derived228 : CNF.Clause.eval v [(565,true),(3294,false),(2477,true),(1178,false),(3038,true),(73,true),(3567,false)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.f0)) (.cons (basis (.f1)) (.cons (derived66 v basis) (.cons (derived153 v basis) (.cons (derived75 v basis) (.cons (derived116 v basis) (.cons (basis (.cu 8 12 13 14 15)) (.cons (basis (.cu 10 12 13 14 15)) (.cons (basis (.cu 7 9 13 14 15)) (.cons (basis (.ca 0 1 2 3 5 7)) (.cons (basis (.ca 0 1 2 3 5 9)) (.cons (derived24 v basis) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.cu 3 5 6 7 8)) (.cons (basis (.ca 0 4 5 6 7 9)) (.cons (derived55 v basis) (.cons (derived140 v basis) (.cons (derived17 v basis) (.cons (derived38 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (derived93 v basis) (.cons (basis (.p21 4 5 9 10)) (.cons (derived159 v basis) (.cons (basis (.ca 0 4 5 9 13 14)) (.cons (derived141 v basis) (.cons (basis (.cu 2 3 6 8 12)) (.cons (basis (.cu 3 5 7 8 10)) (.cons (basis (.jj 3 10 4 9 6 8)) (.cons (basis (.jk 7 13 9 8 10 12)) (.cons (derived162 v basis) (.cons (basis (.cu 6 8 10 12 14)) .nil))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived229 : CNF.Clause.eval v [(1930,true),(1435,false),(871,true),(2253,true),(2765,true),(1179,false),(1178,false),(3038,true),(3567,false),(2748,false)] = true :=
  infer_clause
    (.cons (derived9 v basis) (.cons (basis (.f4)) (.cons (derived116 v basis) (.cons (derived75 v basis) (.cons (derived156 v basis) (.cons (derived22 v basis) (.cons (basis (.p31 3 6 8 9)) (.cons (derived20 v basis) (.cons (basis (.cu 7 9 13 14 15)) (.cons (basis (.jk 7 13 9 8 10 12)) (.cons (basis (.jj 3 10 4 9 7 8)) (.cons (basis (.cu 2 3 8 10 12)) (.cons (derived119 v basis) (.cons (basis (.jj 3 11 4 9 8 10)) (.cons (basis (.jk 7 14 9 8 11 13)) (.cons (derived160 v basis) (.cons (basis (.p00 8 10 11 13)) (.cons (basis (.cu 8 10 13 14 15)) .nil))))))))))))))))))
    (by decide +kernel)

private theorem derived230 : CNF.Clause.eval v [(871,true),(565,false),(1179,false),(3294,false),(2492,true),(1178,false),(3038,true),(3567,false),(3021,true)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (derived66 v basis) (.cons (derived75 v basis) (.cons (basis (.cu 8 12 13 14 15)) (.cons (basis (.cu 10 12 13 14 15)) (.cons (derived224 v basis) (.cons (derived38 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (derived93 v basis) (.cons (basis (.ca 4 5 9 11 12 13)) (.cons (basis (.cu 6 7 10 11 12)) (.cons (basis (.jj 3 11 4 9 7 10)) (.cons (basis (.cu 2 3 7 10 12)) (.cons (derived229 v basis) (.cons (derived10 v basis) (.cons (derived92 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (derived37 v basis) (.cons (basis (.jj 3 11 4 9 7 8)) (.cons (derived165 v basis) .nil)))))))))))))))))))))
    (by decide +kernel)

private theorem derived231 : CNF.Clause.eval v [(1980,true),(1178,false),(3038,true),(73,true),(3567,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived152 v basis) (.cons (derived121 v basis) (.cons (derived156 v basis) (.cons (derived116 v basis) (.cons (basis (.cu 7 9 13 14 15)) (.cons (basis (.p20 7 9 11 12)) (.cons (basis (.jj 7 13 9 10 11 12)) (.cons (basis (.jk 7 14 9 11 12 13)) (.cons (basis (.ca 0 4 9 11 12 13)) (.cons (basis (.cu 10 12 13 14 15)) (.cons (basis (.cu 8 12 13 14 15)) (.cons (derived228 v basis) (.cons (derived230 v basis) (.cons (derived4 v basis) (.cons (derived158 v basis) (.cons (basis (.jk 7 13 9 8 10 12)) .nil))))))))))))))))
    (by decide +kernel)

private theorem derived232 : CNF.Clause.eval v [(1930,true),(1674,false),(3294,false),(1178,false),(3038,true),(73,true),(3567,false)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (basis (.cu 10 12 13 14 15)) (.cons (basis (.jk 7 13 9 8 10 12)) (.cons (derived162 v basis) (.cons (basis (.cu 6 8 10 12 14)) .nil)))))
    (by decide +kernel)

private theorem derived233 : CNF.Clause.eval v [(3294,false),(854,false),(615,true),(871,true),(1178,false),(3038,true),(73,true),(3567,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (derived85 v basis) (.cons (basis (.f1)) (.cons (derived67 v basis) (.cons (derived153 v basis) (.cons (derived75 v basis) (.cons (derived94 v basis) (.cons (derived28 v basis) (.cons (basis (.cu 3 4 9 10 12)) (.cons (basis (.cu 7 9 13 14 15)) (.cons (basis (.cu 10 12 13 14 15)) (.cons (basis (.cu 8 12 13 14 15)) (.cons (basis (.cu 7 9 12 13 14)) (.cons (basis (.p01 9 10 12 13)) (.cons (derived228 v basis) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (basis (.cu 2 3 5 6 8)) (.cons (basis (.jk 3 14 4 5 9 13)) (.cons (basis (.jk 5 13 9 6 8 12)) (.cons (basis (.cu 2 3 6 8 12)) (.cons (basis (.jj 3 10 4 9 6 8)) (.cons (derived232 v basis) (.cons (derived18 v basis) (.cons (basis (.jj 8 13 9 11 10 12)) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (basis (.cu 3 4 9 11 12)) (.cons (derived230 v basis) .nil)))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived234 : CNF.Clause.eval v [(565,false),(1708,true),(2494,true),(2492,false),(854,false),(615,true)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (derived67 v basis) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (basis (.cu 2 3 5 6 10)) (.cons (basis (.jk 3 14 4 5 9 11)) (.cons (basis (.jj 5 12 9 11 6 10)) .nil))))))
    (by decide +kernel)

private theorem derived235 : CNF.Clause.eval v [(1930,false),(3294,true),(567,false),(854,false),(1113,true),(615,true),(73,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived157 v basis) (.cons (derived75 v basis) (.cons (derived67 v basis) (.cons (derived74 v basis) (.cons (derived153 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.jk 8 14 9 11 12 13)) (.cons (derived108 v basis) (.cons (derived18 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (basis (.jk 8 14 9 10 12 13)) (.cons (basis (.jj 3 11 4 9 7 8)) (.cons (basis (.jk 3 14 4 7 8 11)) (.cons (basis (.ca 4 9 11 12 13 14)) (.cons (basis (.p11 0 4 9 11)) (.cons (basis (.ca 0 4 11 12 13 14)) (.cons (basis (.jj 3 12 4 11 7 8)) (.cons (derived86 v basis) (.cons (basis (.jj 8 14 9 11 12 13)) (.cons (basis (.ca 0 4 9 11 14 15)) (.cons (basis (.jj 8 15 11 14 12 13)) (.cons (basis (.cu 6 10 12 13 15)) (.cons (derived234 v basis) (.cons (basis (.ca 0 1 2 3 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.cu 3 5 9 11 12)) (.cons (basis (.ca 0 4 5 9 11 14)) .nil))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived236 : CNF.Clause.eval v [(565,true),(2494,true),(2492,false),(1113,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.ca 0 1 2 3 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.cu 3 5 9 11 12)) (.cons (basis (.ca 0 4 5 9 11 14)) .nil))))))
    (by decide +kernel)

private theorem derived237 : CNF.Clause.eval v [(2492,false),(1964,true),(2765,false),(3294,true),(567,false),(854,false),(566,false),(1113,true),(615,true),(1178,false),(73,true),(3567,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived156 v basis) (.cons (derived75 v basis) (.cons (derived74 v basis) (.cons (derived152 v basis) (.cons (basis (.f1)) (.cons (derived67 v basis) (.cons (derived235 v basis) (.cons (basis (.jj 3 10 4 9 7 8)) (.cons (derived154 v basis) (.cons (basis (.jk 7 14 9 8 12 13)) (.cons (basis (.cu 3 4 9 11 12)) (.cons (basis (.jj 7 12 9 11 8 10)) (.cons (basis (.p11 0 4 9 11)) (.cons (basis (.cu 6 8 10 12 13)) (.cons (basis (.p00 8 10 12 13)) (.cons (basis (.ca 0 4 11 12 13 14)) (.cons (basis (.jj 3 10 4 9 6 8)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (basis (.jj 3 12 4 11 7 10)) (.cons (basis (.cu 2 3 6 8 12)) (.cons (basis (.cu 2 3 7 10 13)) (.cons (basis (.jj 7 14 9 11 10 13)) (.cons (derived236 v basis) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (basis (.cu 2 3 5 6 8)) (.cons (basis (.jk 3 14 4 5 9 11)) (.cons (basis (.jj 5 12 9 11 6 8)) .nil)))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived238 : CNF.Clause.eval v [(2782,true),(1384,true),(857,true),(565,false),(1965,true),(1179,false),(2492,true),(2765,false),(1930,true),(568,false),(566,false),(1980,false),(1178,false),(2749,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived156 v basis) (.cons (derived68 v basis) (.cons (derived75 v basis) (.cons (derived224 v basis) (.cons (basis (.jk 7 14 9 8 10 13)) (.cons (basis (.cu 2 3 8 10 13)) (.cons (basis (.jj 3 11 4 9 8 10)) (.cons (basis (.cu 6 8 10 11 13)) (.cons (basis (.p10 8 10 11 12)) (.cons (basis (.jj 3 10 4 9 6 8)) (.cons (basis (.cu 8 10 12 13 15)) (.cons (basis (.cu 2 3 6 8 12)) (.cons (basis (.jk 9 15 14 11 12 13)) (.cons (basis (.jj 5 12 7 11 6 8)) (.cons (basis (.jk 3 15 4 5 9 14)) (.cons (basis (.jj 3 11 4 9 5 7)) (.cons (basis (.jk 5 14 9 7 10 13)) (.cons (basis (.cu 2 3 5 7 10)) .nil))))))))))))))))))
    (by decide +kernel)

private theorem derived239 : CNF.Clause.eval v [(565,false),(1965,true),(1435,false),(1179,false),(2492,true),(2765,false),(1930,true),(2237,false),(568,false),(854,false),(566,false),(615,true),(1980,false),(1178,false),(2749,false),(3567,false),(3021,true)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (derived75 v basis) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (basis (.cu 2 3 5 6 8)) (.cons (basis (.cu 2 3 5 6 10)) (.cons (derived238 v basis) (.cons (basis (.cu 6 10 13 14 15)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (basis (.p10 6 10 12 13)) (.cons (basis (.p00 8 10 11 13)) (.cons (basis (.jj 5 12 7 11 6 10)) (.cons (basis (.jk 5 11 9 7 8 10)) (.cons (basis (.jj 3 11 4 9 5 7)) (.cons (basis (.cu 2 3 5 7 8)) .nil))))))))))))))
    (by decide +kernel)

private theorem derived240 : CNF.Clause.eval v [(2782,false),(1386,true),(69,true),(1435,false),(155,false),(2765,false),(1930,true),(2237,false),(1980,false),(3567,false)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.cu 6 10 13 14 15)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (basis (.p10 6 10 12 13)) (.cons (basis (.p00 8 10 11 13)) (.cons (basis (.jj 5 12 7 11 6 10)) (.cons (basis (.jk 5 11 9 7 8 10)) (.cons (basis (.jk 0 11 9 4 5 7)) (.cons (basis (.cu 3 4 5 7 8)) .nil)))))))))
    (by decide +kernel)

private theorem derived241 : CNF.Clause.eval v [(2765,false),(2237,false),(3294,true),(568,false),(567,false),(1658,false),(566,false),(1113,true),(1383,true),(615,true),(1980,false),(1178,false),(2749,false),(73,true),(3567,false),(3021,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.f1)) (.cons (derived156 v basis) (.cons (derived75 v basis) (.cons (derived66 v basis) (.cons (derived37 v basis) (.cons (derived235 v basis) (.cons (derived224 v basis) (.cons (basis (.cu 6 7 10 11 12)) (.cons (basis (.cu 6 7 10 12 13)) (.cons (derived237 v basis) (.cons (basis (.ca 4 9 11 12 13 14)) (.cons (basis (.ca 0 9 11 12 13 14)) (.cons (basis (.ca 4 5 9 11 12 13)) (.cons (basis (.jj 3 11 4 9 7 10)) (.cons (basis (.cu 2 3 7 10 13)) (.cons (derived239 v basis) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.ca 0 4 5 6 7 9)) (.cons (basis (.cu 3 4 5 6 8)) (.cons (basis (.cu 3 4 5 6 10)) (.cons (derived240 v basis) (.cons (basis (.jk 7 14 9 8 10 13)) (.cons (basis (.cu 2 3 8 10 13)) (.cons (basis (.jj 3 11 4 9 8 10)) (.cons (basis (.cu 6 8 10 11 13)) (.cons (basis (.p10 8 10 11 12)) (.cons (basis (.jj 3 10 4 9 6 8)) (.cons (basis (.cu 8 10 12 13 15)) (.cons (basis (.cu 2 3 6 8 12)) (.cons (basis (.jk 9 15 14 11 12 13)) (.cons (basis (.jj 5 12 7 11 6 8)) (.cons (basis (.ca 0 4 5 9 14 15)) (.cons (basis (.jk 0 11 9 4 5 7)) (.cons (basis (.jk 5 14 9 7 10 13)) (.cons (basis (.cu 3 4 5 7 10)) .nil)))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived242 : CNF.Clause.eval v [(1178,false),(73,true),(3567,false),(1659,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (derived9 v basis) (.cons (basis (.f4)) (.cons (derived157 v basis) (.cons (derived156 v basis) (.cons (derived75 v basis) (.cons (basis (.f1)) (.cons (derived67 v basis) (.cons (derived224 v basis) (.cons (derived226 v basis) (.cons (derived227 v basis) (.cons (basis (.cu 3 4 9 10 12)) (.cons (derived231 v basis) (.cons (basis (.cu 3 6 7 11 12)) (.cons (basis (.cu 2 6 7 11 12)) (.cons (basis (.cu 5 6 7 11 12)) (.cons (derived22 v basis) (.cons (derived38 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (derived94 v basis) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (derived37 v basis) (.cons (basis (.p31 3 6 8 9)) (.cons (derived93 v basis) (.cons (basis (.cu 6 7 10 11 12)) (.cons (derived20 v basis) (.cons (derived233 v basis) (.cons (basis (.jk 8 14 9 11 12 13)) (.cons (derived108 v basis) (.cons (basis (.jk 7 14 9 8 11 13)) (.cons (derived235 v basis) (.cons (basis (.jj 3 10 4 9 7 8)) (.cons (derived154 v basis) (.cons (basis (.jk 7 14 9 8 12 13)) (.cons (derived241 v basis) (.cons (basis (.jk 7 14 9 10 12 13)) (.cons (basis (.jk 9 14 11 10 12 13)) (.cons (basis (.cu 2 3 7 10 12)) (.cons (basis (.jj 3 11 4 9 7 10)) (.cons (basis (.jk 3 14 4 7 10 11)) (.cons (basis (.ca 4 9 11 12 13 14)) (.cons (basis (.ca 0 4 9 11 14 15)) (.cons (derived236 v basis) (.cons (basis (.jj 10 15 11 14 12 13)) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (basis (.cu 2 3 5 6 8)) (.cons (basis (.cu 6 8 12 13 15)) (.cons (basis (.jk 3 14 4 5 9 11)) (.cons (basis (.jj 5 12 9 11 6 8)) .nil)))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived243 : CNF.Clause.eval v [(2253,true),(1930,true),(3294,true),(567,false),(2750,false),(1179,true),(73,true)] = true :=
  infer_clause
    (.cons (derived156 v basis) (.cons (derived153 v basis) (.cons (derived74 v basis) (.cons (basis (.jk 7 14 9 8 12 13)) (.cons (basis (.jj 8 14 9 11 12 13)) (.cons (basis (.cu 2 3 7 8 12)) (.cons (basis (.ca 0 4 9 11 14 15)) (.cons (basis (.jk 3 11 4 7 8 10)) (.cons (basis (.cu 8 10 11 14 15)) .nil)))))))))
    (by decide +kernel)

private theorem derived244 : CNF.Clause.eval v [(2765,true),(2253,false),(2270,true),(3294,true),(1434,false),(1384,true),(567,false),(2750,false),(1179,true),(1178,true),(73,true)] = true :=
  infer_clause
    (.cons (derived69 v basis) (.cons (derived152 v basis) (.cons (derived86 v basis) (.cons (basis (.p11 0 4 9 10)) (.cons (basis (.ca 0 4 9 10 12 13)) (.cons (basis (.ca 0 4 10 12 13 14)) (.cons (basis (.jj 5 12 9 10 6 8)) (.cons (basis (.cu 6 8 12 13 15)) (.cons (basis (.jj 3 12 4 10 7 8)) (.cons (basis (.jj 10 15 11 14 12 13)) (.cons (basis (.cu 2 3 7 8 13)) (.cons (basis (.ca 0 4 9 11 14 15)) (.cons (basis (.jj 7 14 9 11 8 13)) .nil)))))))))))))
    (by decide +kernel)

private theorem derived245 : CNF.Clause.eval v [(3294,true),(565,false),(567,false),(854,false),(1113,true),(1948,false),(615,true),(2493,false),(1178,true),(73,true),(3567,false),(3021,true)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (derived152 v basis) (.cons (derived74 v basis) (.cons (derived69 v basis) (.cons (derived121 v basis) (.cons (derived224 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (basis (.jk 3 11 4 5 9 10)) (.cons (basis (.cu 2 3 5 6 8)) (.cons (basis (.cu 3 4 10 11 12)) (.cons (basis (.p01 4 9 10 11)) (.cons (basis (.p11 0 4 9 11)) (.cons (basis (.ca 0 4 9 11 12 13)) (.cons (basis (.ca 0 4 9 10 11 14)) (.cons (derived235 v basis) (.cons (basis (.ca 0 4 11 12 13 14)) (.cons (basis (.jj 7 13 9 11 8 10)) (.cons (basis (.jj 7 12 9 11 8 10)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (basis (.ca 0 4 9 10 13 14)) (.cons (basis (.jj 5 13 9 10 6 8)) (.cons (basis (.cu 6 8 13 14 15)) (.cons (derived243 v basis) (.cons (derived86 v basis) (.cons (derived244 v basis) (.cons (basis (.jj 3 12 4 11 7 8)) (.cons (basis (.cu 3 4 10 12 13)) (.cons (basis (.cu 7 9 10 12 13)) (.cons (basis (.cu 2 3 7 8 13)) (.cons (basis (.p01 4 9 10 12)) (.cons (basis (.ca 0 4 9 10 12 14)) (.cons (basis (.jj 7 14 9 12 8 13)) (.cons (basis (.ca 0 4 9 12 14 15)) (.cons (basis (.cu 8 10 12 14 15)) .nil)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived246 : CNF.Clause.eval v [(565,false),(567,false),(3021,true),(854,false),(1113,true),(1948,false),(615,true),(2493,false),(1178,true),(73,true),(3567,false)] = true :=
  infer_clause
    (.cons (derived152 v basis) (.cons (derived153 v basis) (.cons (derived245 v basis) (.cons (basis (.cu 10 12 13 14 15)) (.cons (basis (.cu 8 12 13 14 15)) (.cons (basis (.jj 8 13 9 11 10 12)) (.cons (basis (.jj 7 13 9 11 8 12)) (.cons (derived18 v basis) (.cons (derived164 v basis) .nil)))))))))
    (by decide +kernel)

private theorem derived247 : CNF.Clause.eval v [(73,true),(3567,false),(1659,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived69 v basis) (.cons (derived121 v basis) (.cons (derived116 v basis) (.cons (derived85 v basis) (.cons (basis (.f1)) (.cons (derived66 v basis) (.cons (derived75 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (derived224 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.cu 3 4 10 11 12)) (.cons (derived226 v basis) (.cons (derived242 v basis) (.cons (basis (.p01 4 9 10 11)) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (basis (.p30 7 9 11 13)) (.cons (basis (.cu 3 6 7 11 13)) (.cons (basis (.cu 5 6 7 11 13)) (.cons (basis (.cu 2 6 7 11 13)) (.cons (derived28 v basis) (.cons (derived38 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (derived37 v basis) (.cons (derived93 v basis) (.cons (derived246 v basis) (.cons (basis (.ca 0 1 2 3 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.ca 0 4 5 9 10 11)) (.cons (basis (.cu 3 5 9 10 12)) (.cons (basis (.cu 3 5 9 10 13)) (.cons (basis (.ca 0 4 9 10 12 13)) (.cons (basis (.p11 4 9 10 12)) (.cons (basis (.ca 0 4 9 10 13 14)) (.cons (basis (.cu 10 12 13 14 15)) (.cons (basis (.ca 0 4 9 12 13 14)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (derived235 v basis) (.cons (basis (.jj 7 13 9 12 8 10)) .nil)))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived248 : CNF.Clause.eval v [(922,false),(1674,true),(2765,false),(2782,true),(2492,false),(1384,true),(295,false),(615,true),(3294,true),(857,true),(567,false),(569,false),(3021,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f1)) (.cons (derived67 v basis) (.cons (derived152 v basis) (.cons (derived74 v basis) (.cons (basis (.f4)) (.cons (basis (.ca 0 1 2 6 7 9)) (.cons (basis (.jk 3 14 4 11 12 13)) (.cons (basis (.jj 2 10 3 9 6 7)) (.cons (basis (.jj 2 10 3 9 6 8)) (.cons (basis (.cu 6 7 10 12 13)) (.cons (basis (.cu 1 2 6 8 12)) (.cons (basis (.jj 5 12 9 11 6 8)) (.cons (basis (.jk 3 14 4 5 9 11)) (.cons (basis (.jj 7 14 9 11 10 13)) (.cons (basis (.cu 2 3 7 10 13)) (.cons (basis (.cu 1 2 7 10 13)) (.cons (basis (.jj 3 12 4 11 7 10)) (.cons (basis (.jj 2 12 3 11 7 10)) (.cons (basis (.ca 0 4 11 12 13 14)) (.cons (derived51 v basis) .nil)))))))))))))))))))))
    (by decide +kernel)

private theorem derived249 : CNF.Clause.eval v [(2765,false),(2782,true),(2220,false),(2492,false),(1384,true),(295,false),(615,true),(3294,true),(857,true),(567,false),(1948,false),(569,false),(3567,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (derived74 v basis) (.cons (derived67 v basis) (.cons (derived117 v basis) (.cons (basis (.f4)) (.cons (derived68 v basis) (.cons (basis (.jk 3 14 4 11 12 13)) (.cons (derived224 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.jk 3 11 4 5 9 10)) (.cons (basis (.cu 7 9 10 12 13)) (.cons (basis (.cu 6 8 10 12 13)) (.cons (derived248 v basis) (.cons (basis (.jk 3 14 4 9 10 13)) (.cons (basis (.jj 3 12 4 11 9 10)) (.cons (basis (.jk 3 14 4 9 10 12)) (.cons (basis (.jj 5 13 9 10 6 8)) (.cons (basis (.p01 9 10 12 13)) (.cons (basis (.ca 0 4 11 12 13 14)) (.cons (basis (.cu 8 10 12 14 15)) (.cons (basis (.cu 6 8 13 14 15)) (.cons (basis (.p30 8 9 12 13)) (.cons (basis (.cu 2 3 9 12 13)) (.cons (derived51 v basis) (.cons (derived86 v basis) (.cons (basis (.jk 3 15 4 9 12 14)) (.cons (basis (.jj 2 12 3 11 7 8)) (.cons (basis (.jj 7 14 9 12 8 13)) (.cons (basis (.cu 1 2 7 8 13)) .nil)))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived250 : CNF.Clause.eval v [(2494,false),(571,false),(2270,true),(295,false),(956,false),(3294,true)] = true :=
  infer_clause
    (.cons (derived153 v basis) (.cons (derived152 v basis) (.cons (basis (.jj 8 14 9 11 12 13)) (.cons (basis (.jj 7 14 9 11 8 13)) (.cons (derived86 v basis) (.cons (basis (.cu 1 2 7 8 13)) (.cons (basis (.jj 2 12 3 11 7 8)) .nil)))))))
    (by decide +kernel)

private theorem derived251 : CNF.Clause.eval v [(3055,false),(2750,false),(1676,false),(2765,true),(1930,true),(3294,true)] = true :=
  infer_clause
    (.cons (derived74 v basis) (.cons (derived156 v basis) (.cons (basis (.jj 10 15 11 14 12 13)) (.cons (basis (.cu 8 10 11 14 15)) (.cons (basis (.cu 6 8 12 13 15)) (.cons (basis (.jk 3 11 4 7 8 10)) (.cons (basis (.jk 7 14 9 8 12 13)) (.cons (derived154 v basis) .nil))))))))
    (by decide +kernel)

private theorem derived252 : CNF.Clause.eval v [(1930,true),(2493,false),(1178,true),(1384,true),(295,false),(615,true),(3294,true),(857,true),(567,false),(1948,false),(569,false),(3567,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (derived69 v basis) (.cons (derived67 v basis) (.cons (derived68 v basis) (.cons (derived153 v basis) (.cons (derived152 v basis) (.cons (basis (.f4)) (.cons (derived74 v basis) (.cons (derived224 v basis) (.cons (basis (.cu 3 4 10 11 12)) (.cons (basis (.p01 4 9 10 11)) (.cons (basis (.ca 4 9 11 12 13 14)) (.cons (basis (.cu 2 3 9 11 12)) (.cons (basis (.jk 3 14 4 11 12 13)) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.jk 3 11 4 5 9 10)) (.cons (basis (.jj 7 13 9 11 8 10)) (.cons (basis (.jj 7 12 9 11 8 10)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (derived249 v basis) (.cons (basis (.ca 4 9 10 12 13 14)) (.cons (basis (.jj 5 12 9 10 6 8)) (.cons (basis (.cu 2 3 9 10 12)) (.cons (basis (.jk 3 14 4 9 10 13)) (.cons (derived103 v basis) (.cons (basis (.jj 5 13 9 10 6 8)) (.cons (basis (.cu 6 8 13 14 15)) (.cons (derived251 v basis) (.cons (basis (.jk 3 15 4 9 11 14)) (.cons (basis (.jj 8 14 9 11 12 13)) (.cons (basis (.jj 7 14 9 11 8 13)) (.cons (derived250 v basis) (.cons (derived86 v basis) (.cons (basis (.cu 2 3 7 8 13)) (.cons (derived51 v basis) (.cons (basis (.jj 3 12 4 11 7 8)) (.cons (basis (.ca 0 4 11 12 13 14)) .nil)))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived253 : CNF.Clause.eval v [(1932,true),(632,true),(888,true),(3294,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (derived74 v basis) (.cons (basis (.f4)) (.cons (basis (.jk 3 14 4 11 12 13)) (.cons (basis (.jj 2 12 3 11 7 8)) (.cons (basis (.jj 3 12 4 11 7 8)) (.cons (derived51 v basis) (.cons (basis (.ca 0 4 11 12 13 14)) .nil))))))))
    (by decide +kernel)

private theorem derived254 : CNF.Clause.eval v [(1178,true),(295,false),(854,false),(615,true),(3294,true),(857,true),(565,false),(567,false),(3038,true),(1948,false),(569,false),(3567,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived69 v basis) (.cons (derived157 v basis) (.cons (derived67 v basis) (.cons (derived153 v basis) (.cons (derived68 v basis) (.cons (basis (.cu 2 3 5 6 8)) (.cons (basis (.jk 8 14 9 11 12 13)) (.cons (derived108 v basis) (.cons (derived224 v basis) (.cons (basis (.cu 3 4 10 11 12)) (.cons (basis (.p01 4 9 10 11)) (.cons (basis (.ca 4 9 11 12 13 14)) (.cons (basis (.cu 2 3 9 11 12)) (.cons (basis (.jk 3 14 4 9 11 13)) (.cons (derived252 v basis) (.cons (derived18 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (basis (.cu 1 2 7 8 10)) (.cons (basis (.jk 8 14 9 10 12 13)) (.cons (basis (.jk 3 14 4 7 8 11)) (.cons (derived253 v basis) (.cons (derived86 v basis) (.cons (basis (.jj 8 14 9 11 12 13)) (.cons (derived234 v basis) (.cons (basis (.jk 3 15 4 9 11 14)) (.cons (basis (.cu 6 10 12 13 15)) (.cons (basis (.jj 8 15 11 14 12 13)) .nil)))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived255 : CNF.Clause.eval v [(2253,true),(1178,false),(854,false),(615,true),(3294,true),(73,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived77 v basis) (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (basis (.f3)) (.cons (basis (.f4)) (.cons (derived156 v basis) (.cons (derived153 v basis) (.cons (derived75 v basis) (.cons (derived67 v basis) (.cons (derived68 v basis) (.cons (derived157 v basis) (.cons (derived54 v basis) (.cons (derived58 v basis) (.cons (basis (.jk 8 14 9 11 12 13)) (.cons (derived108 v basis) (.cons (basis (.p11 0 4 6 9)) (.cons (derived44 v basis) (.cons (derived17 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.p11 0 4 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived88 v basis) (.cons (basis (.jk 7 14 9 8 12 13)) (.cons (basis (.jj 8 14 9 11 12 13)) (.cons (basis (.cu 2 3 7 8 12)) (.cons (basis (.cu 1 2 7 8 12)) (.cons (basis (.jj 3 10 4 9 7 8)) (.cons (basis (.jj 3 11 4 9 7 8)) (.cons (basis (.jk 3 14 4 7 8 11)) (.cons (basis (.jj 2 11 3 9 7 8)) (.cons (derived18 v basis) (.cons (basis (.ca 4 9 11 12 13 14)) (.cons (basis (.jk 3 15 4 9 11 14)) (.cons (basis (.jk 8 14 9 10 12 13)) (.cons (derived234 v basis) (.cons (basis (.jj 8 15 11 14 12 13)) (.cons (basis (.cu 6 10 12 13 15)) .nil)))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived256 : CNF.Clause.eval v [(1930,false),(1932,true),(295,false),(3294,true),(567,false),(3021,true)] = true :=
  infer_clause
    (.cons (basis (.cu 2 3 7 8 10)) (.cons (basis (.cu 1 2 7 8 10)) (.cons (derived253 v basis) .nil)))
    (by decide +kernel)

private theorem derived257 : CNF.Clause.eval v [(923,true),(3055,false),(1435,false),(2253,false),(1963,true),(1386,true),(1384,true),(295,false),(615,true),(3294,true),(857,true),(567,false),(3038,true),(1948,false),(569,false),(3567,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (derived152 v basis) (.cons (derived156 v basis) (.cons (derived67 v basis) (.cons (derived86 v basis) (.cons (derived256 v basis) (.cons (basis (.jk 3 14 4 9 11 13)) (.cons (basis (.jk 3 13 4 9 11 12)) (.cons (basis (.jj 5 13 9 11 6 10)) (.cons (basis (.jj 7 12 9 11 8 10)) (.cons (basis (.jj 5 12 9 11 6 8)) (.cons (basis (.cu 6 10 13 14 15)) (.cons (basis (.cu 6 8 12 13 15)) (.cons (derived249 v basis) (.cons (basis (.jk 7 14 9 10 12 13)) (.cons (basis (.jj 10 15 11 14 12 13)) (.cons (basis (.cu 2 3 7 10 12)) (.cons (basis (.jk 3 14 4 7 10 11)) .nil))))))))))))))))))
    (by decide +kernel)

private theorem derived258 : CNF.Clause.eval v [(923,false),(1435,false),(1930,true),(1178,false),(295,false),(2237,false),(854,false),(615,true),(3294,true),(565,false),(2749,false),(566,false),(569,false),(3567,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived9 v basis) (.cons (basis (.f4)) (.cons (derived75 v basis) (.cons (derived156 v basis) (.cons (derived224 v basis) (.cons (derived17 v basis) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (basis (.cu 6 7 10 11 12)) (.cons (basis (.jk 7 14 9 11 12 13)) (.cons (derived22 v basis) (.cons (basis (.p31 3 6 8 9)) (.cons (derived20 v basis) (.cons (basis (.cu 2 3 9 11 12)) (.cons (basis (.jj 2 11 3 9 7 10)) (.cons (basis (.ca 4 9 11 12 13 14)) (.cons (basis (.cu 1 2 7 10 12)) (.cons (basis (.cu 1 2 7 10 13)) (.cons (basis (.jk 7 14 9 10 12 13)) (.cons (derived239 v basis) .nil)))))))))))))))))))
    (by decide +kernel)

private theorem derived259 : CNF.Clause.eval v [(2494,true),(2253,false),(295,false),(854,false),(615,true),(3294,true),(857,true),(565,false),(3038,true),(566,false),(569,false),(3567,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived157 v basis) (.cons (derived156 v basis) (.cons (derived85 v basis) (.cons (derived75 v basis) (.cons (derived67 v basis) (.cons (derived68 v basis) (.cons (derived17 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived86 v basis) (.cons (derived256 v basis) (.cons (derived224 v basis) (.cons (derived28 v basis) (.cons (derived254 v basis) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (basis (.cu 6 7 10 11 12)) (.cons (basis (.cu 2 3 5 6 10)) (.cons (basis (.cu 2 3 5 6 8)) (.cons (basis (.jk 8 14 9 11 12 13)) (.cons (derived108 v basis) (.cons (basis (.jk 7 14 9 8 11 13)) (.cons (derived227 v basis) (.cons (basis (.jk 3 14 4 5 9 11)) (.cons (derived258 v basis) (.cons (basis (.jk 3 15 4 9 11 14)) (.cons (derived257 v basis) .nil))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived260 : CNF.Clause.eval v [(2493,true),(1930,true),(1178,false),(295,false),(854,false),(615,true),(3294,true),(565,false),(3038,true),(566,false),(569,false),(3567,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (derived157 v basis) (.cons (derived156 v basis) (.cons (derived67 v basis) (.cons (basis (.jk 8 14 9 11 12 13)) (.cons (derived108 v basis) (.cons (basis (.jk 7 14 9 8 11 13)) (.cons (derived224 v basis) (.cons (derived227 v basis) (.cons (derived17 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.jk 3 14 4 9 11 13)) (.cons (basis (.ca 4 5 9 11 13 14)) (.cons (derived258 v basis) .nil)))))))))))))))
    (by decide +kernel)

private theorem derived261 : CNF.Clause.eval v [(3294,true),(3567,false),(1659,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (basis (.f3)) (.cons (derived77 v basis) (.cons (basis (.f4)) (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (derived156 v basis) (.cons (derived75 v basis) (.cons (derived152 v basis) (.cons (derived247 v basis) (.cons (basis (.p11 0 4 6 9)) (.cons (derived44 v basis) (.cons (derived17 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.p11 0 4 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (derived134 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived225 v basis) (.cons (derived28 v basis) (.cons (derived88 v basis) (.cons (basis (.jk 7 14 9 11 12 13)) (.cons (basis (.cu 2 6 7 11 12)) (.cons (basis (.cu 5 6 7 11 12)) (.cons (derived54 v basis) (.cons (derived37 v basis) (.cons (derived58 v basis) (.cons (basis (.cu 2 3 5 6 8)) (.cons (derived254 v basis) (.cons (basis (.cu 3 4 9 10 12)) (.cons (derived255 v basis) (.cons (derived86 v basis) (.cons (derived256 v basis) (.cons (derived259 v basis) (.cons (basis (.jk 9 14 11 10 12 13)) (.cons (derived260 v basis) (.cons (basis (.p11 9 11 12 13)) (.cons (basis (.jj 7 13 9 11 8 10)) (.cons (basis (.jj 7 12 9 11 8 10)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (derived249 v basis) .nil))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived262 : CNF.Clause.eval v [(3567,false),(1659,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (derived77 v basis) (.cons (basis (.f1)) (.cons (derived66 v basis) (.cons (basis (.f4)) (.cons (derived116 v basis) (.cons (derived152 v basis) (.cons (derived70 v basis) (.cons (derived75 v basis) (.cons (basis (.f3)) (.cons (derived67 v basis) (.cons (derived224 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.cu 7 9 13 14 15)) (.cons (derived247 v basis) (.cons (basis (.p11 0 4 6 9)) (.cons (derived88 v basis) (.cons (derived44 v basis) (.cons (derived17 v basis) (.cons (derived22 v basis) (.cons (derived38 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (derived225 v basis) (.cons (derived56 v basis) (.cons (derived93 v basis) (.cons (basis (.p11 0 4 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (derived134 v basis) (.cons (basis (.jk 3 14 4 5 9 13)) (.cons (derived261 v basis) (.cons (basis (.cu 10 12 13 14 15)) (.cons (basis (.cu 8 12 13 14 15)) (.cons (derived167 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (derived119 v basis) (.cons (derived154 v basis) (.cons (basis (.jk 7 13 9 8 10 12)) (.cons (basis (.jk 7 13 9 8 11 12)) (.cons (basis (.jj 7 13 9 11 8 12)) (.cons (basis (.jk 5 13 9 7 8 12)) (.cons (basis (.jk 3 14 4 9 11 13)) (.cons (basis (.jk 3 13 4 6 9 11)) (.cons (basis (.cu 2 3 5 7 8)) (.cons (basis (.p11 3 9 10 11)) (.cons (derived169 v basis) (.cons (derived37 v basis) (.cons (derived114 v basis) (.cons (derived21 v basis) (.cons (basis (.cu 5 6 7 11 12)) (.cons (basis (.cu 5 6 8 11 12)) (.cons (basis (.jk 0 6 4 1 2 5)) (.cons (basis (.jj 2 11 3 9 6 8)) (.cons (basis (.cu 2 6 8 10 12)) (.cons (derived170 v basis) (.cons (basis (.cu 8 10 11 12 15)) (.cons (basis (.cu 5 8 10 11 12)) (.cons (basis (.jj 7 15 13 14 11 12)) (.cons (basis (.jj 2 10 3 9 5 8)) (.cons (basis (.jk 3 14 4 6 7 13)) (.cons (basis (.cu 1 2 5 8 12)) (.cons (basis (.jj 5 13 6 7 8 12)) .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived263 : CNF.Clause.eval v [(2219,false),(634,false),(3038,false),(1980,true),(73,false),(3567,true),(2748,false)] = true :=
  infer_clause
    (.cons (derived77 v basis) (.cons (basis (.f4)) (.cons (derived74 v basis) (.cons (derived121 v basis) (.cons (derived116 v basis) (.cons (derived68 v basis) (.cons (derived70 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.p11 0 4 6 9)) (.cons (derived44 v basis) (.cons (derived17 v basis) (.cons (derived22 v basis) (.cons (basis (.jk 3 11 4 6 9 10)) (.cons (derived56 v basis) (.cons (derived88 v basis) (.cons (basis (.cu 8 10 11 12 14)) (.cons (basis (.cu 8 10 11 13 14)) (.cons (basis (.jj 7 14 9 13 11 12)) (.cons (basis (.jk 3 15 4 9 13 14)) (.cons (basis (.jj 2 13 3 9 10 11)) (.cons (basis (.cu 1 2 10 11 12)) (.cons (basis (.p10 1 2 7 10)) (.cons (derived41 v basis) (.cons (derived58 v basis) (.cons (basis (.jk 3 13 4 6 10 11)) (.cons (derived42 v basis) (.cons (basis (.cu 2 6 10 11 12)) (.cons (basis (.p10 2 6 9 10)) .nil))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived264 : CNF.Clause.eval v [(854,true),(73,false),(1659,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (basis (.f1)) (.cons (derived77 v basis) (.cons (basis (.f4)) (.cons (derived75 v basis) (.cons (basis (.f3)) (.cons (derived152 v basis) (.cons (derived70 v basis) (.cons (derived116 v basis) (.cons (derived68 v basis) (.cons (basis (.p11 0 4 6 9)) (.cons (derived44 v basis) (.cons (derived17 v basis) (.cons (derived56 v basis) (.cons (basis (.jk 3 15 4 6 7 9)) (.cons (derived88 v basis) (.cons (derived262 v basis) (.cons (derived224 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (derived37 v basis) (.cons (derived114 v basis) (.cons (derived21 v basis) (.cons (derived59 v basis) (.cons (basis (.cu 5 6 7 11 12)) (.cons (basis (.cu 5 6 7 11 13)) (.cons (derived205 v basis) (.cons (basis (.jk 0 6 4 1 2 5)) (.cons (basis (.jk 7 13 9 8 11 12)) (.cons (basis (.p20 7 9 11 12)) (.cons (basis (.jk 7 15 9 11 13 14)) (.cons (basis (.cu 5 6 8 11 12)) (.cons (basis (.jk 3 13 4 9 11 12)) (.cons (basis (.p11 3 9 10 11)) (.cons (basis (.jj 2 10 3 9 5 7)) (.cons (basis (.cu 5 7 10 11 12)) (.cons (basis (.jj 2 11 3 9 7 10)) (.cons (derived263 v basis) (.cons (basis (.jj 5 11 6 7 8 10)) (.cons (basis (.cu 1 2 5 8 10)) (.cons (basis (.jj 2 11 3 9 5 8)) (.cons (basis (.cu 5 8 11 13 14)) (.cons (basis (.cu 5 8 11 12 14)) (.cons (derived110 v basis) (.cons (basis (.jj 7 14 9 13 11 12)) (.cons (derived61 v basis) (.cons (basis (.jk 3 15 4 9 13 14)) (.cons (basis (.cu 1 2 8 11 12)) (.cons (basis (.jj 2 13 3 9 8 11)) .nil))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived265 : CNF.Clause.eval v [(2219,true),(1980,true),(854,false),(73,false),(1930,true),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f0)) (.cons (derived70 v basis) (.cons (derived85 v basis) (.cons (derived152 v basis) (.cons (derived77 v basis) (.cons (basis (.f4)) (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (derived116 v basis) (.cons (derived68 v basis) (.cons (basis (.p11 0 4 6 9)) (.cons (derived44 v basis) (.cons (derived17 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.p20 7 9 11 12)) (.cons (basis (.ca 4 5 9 11 12 13)) (.cons (derived22 v basis) (.cons (basis (.jk 3 12 4 6 9 11)) (.cons (basis (.jk 3 13 4 9 11 12)) (.cons (basis (.jk 3 15 4 6 7 9)) (.cons (basis (.p11 7 11 12 13)) (.cons (basis (.jk 7 15 9 11 13 14)) (.cons (basis (.cu 3 5 6 7 8)) (.cons (derived55 v basis) (.cons (basis (.p11 0 4 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.cu 2 3 5 6 8)) (.cons (derived88 v basis) (.cons (basis (.jk 5 11 9 6 8 10)) (.cons (basis (.p11 7 8 10 11)) (.cons (basis (.jk 5 11 9 7 8 10)) (.cons (basis (.jk 7 13 9 8 11 12)) (.cons (basis (.cu 2 3 5 7 8)) (.cons (basis (.jk 0 9 4 3 5 7)) (.cons (derived60 v basis) (.cons (basis (.cu 1 2 6 9 11)) (.cons (basis (.cu 1 2 6 8 10)) (.cons (derived47 v basis) (.cons (basis (.jj 2 11 3 9 6 8)) (.cons (derived34 v basis) (.cons (basis (.cu 6 8 11 13 14)) (.cons (basis (.cu 6 8 11 12 14)) (.cons (basis (.cu 1 2 8 11 12)) (.cons (basis (.jj 7 14 9 13 11 12)) (.cons (basis (.jj 2 13 3 9 8 11)) (.cons (basis (.jk 3 15 4 9 13 14)) .nil)))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived266 : CNF.Clause.eval v [(1980,true),(854,false),(73,false),(1930,true),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (derived74 v basis) (.cons (derived121 v basis) (.cons (derived77 v basis) (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (basis (.f3)) (.cons (basis (.f4)) (.cons (derived152 v basis) (.cons (derived70 v basis) (.cons (derived116 v basis) (.cons (basis (.p11 0 4 6 9)) (.cons (derived44 v basis) (.cons (derived17 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.p11 0 4 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.cu 2 3 5 6 10)) (.cons (derived224 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (derived22 v basis) (.cons (basis (.jk 3 11 4 6 9 10)) (.cons (basis (.jk 3 15 4 6 7 9)) (.cons (derived88 v basis) (.cons (basis (.p11 7 11 12 13)) (.cons (basis (.p20 7 9 11 12)) (.cons (basis (.jk 7 15 9 11 13 14)) (.cons (basis (.jk 3 13 4 9 11 12)) (.cons (basis (.p11 3 9 10 11)) (.cons (derived265 v basis) (.cons (basis (.cu 8 10 11 12 14)) (.cons (basis (.cu 8 10 11 13 14)) (.cons (derived263 v basis) (.cons (basis (.jj 7 14 9 13 11 12)) (.cons (basis (.jj 2 11 3 9 7 10)) (.cons (basis (.ca 4 5 9 13 14 15)) (.cons (basis (.cu 6 7 10 11 12)) (.cons (basis (.jk 5 13 9 6 10 11)) (.cons (basis (.jj 2 10 3 9 6 7)) (.cons (basis (.cu 2 6 10 11 12)) (.cons (derived19 v basis) (.cons (basis (.p10 2 6 9 10)) (.cons (derived81 v basis) .nil)))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived267 : CNF.Clause.eval v [(923,false),(650,true),(2526,false),(295,false),(615,true),(854,false),(1113,true),(569,false),(1659,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (basis (.f3)) (.cons (basis (.f1)) (.cons (derived116 v basis) (.cons (basis (.ca 0 1 2 6 7 9)) (.cons (derived224 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.p11 3 9 10 11)) (.cons (basis (.cu 2 3 9 11 12)) (.cons (basis (.jj 2 11 3 9 8 10)) (.cons (basis (.jj 2 10 3 9 6 7)) (.cons (basis (.cu 8 10 11 12 14)) (.cons (basis (.cu 6 8 10 11 12)) (.cons (basis (.p10 8 10 11 12)) (.cons (basis (.cu 6 7 10 11 12)) (.cons (basis (.jj 2 10 3 9 6 8)) (.cons (basis (.jj 2 11 3 9 7 10)) (.cons (basis (.cu 1 2 6 8 14)) (.cons (basis (.cu 1 2 7 10 12)) (.cons (derived195 v basis) (.cons (basis (.jj 7 14 9 13 10 12)) (.cons (basis (.jk 9 15 13 11 12 14)) (.cons (basis (.cu 8 10 12 14 15)) .nil)))))))))))))))))))))))
    (by decide +kernel)

private theorem derived268 : CNF.Clause.eval v [(2219,false),(616,true),(3038,false),(569,false),(2748,false)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (derived70 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.cu 6 8 10 11 12)) (.cons (basis (.cu 8 10 11 13 14)) (.cons (basis (.jj 2 10 3 9 6 8)) (.cons (basis (.jk 3 13 4 9 10 11)) .nil)))))))
    (by decide +kernel)

private theorem derived269 : CNF.Clause.eval v [(3038,false),(73,false),(1930,true),(1659,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived77 v basis) (.cons (derived66 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.f1)) (.cons (derived70 v basis) (.cons (derived68 v basis) (.cons (derived152 v basis) (.cons (derived74 v basis) (.cons (derived116 v basis) (.cons (derived262 v basis) (.cons (derived264 v basis) (.cons (derived266 v basis) (.cons (basis (.cu 2 6 7 11 12)) (.cons (derived54 v basis) (.cons (derived58 v basis) (.cons (basis (.cu 1 2 7 11 12)) (.cons (basis (.p11 2 6 7 9)) (.cons (derived47 v basis) (.cons (derived34 v basis) (.cons (basis (.ca 0 1 2 6 7 9)) (.cons (basis (.p11 0 4 6 9)) (.cons (derived44 v basis) (.cons (derived17 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.p11 0 4 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.cu 2 3 5 6 8)) (.cons (derived134 v basis) (.cons (derived88 v basis) (.cons (derived224 v basis) (.cons (basis (.cu 7 9 11 13 14)) (.cons (basis (.cu 6 7 11 13 14)) (.cons (basis (.jk 3 13 4 5 9 11)) (.cons (basis (.jj 2 13 3 9 7 11)) (.cons (basis (.jk 3 15 4 9 13 14)) (.cons (basis (.jj 7 14 9 13 8 10)) (.cons (basis (.cu 1 2 8 10 14)) (.cons (derived267 v basis) (.cons (basis (.jk 3 13 4 9 11 12)) (.cons (basis (.jk 3 15 4 9 11 13)) (.cons (basis (.jj 7 12 9 11 8 10)) (.cons (basis (.jj 5 12 9 11 6 8)) (.cons (basis (.cu 1 2 6 8 12)) (.cons (derived268 v basis) (.cons (basis (.jk 7 13 9 8 10 11)) (.cons (basis (.jk 3 11 4 7 8 10)) (.cons (basis (.jk 5 11 9 6 8 10)) (.cons (derived154 v basis) (.cons (basis (.cu 6 8 10 12 14)) (.cons (basis (.jj 7 14 9 13 8 12)) (.cons (basis (.jj 10 15 11 13 12 14)) (.cons (basis (.cu 6 8 12 14 15)) .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived270 : CNF.Clause.eval v [(2493,true),(2219,true),(3038,true),(296,false),(1980,false),(1386,true),(565,false),(1113,true),(569,false),(1930,true),(3294,false),(3567,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (derived116 v basis) (.cons (derived75 v basis) (.cons (basis (.jk 3 14 4 9 11 13)) (.cons (basis (.ca 4 9 11 13 14 15)) (.cons (basis (.ca 4 5 9 11 13 14)) (.cons (basis (.jj 2 11 3 9 8 10)) (.cons (basis (.jk 5 11 9 7 8 10)) (.cons (basis (.cu 1 2 8 10 12)) (.cons (basis (.cu 2 3 5 7 8)) (.cons (basis (.jk 7 13 9 8 10 12)) (.cons (basis (.jj 3 11 4 9 5 7)) (.cons (basis (.cu 6 10 12 13 14)) (.cons (basis (.jj 5 12 7 11 6 10)) .nil))))))))))))))
    (by decide +kernel)

private theorem derived271 : CNF.Clause.eval v [(2219,true),(3038,true),(296,false),(295,false),(1980,false),(1386,true),(1384,true),(857,true),(565,false),(871,true),(569,false),(1930,true),(567,false),(3294,false),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (derived85 v basis) (.cons (derived121 v basis) (.cons (basis (.f1)) (.cons (derived68 v basis) (.cons (derived152 v basis) (.cons (derived74 v basis) (.cons (basis (.f4)) (.cons (basis (.jk 3 15 4 6 7 9)) (.cons (derived46 v basis) (.cons (basis (.jk 8 15 9 11 13 14)) (.cons (derived45 v basis) (.cons (basis (.jk 3 15 4 11 13 14)) (.cons (derived224 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.jk 3 11 4 5 9 10)) (.cons (derived28 v basis) (.cons (basis (.cu 7 9 12 13 14)) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.jk 3 11 4 7 8 10)) (.cons (basis (.p31 7 8 10 11)) (.cons (derived154 v basis) (.cons (basis (.jk 3 11 4 6 7 10)) (.cons (derived270 v basis) (.cons (basis (.p11 9 11 12 13)) (.cons (basis (.jj 7 13 9 11 8 12)) (.cons (basis (.jj 7 12 9 11 8 10)) (.cons (basis (.cu 6 8 12 13 14)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (basis (.jj 5 12 9 10 6 8)) (.cons (basis (.jj 5 12 9 11 6 8)) (.cons (basis (.jj 7 13 9 11 10 12)) (.cons (basis (.p01 9 10 12 13)) (.cons (derived99 v basis) (.cons (basis (.jk 9 15 11 10 13 14)) (.cons (basis (.cu 2 3 7 10 12)) (.cons (basis (.cu 1 2 7 10 12)) (.cons (basis (.cu 6 7 10 13 14)) (.cons (basis (.jj 3 13 4 11 7 10)) (.cons (basis (.jj 2 13 3 11 7 10)) (.cons (basis (.ca 0 4 11 13 14 15)) (.cons (derived51 v basis) .nil))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived272 : CNF.Clause.eval v [(1965,true),(634,true),(890,true),(3038,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (derived74 v basis) (.cons (basis (.f4)) (.cons (basis (.jk 3 15 4 11 13 14)) (.cons (basis (.jj 3 13 4 11 7 10)) (.cons (basis (.jj 2 13 3 11 7 10)) (.cons (basis (.ca 0 4 11 13 14 15)) (.cons (derived51 v basis) .nil))))))))
    (by decide +kernel)

private theorem derived273 : CNF.Clause.eval v [(1932,false),(1933,true),(3038,true),(295,false),(567,false),(3567,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (derived74 v basis) (.cons (basis (.f4)) (.cons (basis (.jk 3 15 4 11 13 14)) (.cons (basis (.cu 2 3 7 8 12)) (.cons (basis (.cu 1 2 7 8 12)) (.cons (basis (.jj 3 13 4 11 7 8)) (.cons (basis (.jj 2 13 3 11 7 8)) (.cons (basis (.ca 0 4 11 13 14 15)) (.cons (derived51 v basis) .nil))))))))))
    (by decide +kernel)

private theorem derived274 : CNF.Clause.eval v [(1435,true),(2765,true),(3038,true),(295,false),(615,true),(1384,true),(1434,false),(857,true),(2509,true),(1113,true),(569,false),(567,false),(3294,false),(3567,true)] = true :=
  infer_clause
    (.cons (derived153 v basis) (.cons (derived152 v basis) (.cons (basis (.ca 4 5 9 11 13 14)) (.cons (derived99 v basis) (.cons (basis (.jj 7 13 9 11 10 12)) (.cons (basis (.jj 8 15 9 11 13 14)) (.cons (basis (.cu 2 3 7 10 12)) (.cons (basis (.cu 1 2 7 10 12)) (.cons (derived14 v basis) (.cons (derived272 v basis) (.cons (derived273 v basis) (.cons (basis (.jj 7 13 9 11 8 12)) (.cons (basis (.cu 6 8 12 13 14)) (.cons (basis (.jj 5 12 9 10 6 8)) (.cons (derived84 v basis) (.cons (basis (.p01 9 10 12 13)) (.cons (basis (.jj 2 10 3 9 6 7)) (.cons (basis (.jk 9 15 11 10 13 14)) (.cons (basis (.cu 6 7 10 13 14)) .nil)))))))))))))))))))
    (by decide +kernel)

private theorem derived275 : CNF.Clause.eval v [(2493,false),(1932,true),(1435,false),(1384,true),(3294,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived152 v basis) (.cons (basis (.p11 9 11 12 13)) (.cons (basis (.jj 7 13 9 11 8 12)) (.cons (basis (.jj 5 12 9 11 6 8)) (.cons (basis (.cu 6 8 12 13 14)) .nil)))))
    (by decide +kernel)

private theorem derived276 : CNF.Clause.eval v [(2493,true),(2765,true),(1674,true),(3038,true),(295,false),(615,true),(1980,false),(1384,true),(565,false),(1113,true),(569,false),(3567,true),(2748,false)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (basis (.f3)) (.cons (basis (.f1)) (.cons (derived67 v basis) (.cons (derived75 v basis) (.cons (basis (.ca 0 1 2 6 7 9)) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.jk 3 14 4 9 11 13)) (.cons (basis (.ca 4 9 11 13 14 15)) (.cons (basis (.p21 9 11 13 14)) (.cons (basis (.p11 3 9 10 11)) (.cons (basis (.ca 4 5 9 13 14 15)) (.cons (basis (.jj 2 10 3 9 6 7)) (.cons (basis (.jj 2 10 3 9 6 8)) (.cons (basis (.cu 6 7 10 11 12)) (.cons (basis (.cu 1 2 6 8 12)) (.cons (basis (.jj 2 11 3 9 7 10)) (.cons (basis (.jj 5 12 7 11 6 8)) (.cons (basis (.cu 1 2 7 10 12)) (.cons (basis (.jj 3 11 4 9 5 7)) (.cons (basis (.jk 5 13 9 7 10 12)) (.cons (basis (.cu 2 3 5 7 10)) .nil))))))))))))))))))))))
    (by decide +kernel)

private theorem derived277 : CNF.Clause.eval v [(73,false),(1930,true),(567,false),(3294,false),(1659,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (derived77 v basis) (.cons (derived85 v basis) (.cons (derived66 v basis) (.cons (basis (.f4)) (.cons (derived152 v basis) (.cons (derived74 v basis) (.cons (basis (.f1)) (.cons (basis (.f3)) (.cons (derived68 v basis) (.cons (derived262 v basis) (.cons (derived224 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.p11 0 4 6 9)) (.cons (derived88 v basis) (.cons (derived44 v basis) (.cons (derived17 v basis) (.cons (derived28 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.cu 7 9 12 13 14)) (.cons (basis (.p11 0 4 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (derived134 v basis) (.cons (basis (.jk 3 11 4 5 9 10)) (.cons (derived264 v basis) (.cons (basis (.cu 2 3 5 6 8)) (.cons (basis (.cu 2 3 5 6 10)) (.cons (derived266 v basis) (.cons (basis (.cu 2 6 7 11 12)) (.cons (basis (.p11 2 6 7 9)) (.cons (basis (.ca 0 1 2 6 7 9)) (.cons (derived54 v basis) (.cons (derived47 v basis) (.cons (derived58 v basis) (.cons (derived34 v basis) (.cons (derived269 v basis) (.cons (derived271 v basis) (.cons (basis (.cu 6 8 10 11 12)) (.cons (basis (.p10 8 10 11 12)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (derived274 v basis) (.cons (derived276 v basis) (.cons (basis (.jj 5 13 9 11 6 8)) (.cons (derived275 v basis) (.cons (basis (.cu 1 2 6 8 13)) (.cons (derived273 v basis) (.cons (basis (.jj 2 10 3 9 6 8)) (.cons (derived14 v basis) (.cons (basis (.jk 3 15 4 9 10 11)) (.cons (basis (.jj 8 15 10 11 13 14)) .nil))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived278 : CNF.Clause.eval v [(1933,false),(2219,false),(73,true),(1930,true),(567,false),(3567,true),(2475,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (derived14 v basis) (.cons (basis (.cu 2 3 7 8 13)) (.cons (basis (.jj 8 15 10 11 13 14)) (.cons (basis (.jj 3 10 4 9 7 8)) (.cons (basis (.ca 0 4 9 10 11 15)) .nil))))))
    (by decide +kernel)

private theorem derived279 : CNF.Clause.eval v [(1951,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (basis (.f1)) (.cons (derived76 v basis) (.cons (basis (.f4)) (.cons (basis (.jk 3 15 4 6 7 9)) (.cons (derived57 v basis) (.cons (derived17 v basis) (.cons (derived44 v basis) .nil))))))))
    (by decide +kernel)

private theorem derived280 : CNF.Clause.eval v [(2207,true)] = true :=
  infer_clause
    (.cons (derived279 v basis) (.cons (derived46 v basis) .nil))
    (by decide +kernel)

private theorem derived281 : CNF.Clause.eval v [(1435,false),(2493,false),(854,false),(1932,true),(3294,false),(3021,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.p11 9 11 12 13)) (.cons (basis (.cu 3 5 9 11 12)) (.cons (derived275 v basis) (.cons (basis (.ca 0 1 2 3 5 9)) (.cons (basis (.cu 2 3 5 6 8)) .nil)))))))
    (by decide +kernel)

private theorem derived282 : CNF.Clause.eval v [(2493,false),(295,false),(854,false),(1658,false),(1113,true),(615,true),(3038,true),(2477,true),(1932,true),(567,false),(2765,true),(3294,false),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived152 v basis) (.cons (basis (.f1)) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.jj 7 13 9 11 10 12)) (.cons (basis (.cu 2 3 7 10 12)) (.cons (basis (.cu 1 2 7 10 12)) (.cons (derived272 v basis) (.cons (basis (.cu 6 7 10 13 14)) (.cons (basis (.jk 9 15 11 10 13 14)) (.cons (derived281 v basis) (.cons (derived99 v basis) (.cons (basis (.ca 0 4 5 9 11 15)) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (basis (.jk 0 5 4 1 2 3)) .nil)))))))))))))))
    (by decide +kernel)

private theorem derived283 : CNF.Clause.eval v [(69,true),(1111,true),(155,false),(1676,true),(1383,true),(1980,false)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (derived66 v basis) (.cons (basis (.ca 0 4 5 6 7 9)) (.cons (basis (.jk 0 11 9 4 5 7)) (.cons (basis (.cu 3 4 5 6 8)) (.cons (basis (.jj 5 12 7 11 6 8)) .nil))))))
    (by decide +kernel)

private theorem derived284 : CNF.Clause.eval v [(2493,true),(1963,true),(1676,true),(1113,true),(1383,true),(1980,false),(3038,true),(567,false),(2765,true),(73,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (derived75 v basis) (.cons (derived37 v basis) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (basis (.ca 0 9 11 13 14 15)) (.cons (basis (.p21 9 11 13 14)) (.cons (basis (.jj 3 11 4 9 7 10)) (.cons (basis (.ca 4 5 9 13 14 15)) (.cons (basis (.cu 2 3 7 10 12)) (.cons (basis (.jk 5 13 9 7 10 12)) (.cons (basis (.cu 3 4 5 7 10)) (.cons (derived283 v basis) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.cu 2 3 5 6 8)) (.cons (basis (.cu 2 3 5 7 10)) (.cons (basis (.jj 5 12 7 11 6 8)) (.cons (basis (.jj 3 11 4 9 5 7)) .nil)))))))))))))))))))
    (by decide +kernel)

private theorem derived285 : CNF.Clause.eval v [(3038,true),(1932,true),(872,false),(1178,false),(567,false),(2765,true),(1659,false),(73,true),(3294,false),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived279 v basis) (.cons (derived66 v basis) (.cons (derived75 v basis) (.cons (derived152 v basis) (.cons (derived74 v basis) (.cons (basis (.f1)) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.cu 3 4 9 10 12)) (.cons (basis (.p21 9 10 12 13)) (.cons (basis (.p01 9 10 12 13)) (.cons (derived224 v basis) (.cons (basis (.jk 7 15 9 11 13 14)) (.cons (basis (.p11 7 11 12 13)) (.cons (basis (.cu 3 6 7 11 13)) (.cons (basis (.cu 5 6 7 11 13)) (.cons (basis (.cu 2 6 7 11 13)) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (derived94 v basis) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (derived37 v basis) (.cons (basis (.cu 2 3 6 8 12)) (.cons (basis (.cu 6 7 10 11 12)) (.cons (derived284 v basis) (.cons (basis (.cu 3 4 9 11 13)) (.cons (basis (.jj 7 13 9 11 10 12)) (.cons (derived281 v basis) (.cons (basis (.p11 0 4 9 11)) (.cons (basis (.cu 2 3 7 10 12)) (.cons (basis (.ca 0 4 11 13 14 15)) (.cons (basis (.jj 3 13 4 11 7 10)) (.cons (basis (.cu 6 7 10 13 14)) (.cons (basis (.jk 9 15 11 10 13 14)) (.cons (derived99 v basis) (.cons (basis (.ca 0 4 5 9 11 15)) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (basis (.jk 0 5 4 1 2 3)) .nil)))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived286 : CNF.Clause.eval v [(1980,false),(565,true),(2749,true),(2493,true),(1178,false),(567,false),(2219,false),(1659,false),(73,true),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (basis (.f3)) (.cons (basis (.f4)) (.cons (basis (.f1)) (.cons (derived66 v basis) (.cons (derived75 v basis) (.cons (derived116 v basis) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (derived24 v basis) (.cons (basis (.ca 0 1 2 3 5 9)) (.cons (derived224 v basis) (.cons (basis (.cu 6 8 10 11 12)) (.cons (basis (.jj 3 10 4 9 6 8)) (.cons (basis (.p10 8 10 11 12)) (.cons (basis (.cu 8 10 11 12 14)) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.cu 3 6 7 11 12)) (.cons (basis (.cu 2 3 7 11 12)) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (derived94 v basis) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (derived223 v basis) (.cons (basis (.ca 0 4 5 9 11 13)) (.cons (basis (.cu 2 3 6 8 14)) (.cons (basis (.cu 6 7 10 11 12)) (.cons (derived195 v basis) (.cons (basis (.cu 3 5 9 11 12)) (.cons (derived82 v basis) (.cons (basis (.jk 9 15 13 11 12 14)) (.cons (basis (.cu 2 3 7 10 12)) (.cons (basis (.cu 8 10 12 14 15)) (.cons (basis (.jj 7 14 9 13 10 12)) .nil))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived287 : CNF.Clause.eval v [(570,true),(2749,true),(1178,false),(567,false),(2748,false)] = true :=
  infer_clause
    (.cons (derived78 v basis) (.cons (derived75 v basis) (.cons (basis (.f4)) (.cons (basis (.p10 2 3 7 10)) (.cons (basis (.jj 1 10 4 6 2 3)) (.cons (derived82 v basis) (.cons (basis (.cu 6 7 10 11 12)) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (derived17 v basis) (.cons (derived39 v basis) (.cons (derived44 v basis) (.cons (basis (.cu 3 6 10 11 12)) (.cons (basis (.ca 0 4 6 10 11 13)) .nil)))))))))))))
    (by decide +kernel)

private theorem derived288 : CNF.Clause.eval v [(1178,false),(567,false),(2219,false),(1930,true),(1659,false),(73,true),(3294,false),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (derived66 v basis) (.cons (derived75 v basis) (.cons (derived152 v basis) (.cons (derived70 v basis) (.cons (derived116 v basis) (.cons (derived224 v basis) (.cons (basis (.p10 8 10 11 12)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (basis (.cu 6 8 10 11 12)) (.cons (basis (.cu 8 10 11 12 14)) (.cons (basis (.jj 3 10 4 9 6 8)) (.cons (basis (.jj 3 10 4 9 7 8)) (.cons (derived154 v basis) (.cons (derived285 v basis) (.cons (basis (.cu 7 9 11 13 14)) (.cons (basis (.cu 8 10 11 13 14)) (.cons (derived287 v basis) (.cons (basis (.cu 2 3 10 11 12)) (.cons (basis (.jj 3 13 4 9 10 11)) (.cons (basis (.ca 0 4 9 13 14 15)) (.cons (basis (.jj 7 14 9 13 11 12)) (.cons (basis (.cu 3 6 7 11 12)) (.cons (basis (.cu 5 6 7 11 12)) (.cons (derived286 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (derived94 v basis) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (derived37 v basis) (.cons (derived134 v basis) (.cons (basis (.cu 2 3 5 6 8)) (.cons (basis (.cu 2 3 6 8 12)) (.cons (basis (.cu 2 3 6 8 14)) (.cons (basis (.cu 6 7 10 11 12)) (.cons (basis (.jk 3 13 4 5 9 11)) (.cons (derived195 v basis) (.cons (derived82 v basis) (.cons (basis (.jj 5 12 9 11 6 8)) (.cons (basis (.jk 9 15 13 11 12 14)) (.cons (basis (.cu 2 3 7 10 12)) (.cons (basis (.cu 8 10 12 14 15)) (.cons (basis (.jj 7 14 9 13 10 12)) .nil))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived289 : CNF.Clause.eval v [(565,false),(1676,true),(854,false),(1113,true),(2476,false),(1659,false),(3021,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (derived152 v basis) (.cons (derived74 v basis) (.cons (derived224 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (derived134 v basis) (.cons (basis (.cu 2 3 5 6 8)) (.cons (basis (.jk 3 11 4 5 9 10)) (.cons (basis (.jj 5 12 9 10 6 8)) .nil)))))))))
    (by decide +kernel)

private theorem derived290 : CNF.Clause.eval v [(567,false),(2219,false),(1930,true),(1659,false),(73,true),(3294,false),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived69 v basis) (.cons (derived121 v basis) (.cons (derived74 v basis) (.cons (basis (.f1)) (.cons (derived66 v basis) (.cons (derived75 v basis) (.cons (derived152 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (derived224 v basis) (.cons (basis (.p10 8 10 11 12)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.cu 3 4 10 11 12)) (.cons (derived278 v basis) (.cons (derived288 v basis) (.cons (basis (.p01 4 9 10 11)) (.cons (basis (.ca 0 4 9 10 11 13)) (.cons (basis (.ca 0 4 9 10 12 13)) (.cons (basis (.ca 0 4 9 11 12 13)) (.cons (basis (.p11 0 4 9 11)) (.cons (basis (.cu 8 10 11 13 14)) (.cons (basis (.p20 7 9 11 12)) (.cons (basis (.ca 0 4 11 13 14 15)) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (basis (.cu 3 6 7 11 12)) (.cons (basis (.cu 5 6 7 11 12)) (.cons (basis (.jj 3 13 4 11 7 8)) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (derived37 v basis) (.cons (derived154 v basis) (.cons (basis (.jj 7 13 9 11 8 12)) (.cons (basis (.cu 6 8 12 13 14)) (.cons (derived289 v basis) (.cons (basis (.ca 0 1 2 3 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.cu 3 5 9 10 12)) (.cons (basis (.ca 0 4 5 9 10 11)) .nil))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived291 : CNF.Clause.eval v [(2219,false),(1930,true),(1659,false),(73,true),(3294,false),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (derived279 v basis) (.cons (derived75 v basis) (.cons (derived78 v basis) (.cons (basis (.f4)) (.cons (derived224 v basis) (.cons (basis (.cu 8 10 11 12 14)) (.cons (derived290 v basis) (.cons (derived93 v basis) (.cons (derived38 v basis) (.cons (derived17 v basis) (.cons (basis (.cu 3 6 7 11 12)) (.cons (basis (.cu 3 6 7 11 13)) (.cons (derived39 v basis) (.cons (derived44 v basis) (.cons (basis (.jj 7 14 9 13 11 12)) (.cons (basis (.jk 7 15 9 11 13 14)) (.cons (basis (.cu 3 6 10 11 12)) (.cons (basis (.ca 0 4 9 13 14 15)) (.cons (basis (.cu 8 10 11 13 14)) (.cons (basis (.ca 0 4 6 10 11 13)) (.cons (basis (.jj 3 13 4 9 10 11)) (.cons (basis (.jj 1 10 4 6 2 3)) (.cons (basis (.cu 2 3 10 11 12)) .nil))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived292 : CNF.Clause.eval v [(565,true),(1111,true),(566,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f0)) (.cons (basis (.f1)) (.cons (basis (.f4)) (.cons (derived72 v basis) (.cons (derived24 v basis) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.cu 3 5 6 7 8)) (.cons (basis (.ca 0 4 5 6 7 9)) (.cons (derived55 v basis) (.cons (basis (.jj 1 6 4 5 2 3)) (.cons (basis (.ca 0 1 4 5 7 9)) .nil))))))))))))
    (by decide +kernel)

private theorem derived293 : CNF.Clause.eval v [(1181,false),(2237,true),(1675,true),(2236,false)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (derived78 v basis) (.cons (basis (.f4)) (.cons (basis (.jj 3 13 4 9 8 11)) (.cons (basis (.jk 4 13 9 6 8 11)) (.cons (basis (.cu 2 3 8 11 12)) (.cons (basis (.jj 1 8 4 6 2 3)) .nil)))))))
    (by decide +kernel)

private theorem derived294 : CNF.Clause.eval v [(871,false),(2236,false),(2219,true),(1930,true),(1659,false),(73,true),(3567,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f4)) (.cons (derived152 v basis) (.cons (derived279 v basis) (.cons (derived76 v basis) (.cons (derived77 v basis) (.cons (derived66 v basis) (.cons (derived75 v basis) (.cons (derived116 v basis) (.cons (derived17 v basis) (.cons (basis (.cu 3 6 7 11 12)) (.cons (basis (.cu 3 6 7 11 13)) (.cons (basis (.jk 0 6 5 1 2 3)) (.cons (derived44 v basis) (.cons (derived89 v basis) (.cons (basis (.p20 7 9 11 12)) (.cons (basis (.jk 7 15 9 11 13 14)) (.cons (basis (.p21 0 4 6 7)) (.cons (basis (.ca 0 4 6 9 11 12)) (.cons (basis (.p01 0 5 6 7)) (.cons (basis (.ca 0 5 7 8 10 11)) (.cons (basis (.cu 3 4 5 7 8)) (.cons (derived292 v basis) (.cons (basis (.p10 2 3 5 6)) (.cons (derived37 v basis) (.cons (derived114 v basis) (.cons (basis (.jj 5 11 6 7 8 10)) (.cons (basis (.cu 5 6 8 11 12)) (.cons (basis (.cu 2 3 5 8 10)) (.cons (basis (.jj 3 11 6 9 5 8)) (.cons (basis (.cu 5 8 11 13 14)) (.cons (derived293 v basis) (.cons (basis (.cu 5 8 11 12 14)) (.cons (basis (.ca 0 4 9 13 14 15)) (.cons (basis (.jj 7 14 9 13 11 12)) .nil)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived295 : CNF.Clause.eval v [(1384,false),(1383,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (derived37 v basis) (.cons (basis (.cu 3 4 5 6 8)) (.cons (basis (.cu 2 3 5 6 8)) (.cons (basis (.ca 0 4 5 6 7 9)) (.cons (basis (.jk 0 5 4 1 2 3)) .nil))))))))))
    (by decide +kernel)

private theorem derived296 : CNF.Clause.eval v [(565,true),(2492,false),(2493,true),(1113,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.ca 0 1 2 3 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.cu 3 5 9 11 12)) (.cons (basis (.ca 0 4 5 9 11 13)) .nil))))))
    (by decide +kernel)

private theorem derived297 : CNF.Clause.eval v [(2526,false),(2493,true),(568,false),(1113,true),(2219,true),(1930,true),(1659,false),(73,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived74 v basis) (.cons (derived116 v basis) (.cons (derived75 v basis) (.cons (derived152 v basis) (.cons (basis (.f1)) (.cons (derived70 v basis) (.cons (basis (.jk 3 11 4 7 8 10)) (.cons (derived154 v basis) (.cons (basis (.jk 7 13 9 8 10 11)) (.cons (basis (.jj 7 14 9 13 8 10)) (.cons (basis (.jj 7 14 9 13 8 12)) (.cons (basis (.cu 2 3 8 10 14)) (.cons (basis (.jj 3 11 4 9 8 10)) (.cons (basis (.ca 0 4 9 11 12 13)) (.cons (basis (.ca 0 4 9 11 13 15)) (.cons (basis (.p20 7 9 11 12)) (.cons (basis (.jj 7 12 9 11 8 10)) (.cons (basis (.cu 2 6 7 11 12)) (.cons (basis (.cu 5 6 7 11 12)) (.cons (derived295 v basis) (.cons (derived296 v basis) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (basis (.jk 3 13 4 5 9 11)) (.cons (basis (.jj 5 12 9 11 6 8)) (.cons (basis (.jk 5 11 9 6 8 10)) (.cons (basis (.cu 6 8 12 14 15)) (.cons (basis (.cu 6 8 10 12 14)) (.cons (basis (.jj 10 15 11 13 12 14)) .nil))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived298 : CNF.Clause.eval v [(3038,false),(2219,true),(1930,true),(1659,false),(73,true),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (derived9 v basis) (.cons (derived116 v basis) (.cons (derived152 v basis) (.cons (derived75 v basis) (.cons (basis (.f0)) (.cons (basis (.f4)) (.cons (basis (.p11 7 8 10 11)) (.cons (basis (.jk 7 13 9 8 11 12)) (.cons (derived294 v basis) (.cons (derived22 v basis) (.cons (basis (.p31 3 6 8 9)) (.cons (derived20 v basis) (.cons (basis (.cu 2 3 8 11 12)) (.cons (derived94 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (derived96 v basis) (.cons (basis (.cu 7 9 11 13 14)) (.cons (derived297 v basis) (.cons (basis (.ca 0 4 9 13 14 15)) (.cons (basis (.p01 4 9 11 13)) (.cons (basis (.jj 3 13 4 9 8 11)) (.cons (basis (.p21 4 5 9 11)) (.cons (basis (.cu 5 8 11 13 14)) (.cons (basis (.cu 6 8 11 13 14)) (.cons (basis (.jj 3 11 4 9 5 8)) (.cons (basis (.jj 3 11 4 9 6 8)) (.cons (basis (.cu 2 3 6 8 10)) (.cons (basis (.jk 5 11 9 6 8 10)) (.cons (derived295 v basis) (.cons (basis (.cu 3 5 6 7 8)) (.cons (basis (.jj 5 11 6 7 8 10)) (.cons (derived24 v basis) (.cons (basis (.cu 2 3 5 8 10)) .nil)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived299 : CNF.Clause.eval v [(2493,true),(1386,true),(565,false),(1980,false),(3038,true),(568,false),(1113,true),(2219,true),(1930,true),(73,true),(3294,false)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (derived75 v basis) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (basis (.ca 4 5 9 11 13 14)) (.cons (basis (.jj 3 11 4 9 8 10)) (.cons (basis (.jk 5 11 9 7 8 10)) (.cons (basis (.cu 2 3 8 10 12)) (.cons (basis (.cu 2 3 5 7 8)) (.cons (basis (.jk 7 13 9 8 10 12)) (.cons (basis (.jj 3 11 4 9 5 7)) (.cons (basis (.cu 6 10 12 13 14)) (.cons (basis (.jj 5 12 7 11 6 10)) .nil))))))))))))
    (by decide +kernel)

private theorem derived300 : CNF.Clause.eval v [(565,false),(1930,true),(1659,false),(73,true),(3294,false),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (derived85 v basis) (.cons (derived116 v basis) (.cons (derived9 v basis) (.cons (basis (.f4)) (.cons (derived279 v basis) (.cons (basis (.f1)) (.cons (derived75 v basis) (.cons (derived152 v basis) (.cons (derived74 v basis) (.cons (derived291 v basis) (.cons (derived298 v basis) (.cons (basis (.jk 7 15 9 11 13 14)) (.cons (basis (.cu 5 6 7 11 13)) (.cons (derived37 v basis) (.cons (basis (.cu 2 6 7 11 13)) (.cons (basis (.p11 7 11 12 13)) (.cons (basis (.p11 7 8 10 11)) (.cons (basis (.jk 7 13 9 8 11 12)) (.cons (derived294 v basis) (.cons (derived22 v basis) (.cons (basis (.p31 3 6 8 9)) (.cons (derived20 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived28 v basis) (.cons (basis (.cu 7 9 12 13 14)) (.cons (basis (.p31 7 8 10 11)) (.cons (basis (.jk 3 11 4 6 7 10)) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.jk 3 11 4 7 8 10)) (.cons (derived154 v basis) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (basis (.cu 2 3 5 6 10)) (.cons (derived299 v basis) (.cons (basis (.p11 9 11 12 13)) (.cons (basis (.cu 3 4 9 11 13)) (.cons (basis (.jj 7 13 9 11 8 12)) (.cons (derived281 v basis) (.cons (basis (.jj 7 12 9 11 8 10)) (.cons (basis (.p11 0 4 9 11)) (.cons (basis (.cu 6 8 12 13 14)) (.cons (derived99 v basis) (.cons (basis (.cu 8 10 12 13 14)) (.cons (basis (.ca 0 4 11 13 14 15)) (.cons (derived289 v basis) (.cons (basis (.jj 7 13 9 11 10 12)) (.cons (basis (.p01 9 10 12 13)) (.cons (basis (.cu 2 3 7 10 12)) (.cons (basis (.jk 9 15 11 10 13 14)) (.cons (basis (.jj 3 13 4 11 7 10)) (.cons (basis (.cu 6 7 10 13 14)) .nil))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived301 : CNF.Clause.eval v [(2493,false),(2477,true),(69,true),(854,false),(3038,true),(567,false),(1658,false),(1113,true),(1932,true),(1930,true),(73,true),(3294,false),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (derived152 v basis) (.cons (derived74 v basis) (.cons (basis (.p11 9 11 12 13)) (.cons (basis (.cu 3 4 9 11 13)) (.cons (derived281 v basis) (.cons (basis (.jj 7 12 9 11 8 10)) (.cons (basis (.p11 0 4 9 11)) (.cons (basis (.ca 0 4 5 9 11 15)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (basis (.ca 0 4 11 13 14 15)) (.cons (basis (.jk 9 15 11 10 13 14)) (.cons (basis (.jj 7 13 9 11 10 12)) (.cons (basis (.cu 6 7 10 13 14)) (.cons (basis (.cu 2 3 7 10 12)) (.cons (basis (.jj 3 13 4 11 7 10)) .nil))))))))))))))))
    (by decide +kernel)

private theorem derived302 : CNF.Clause.eval v [(1930,true),(1659,false),(73,true),(3294,false),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (derived74 v basis) (.cons (derived9 v basis) (.cons (derived279 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.f1)) (.cons (derived75 v basis) (.cons (derived66 v basis) (.cons (derived116 v basis) (.cons (derived224 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (derived291 v basis) (.cons (basis (.jk 3 11 4 7 8 10)) (.cons (basis (.p11 7 8 10 11)) (.cons (basis (.p31 7 8 10 11)) (.cons (derived154 v basis) (.cons (basis (.jk 7 13 9 8 11 12)) (.cons (derived294 v basis) (.cons (derived22 v basis) (.cons (derived38 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.jk 3 11 4 6 7 10)) (.cons (basis (.p31 3 6 8 9)) (.cons (derived93 v basis) (.cons (derived20 v basis) (.cons (derived298 v basis) (.cons (basis (.jk 7 15 9 11 13 14)) (.cons (basis (.p11 7 11 12 13)) (.cons (basis (.cu 5 6 7 11 13)) (.cons (derived37 v basis) (.cons (derived300 v basis) (.cons (basis (.ca 0 1 2 3 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.ca 0 4 5 6 7 9)) (.cons (basis (.ca 0 4 5 9 10 11)) (.cons (basis (.cu 3 4 5 6 10)) (.cons (basis (.cu 3 5 9 10 13)) (.cons (derived301 v basis) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (basis (.ca 0 9 11 13 14 15)) (.cons (basis (.ca 4 5 9 11 13 14)) (.cons (basis (.jj 3 11 4 9 8 10)) (.cons (basis (.jk 5 11 9 7 8 10)) (.cons (basis (.cu 2 3 8 10 12)) (.cons (basis (.cu 3 4 5 7 8)) (.cons (basis (.jk 7 13 9 8 10 12)) (.cons (basis (.jk 0 11 9 4 5 7)) (.cons (basis (.cu 6 10 12 13 14)) (.cons (basis (.jj 5 12 7 11 6 10)) .nil))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived303 : CNF.Clause.eval v [(3038,true),(565,true),(1930,false),(73,true),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (basis (.f3)) (.cons (basis (.f4)) (.cons (derived280 v basis) (.cons (derived75 v basis) (.cons (derived74 v basis) (.cons (derived153 v basis) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.ca 0 1 2 3 5 9)) (.cons (derived4 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.jk 8 15 9 11 13 14)) (.cons (derived45 v basis) (.cons (basis (.jj 3 11 4 9 7 8)) (.cons (basis (.ca 0 4 9 11 12 13)) (.cons (basis (.p11 0 4 9 11)) (.cons (basis (.cu 3 5 9 11 12)) (.cons (basis (.ca 0 4 11 13 14 15)) (.cons (basis (.ca 0 4 5 9 11 15)) (.cons (basis (.jj 3 13 4 11 7 8)) (.cons (basis (.jj 8 15 9 11 13 14)) (.cons (derived14 v basis) .nil))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived304 : CNF.Clause.eval v [(2526,false),(2236,true),(2254,true),(69,true),(857,false),(1113,true),(2748,false)] = true :=
  infer_clause
    (.cons (derived117 v basis) (.cons (basis (.jj 8 14 9 13 11 12)) (.cons (basis (.cu 3 5 9 13 14)) (.cons (basis (.cu 10 11 12 14 15)) (.cons (basis (.ca 0 4 5 9 13 15)) (.cons (basis (.jj 8 15 9 13 12 14)) .nil))))))
    (by decide +kernel)

private theorem derived305 : CNF.Clause.eval v [(565,true),(2509,true),(1930,false),(1659,false),(73,true),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (derived152 v basis) (.cons (derived75 v basis) (.cons (derived4 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (derived224 v basis) (.cons (basis (.ca 0 1 2 3 5 7)) (.cons (basis (.ca 0 1 2 3 5 9)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.cu 3 5 7 8 10)) (.cons (basis (.ca 0 4 5 9 12 13)) (.cons (derived49 v basis) (.cons (basis (.jj 3 12 5 9 7 8)) (.cons (derived104 v basis) (.cons (derived1 v basis) (.cons (derived303 v basis) (.cons (basis (.cu 7 9 11 13 14)) (.cons (basis (.cu 6 7 11 13 14)) (.cons (derived296 v basis) (.cons (basis (.ca 0 4 9 11 12 13)) (.cons (basis (.jj 3 11 4 9 7 8)) (.cons (derived108 v basis) (.cons (derived304 v basis) (.cons (basis (.ca 0 4 9 13 14 15)) (.cons (basis (.ca 4 5 9 13 14 15)) (.cons (derived115 v basis) (.cons (basis (.jk 5 13 9 7 11 12)) (.cons (basis (.cu 2 3 7 11 12)) .nil))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived306 : CNF.Clause.eval v [(2526,false),(2492,false),(2237,false),(1179,true),(1386,true),(857,true),(888,true),(1384,true),(2220,true),(73,true),(3294,false),(3567,true)] = true :=
  infer_clause
    (.cons (derived117 v basis) (.cons (derived74 v basis) (.cons (derived152 v basis) (.cons (derived70 v basis) (.cons (basis (.p11 0 4 9 11)) (.cons (basis (.p20 8 9 13 14)) (.cons (basis (.jj 8 14 9 13 10 12)) (.cons (derived14 v basis) (.cons (basis (.jj 3 13 4 11 7 8)) (.cons (basis (.ca 0 4 11 13 14 15)) (.cons (basis (.cu 7 9 11 13 14)) (.cons (basis (.jk 3 13 4 5 9 11)) (.cons (basis (.ca 0 4 9 11 13 15)) (.cons (basis (.jj 5 12 9 11 6 8)) (.cons (basis (.jj 5 12 9 11 6 10)) (.cons (basis (.cu 6 8 12 13 14)) (.cons (basis (.cu 6 10 12 14 15)) (.cons (basis (.jk 3 13 4 7 8 12)) (.cons (basis (.jj 8 15 11 13 12 14)) (.cons (derived1 v basis) .nil))))))))))))))))))))
    (by decide +kernel)

private theorem derived307 : CNF.Clause.eval v [(2492,false),(2237,false),(3567,true),(1179,true),(1386,true),(857,true),(888,true),(1384,true),(2220,true),(73,true),(3294,false)] = true :=
  infer_clause
    (.cons (derived153 v basis) (.cons (derived75 v basis) (.cons (derived306 v basis) (.cons (basis (.ca 0 4 9 13 14 15)) (.cons (basis (.jj 3 13 4 9 7 8)) (.cons (basis (.p01 4 9 11 13)) (.cons (derived14 v basis) (.cons (derived96 v basis) (.cons (basis (.jj 8 15 9 11 13 14)) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (derived99 v basis) (.cons (basis (.jj 8 13 9 11 10 12)) (.cons (basis (.jj 5 12 9 11 6 10)) (.cons (basis (.cu 6 10 12 13 14)) .nil))))))))))))))
    (by decide +kernel)

private theorem derived308 : CNF.Clause.eval v [(1931,true),(1659,false),(73,true),(3294,false),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (derived85 v basis) (.cons (derived75 v basis) (.cons (derived70 v basis) (.cons (derived302 v basis) (.cons (derived92 v basis) (.cons (derived37 v basis) (.cons (derived4 v basis) (.cons (derived28 v basis) (.cons (basis (.cu 7 9 12 13 14)) (.cons (derived305 v basis) (.cons (basis (.cu 2 3 5 6 10)) (.cons (derived10 v basis) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (derived295 v basis) (.cons (derived18 v basis) (.cons (basis (.jj 3 11 4 9 7 8)) (.cons (basis (.jk 3 13 4 7 8 11)) (.cons (basis (.ca 0 4 9 11 12 13)) (.cons (derived307 v basis) .nil)))))))))))))))))))))))
    (by decide +kernel)

private theorem derived309 : CNF.Clause.eval v [(1179,true),(1931,false),(73,true),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived280 v basis) (.cons (derived152 v basis) (.cons (derived117 v basis) (.cons (derived45 v basis) (.cons (basis (.jk 8 15 9 11 13 14)) (.cons (derived96 v basis) (.cons (derived108 v basis) (.cons (basis (.ca 0 4 9 11 12 13)) (.cons (basis (.p01 4 9 11 13)) (.cons (basis (.cu 7 9 11 12 14)) (.cons (basis (.ca 0 4 9 13 14 15)) (.cons (basis (.jj 8 14 9 13 11 12)) .nil))))))))))))
    (by decide +kernel)

private theorem derived310 : CNF.Clause.eval v [(2526,false),(2254,true),(907,false),(2236,true),(1386,true),(857,true),(568,false),(294,false),(2748,false)] = true :=
  infer_clause
    (.cons (derived117 v basis) (.cons (derived68 v basis) (.cons (basis (.jj 8 14 9 13 11 12)) (.cons (basis (.cu 10 11 12 14 15)) (.cons (basis (.cu 6 10 11 12 14)) (.cons (basis (.jj 8 15 9 13 12 14)) (.cons (basis (.jj 2 11 3 8 6 10)) (.cons (basis (.jk 3 15 4 5 9 13)) (.cons (basis (.cu 1 2 6 10 14)) (.cons (basis (.jj 5 14 9 13 6 10)) .nil))))))))))
    (by decide +kernel)

private theorem derived311 : CNF.Clause.eval v [(1659,false),(73,true),(3294,false),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (derived66 v basis) (.cons (basis (.f3)) (.cons (derived9 v basis) (.cons (basis (.f4)) (.cons (basis (.f1)) (.cons (derived280 v basis) (.cons (derived70 v basis) (.cons (derived75 v basis) (.cons (derived224 v basis) (.cons (derived302 v basis) (.cons (derived2 v basis) (.cons (derived4 v basis) (.cons (derived10 v basis) (.cons (derived92 v basis) (.cons (basis (.cu 6 7 10 11 12)) (.cons (derived22 v basis) (.cons (derived28 v basis) (.cons (derived38 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.ca 0 1 2 6 7 9)) (.cons (derived37 v basis) (.cons (basis (.p31 3 6 8 9)) (.cons (basis (.cu 7 9 12 13 14)) (.cons (derived93 v basis) (.cons (derived20 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (derived305 v basis) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (basis (.cu 2 3 5 6 10)) (.cons (derived308 v basis) (.cons (derived45 v basis) (.cons (derived108 v basis) (.cons (basis (.p31 8 11 12 13)) (.cons (basis (.jk 8 15 9 11 13 14)) (.cons (basis (.jk 3 13 4 8 11 12)) (.cons (basis (.jk 3 13 4 7 8 12)) (.cons (basis (.cu 6 7 11 13 14)) (.cons (derived1 v basis) (.cons (derived309 v basis) (.cons (basis (.jj 3 11 4 9 7 10)) (.cons (basis (.p10 2 3 7 10)) (.cons (basis (.cu 2 3 10 11 12)) (.cons (derived310 v basis) (.cons (basis (.ca 0 4 9 13 14 15)) (.cons (basis (.ca 4 5 9 13 14 15)) (.cons (derived115 v basis) (.cons (basis (.jj 3 13 4 9 10 11)) (.cons (basis (.cu 2 3 7 11 12)) (.cons (basis (.cu 6 10 11 13 14)) (.cons (basis (.jk 5 13 9 7 11 12)) (.cons (basis (.jj 5 11 7 8 6 10)) (.cons (basis (.cu 2 3 5 7 11)) (.cons (derived113 v basis) .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived312 : CNF.Clause.eval v [(888,true),(1384,true),(2492,false),(567,false),(1179,true),(2237,false),(857,true),(1386,true),(1181,false),(73,true),(3294,false),(3567,true),(2475,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (derived74 v basis) (.cons (basis (.jj 3 13 4 9 7 8)) (.cons (derived307 v basis) (.cons (derived18 v basis) (.cons (basis (.jk 3 11 4 7 8 10)) (.cons (derived278 v basis) .nil)))))))
    (by decide +kernel)

private theorem derived313 : CNF.Clause.eval v [(854,false),(871,true),(2237,false),(857,true),(1386,true),(1181,false),(73,true),(3294,false),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f4)) (.cons (derived121 v basis) (.cons (derived85 v basis) (.cons (derived152 v basis) (.cons (derived74 v basis) (.cons (derived75 v basis) (.cons (derived311 v basis) (.cons (basis (.jj 3 11 4 9 6 7)) (.cons (basis (.p01 4 9 11 13)) (.cons (derived96 v basis) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (derived28 v basis) (.cons (basis (.cu 7 9 12 13 14)) (.cons (basis (.p11 4 9 12 13)) (.cons (basis (.ca 0 4 9 11 12 13)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived224 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.jk 3 11 4 5 9 10)) (.cons (basis (.ca 0 1 2 3 5 9)) (.cons (basis (.cu 2 3 5 6 8)) (.cons (derived312 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (derived154 v basis) (.cons (basis (.jj 7 12 9 11 8 10)) (.cons (basis (.jj 7 13 9 11 8 12)) (.cons (derived281 v basis) (.cons (basis (.cu 8 10 12 13 14)) (.cons (basis (.cu 6 8 12 13 14)) (.cons (derived99 v basis) (.cons (basis (.jj 7 13 9 11 10 12)) (.cons (basis (.jj 5 12 9 10 6 8)) (.cons (basis (.cu 2 3 7 10 12)) (.cons (basis (.p01 9 10 12 13)) (.cons (basis (.p11 4 9 10 12)) (.cons (basis (.jj 3 13 4 11 7 10)) (.cons (basis (.jk 9 15 11 10 13 14)) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (basis (.cu 6 7 10 13 14)) .nil)))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived314 : CNF.Clause.eval v [(871,true),(2237,false),(857,true),(1386,true),(1181,false),(73,true),(3294,false),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (derived152 v basis) (.cons (derived74 v basis) (.cons (derived75 v basis) (.cons (derived311 v basis) (.cons (derived224 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.jj 3 11 4 9 6 7)) (.cons (basis (.ca 0 4 9 11 12 13)) (.cons (basis (.p01 4 9 11 13)) (.cons (basis (.jj 3 13 4 11 6 7)) (.cons (derived96 v basis) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (derived313 v basis) (.cons (derived37 v basis) (.cons (derived92 v basis) (.cons (basis (.cu 5 6 7 13 14)) (.cons (basis (.jj 7 12 9 11 8 10)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (basis (.jj 7 13 9 11 10 12)) (.cons (basis (.cu 5 6 7 10 12)) (.cons (basis (.jk 3 11 4 6 7 10)) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (basis (.jj 7 15 10 11 13 14)) (.cons (basis (.ca 0 4 9 10 11 15)) .nil)))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived315 : CNF.Clause.eval v [(2492,false),(1964,true),(873,false),(70,true),(1930,true),(3294,false)] = true :=
  infer_clause
    (.cons (derived77 v basis) (.cons (derived152 v basis) (.cons (basis (.jj 7 12 9 11 8 10)) (.cons (basis (.cu 3 6 9 11 12)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (basis (.ca 0 4 6 9 11 13)) (.cons (basis (.jj 7 13 9 11 10 12)) .nil)))))))
    (by decide +kernel)

private theorem derived316 : CNF.Clause.eval v [(871,false),(565,false),(1181,false),(73,true),(3294,false),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (basis (.f4)) (.cons (derived77 v basis) (.cons (derived76 v basis) (.cons (derived75 v basis) (.cons (derived311 v basis) (.cons (derived224 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (derived4 v basis) (.cons (derived17 v basis) (.cons (derived44 v basis) (.cons (derived89 v basis) (.cons (basis (.p10 2 3 5 6)) (.cons (basis (.ca 0 4 6 9 10 11)) (.cons (basis (.jk 0 11 9 4 6 7)) (.cons (basis (.ca 0 4 6 7 11 13)) (.cons (derived37 v basis) (.cons (basis (.cu 3 6 9 10 13)) (.cons (derived53 v basis) (.cons (basis (.p11 4 9 10 13)) (.cons (basis (.cu 2 3 5 7 8)) (.cons (basis (.jj 3 10 4 9 5 7)) (.cons (basis (.cu 5 7 10 11 12)) (.cons (derived98 v basis) (.cons (basis (.cu 3 6 7 10 12)) (.cons (derived315 v basis) (.cons (basis (.p11 9 11 12 13)) (.cons (basis (.ca 0 4 9 11 12 13)) (.cons (basis (.ca 0 9 11 13 14 15)) (.cons (basis (.jj 3 11 4 9 5 7)) (.cons (basis (.cu 5 7 11 13 14)) .nil)))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived317 : CNF.Clause.eval v [(857,true),(1386,true),(1181,false),(73,true),(3294,false),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (derived75 v basis) (.cons (derived156 v basis) (.cons (derived311 v basis) (.cons (derived16 v basis) (.cons (basis (.ca 0 1 2 3 5 9)) (.cons (derived316 v basis) (.cons (basis (.jj 3 11 4 9 6 7)) (.cons (derived314 v basis) (.cons (basis (.p01 4 9 11 13)) (.cons (basis (.jk 7 14 9 8 11 13)) (.cons (derived96 v basis) .nil)))))))))))))
    (by decide +kernel)

private theorem derived318 : CNF.Clause.eval v [(871,true),(1179,true),(857,false),(2526,true),(73,true),(3294,false),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (basis (.f1)) (.cons (derived66 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.ca 0 4 9 13 14 15)) (.cons (basis (.p01 4 9 11 13)) (.cons (derived96 v basis) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (derived224 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (derived38 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (derived93 v basis) (.cons (basis (.ca 4 5 9 13 14 15)) (.cons (basis (.cu 2 3 5 9 13)) (.cons (derived24 v basis) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (derived303 v basis) (.cons (basis (.ca 0 4 5 9 10 11)) (.cons (basis (.cu 3 5 9 10 13)) (.cons (basis (.jj 3 10 5 9 7 8)) (.cons (basis (.jj 3 10 5 9 6 7)) (.cons (derived301 v basis) (.cons (derived154 v basis) .nil)))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived319 : CNF.Clause.eval v [(1179,true),(857,false),(2526,true),(73,true),(3294,false),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (derived152 v basis) (.cons (basis (.f3)) (.cons (derived77 v basis) (.cons (basis (.f0)) (.cons (basis (.f1)) (.cons (basis (.f4)) (.cons (derived72 v basis) (.cons (derived66 v basis) (.cons (basis (.ca 0 4 9 13 14 15)) (.cons (derived224 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.ca 0 4 9 11 12 13)) (.cons (basis (.p01 4 9 11 13)) (.cons (basis (.cu 3 5 9 11 12)) (.cons (derived96 v basis) (.cons (derived318 v basis) (.cons (derived4 v basis) (.cons (derived17 v basis) (.cons (derived316 v basis) (.cons (basis (.jj 7 12 9 11 8 10)) (.cons (basis (.jk 0 6 5 1 2 3)) (.cons (derived44 v basis) (.cons (derived89 v basis) (.cons (derived24 v basis) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (basis (.ca 0 4 6 9 10 11)) (.cons (basis (.cu 3 5 6 7 8)) (.cons (basis (.ca 0 4 5 6 7 9)) (.cons (basis (.cu 3 6 9 10 12)) (.cons (derived109 v basis) (.cons (basis (.jj 1 6 4 5 2 3)) (.cons (basis (.p11 0 5 6 11)) (.cons (basis (.ca 0 1 4 5 9 11)) (.cons (basis (.ca 0 5 11 13 14 15)) (.cons (basis (.cu 3 4 5 9 10)) (.cons (basis (.jk 5 13 11 9 10 12)) .nil))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived320 : CNF.Clause.eval v [(1179,false),(2526,true),(73,true),(3294,false),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (derived76 v basis) (.cons (basis (.f0)) (.cons (derived66 v basis) (.cons (basis (.ca 0 4 9 13 14 15)) (.cons (derived311 v basis) (.cons (derived224 v basis) (.cons (basis (.cu 3 4 9 11 12)) (.cons (basis (.cu 3 4 9 11 13)) (.cons (basis (.jj 3 11 4 9 6 7)) (.cons (derived4 v basis) (.cons (derived17 v basis) (.cons (derived316 v basis) (.cons (derived39 v basis) (.cons (basis (.jk 0 6 5 1 2 3)) (.cons (derived44 v basis) (.cons (derived24 v basis) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (derived292 v basis) (.cons (basis (.cu 3 6 10 11 12)) (.cons (basis (.p21 0 4 6 7)) (.cons (derived62 v basis) (.cons (basis (.jk 0 11 9 4 6 7)) (.cons (basis (.cu 3 5 6 7 8)) (.cons (basis (.cu 3 4 5 7 8)) (.cons (basis (.p01 0 5 6 7)) (.cons (basis (.ca 0 9 11 13 14 15)) (.cons (basis (.ca 0 5 7 8 10 11)) (.cons (basis (.cu 8 10 11 12 14)) (.cons (basis (.cu 8 10 11 13 14)) (.cons (basis (.ca 0 5 9 11 12 14)) (.cons (derived124 v basis) (.cons (basis (.cu 3 4 5 9 11)) .nil)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived321 : CNF.Clause.eval v [(2526,true),(73,true),(3294,false),(3567,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (derived152 v basis) (.cons (derived74 v basis) (.cons (derived75 v basis) (.cons (derived224 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.ca 0 4 9 13 14 15)) (.cons (derived320 v basis) (.cons (basis (.ca 0 4 9 11 12 13)) (.cons (basis (.p01 4 9 11 13)) (.cons (derived319 v basis) (.cons (derived96 v basis) (.cons (basis (.ca 0 1 2 3 5 9)) (.cons (derived317 v basis) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (derived316 v basis) (.cons (basis (.cu 2 3 5 6 10)) (.cons (basis (.jj 3 13 4 11 6 7)) (.cons (derived37 v basis) (.cons (derived92 v basis) (.cons (basis (.cu 5 6 7 13 14)) (.cons (basis (.jj 7 12 9 11 8 10)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (basis (.jj 7 13 9 11 10 12)) (.cons (basis (.cu 5 6 7 10 12)) (.cons (basis (.jk 3 11 4 6 7 10)) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (basis (.jj 7 15 10 11 13 14)) (.cons (basis (.ca 0 4 9 10 11 15)) .nil)))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived322 : CNF.Clause.eval v [(1658,true),(3038,false),(1931,true),(871,true),(73,true),(2475,true)] = true :=
  infer_clause
    (.cons (derived74 v basis) (.cons (derived75 v basis) (.cons (basis (.jk 3 11 4 6 7 10)) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (basis (.p31 7 8 10 11)) (.cons (basis (.ca 0 4 9 10 11 13)) (.cons (basis (.cu 8 10 11 13 14)) .nil)))))))
    (by decide +kernel)

private theorem derived323 : CNF.Clause.eval v [(1383,false),(1981,false),(1931,true),(2526,false),(871,true),(3294,false),(2492,false),(1179,true),(73,true),(2475,true)] = true :=
  infer_clause
    (.cons (derived74 v basis) (.cons (derived152 v basis) (.cons (derived116 v basis) (.cons (derived70 v basis) (.cons (basis (.p20 7 9 13 14)) (.cons (basis (.cu 7 9 13 14 15)) (.cons (basis (.p11 0 4 9 11)) (.cons (derived92 v basis) (.cons (basis (.cu 5 6 7 13 14)) (.cons (basis (.jj 7 12 9 11 8 10)) (.cons (basis (.jj 3 13 4 11 6 7)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (basis (.ca 0 4 11 13 14 15)) (.cons (basis (.cu 7 9 11 13 14)) (.cons (basis (.ca 0 4 9 11 13 15)) (.cons (derived322 v basis) (.cons (basis (.cu 5 6 7 10 12)) (.cons (basis (.cu 5 6 7 10 13)) (.cons (basis (.jj 7 14 9 13 10 12)) (.cons (basis (.p31 7 10 12 13)) (.cons (basis (.cu 8 10 12 14 15)) (.cons (basis (.jk 3 13 4 6 7 12)) (.cons (basis (.jj 7 15 11 13 12 14)) (.cons (basis (.cu 5 6 7 12 14)) .nil))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived324 : CNF.Clause.eval v [(1964,true),(2765,true),(2220,false),(2219,true),(1384,true),(565,false),(2526,false),(2493,true),(1113,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (derived116 v basis) (.cons (derived70 v basis) (.cons (basis (.p20 7 9 10 12)) (.cons (basis (.jj 7 14 9 13 10 12)) (.cons (basis (.ca 4 5 9 10 12 13)) (.cons (basis (.cu 6 8 10 12 14)) (.cons (basis (.cu 2 3 5 9 10)) (.cons (basis (.jk 5 11 9 6 8 10)) (.cons (basis (.jk 3 13 4 5 9 11)) .nil))))))))))
    (by decide +kernel)

private theorem derived325 : CNF.Clause.eval v [(1930,true),(2219,true),(2749,false),(1384,true),(3039,false),(2526,false),(1658,false),(2493,true),(3294,false),(1113,true),(2492,false)] = true :=
  infer_clause
    (.cons (derived152 v basis) (.cons (derived74 v basis) (.cons (derived116 v basis) (.cons (basis (.f1)) (.cons (derived70 v basis) (.cons (derived296 v basis) (.cons (basis (.jj 7 12 9 11 8 10)) (.cons (basis (.jk 3 11 4 7 8 10)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (derived154 v basis) (.cons (basis (.jj 7 14 9 13 8 12)) (.cons (derived324 v basis) (.cons (basis (.cu 6 7 10 12 14)) (.cons (basis (.cu 2 6 7 10 12)) (.cons (basis (.jj 10 15 11 13 12 14)) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (basis (.cu 6 8 12 14 15)) (.cons (basis (.jk 3 13 4 5 9 11)) (.cons (basis (.jj 5 12 9 11 6 8)) .nil)))))))))))))))))))
    (by decide +kernel)

private theorem derived326 : CNF.Clause.eval v [(1213,true),(3567,true),(871,true),(1179,true),(73,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (derived66 v basis) (.cons (derived152 v basis) (.cons (derived75 v basis) (.cons (basis (.f1)) (.cons (derived70 v basis) (.cons (derived309 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.p11 0 4 9 11)) (.cons (basis (.ca 0 4 9 11 12 13)) (.cons (derived224 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.ca 0 4 11 13 14 15)) (.cons (basis (.p01 4 9 11 13)) (.cons (basis (.p21 11 12 13 14)) (.cons (basis (.cu 7 9 11 13 14)) (.cons (derived322 v basis) (.cons (basis (.ca 0 4 9 13 14 15)) (.cons (derived311 v basis) (.cons (basis (.p01 9 10 11 13)) (.cons (derived296 v basis) (.cons (basis (.ca 0 4 9 11 13 15)) (.cons (basis (.jk 3 13 4 6 7 11)) (.cons (basis (.p21 9 10 13 14)) (.cons (derived323 v basis) (.cons (basis (.cu 6 7 10 13 14)) (.cons (derived37 v basis) (.cons (derived295 v basis) (.cons (basis (.p31 7 10 11 13)) (.cons (basis (.cu 2 3 5 6 10)) (.cons (basis (.cu 8 10 11 13 14)) (.cons (derived325 v basis) (.cons (derived10 v basis) (.cons (derived18 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (basis (.jk 3 13 4 7 8 11)) (.cons (derived307 v basis) .nil))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived327 : CNF.Clause.eval v [(1434,true),(615,true),(2475,true),(1113,true)] = true :=
  infer_clause
    (.cons (derived74 v basis) (.cons (basis (.f1)) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (basis (.jk 3 11 4 5 9 10)) (.cons (basis (.ca 0 4 5 9 10 11)) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (basis (.jk 0 5 4 1 2 3)) .nil))))))))
    (by decide +kernel)

private theorem derived328 : CNF.Clause.eval v [(3294,false),(3038,true),(3567,true),(871,true),(73,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (derived279 v basis) (.cons (derived280 v basis) (.cons (derived116 v basis) (.cons (derived117 v basis) (.cons (derived121 v basis) (.cons (derived152 v basis) (.cons (derived74 v basis) (.cons (derived75 v basis) (.cons (basis (.jk 8 15 9 11 13 14)) (.cons (derived45 v basis) (.cons (basis (.jk 7 15 9 11 13 14)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (derived28 v basis) (.cons (basis (.p20 11 12 13 14)) (.cons (basis (.cu 7 9 12 13 14)) (.cons (derived311 v basis) (.cons (derived321 v basis) (.cons (derived224 v basis) (.cons (basis (.jj 3 11 4 9 6 7)) (.cons (basis (.p20 7 9 13 14)) (.cons (basis (.p20 8 9 13 14)) (.cons (basis (.p21 9 11 13 14)) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.ca 0 4 9 11 12 13)) (.cons (derived326 v basis) (.cons (derived14 v basis) (.cons (derived323 v basis) (.cons (basis (.jj 3 13 4 11 6 7)) (.cons (basis (.jj 3 13 4 11 7 8)) (.cons (derived295 v basis) (.cons (basis (.cu 2 6 7 13 14)) (.cons (basis (.cu 2 3 7 8 10)) (.cons (derived154 v basis) (.cons (basis (.jj 7 12 9 11 8 10)) (.cons (basis (.jj 7 13 9 11 8 12)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (basis (.cu 6 8 12 13 14)) (.cons (basis (.jj 7 13 9 11 10 12)) (.cons (basis (.cu 2 3 7 10 12)) (.cons (basis (.jj 3 13 4 11 7 10)) (.cons (derived327 v basis) (.cons (basis (.jj 5 12 9 10 6 8)) (.cons (basis (.p01 9 10 12 13)) (.cons (basis (.ca 0 4 9 10 12 13)) (.cons (basis (.p21 9 10 13 14)) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (basis (.cu 6 7 10 13 14)) .nil))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived329 : CNF.Clause.eval v [(2495,true),(1435,true),(615,true),(1113,true)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (derived99 v basis) (.cons (basis (.ca 0 4 5 9 11 15)) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (basis (.jk 0 5 4 1 2 3)) .nil)))))))
    (by decide +kernel)

private theorem derived330 : CNF.Clause.eval v [(3038,true),(1980,true),(2493,true),(69,true),(857,false),(3294,true),(3567,true),(871,true)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (derived279 v basis) (.cons (derived75 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.jk 7 15 9 11 13 14)) (.cons (basis (.jk 9 15 12 11 13 14)) (.cons (basis (.cu 2 3 7 11 13)) (.cons (basis (.ca 0 4 5 9 12 15)) (.cons (basis (.jj 3 12 4 9 7 11)) (.cons (basis (.cu 3 5 9 12 13)) (.cons (basis (.ca 4 9 12 13 14 15)) .nil))))))))))))))
    (by decide +kernel)

private theorem derived331 : CNF.Clause.eval v [(2509,true),(1964,true),(1435,false),(1404,true),(69,true),(857,false),(3021,false),(3294,true),(3567,true),(871,true)] = true :=
  infer_clause
    (.cons (derived280 v basis) (.cons (basis (.f1)) (.cons (derived75 v basis) (.cons (derived66 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.p11 0 4 5 9)) (.cons (basis (.jk 8 15 9 12 13 14)) (.cons (derived86 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.ca 4 5 9 12 13 14)) (.cons (basis (.ca 0 4 9 12 13 14)) (.cons (basis (.ca 0 9 12 13 14 15)) (.cons (basis (.jj 3 12 5 9 7 8)) (.cons (basis (.jj 3 12 4 9 7 10)) (.cons (basis (.jk 0 12 9 4 5 7)) (.cons (basis (.cu 2 3 7 8 10)) (.cons (basis (.cu 2 3 7 10 11)) (.cons (basis (.cu 3 4 5 7 10)) (.cons (basis (.cu 3 4 5 7 8)) (.cons (basis (.jk 5 12 9 7 10 11)) (.cons (basis (.jk 5 11 9 7 8 10)) (.cons (basis (.cu 8 10 11 12 13)) .nil)))))))))))))))))))))))
    (by decide +kernel)

private theorem derived332 : CNF.Clause.eval v [(1434,false),(1435,false),(69,true),(857,false),(3021,false),(3294,true),(3567,true),(1676,true),(1384,true),(871,true)] = true :=
  infer_clause
    (.cons (derived8 v basis) (.cons (basis (.f0)) (.cons (derived279 v basis) (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (derived75 v basis) (.cons (derived85 v basis) (.cons (basis (.cu 3 5 9 11 13)) (.cons (basis (.jj 3 11 5 9 6 7)) (.cons (basis (.cu 6 7 11 12 13)) (.cons (derived330 v basis) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.p11 0 4 5 9)) (.cons (basis (.jk 7 15 9 12 13 14)) (.cons (derived114 v basis) (.cons (basis (.cu 3 5 6 7 8)) (.cons (derived55 v basis) (.cons (basis (.p11 3 5 7 9)) (.cons (basis (.cu 3 5 7 12 13)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived28 v basis) (.cons (basis (.p21 7 8 9 12)) (.cons (basis (.jj 5 12 9 10 6 8)) (.cons (basis (.cu 3 5 9 10 13)) (.cons (basis (.jj 3 10 5 9 6 7)) (.cons (basis (.ca 9 10 12 13 14 15)) (.cons (basis (.cu 6 7 10 12 13)) (.cons (derived331 v basis) (.cons (basis (.cu 3 4 9 12 13)) (.cons (basis (.cu 3 5 9 12 13)) (.cons (basis (.p11 0 4 9 12)) (.cons (basis (.ca 0 4 5 9 12 15)) (.cons (basis (.ca 0 4 12 13 14 15)) (.cons (basis (.jk 9 15 12 10 13 14)) (.cons (basis (.jj 8 15 9 12 13 14)) (.cons (basis (.cu 6 7 10 13 14)) (.cons (derived14 v basis) (.cons (basis (.jj 3 13 4 12 7 10)) (.cons (derived97 v basis) (.cons (basis (.cu 2 3 7 10 11)) (.cons (basis (.cu 2 3 7 8 10)) (.cons (basis (.jj 7 13 9 12 10 11)) (.cons (basis (.jj 7 13 9 12 8 10)) (.cons (basis (.cu 8 10 11 13 14)) (.cons (basis (.cu 6 8 10 13 14)) (.cons (basis (.jk 5 11 9 6 8 10)) .nil)))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived333 : CNF.Clause.eval v [(857,false),(2492,true),(3294,true),(3567,true),(1676,true),(615,true),(1384,true),(871,true)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (derived121 v basis) (.cons (basis (.ca 9 11 12 13 14 15)) (.cons (basis (.jj 3 9 4 5 6 7)) (.cons (basis (.jj 2 9 3 5 6 7)) (.cons (basis (.jk 0 5 4 1 2 3)) (.cons (basis (.ca 0 4 5 9 11 12)) (.cons (derived332 v basis) (.cons (basis (.ca 0 4 5 9 10 15)) (.cons (basis (.ca 0 4 5 9 10 12)) (.cons (basis (.jk 9 15 10 12 13 14)) (.cons (basis (.cu 7 9 10 12 13)) (.cons (basis (.cu 3 5 9 12 13)) (.cons (basis (.ca 0 10 12 13 14 15)) (.cons (basis (.jk 0 12 10 4 5 9)) .nil))))))))))))))))))
    (by decide +kernel)

private theorem derived334 : CNF.Clause.eval v [(3038,false),(2477,false),(1384,true),(2237,false),(1434,false)] = true :=
  infer_clause
    (.cons (derived152 v basis) (.cons (basis (.cu 7 9 11 13 14)) (.cons (basis (.cu 6 8 11 13 14)) (.cons (basis (.p01 9 10 11 13)) (.cons (basis (.jj 5 11 9 10 6 8)) .nil)))))
    (by decide +kernel)

private theorem derived335 : CNF.Clause.eval v [(890,true),(1658,false),(2748,true),(1384,true),(2237,false),(1434,false),(2476,true),(2511,false),(2510,false),(1229,false),(73,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (derived75 v basis) (.cons (basis (.jk 3 12 4 7 10 11)) (.cons (basis (.jj 3 13 4 12 7 10)) (.cons (basis (.cu 6 7 10 11 13)) (.cons (basis (.cu 6 7 10 13 14)) (.cons (basis (.jk 9 15 12 10 13 14)) (.cons (derived334 v basis) (.cons (basis (.jk 9 14 12 10 11 13)) (.cons (basis (.jk 10 15 12 11 13 14)) (.cons (basis (.cu 3 4 9 10 11)) (.cons (basis (.ca 0 4 9 10 12 15)) .nil))))))))))))
    (by decide +kernel)

private theorem derived336 : CNF.Clause.eval v [(890,false),(2219,false),(294,false),(1384,true),(2221,false),(2511,false),(2509,false),(1435,false),(3567,true),(871,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (derived279 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived28 v basis) (.cons (basis (.cu 2 3 7 10 13)) (.cons (basis (.cu 2 3 7 10 11)) (.cons (basis (.jk 7 15 9 10 13 14)) (.cons (basis (.jj 7 13 9 12 10 11)) (.cons (basis (.cu 6 8 10 13 14)) (.cons (basis (.cu 8 10 11 13 14)) (.cons (basis (.jj 2 10 3 7 6 8)) (.cons (basis (.jk 9 15 12 11 13 14)) (.cons (basis (.cu 1 2 6 8 13)) (.cons (basis (.jj 5 13 9 11 6 8)) .nil)))))))))))))))
    (by decide +kernel)

private theorem derived337 : CNF.Clause.eval v [(2219,false),(294,false),(1384,true),(1434,false),(2476,true),(2511,false),(2510,false),(1229,false),(2509,false),(3021,false),(1435,false),(73,true),(3567,true),(871,true)] = true :=
  infer_clause
    (.cons (derived8 v basis) (.cons (derived85 v basis) (.cons (derived75 v basis) (.cons (derived121 v basis) (.cons (derived28 v basis) (.cons (basis (.p21 7 8 9 12)) (.cons (basis (.jj 8 15 9 12 13 14)) (.cons (derived14 v basis) (.cons (derived97 v basis) (.cons (derived119 v basis) (.cons (basis (.jj 7 13 9 12 8 11)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (basis (.jj 7 13 9 12 8 10)) (.cons (basis (.cu 8 10 11 12 13)) (.cons (derived336 v basis) (.cons (derived335 v basis) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (basis (.ca 0 4 9 10 11 12)) (.cons (basis (.ca 0 4 9 10 12 15)) (.cons (basis (.cu 7 9 10 11 13)) (.cons (basis (.jj 5 11 9 10 6 8)) (.cons (basis (.jk 10 15 12 11 13 14)) (.cons (basis (.cu 6 8 11 13 14)) .nil)))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived338 : CNF.Clause.eval v [(2219,true),(1384,true),(906,true),(2221,false),(1930,true),(2492,true),(1435,false),(73,true),(3567,true),(1948,false)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jk 7 12 9 8 10 11)) (.cons (basis (.jk 5 11 9 6 8 10)) (.cons (basis (.jj 3 11 4 9 8 10)) (.cons (basis (.cu 6 8 10 13 14)) (.cons (basis (.ca 0 4 9 11 12 15)) (.cons (basis (.jj 10 15 11 12 13 14)) .nil)))))))
    (by decide +kernel)

private theorem derived339 : CNF.Clause.eval v [(1384,true),(1434,false),(2476,true),(2511,false),(2510,false),(1229,false),(2509,false),(3021,false),(1435,false),(73,true),(3567,true),(871,true)] = true :=
  infer_clause
    (.cons (derived152 v basis) (.cons (derived8 v basis) (.cons (derived85 v basis) (.cons (derived9 v basis) (.cons (basis (.f4)) (.cons (basis (.f1)) (.cons (basis (.f3)) (.cons (derived22 v basis) (.cons (basis (.p31 3 6 8 9)) (.cons (derived20 v basis) (.cons (derived28 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.p21 7 8 9 12)) (.cons (basis (.jj 8 15 9 12 13 14)) (.cons (derived14 v basis) (.cons (derived97 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (basis (.jj 7 13 9 12 8 10)) (.cons (basis (.cu 2 3 8 10 13)) (.cons (derived119 v basis) (.cons (basis (.jj 7 13 9 12 8 11)) (.cons (basis (.cu 7 9 11 12 13)) (.cons (derived338 v basis) (.cons (derived337 v basis) (.cons (basis (.ca 0 1 2 6 7 9)) (.cons (derived32 v basis) (.cons (basis (.cu 2 6 8 13 14)) (.cons (basis (.p10 6 8 11 13)) (.cons (basis (.jj 5 13 9 11 6 8)) (.cons (basis (.jj 5 11 9 10 6 8)) (.cons (basis (.jk 9 15 12 11 13 14)) (.cons (derived322 v basis) (.cons (basis (.cu 8 10 11 13 14)) (.cons (basis (.cu 2 6 7 10 11)) (.cons (basis (.jj 7 13 9 12 10 11)) .nil))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived340 : CNF.Clause.eval v [(1658,true),(2014,true),(871,true),(2476,true),(73,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (derived75 v basis) (.cons (basis (.jk 3 12 4 6 7 10)) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (basis (.jj 7 15 10 12 13 14)) (.cons (basis (.ca 0 4 9 10 12 15)) .nil))))))
    (by decide +kernel)

private theorem derived341 : CNF.Clause.eval v [(1963,true),(871,true),(2219,false),(1383,false),(2509,false),(3567,true)] = true :=
  infer_clause
    (.cons (derived74 v basis) (.cons (derived116 v basis) (.cons (derived85 v basis) (.cons (derived279 v basis) (.cons (derived28 v basis) (.cons (basis (.cu 7 9 12 13 14)) (.cons (basis (.p30 7 9 12 13)) (.cons (basis (.cu 5 6 7 12 13)) (.cons (basis (.jj 3 12 4 11 6 7)) (.cons (basis (.ca 4 11 12 13 14 15)) (.cons (basis (.cu 8 10 11 12 13)) (.cons (basis (.p21 7 10 11 12)) (.cons (basis (.jj 7 13 9 12 10 11)) (.cons (basis (.jk 3 12 4 6 7 11)) (.cons (basis (.cu 8 10 11 13 14)) (.cons (basis (.cu 5 6 7 11 13)) (.cons (basis (.jk 7 15 9 11 13 14)) .nil)))))))))))))))))
    (by decide +kernel)

private theorem derived342 : CNF.Clause.eval v [(871,true),(1229,false),(2219,false),(2476,true),(1383,false),(2509,false),(73,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (basis (.jj 3 13 4 12 6 7)) (.cons (basis (.cu 5 6 7 13 14)) (.cons (derived340 v basis) (.cons (derived341 v basis) (.cons (basis (.cu 5 6 7 10 11)) .nil))))))
    (by decide +kernel)

private theorem derived343 : CNF.Clause.eval v [(73,true),(2219,true),(2509,false),(1383,false),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (derived152 v basis) (.cons (derived75 v basis) (.cons (derived9 v basis) (.cons (basis (.f4)) (.cons (derived74 v basis) (.cons (derived279 v basis) (.cons (derived85 v basis) (.cons (derived92 v basis) (.cons (derived28 v basis) (.cons (basis (.jj 7 13 9 12 8 10)) (.cons (derived59 v basis) (.cons (basis (.p31 7 8 10 11)) (.cons (basis (.jk 3 11 4 6 7 10)) (.cons (basis (.cu 5 6 7 10 13)) (.cons (basis (.jk 7 15 9 10 13 14)) (.cons (basis (.cu 5 8 10 13 14)) (.cons (basis (.jj 5 11 6 7 8 10)) (.cons (basis (.jk 3 12 4 6 7 11)) (.cons (derived22 v basis) (.cons (basis (.p31 3 6 8 9)) (.cons (derived20 v basis) (.cons (basis (.cu 2 3 8 10 13)) (.cons (basis (.jj 3 11 4 9 8 10)) (.cons (basis (.cu 7 9 12 13 14)) (.cons (basis (.p30 7 9 12 13)) (.cons (basis (.cu 5 6 7 12 13)) (.cons (basis (.jj 3 12 4 11 6 7)) (.cons (basis (.ca 4 11 12 13 14 15)) (.cons (basis (.cu 7 9 11 12 13)) (.cons (basis (.cu 3 4 9 12 13)) (.cons (basis (.p11 0 4 9 12)) (.cons (basis (.ca 0 4 9 11 12 15)) (.cons (basis (.ca 0 4 12 13 14 15)) (.cons (basis (.jj 7 15 11 12 13 14)) (.cons (basis (.jj 3 13 4 12 6 7)) (.cons (basis (.cu 5 6 7 13 14)) .nil)))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived344 : CNF.Clause.eval v [(2219,true),(2509,false),(1383,false),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (derived152 v basis) (.cons (derived74 v basis) (.cons (derived279 v basis) (.cons (derived77 v basis) (.cons (derived68 v basis) (.cons (derived85 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (derived22 v basis) (.cons (derived28 v basis) (.cons (basis (.cu 7 9 12 13 14)) (.cons (basis (.p30 7 9 12 13)) (.cons (basis (.cu 5 6 7 12 13)) (.cons (basis (.jj 3 12 4 11 6 7)) (.cons (basis (.ca 4 11 12 13 14 15)) (.cons (basis (.cu 7 9 11 12 13)) (.cons (basis (.jk 3 12 4 6 9 11)) (.cons (derived102 v basis) (.cons (derived92 v basis) (.cons (basis (.jj 7 13 9 12 8 10)) (.cons (derived59 v basis) (.cons (derived21 v basis) (.cons (basis (.p31 7 8 10 11)) (.cons (basis (.jk 3 11 4 6 7 10)) (.cons (basis (.cu 5 6 7 10 13)) (.cons (basis (.jk 7 15 9 10 13 14)) (.cons (basis (.cu 5 8 10 13 14)) (.cons (basis (.jj 5 11 6 7 8 10)) (.cons (basis (.jj 5 11 6 9 8 10)) (.cons (basis (.jk 3 12 4 6 7 11)) (.cons (basis (.p21 2 5 6 9)) (.cons (basis (.cu 5 7 11 12 13)) (.cons (derived343 v basis) (.cons (basis (.p11 0 4 6 9)) (.cons (derived88 v basis) (.cons (derived81 v basis) (.cons (derived205 v basis) (.cons (derived19 v basis) (.cons (basis (.jj 2 11 3 9 5 7)) (.cons (basis (.jk 3 15 4 9 11 12)) (.cons (basis (.jj 7 15 11 12 13 14)) (.cons (basis (.cu 5 6 7 13 14)) (.cons (basis (.jj 3 13 4 12 6 7)) (.cons (basis (.jj 2 13 3 12 6 7)) (.cons (basis (.ca 0 4 12 13 14 15)) (.cons (basis (.jk 0 12 4 1 2 3)) .nil)))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived345 : CNF.Clause.eval v [(73,false),(2509,false),(1383,false),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (derived116 v basis) (.cons (derived69 v basis) (.cons (derived77 v basis) (.cons (derived68 v basis) (.cons (derived85 v basis) (.cons (basis (.f4)) (.cons (basis (.f3)) (.cons (derived28 v basis) (.cons (basis (.cu 7 9 12 13 14)) (.cons (basis (.p30 7 9 12 13)) (.cons (basis (.cu 5 6 7 12 13)) (.cons (basis (.jj 3 12 4 10 6 7)) (.cons (basis (.ca 4 10 12 13 14 15)) (.cons (derived344 v basis) (.cons (derived341 v basis) (.cons (basis (.cu 5 6 7 10 11)) (.cons (basis (.jk 3 12 4 6 7 10)) (.cons (basis (.cu 5 7 10 12 13)) (.cons (derived22 v basis) (.cons (basis (.cu 7 9 10 12 13)) (.cons (derived111 v basis) (.cons (derived102 v basis) (.cons (basis (.p11 0 4 6 9)) (.cons (derived88 v basis) (.cons (derived205 v basis) (.cons (basis (.jj 2 10 6 9 5 7)) (.cons (basis (.jj 2 10 3 9 5 7)) (.cons (derived81 v basis) (.cons (basis (.jk 3 15 4 9 10 12)) (.cons (derived19 v basis) (.cons (basis (.jj 7 15 10 12 13 14)) (.cons (basis (.cu 5 6 7 13 14)) (.cons (basis (.jj 3 13 4 12 6 7)) (.cons (basis (.jj 2 13 3 12 6 7)) (.cons (basis (.ca 0 4 12 13 14 15)) (.cons (basis (.jk 0 12 4 1 2 3)) .nil)))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived346 : CNF.Clause.eval v [(2509,false),(1383,false),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (derived75 v basis) (.cons (derived116 v basis) (.cons (derived69 v basis) (.cons (derived121 v basis) (.cons (derived28 v basis) (.cons (basis (.cu 3 4 9 12 13)) (.cons (basis (.p30 7 9 12 13)) (.cons (basis (.cu 7 9 12 13 14)) (.cons (basis (.cu 5 6 7 12 13)) (.cons (basis (.jj 3 12 4 10 6 7)) (.cons (basis (.ca 4 10 12 13 14 15)) (.cons (basis (.cu 7 9 10 12 13)) (.cons (derived344 v basis) (.cons (derived345 v basis) (.cons (basis (.p11 0 4 9 12)) (.cons (derived342 v basis) (.cons (basis (.ca 0 4 12 13 14 15)) .nil))))))))))))))))))
    (by decide +kernel)

private theorem derived347 : CNF.Clause.eval v [(3294,true),(73,true),(1383,false),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived279 v basis) (.cons (derived346 v basis) (.cons (basis (.jk 7 15 9 12 13 14)) (.cons (basis (.ca 0 4 9 12 13 14)) (.cons (basis (.cu 5 6 7 12 13)) (.cons (derived100 v basis) .nil))))))
    (by decide +kernel)

private theorem derived348 : CNF.Clause.eval v [(2219,false),(1178,false),(1660,false),(73,true),(1383,false),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived9 v basis) (.cons (basis (.f0)) (.cons (basis (.f4)) (.cons (derived279 v basis) (.cons (derived70 v basis) (.cons (derived75 v basis) (.cons (derived116 v basis) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (basis (.cu 5 6 7 10 13)) (.cons (basis (.jk 7 15 9 10 13 14)) (.cons (basis (.cu 5 6 7 10 11)) (.cons (derived347 v basis) (.cons (derived328 v basis) (.cons (basis (.cu 3 5 6 7 8)) (.cons (derived24 v basis) (.cons (derived22 v basis) (.cons (basis (.p31 3 6 8 9)) (.cons (derived20 v basis) (.cons (basis (.cu 2 3 8 10 11)) (.cons (basis (.cu 8 10 11 13 14)) (.cons (basis (.p31 7 10 11 13)) (.cons (basis (.jk 3 13 4 6 7 11)) (.cons (derived311 v basis) (.cons (basis (.cu 8 11 12 13 14)) (.cons (basis (.jj 5 12 6 7 8 11)) (.cons (basis (.cu 2 3 5 8 11)) (.cons (basis (.jj 3 10 4 9 5 8)) (.cons (basis (.cu 5 8 10 13 14)) (.cons (basis (.cu 5 8 10 11 14)) (.cons (basis (.jj 3 13 4 9 8 10)) (.cons (basis (.jj 7 14 9 13 10 11)) (.cons (basis (.ca 0 4 9 13 14 15)) .nil))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived349 : CNF.Clause.eval v [(2219,true),(3294,false),(73,true),(1930,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (derived75 v basis) (.cons (derived328 v basis) (.cons (derived96 v basis) (.cons (derived28 v basis) (.cons (basis (.jk 7 12 9 8 10 11)) (.cons (basis (.cu 10 11 12 13 14)) (.cons (derived326 v basis) (.cons (derived298 v basis) (.cons (basis (.jj 3 11 4 9 6 7)) .nil))))))))))
    (by decide +kernel)

private theorem derived350 : CNF.Clause.eval v [(1178,true),(2749,true),(3294,false),(73,true),(1383,false),(871,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (derived121 v basis) (.cons (derived59 v basis) (.cons (basis (.ca 0 4 9 10 11 13)) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.p20 7 9 10 11)) (.cons (derived224 v basis) (.cons (basis (.cu 5 6 7 10 11)) (.cons (basis (.cu 8 11 12 13 14)) (.cons (basis (.jk 3 12 4 6 7 10)) (.cons (basis (.jj 7 12 9 10 8 11)) (.cons (basis (.cu 7 10 12 13 14)) (.cons (basis (.ca 0 4 9 10 12 13)) .nil)))))))))))))
    (by decide +kernel)

private theorem derived351 : CNF.Clause.eval v [(73,true),(1383,false),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (derived70 v basis) (.cons (derived116 v basis) (.cons (derived346 v basis) (.cons (derived92 v basis) (.cons (derived347 v basis) (.cons (derived328 v basis) (.cons (derived349 v basis) (.cons (basis (.cu 8 10 11 13 14)) (.cons (derived350 v basis) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (derived348 v basis) (.cons (basis (.cu 5 6 7 10 11)) (.cons (basis (.cu 5 6 7 10 13)) (.cons (basis (.jk 3 13 4 6 7 12)) (.cons (derived100 v basis) (.cons (basis (.p31 7 10 11 13)) (.cons (basis (.p11 4 9 12 13)) (.cons (basis (.ca 0 4 9 12 13 15)) (.cons (basis (.jk 3 13 4 6 7 11)) (.cons (basis (.ca 0 4 9 13 14 15)) (.cons (basis (.cu 5 6 7 11 14)) (.cons (basis (.jj 7 14 9 13 10 11)) (.cons (basis (.jj 7 15 12 13 11 14)) (.cons (basis (.cu 8 10 11 14 15)) .nil)))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived352 : CNF.Clause.eval v [(1178,false),(2749,true),(2219,false),(1997,false),(3294,false),(1383,false),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (derived75 v basis) (.cons (derived70 v basis) (.cons (derived68 v basis) (.cons (derived116 v basis) (.cons (basis (.cu 3 5 6 7 8)) (.cons (derived114 v basis) (.cons (basis (.cu 5 6 8 10 11)) (.cons (derived351 v basis) (.cons (derived56 v basis) (.cons (derived88 v basis) (.cons (derived346 v basis) (.cons (basis (.jj 3 10 4 9 6 7)) (.cons (basis (.jj 3 10 4 9 6 8)) (.cons (basis (.cu 5 6 7 10 11)) (.cons (basis (.cu 5 6 7 10 13)) (.cons (derived61 v basis) (.cons (basis (.p31 7 10 12 13)) (.cons (basis (.p31 7 10 11 13)) (.cons (basis (.cu 1 2 8 10 11)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (basis (.jk 3 13 4 6 7 11)) (.cons (basis (.jj 2 12 3 9 8 10)) (.cons (basis (.cu 5 6 7 11 14)) (.cons (basis (.p11 3 9 12 13)) (.cons (basis (.jk 3 15 4 9 12 13)) (.cons (basis (.jj 7 15 12 13 11 14)) (.cons (basis (.jk 3 15 4 9 13 14)) (.cons (basis (.cu 8 10 11 14 15)) (.cons (basis (.jj 7 14 9 13 10 11)) .nil))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived353 : CNF.Clause.eval v [(1963,true),(2749,true),(2219,false),(1997,false),(3294,false),(1383,false),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (derived74 v basis) (.cons (derived70 v basis) (.cons (derived85 v basis) (.cons (derived68 v basis) (.cons (derived116 v basis) (.cons (basis (.cu 3 5 6 7 8)) (.cons (derived114 v basis) (.cons (basis (.cu 5 6 8 10 11)) (.cons (derived351 v basis) (.cons (derived56 v basis) (.cons (derived88 v basis) (.cons (derived346 v basis) (.cons (basis (.jk 3 11 4 6 7 10)) (.cons (basis (.cu 5 6 7 10 13)) (.cons (basis (.p31 7 10 12 13)) (.cons (basis (.p31 7 10 11 13)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (basis (.jk 3 13 4 6 7 11)) (.cons (basis (.jk 3 12 4 6 8 10)) (.cons (basis (.cu 5 6 7 11 14)) (.cons (derived61 v basis) (.cons (basis (.cu 1 2 8 10 11)) (.cons (basis (.jj 2 12 3 9 8 10)) (.cons (basis (.p11 3 9 12 13)) (.cons (basis (.jk 3 15 4 9 12 13)) (.cons (basis (.jk 3 15 4 9 13 14)) (.cons (basis (.jj 7 15 12 13 11 14)) (.cons (basis (.jj 7 14 9 13 10 11)) (.cons (basis (.cu 8 10 11 14 15)) .nil))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived354 : CNF.Clause.eval v [(2476,true),(2765,true),(1965,false),(1178,true),(599,true),(569,false),(2509,true),(3567,true)] = true :=
  infer_clause
    (.cons (basis (.p01 9 10 12 13)) (.cons (derived84 v basis) (.cons (basis (.ca 4 9 10 13 14 15)) (.cons (basis (.jj 2 10 3 9 5 7)) (.cons (basis (.cu 5 7 10 13 14)) .nil)))))
    (by decide +kernel)

private theorem derived355 : CNF.Clause.eval v [(2749,true),(2219,false),(1997,false),(3294,false),(1383,false),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived77 v basis) (.cons (derived85 v basis) (.cons (derived70 v basis) (.cons (derived121 v basis) (.cons (derived351 v basis) (.cons (basis (.p11 0 4 6 9)) (.cons (derived205 v basis) (.cons (derived88 v basis) (.cons (derived346 v basis) (.cons (derived59 v basis) (.cons (derived352 v basis) (.cons (derived353 v basis) (.cons (basis (.cu 5 6 7 10 11)) (.cons (basis (.jk 3 13 4 6 7 10)) (.cons (basis (.jk 3 12 4 6 7 10)) (.cons (basis (.cu 7 10 12 13 14)) (.cons (derived354 v basis) (.cons (basis (.jj 7 12 9 10 8 11)) (.cons (basis (.cu 2 3 9 10 12)) (.cons (basis (.cu 8 11 12 13 14)) (.cons (basis (.jk 3 13 4 9 10 11)) (.cons (derived224 v basis) (.cons (basis (.cu 7 9 10 11 12)) .nil)))))))))))))))))))))))
    (by decide +kernel)

private theorem derived356 : CNF.Clause.eval v [(2219,false),(1997,false),(3294,false),(1383,false),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived77 v basis) (.cons (derived121 v basis) (.cons (derived279 v basis) (.cons (derived75 v basis) (.cons (derived152 v basis) (.cons (derived68 v basis) (.cons (derived74 v basis) (.cons (basis (.f4)) (.cons (derived351 v basis) (.cons (basis (.p11 0 4 6 9)) (.cons (derived205 v basis) (.cons (derived88 v basis) (.cons (derived22 v basis) (.cons (derived355 v basis) (.cons (basis (.cu 7 9 10 11 13)) (.cons (basis (.cu 8 10 11 13 14)) (.cons (basis (.jk 3 11 4 6 9 10)) (.cons (basis (.jk 3 15 4 11 13 14)) (.cons (basis (.jk 7 15 9 11 13 14)) (.cons (basis (.p20 11 12 13 14)) (.cons (basis (.cu 5 6 7 11 13)) (.cons (derived224 v basis) (.cons (basis (.jj 3 11 4 9 6 7)) (.cons (basis (.p10 8 10 11 12)) (.cons (basis (.ca 4 9 11 13 14 15)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (basis (.jj 7 13 9 11 10 12)) (.cons (basis (.cu 5 6 7 10 12)) (.cons (basis (.jk 3 11 4 6 7 10)) (.cons (basis (.cu 5 7 10 11 12)) (.cons (basis (.jj 2 10 6 9 5 7)) (.cons (basis (.jj 2 10 3 9 5 7)) (.cons (derived81 v basis) (.cons (basis (.jk 3 15 4 9 10 11)) (.cons (derived19 v basis) (.cons (basis (.jj 7 15 10 11 13 14)) (.cons (basis (.cu 5 6 7 13 14)) (.cons (basis (.jj 3 13 4 11 6 7)) (.cons (basis (.jj 2 13 3 11 6 7)) (.cons (basis (.ca 0 4 11 13 14 15)) (.cons (derived51 v basis) .nil)))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived357 : CNF.Clause.eval v [(1997,false),(3294,false),(1383,false),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (basis (.f0)) (.cons (derived77 v basis) (.cons (derived74 v basis) (.cons (derived75 v basis) (.cons (derived152 v basis) (.cons (derived70 v basis) (.cons (derived351 v basis) (.cons (basis (.p11 0 4 6 9)) (.cons (derived205 v basis) (.cons (derived88 v basis) (.cons (derived92 v basis) (.cons (derived59 v basis) (.cons (basis (.cu 3 5 6 7 8)) (.cons (derived28 v basis) (.cons (derived356 v basis) (.cons (basis (.p31 7 8 10 11)) (.cons (basis (.jk 7 12 9 8 10 11)) (.cons (basis (.jk 3 11 4 6 7 10)) (.cons (basis (.cu 10 11 12 13 14)) (.cons (basis (.cu 5 6 7 10 13)) (.cons (basis (.p31 7 11 12 13)) (.cons (derived264 v basis) (.cons (basis (.p31 7 10 12 13)) (.cons (basis (.jj 3 11 4 9 6 7)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (basis (.jj 7 12 9 11 8 10)) (.cons (basis (.jk 3 13 4 9 11 12)) (.cons (basis (.p11 9 11 12 13)) (.cons (basis (.jj 2 11 3 9 5 7)) (.cons (basis (.ca 4 9 11 13 14 15)) (.cons (basis (.cu 5 7 11 13 14)) .nil))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived358 : CNF.Clause.eval v [(2492,true),(1179,true),(1981,false),(3021,true),(599,true),(569,false),(3567,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (basis (.jk 3 13 4 9 11 12)) (.cons (basis (.p11 9 11 12 13)) (.cons (basis (.jj 2 11 3 9 5 7)) (.cons (basis (.ca 4 9 11 13 14 15)) (.cons (basis (.cu 5 7 11 13 14)) .nil))))))
    (by decide +kernel)

private theorem derived359 : CNF.Clause.eval v [(2219,true),(3294,false),(1383,false),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (basis (.f0)) (.cons (derived77 v basis) (.cons (derived74 v basis) (.cons (derived70 v basis) (.cons (derived75 v basis) (.cons (derived152 v basis) (.cons (derived68 v basis) (.cons (derived116 v basis) (.cons (derived357 v basis) (.cons (basis (.jk 3 13 4 6 7 12)) (.cons (basis (.cu 5 6 7 12 14)) (.cons (derived351 v basis) (.cons (basis (.p11 0 4 6 9)) (.cons (derived205 v basis) (.cons (derived88 v basis) (.cons (derived92 v basis) (.cons (derived59 v basis) (.cons (basis (.cu 3 5 6 7 8)) (.cons (derived28 v basis) (.cons (basis (.p31 7 8 10 11)) (.cons (basis (.jk 7 12 9 8 10 11)) (.cons (basis (.jk 3 11 4 6 7 10)) (.cons (basis (.cu 10 11 12 13 14)) (.cons (basis (.cu 5 6 7 10 12)) (.cons (derived264 v basis) (.cons (basis (.jk 3 13 4 6 7 11)) (.cons (basis (.jj 3 11 4 9 6 7)) (.cons (derived358 v basis) (.cons (basis (.jj 7 12 9 11 8 10)) (.cons (basis (.cu 2 3 9 11 12)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (basis (.jj 7 13 9 11 10 12)) (.cons (basis (.jk 3 15 4 9 11 13)) (.cons (basis (.p11 3 9 11 13)) (.cons (basis (.jj 7 15 11 13 12 14)) (.cons (basis (.jk 3 15 4 9 13 14)) (.cons (basis (.cu 8 10 12 14 15)) (.cons (basis (.jj 7 14 9 13 10 12)) .nil)))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived360 : CNF.Clause.eval v [(2493,true),(923,true),(1981,false),(2475,true),(2219,false),(599,true),(569,false),(3567,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (derived68 v basis) (.cons (derived70 v basis) (.cons (basis (.jk 3 14 4 9 11 13)) (.cons (basis (.p01 9 10 11 13)) (.cons (basis (.p11 3 9 11 13)) (.cons (basis (.cu 8 10 11 13 14)) (.cons (basis (.jk 3 15 4 9 13 14)) (.cons (basis (.jk 3 13 4 9 10 11)) (.cons (basis (.p31 7 10 11 13)) (.cons (basis (.p21 9 10 13 14)) (.cons (basis (.jj 2 10 3 9 5 7)) (.cons (basis (.cu 5 7 10 13 14)) .nil)))))))))))))
    (by decide +kernel)

private theorem derived361 : CNF.Clause.eval v [(3021,true),(3294,false),(1383,false),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (derived77 v basis) (.cons (derived121 v basis) (.cons (derived70 v basis) (.cons (derived75 v basis) (.cons (derived152 v basis) (.cons (derived68 v basis) (.cons (derived74 v basis) (.cons (basis (.f4)) (.cons (derived359 v basis) (.cons (derived351 v basis) (.cons (basis (.p11 0 4 6 9)) (.cons (derived205 v basis) (.cons (derived88 v basis) (.cons (basis (.cu 3 5 6 7 8)) (.cons (derived22 v basis) (.cons (derived224 v basis) (.cons (derived264 v basis) (.cons (basis (.cu 7 9 10 11 12)) (.cons (basis (.p10 8 10 11 12)) (.cons (basis (.jk 3 13 4 6 7 11)) (.cons (basis (.jj 3 11 4 9 6 7)) (.cons (basis (.jk 3 11 4 6 9 10)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (derived358 v basis) (.cons (basis (.cu 2 3 9 11 12)) (.cons (derived360 v basis) (.cons (basis (.cu 7 9 11 13 14)) (.cons (basis (.jj 7 13 9 11 10 12)) (.cons (basis (.jk 3 15 4 11 13 14)) (.cons (basis (.cu 5 6 7 10 12)) (.cons (basis (.jk 3 11 4 6 7 10)) (.cons (basis (.cu 5 7 10 11 12)) (.cons (basis (.jj 2 10 6 9 5 7)) (.cons (basis (.jj 2 10 3 9 5 7)) (.cons (derived81 v basis) (.cons (basis (.jk 3 15 4 9 10 11)) (.cons (derived19 v basis) (.cons (basis (.jj 7 15 10 11 13 14)) (.cons (basis (.cu 5 6 7 13 14)) (.cons (basis (.jj 3 13 4 11 6 7)) (.cons (basis (.jj 2 13 3 11 6 7)) (.cons (basis (.ca 0 4 11 13 14 15)) (.cons (derived51 v basis) .nil))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived362 : CNF.Clause.eval v [(922,true),(2476,true),(2749,true),(3294,false),(1383,false),(871,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (derived121 v basis) (.cons (derived85 v basis) (.cons (derived84 v basis) (.cons (basis (.jk 3 13 4 9 10 11)) (.cons (basis (.cu 7 10 12 13 14)) (.cons (basis (.p20 7 9 10 11)) (.cons (basis (.jk 3 12 4 6 7 10)) (.cons (basis (.cu 5 6 7 10 11)) .nil)))))))))
    (by decide +kernel)

private theorem derived363 : CNF.Clause.eval v [(2526,false),(2750,true),(1402,false),(2477,true),(1383,false),(871,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (derived116 v basis) (.cons (basis (.p21 9 10 13 14)) (.cons (basis (.cu 5 7 10 13 14)) (.cons (basis (.jk 3 13 4 6 7 10)) (.cons (basis (.jj 7 14 9 13 10 11)) (.cons (basis (.cu 5 6 7 10 11)) .nil)))))))
    (by decide +kernel)

private theorem derived364 : CNF.Clause.eval v [(2221,true),(925,false),(1674,true),(2219,false),(54,false),(569,false)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (basis (.jk 3 13 4 6 8 10)) (.cons (basis (.jj 2 13 3 9 8 10)) (.cons (derived61 v basis) (.cons (basis (.cu 1 2 8 10 11)) .nil)))))
    (by decide +kernel)

private theorem derived365 : CNF.Clause.eval v [(3294,false),(1383,false),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (derived77 v basis) (.cons (basis (.f3)) (.cons (derived70 v basis) (.cons (derived121 v basis) (.cons (derived68 v basis) (.cons (derived279 v basis) (.cons (derived75 v basis) (.cons (derived21 v basis) (.cons (derived351 v basis) (.cons (basis (.p11 0 4 6 9)) (.cons (basis (.jk 0 6 4 1 2 5)) (.cons (derived205 v basis) (.cons (derived56 v basis) (.cons (derived88 v basis) (.cons (derived346 v basis) (.cons (basis (.cu 3 5 6 7 8)) (.cons (derived114 v basis) (.cons (derived59 v basis) (.cons (derived357 v basis) (.cons (basis (.jk 3 13 4 6 7 12)) (.cons (derived359 v basis) (.cons (basis (.cu 5 6 8 10 11)) (.cons (derived361 v basis) (.cons (basis (.p20 11 12 13 14)) (.cons (basis (.cu 8 11 12 13 14)) (.cons (basis (.cu 8 10 11 13 14)) (.cons (basis (.jj 7 12 9 10 8 11)) (.cons (basis (.jj 5 12 6 7 8 11)) (.cons (basis (.p01 9 10 12 13)) (.cons (basis (.cu 1 2 5 8 11)) (.cons (derived362 v basis) (.cons (basis (.jj 2 10 3 9 5 7)) (.cons (basis (.jj 2 10 3 9 5 8)) (.cons (basis (.cu 5 8 10 11 14)) (.cons (derived363 v basis) (.cons (basis (.jk 3 15 4 9 13 14)) (.cons (derived364 v basis) (.cons (basis (.cu 5 8 10 13 14)) (.cons (basis (.jk 7 15 9 10 13 14)) (.cons (basis (.ca 4 9 10 13 14 15)) (.cons (basis (.cu 5 6 7 10 13)) (.cons (basis (.jj 3 10 4 9 6 7)) .nil)))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived366 : CNF.Clause.eval v [(1383,false),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived279 v basis) (.cons (derived346 v basis) (.cons (derived365 v basis) (.cons (basis (.jk 7 15 9 12 13 14)) (.cons (basis (.ca 4 9 12 13 14 15)) (.cons (basis (.cu 5 6 7 12 13)) (.cons (derived100 v basis) .nil)))))))
    (by decide +kernel)

private theorem derived367 : CNF.Clause.eval v [(1981,true),(3038,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived279 v basis) (.cons (basis (.jk 7 15 9 11 13 14)) .nil))
    (by decide +kernel)

private theorem derived368 : CNF.Clause.eval v [(2749,true),(2219,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived157 v basis) (.cons (basis (.jk 8 14 9 10 11 13)) .nil))
    (by decide +kernel)

private theorem derived369 : CNF.Clause.eval v [(1179,false),(2492,false)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.cu 3 4 9 11 12)) .nil))
    (by decide +kernel)

private theorem derived370 : CNF.Clause.eval v [(2493,true),(3038,true),(923,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.jk 3 14 4 9 11 13)) .nil))
    (by decide +kernel)

private theorem derived371 : CNF.Clause.eval v [(1111,false),(1402,false)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.cu 3 4 5 7 10)) .nil))
    (by decide +kernel)

private theorem derived372 : CNF.Clause.eval v [(293,true),(70,false),(598,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.jk 0 6 4 1 2 5)) .nil))
    (by decide +kernel)

private theorem derived373 : CNF.Clause.eval v [(854,false),(1383,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.cu 3 5 6 7 8)) .nil))
    (by decide +kernel)

private theorem derived374 : CNF.Clause.eval v [(1690,true),(70,true),(2475,true)] = true :=
  infer_clause
    (.cons (derived77 v basis) (.cons (basis (.ca 0 4 6 9 10 11)) .nil))
    (by decide +kernel)

private theorem derived375 : CNF.Clause.eval v [(1707,true),(874,true),(2748,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (basis (.jk 3 12 4 6 10 11)) .nil))
    (by decide +kernel)

private theorem derived376 : CNF.Clause.eval v [(2475,false),(2748,false)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (basis (.cu 7 9 10 11 12)) .nil))
    (by decide +kernel)

private theorem derived377 : CNF.Clause.eval v [(1110,true),(69,true),(1383,true)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (basis (.ca 0 4 5 6 7 9)) .nil))
    (by decide +kernel)

private theorem derived378 : CNF.Clause.eval v [(1948,false),(2204,true)] = true :=
  infer_clause
    (.cons (derived8 v basis) (.cons (basis (.p21 7 8 9 12)) .nil))
    (by decide +kernel)

private theorem derived379 : CNF.Clause.eval v [(2750,true),(2526,false),(2219,true)] = true :=
  infer_clause
    (.cons (derived117 v basis) (.cons (basis (.jj 8 14 9 13 10 11)) .nil))
    (by decide +kernel)

private theorem derived380 : CNF.Clause.eval v [(2799,true),(2478,true),(922,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (basis (.jk 3 15 4 9 10 14)) .nil))
    (by decide +kernel)

private theorem derived381 : CNF.Clause.eval v [(1383,false),(1932,false)] = true :=
  infer_clause
    (.cons (basis (.f0)) (.cons (basis (.cu 5 6 7 8 12)) .nil))
    (by decide +kernel)

private theorem derived382 : CNF.Clause.eval v [(1690,true),(70,true),(2478,true)] = true :=
  infer_clause
    (.cons (derived77 v basis) (.cons (basis (.ca 0 4 6 9 10 14)) .nil))
    (by decide +kernel)

private theorem derived383 : CNF.Clause.eval v [(1997,true),(3294,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived279 v basis) (.cons (basis (.jk 7 15 9 12 13 14)) .nil))
    (by decide +kernel)

private theorem derived384 : CNF.Clause.eval v [(1437,true),(2526,true),(857,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.jk 3 14 4 5 9 13)) .nil))
    (by decide +kernel)

private theorem derived385 : CNF.Clause.eval v [(565,true),(855,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f4)) (.cons (basis (.ca 0 1 2 3 5 7)) .nil)))
    (by decide +kernel)

private theorem derived386 : CNF.Clause.eval v [(888,true),(1180,false),(1932,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 12 4 9 7 8)) .nil))
    (by decide +kernel)

private theorem derived387 : CNF.Clause.eval v [(2270,true),(2479,false),(3567,true)] = true :=
  infer_clause
    (.cons (derived122 v basis) (.cons (basis (.jj 8 15 9 10 13 14)) .nil))
    (by decide +kernel)

private theorem derived388 : CNF.Clause.eval v [(76,false),(572,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f4)) (.cons (basis (.jk 0 12 4 1 2 3)) .nil)))
    (by decide +kernel)

private theorem derived389 : CNF.Clause.eval v [(922,true),(2766,true),(2476,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.jk 3 14 4 9 10 12)) .nil))
    (by decide +kernel)

private theorem derived390 : CNF.Clause.eval v [(2782,true),(922,true),(2477,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.jk 3 14 4 9 10 13)) .nil))
    (by decide +kernel)

private theorem derived391 : CNF.Clause.eval v [(856,true),(1179,false),(1419,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 11 4 9 5 8)) .nil))
    (by decide +kernel)

private theorem derived392 : CNF.Clause.eval v [(1965,true),(1658,true),(70,true)] = true :=
  infer_clause
    (.cons (derived76 v basis) (.cons (basis (.ca 0 4 6 7 10 13)) .nil))
    (by decide +kernel)

private theorem derived393 : CNF.Clause.eval v [(1179,false),(906,true),(2219,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 11 4 9 8 10)) .nil))
    (by decide +kernel)

private theorem derived394 : CNF.Clause.eval v [(923,true),(2492,true),(3021,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (basis (.jk 3 13 4 9 11 12)) .nil))
    (by decide +kernel)

private theorem derived395 : CNF.Clause.eval v [(890,true),(1179,false),(1963,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 11 4 9 7 10)) .nil))
    (by decide +kernel)

private theorem derived396 : CNF.Clause.eval v [(1707,true),(874,true),(2749,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (basis (.jk 3 13 4 6 10 11)) .nil))
    (by decide +kernel)

private theorem derived397 : CNF.Clause.eval v [(1195,false),(2748,false)] = true :=
  infer_clause
    (.cons (derived69 v basis) (.cons (basis (.cu 3 4 10 11 12)) .nil))
    (by decide +kernel)

private theorem derived398 : CNF.Clause.eval v [(2237,true),(2477,false),(1931,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (basis (.jj 7 13 9 10 8 11)) .nil))
    (by decide +kernel)

private theorem derived399 : CNF.Clause.eval v [(2220,true),(888,true),(1930,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (basis (.jk 3 12 4 7 8 10)) .nil))
    (by decide +kernel)

private theorem derived400 : CNF.Clause.eval v [(1178,false),(1418,true),(856,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 10 4 9 5 8)) .nil))
    (by decide +kernel)

private theorem derived401 : CNF.Clause.eval v [(2766,true),(1964,true),(2526,false)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (basis (.jj 7 14 9 13 10 12)) .nil))
    (by decide +kernel)

private theorem derived402 : CNF.Clause.eval v [(633,false),(2493,false)] = true :=
  infer_clause
    (.cons (derived152 v basis) (.cons (basis (.cu 2 7 9 11 13)) .nil))
    (by decide +kernel)

private theorem derived403 : CNF.Clause.eval v [(941,true),(2782,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (basis (.jk 3 15 4 10 13 14)) .nil))
    (by decide +kernel)

private theorem derived404 : CNF.Clause.eval v [(565,true),(857,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f4)) (.cons (basis (.ca 0 1 2 3 5 9)) .nil)))
    (by decide +kernel)

private theorem derived405 : CNF.Clause.eval v [(1212,false),(1660,true),(871,true)] = true :=
  infer_clause
    (.cons (derived74 v basis) (.cons (basis (.jj 3 12 4 11 6 7)) .nil))
    (by decide +kernel)

private theorem derived406 : CNF.Clause.eval v [(1113,false),(871,true)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.f1)) (.cons (basis (.jj 3 9 4 5 6 7)) .nil)))
    (by decide +kernel)

private theorem derived407 : CNF.Clause.eval v [(1178,false),(888,true),(1930,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 10 4 9 7 8)) .nil))
    (by decide +kernel)

private theorem derived408 : CNF.Clause.eval v [(890,true),(1964,true),(2765,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (basis (.jk 3 13 4 7 10 12)) .nil))
    (by decide +kernel)

private theorem derived409 : CNF.Clause.eval v [(888,true),(2219,true),(1930,true)] = true :=
  infer_clause
    (.cons (derived74 v basis) (.cons (basis (.jk 3 11 4 7 8 10)) .nil))
    (by decide +kernel)

private theorem derived410 : CNF.Clause.eval v [(1179,false),(1659,true),(871,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 11 4 9 6 7)) .nil))
    (by decide +kernel)

private theorem derived411 : CNF.Clause.eval v [(924,true),(3294,true),(2509,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.jk 3 14 4 9 12 13)) .nil))
    (by decide +kernel)

private theorem derived412 : CNF.Clause.eval v [(1434,true),(325,true),(1113,true)] = true :=
  infer_clause
    (.cons (derived72 v basis) (.cons (basis (.ca 0 1 4 5 9 10)) .nil))
    (by decide +kernel)

private theorem derived413 : CNF.Clause.eval v [(890,true),(1229,false),(1965,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (basis (.jj 3 13 4 12 7 10)) .nil))
    (by decide +kernel)

private theorem derived414 : CNF.Clause.eval v [(2220,true),(2765,true),(1930,true)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (basis (.jk 7 13 9 8 10 12)) .nil))
    (by decide +kernel)

private theorem derived415 : CNF.Clause.eval v [(294,true),(615,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f1)) (.cons (basis (.ca 0 1 2 6 7 9)) .nil)))
    (by decide +kernel)

private theorem derived416 : CNF.Clause.eval v [(2254,true),(888,true),(1932,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.jk 3 14 4 7 8 12)) .nil))
    (by decide +kernel)

private theorem derived417 : CNF.Clause.eval v [(1434,true),(857,true),(2476,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (basis (.jk 3 12 4 5 9 10)) .nil))
    (by decide +kernel)

private theorem derived418 : CNF.Clause.eval v [(1982,true),(1659,true),(871,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.jk 3 14 4 6 7 11)) .nil))
    (by decide +kernel)

private theorem derived419 : CNF.Clause.eval v [(2782,true),(1965,true),(890,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.jk 3 14 4 7 10 13)) .nil))
    (by decide +kernel)

private theorem derived420 : CNF.Clause.eval v [(2236,true),(3021,true),(907,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (basis (.jk 3 13 4 8 11 12)) .nil))
    (by decide +kernel)

private theorem derived421 : CNF.Clause.eval v [(1196,false),(888,true),(1932,true)] = true :=
  infer_clause
    (.cons (derived69 v basis) (.cons (basis (.jj 3 12 4 10 7 8)) .nil))
    (by decide +kernel)

private theorem derived422 : CNF.Clause.eval v [(2220,true),(2765,true),(3294,true)] = true :=
  infer_clause
    (.cons (derived157 v basis) (.cons (basis (.jk 8 14 9 10 12 13)) .nil))
    (by decide +kernel)

private theorem derived423 : CNF.Clause.eval v [(1113,false),(1434,false)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.cu 3 4 5 9 10)) .nil))
    (by decide +kernel)

private theorem derived424 : CNF.Clause.eval v [(939,true),(1180,false),(2748,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 12 4 9 10 11)) .nil))
    (by decide +kernel)

private theorem derived425 : CNF.Clause.eval v [(907,true),(1180,false),(2236,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 12 4 9 8 11)) .nil))
    (by decide +kernel)

private theorem derived426 : CNF.Clause.eval v [(2493,false),(1981,true)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (basis (.p30 7 9 11 13)) .nil))
    (by decide +kernel)

private theorem derived427 : CNF.Clause.eval v [(154,false),(70,true),(1658,true)] = true :=
  infer_clause
    (.cons (derived76 v basis) (.cons (basis (.jk 0 10 9 4 6 7)) .nil))
    (by decide +kernel)

private theorem derived428 : CNF.Clause.eval v [(1963,true),(2475,false)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (basis (.p20 7 9 10 11)) .nil))
    (by decide +kernel)

private theorem derived429 : CNF.Clause.eval v [(1434,true),(857,true),(2479,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (basis (.jk 3 15 4 5 9 10)) .nil))
    (by decide +kernel)

private theorem derived430 : CNF.Clause.eval v [(873,true),(905,false)] = true :=
  infer_clause
    (.cons (derived9 v basis) (.cons (basis (.p31 3 6 8 9)) .nil))
    (by decide +kernel)

private theorem derived431 : CNF.Clause.eval v [(1130,false),(570,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (derived78 v basis) (.cons (basis (.jj 1 10 4 6 2 3)) .nil)))
    (by decide +kernel)

private theorem derived432 : CNF.Clause.eval v [(2475,false),(2219,true)] = true :=
  infer_clause
    (.cons (derived122 v basis) (.cons (basis (.p20 8 9 10 11)) .nil))
    (by decide +kernel)

private theorem derived433 : CNF.Clause.eval v [(922,true),(2475,true),(2748,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (basis (.jk 3 12 4 9 10 11)) .nil))
    (by decide +kernel)

private theorem derived434 : CNF.Clause.eval v [(188,false),(70,true),(1660,true)] = true :=
  infer_clause
    (.cons (derived76 v basis) (.cons (basis (.jk 0 12 11 4 6 7)) .nil))
    (by decide +kernel)

private theorem derived435 : CNF.Clause.eval v [(70,true),(103,false)] = true :=
  infer_clause
    (.cons (derived76 v basis) (.cons (basis (.p21 0 4 6 7)) .nil))
    (by decide +kernel)

private theorem derived436 : CNF.Clause.eval v [(2526,false),(3567,false)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (basis (.cu 7 9 13 14 15)) .nil))
    (by decide +kernel)

private theorem derived437 : CNF.Clause.eval v [(2221,true),(1181,false),(906,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 13 4 9 8 10)) .nil))
    (by decide +kernel)

private theorem derived438 : CNF.Clause.eval v [(294,false),(310,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (basis (.p01 1 2 3 6)) .nil))
    (by decide +kernel)

private theorem derived439 : CNF.Clause.eval v [(1436,true),(1196,false),(857,true)] = true :=
  infer_clause
    (.cons (derived69 v basis) (.cons (basis (.jj 3 12 4 10 5 9)) .nil))
    (by decide +kernel)

private theorem derived440 : CNF.Clause.eval v [(2236,true),(3022,true),(2526,false)] = true :=
  infer_clause
    (.cons (derived117 v basis) (.cons (basis (.jj 8 14 9 13 11 12)) .nil))
    (by decide +kernel)

private theorem derived441 : CNF.Clause.eval v [(2219,true),(2749,true),(1930,true)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (basis (.jk 7 13 9 8 10 11)) .nil))
    (by decide +kernel)

private theorem derived442 : CNF.Clause.eval v [(1436,true),(857,true),(2509,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (basis (.jk 3 13 4 5 9 12)) .nil))
    (by decide +kernel)

private theorem derived443 : CNF.Clause.eval v [(1435,true),(325,true),(1113,true)] = true :=
  infer_clause
    (.cons (derived72 v basis) (.cons (basis (.ca 0 1 4 5 9 11)) .nil))
    (by decide +kernel)

private theorem derived444 : CNF.Clause.eval v [(2237,true),(888,true),(1931,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (basis (.jk 3 13 4 7 8 11)) .nil))
    (by decide +kernel)

private theorem derived445 : CNF.Clause.eval v [(1196,false),(1660,true),(871,true)] = true :=
  infer_clause
    (.cons (derived69 v basis) (.cons (basis (.jj 3 12 4 10 6 7)) .nil))
    (by decide +kernel)

private theorem derived446 : CNF.Clause.eval v [(1981,true),(1659,true),(70,true)] = true :=
  infer_clause
    (.cons (derived76 v basis) (.cons (basis (.ca 0 4 6 7 11 13)) .nil))
    (by decide +kernel)

private theorem derived447 : CNF.Clause.eval v [(857,false),(615,true),(565,false)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (basis (.jj 2 9 3 5 6 7)) .nil))
    (by decide +kernel)

private theorem derived448 : CNF.Clause.eval v [(2477,false),(2782,false)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (basis (.cu 7 9 10 13 14)) .nil))
    (by decide +kernel)

private theorem derived449 : CNF.Clause.eval v [(1403,true),(1179,false),(855,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 11 4 9 5 7)) .nil))
    (by decide +kernel)

private theorem derived450 : CNF.Clause.eval v [(615,true),(617,false)] = true :=
  infer_clause
    (.cons (basis (.f1)) (.cons (basis (.p11 2 6 7 9)) .nil))
    (by decide +kernel)

private theorem derived451 : CNF.Clause.eval v [(1965,true),(2782,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived279 v basis) (.cons (basis (.jk 7 15 9 10 13 14)) .nil))
    (by decide +kernel)

private theorem derived452 : CNF.Clause.eval v [(633,false),(2475,false)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (basis (.cu 2 7 9 10 11)) .nil))
    (by decide +kernel)

private theorem derived453 : CNF.Clause.eval v [(922,true),(1212,false),(2476,true)] = true :=
  infer_clause
    (.cons (derived74 v basis) (.cons (basis (.jj 3 12 4 11 9 10)) .nil))
    (by decide +kernel)

private theorem derived454 : CNF.Clause.eval v [(1434,true),(857,true),(2477,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (basis (.jk 3 13 4 5 9 10)) .nil))
    (by decide +kernel)

private theorem derived455 : CNF.Clause.eval v [(1436,true),(1212,false),(857,true)] = true :=
  infer_clause
    (.cons (derived74 v basis) (.cons (basis (.jj 3 12 4 11 5 9)) .nil))
    (by decide +kernel)

private theorem derived456 : CNF.Clause.eval v [(325,false),(1110,false),(566,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (basis (.jj 1 6 4 5 2 3)) .nil))
    (by decide +kernel)

private theorem derived457 : CNF.Clause.eval v [(74,false),(570,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f4)) (.cons (basis (.jk 0 10 4 1 2 3)) .nil)))
    (by decide +kernel)

private theorem derived458 : CNF.Clause.eval v [(1998,true),(1660,true),(871,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.jk 3 14 4 6 7 12)) .nil))
    (by decide +kernel)

private theorem derived459 : CNF.Clause.eval v [(2750,true),(1963,true),(2526,false)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (basis (.jj 7 14 9 13 10 11)) .nil))
    (by decide +kernel)

private theorem derived460 : CNF.Clause.eval v [(890,true),(1180,false),(1964,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 12 4 9 7 10)) .nil))
    (by decide +kernel)

private theorem derived461 : CNF.Clause.eval v [(922,true),(2767,true),(2476,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (basis (.jk 3 15 4 9 10 12)) .nil))
    (by decide +kernel)

private theorem derived462 : CNF.Clause.eval v [(172,false),(70,true),(1660,true)] = true :=
  infer_clause
    (.cons (derived76 v basis) (.cons (basis (.jk 0 12 10 4 6 7)) .nil))
    (by decide +kernel)

private theorem derived463 : CNF.Clause.eval v [(2495,false),(2270,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived153 v basis) (.cons (basis (.jj 8 15 9 11 13 14)) .nil))
    (by decide +kernel)

private theorem derived464 : CNF.Clause.eval v [(1434,true),(857,true),(2475,true)] = true :=
  infer_clause
    (.cons (derived74 v basis) (.cons (basis (.jk 3 11 4 5 9 10)) .nil))
    (by decide +kernel)

private theorem derived465 : CNF.Clause.eval v [(2475,false),(2749,false)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (basis (.cu 7 9 10 11 13)) .nil))
    (by decide +kernel)

private theorem derived466 : CNF.Clause.eval v [(2221,true),(2782,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived280 v basis) (.cons (basis (.jk 8 15 9 10 13 14)) .nil))
    (by decide +kernel)

private theorem derived467 : CNF.Clause.eval v [(2765,true),(2220,true),(2493,false)] = true :=
  infer_clause
    (.cons (derived153 v basis) (.cons (basis (.jj 8 13 9 11 10 12)) .nil))
    (by decide +kernel)

private theorem derived468 : CNF.Clause.eval v [(2236,true),(3022,true),(1931,true)] = true :=
  infer_clause
    (.cons (derived156 v basis) (.cons (basis (.jk 7 14 9 8 11 12)) .nil))
    (by decide +kernel)

private theorem derived469 : CNF.Clause.eval v [(69,false),(565,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f4)) (.cons (basis (.jk 0 5 4 1 2 3)) .nil)))
    (by decide +kernel)

private theorem derived470 : CNF.Clause.eval v [(1435,true),(857,true),(2493,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (basis (.jk 3 13 4 5 9 11)) .nil))
    (by decide +kernel)

private theorem derived471 : CNF.Clause.eval v [(2511,true),(1436,true),(857,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (basis (.jk 3 15 4 5 9 12)) .nil))
    (by decide +kernel)

private theorem derived472 : CNF.Clause.eval v [(2238,true),(2526,false),(1931,true)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (basis (.jj 7 14 9 13 8 11)) .nil))
    (by decide +kernel)

private theorem derived473 : CNF.Clause.eval v [(2509,false),(1997,true)] = true :=
  infer_clause
    (.cons (derived116 v basis) (.cons (basis (.p30 7 9 12 13)) .nil))
    (by decide +kernel)

private theorem derived474 : CNF.Clause.eval v [(70,true),(1948,true)] = true :=
  infer_clause
    (.cons (derived76 v basis) (.cons (derived15 v basis) .nil))
    (by decide +kernel)

private theorem derived475 : CNF.Clause.eval v [(2236,true),(2476,false),(1931,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (basis (.jj 7 12 9 10 8 11)) .nil))
    (by decide +kernel)

private theorem derived476 : CNF.Clause.eval v [(1195,false),(872,true),(1675,true)] = true :=
  infer_clause
    (.cons (derived69 v basis) (.cons (basis (.jj 3 11 4 10 6 8)) .nil))
    (by decide +kernel)

private theorem derived477 : CNF.Clause.eval v [(2236,true),(3021,true),(3294,true)] = true :=
  infer_clause
    (.cons (derived157 v basis) (.cons (basis (.jk 8 14 9 11 12 13)) .nil))
    (by decide +kernel)

private theorem derived478 : CNF.Clause.eval v [(2751,true),(922,true),(2475,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (basis (.jk 3 15 4 9 10 11)) .nil))
    (by decide +kernel)

private theorem derived479 : CNF.Clause.eval v [(1110,false),(1386,false)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.cu 3 4 5 6 10)) .nil))
    (by decide +kernel)

private theorem derived480 : CNF.Clause.eval v [(86,false),(566,true)] = true :=
  infer_clause
    (.cons (basis (.f3)) (.cons (basis (.f4)) (.cons (basis (.jk 0 6 5 1 2 3)) .nil)))
    (by decide +kernel)

private theorem derived481 : CNF.Clause.eval v [(1212,false),(888,true),(1932,true)] = true :=
  infer_clause
    (.cons (derived74 v basis) (.cons (basis (.jj 3 12 4 11 7 8)) .nil))
    (by decide +kernel)

private theorem derived482 : CNF.Clause.eval v [(2221,true),(888,true),(1930,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (basis (.jk 3 13 4 7 8 10)) .nil))
    (by decide +kernel)

private theorem derived483 : CNF.Clause.eval v [(956,true),(3021,true),(3294,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.jk 3 14 4 11 12 13)) .nil))
    (by decide +kernel)

private theorem derived484 : CNF.Clause.eval v [(2253,true),(888,true),(1932,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (basis (.jk 3 13 4 7 8 12)) .nil))
    (by decide +kernel)

private theorem derived485 : CNF.Clause.eval v [(1964,true),(2765,true),(3294,true)] = true :=
  infer_clause
    (.cons (derived156 v basis) (.cons (basis (.jk 7 14 9 10 12 13)) .nil))
    (by decide +kernel)

private theorem derived486 : CNF.Clause.eval v [(2766,true),(890,true),(1964,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.jk 3 14 4 7 10 12)) .nil))
    (by decide +kernel)

private theorem derived487 : CNF.Clause.eval v [(1113,false),(1435,false)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.cu 3 4 5 9 11)) .nil))
    (by decide +kernel)

private theorem derived488 : CNF.Clause.eval v [(568,true),(905,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (derived20 v basis) .nil))
    (by decide +kernel)

private theorem derived489 : CNF.Clause.eval v [(1181,false),(907,true),(2237,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 13 4 9 8 11)) .nil))
    (by decide +kernel)

private theorem derived490 : CNF.Clause.eval v [(2493,false),(3038,false)] = true :=
  infer_clause
    (.cons (derived152 v basis) (.cons (basis (.cu 7 9 11 13 14)) .nil))
    (by decide +kernel)

private theorem derived491 : CNF.Clause.eval v [(2253,true),(2493,false),(1932,true)] = true :=
  infer_clause
    (.cons (derived152 v basis) (.cons (basis (.jj 7 13 9 11 8 12)) .nil))
    (by decide +kernel)

private theorem derived492 : CNF.Clause.eval v [(1180,false),(1404,true),(855,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 12 4 9 5 7)) .nil))
    (by decide +kernel)

private theorem derived493 : CNF.Clause.eval v [(940,true),(2765,true),(3294,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.jk 3 14 4 10 12 13)) .nil))
    (by decide +kernel)

private theorem derived494 : CNF.Clause.eval v [(1180,false),(2220,true),(906,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 12 4 9 8 10)) .nil))
    (by decide +kernel)

private theorem derived495 : CNF.Clause.eval v [(1691,true),(2494,true),(70,true)] = true :=
  infer_clause
    (.cons (derived77 v basis) (.cons (basis (.ca 0 4 6 9 11 14)) .nil))
    (by decide +kernel)

private theorem derived496 : CNF.Clause.eval v [(2493,false),(2237,true)] = true :=
  infer_clause
    (.cons (derived117 v basis) (.cons (basis (.p30 8 9 11 13)) .nil))
    (by decide +kernel)

private theorem derived497 : CNF.Clause.eval v [(1964,true),(1658,true),(871,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (basis (.jk 3 12 4 6 7 10)) .nil))
    (by decide +kernel)

private theorem derived498 : CNF.Clause.eval v [(1180,false),(2509,false)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.cu 3 4 9 12 13)) .nil))
    (by decide +kernel)

private theorem derived499 : CNF.Clause.eval v [(1661,true),(1229,false),(871,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (basis (.jj 3 13 4 12 6 7)) .nil))
    (by decide +kernel)

private theorem derived500 : CNF.Clause.eval v [(155,false),(70,true),(1659,true)] = true :=
  infer_clause
    (.cons (derived76 v basis) (.cons (basis (.jk 0 11 9 4 6 7)) .nil))
    (by decide +kernel)

private theorem derived501 : CNF.Clause.eval v [(1111,false),(1400,false)] = true :=
  infer_clause
    (.cons (derived66 v basis) (.cons (basis (.cu 3 4 5 7 8)) .nil))
    (by decide +kernel)

private theorem derived502 : CNF.Clause.eval v [(872,true),(1675,true),(2236,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (basis (.jk 3 12 4 6 8 11)) .nil))
    (by decide +kernel)

private theorem derived503 : CNF.Clause.eval v [(2492,false),(3021,false)] = true :=
  infer_clause
    (.cons (derived152 v basis) (.cons (basis (.cu 7 9 11 12 13)) .nil))
    (by decide +kernel)

private theorem derived504 : CNF.Clause.eval v [(70,true),(73,false)] = true :=
  infer_clause
    (.cons (derived77 v basis) (.cons (basis (.p11 0 4 6 9)) .nil))
    (by decide +kernel)

private theorem derived505 : CNF.Clause.eval v [(565,true),(854,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (derived24 v basis) .nil))
    (by decide +kernel)

private theorem derived506 : CNF.Clause.eval v [(1966,true),(1658,true),(871,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.jk 3 14 4 6 7 10)) .nil))
    (by decide +kernel)

private theorem derived507 : CNF.Clause.eval v [(2749,true),(3038,true),(1963,true)] = true :=
  infer_clause
    (.cons (derived156 v basis) (.cons (basis (.jk 7 14 9 10 11 13)) .nil))
    (by decide +kernel)

private theorem derived508 : CNF.Clause.eval v [(925,true),(2526,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (basis (.jk 3 15 4 9 13 14)) .nil))
    (by decide +kernel)

private theorem derived509 : CNF.Clause.eval v [(1692,true),(2510,true),(70,true)] = true :=
  infer_clause
    (.cons (derived77 v basis) (.cons (basis (.ca 0 4 6 9 12 14)) .nil))
    (by decide +kernel)

private theorem derived510 : CNF.Clause.eval v [(3055,true),(2494,true),(923,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (basis (.jk 3 15 4 9 11 14)) .nil))
    (by decide +kernel)

private theorem derived511 : CNF.Clause.eval v [(922,true),(2475,true),(2749,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (basis (.jk 3 13 4 9 10 11)) .nil))
    (by decide +kernel)

private theorem derived512 : CNF.Clause.eval v [(871,true),(1948,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (derived28 v basis) .nil))
    (by decide +kernel)

private theorem derived513 : CNF.Clause.eval v [(1661,true),(2014,true),(871,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.jk 3 14 4 6 7 13)) .nil))
    (by decide +kernel)

private theorem derived514 : CNF.Clause.eval v [(2782,true),(1965,true),(2494,false)] = true :=
  infer_clause
    (.cons (derived152 v basis) (.cons (basis (.jj 7 14 9 11 10 13)) .nil))
    (by decide +kernel)

private theorem derived515 : CNF.Clause.eval v [(1179,false),(1707,true),(874,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 11 4 9 6 10)) .nil))
    (by decide +kernel)

private theorem derived516 : CNF.Clause.eval v [(2476,false),(2765,false)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (basis (.cu 7 9 10 12 13)) .nil))
    (by decide +kernel)

private theorem derived517 : CNF.Clause.eval v [(890,true),(1181,false),(1965,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 13 4 9 7 10)) .nil))
    (by decide +kernel)

private theorem derived518 : CNF.Clause.eval v [(872,true),(1674,true),(2219,true)] = true :=
  infer_clause
    (.cons (derived74 v basis) (.cons (basis (.jk 3 11 4 6 8 10)) .nil))
    (by decide +kernel)

private theorem derived519 : CNF.Clause.eval v [(923,true),(3023,true),(2492,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (basis (.jk 3 15 4 9 11 12)) .nil))
    (by decide +kernel)

private theorem derived520 : CNF.Clause.eval v [(3039,true),(923,true),(2493,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (basis (.jk 3 15 4 9 11 13)) .nil))
    (by decide +kernel)

private theorem derived521 : CNF.Clause.eval v [(1435,true),(857,true),(2492,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (basis (.jk 3 12 4 5 9 11)) .nil))
    (by decide +kernel)

private theorem derived522 : CNF.Clause.eval v [(854,true),(1383,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (derived37 v basis) .nil))
    (by decide +kernel)

private theorem derived523 : CNF.Clause.eval v [(1402,true),(1178,false),(855,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 10 4 9 5 7)) .nil))
    (by decide +kernel)

private theorem derived524 : CNF.Clause.eval v [(1691,true),(2492,true),(70,true)] = true :=
  infer_clause
    (.cons (derived77 v basis) (.cons (basis (.ca 0 4 6 9 11 12)) .nil))
    (by decide +kernel)

private theorem derived525 : CNF.Clause.eval v [(1691,true),(2494,true),(873,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.jk 3 14 4 6 9 11)) .nil))
    (by decide +kernel)

private theorem derived526 : CNF.Clause.eval v [(872,true),(1178,false),(1674,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 10 4 9 6 8)) .nil))
    (by decide +kernel)

private theorem derived527 : CNF.Clause.eval v [(1690,true),(2477,true),(873,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (basis (.jk 3 13 4 6 9 10)) .nil))
    (by decide +kernel)

private theorem derived528 : CNF.Clause.eval v [(566,true),(874,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (derived39 v basis) .nil))
    (by decide +kernel)

private theorem derived529 : CNF.Clause.eval v [(1196,false),(891,true),(1980,true)] = true :=
  infer_clause
    (.cons (derived69 v basis) (.cons (basis (.jj 3 12 4 10 7 11)) .nil))
    (by decide +kernel)

private theorem derived530 : CNF.Clause.eval v [(872,true),(2220,true),(1674,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (basis (.jk 3 12 4 6 8 10)) .nil))
    (by decide +kernel)

private theorem derived531 : CNF.Clause.eval v [(2492,false),(3022,false)] = true :=
  infer_clause
    (.cons (derived152 v basis) (.cons (basis (.cu 7 9 11 12 14)) .nil))
    (by decide +kernel)

private theorem derived532 : CNF.Clause.eval v [(1178,false),(2475,false)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.cu 3 4 9 10 11)) .nil))
    (by decide +kernel)

private theorem derived533 : CNF.Clause.eval v [(1401,false),(1434,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (basis (.p20 5 7 9 10)) .nil))
    (by decide +kernel)

private theorem derived534 : CNF.Clause.eval v [(1179,false),(872,true),(1675,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 11 4 9 6 8)) .nil))
    (by decide +kernel)

private theorem derived535 : CNF.Clause.eval v [(2478,false),(2270,true),(1933,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (basis (.jj 7 14 9 10 8 13)) .nil))
    (by decide +kernel)

private theorem derived536 : CNF.Clause.eval v [(3294,true),(2253,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived280 v basis) (.cons (basis (.jk 8 15 9 12 13 14)) .nil))
    (by decide +kernel)

private theorem derived537 : CNF.Clause.eval v [(70,false),(566,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (derived44 v basis) .nil))
    (by decide +kernel)

private theorem derived538 : CNF.Clause.eval v [(2509,false),(2253,true)] = true :=
  infer_clause
    (.cons (derived117 v basis) (.cons (basis (.p30 8 9 12 13)) .nil))
    (by decide +kernel)

private theorem derived539 : CNF.Clause.eval v [(888,true),(1213,false),(1933,true)] = true :=
  infer_clause
    (.cons (derived74 v basis) (.cons (basis (.jj 3 13 4 11 7 8)) .nil))
    (by decide +kernel)

private theorem derived540 : CNF.Clause.eval v [(2253,true),(3294,true),(1932,true)] = true :=
  infer_clause
    (.cons (derived156 v basis) (.cons (basis (.jk 7 14 9 8 12 13)) .nil))
    (by decide +kernel)

private theorem derived541 : CNF.Clause.eval v [(1178,false),(2476,false)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.cu 3 4 9 10 12)) .nil))
    (by decide +kernel)

private theorem derived542 : CNF.Clause.eval v [(957,true),(3038,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (basis (.jk 3 15 4 11 13 14)) .nil))
    (by decide +kernel)

private theorem derived543 : CNF.Clause.eval v [(1980,true),(2492,false)] = true :=
  infer_clause
    (.cons (derived152 v basis) (.cons (basis (.p20 7 9 11 12)) .nil))
    (by decide +kernel)

private theorem derived544 : CNF.Clause.eval v [(1997,true),(2494,false),(3294,true)] = true :=
  infer_clause
    (.cons (derived152 v basis) (.cons (basis (.jj 7 14 9 11 12 13)) .nil))
    (by decide +kernel)

private theorem derived545 : CNF.Clause.eval v [(1690,true),(70,true),(2477,true)] = true :=
  infer_clause
    (.cons (derived77 v basis) (.cons (basis (.ca 0 4 6 9 10 13)) .nil))
    (by decide +kernel)

private theorem derived546 : CNF.Clause.eval v [(1658,true),(1178,false),(871,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 10 4 9 6 7)) .nil))
    (by decide +kernel)

private theorem derived547 : CNF.Clause.eval v [(1690,true),(2475,true),(873,true)] = true :=
  infer_clause
    (.cons (derived74 v basis) (.cons (basis (.jk 3 11 4 6 9 10)) .nil))
    (by decide +kernel)

private theorem derived548 : CNF.Clause.eval v [(2494,true),(1435,true),(857,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.jk 3 14 4 5 9 11)) .nil))
    (by decide +kernel)

private theorem derived549 : CNF.Clause.eval v [(923,true),(2492,true),(3022,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.jk 3 14 4 9 11 12)) .nil))
    (by decide +kernel)

private theorem derived550 : CNF.Clause.eval v [(1690,true),(70,true),(2476,true)] = true :=
  infer_clause
    (.cons (derived77 v basis) (.cons (basis (.ca 0 4 6 9 10 12)) .nil))
    (by decide +kernel)

private theorem derived551 : CNF.Clause.eval v [(1691,true),(2492,true),(873,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (basis (.jk 3 12 4 6 9 11)) .nil))
    (by decide +kernel)

private theorem derived552 : CNF.Clause.eval v [(2510,true),(3311,true),(924,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (basis (.jk 3 15 4 9 12 14)) .nil))
    (by decide +kernel)

private theorem derived553 : CNF.Clause.eval v [(1436,true),(2510,true),(857,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.jk 3 14 4 5 9 12)) .nil))
    (by decide +kernel)

private theorem derived554 : CNF.Clause.eval v [(75,false),(571,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (derived51 v basis) .nil))
    (by decide +kernel)

private theorem derived555 : CNF.Clause.eval v [(1658,true),(1963,true),(871,true)] = true :=
  infer_clause
    (.cons (derived74 v basis) (.cons (basis (.jk 3 11 4 6 7 10)) .nil))
    (by decide +kernel)

private theorem derived556 : CNF.Clause.eval v [(2478,false),(1981,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived121 v basis) (.cons (basis (.jj 7 14 9 10 11 13)) .nil))
    (by decide +kernel)

private theorem derived557 : CNF.Clause.eval v [(1981,true),(1659,true),(871,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (basis (.jk 3 13 4 6 7 11)) .nil))
    (by decide +kernel)

private theorem derived558 : CNF.Clause.eval v [(890,true),(1963,true),(2748,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (basis (.jk 3 12 4 7 10 11)) .nil))
    (by decide +kernel)

private theorem derived559 : CNF.Clause.eval v [(1179,false),(888,true),(1931,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 11 4 9 7 8)) .nil))
    (by decide +kernel)

private theorem derived560 : CNF.Clause.eval v [(2221,true),(2493,false),(1930,true)] = true :=
  infer_clause
    (.cons (derived152 v basis) (.cons (basis (.jj 7 13 9 11 8 10)) .nil))
    (by decide +kernel)

private theorem derived561 : CNF.Clause.eval v [(1437,true),(325,true),(1113,true)] = true :=
  infer_clause
    (.cons (derived72 v basis) (.cons (basis (.ca 0 1 4 5 9 13)) .nil))
    (by decide +kernel)

private theorem derived562 : CNF.Clause.eval v [(890,true),(1963,true),(2750,true)] = true :=
  infer_clause
    (.cons (derived67 v basis) (.cons (basis (.jk 3 14 4 7 10 11)) .nil))
    (by decide +kernel)

private theorem derived563 : CNF.Clause.eval v [(891,true),(1180,false),(1980,true)] = true :=
  infer_clause
    (.cons (derived75 v basis) (.cons (basis (.jj 3 12 4 9 7 11)) .nil))
    (by decide +kernel)

private theorem derived564 : CNF.Clause.eval v [(1438,true),(2543,true),(857,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (basis (.jk 3 15 4 5 9 14)) .nil))
    (by decide +kernel)

private theorem derived565 : CNF.Clause.eval v [(2270,true),(1933,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived279 v basis) (.cons (basis (.jk 7 15 9 8 13 14)) .nil))
    (by decide +kernel)

private theorem derived566 : CNF.Clause.eval v [(2237,true),(3038,true),(1931,true)] = true :=
  infer_clause
    (.cons (derived156 v basis) (.cons (basis (.jk 7 14 9 8 11 13)) .nil))
    (by decide +kernel)

private theorem derived567 : CNF.Clause.eval v [(2766,true),(2220,true),(2526,false)] = true :=
  infer_clause
    (.cons (derived117 v basis) (.cons (basis (.jj 8 14 9 13 10 12)) .nil))
    (by decide +kernel)

private theorem derived568 : CNF.Clause.eval v [(924,true),(3295,true),(2509,true)] = true :=
  infer_clause
    (.cons (derived68 v basis) (.cons (basis (.jk 3 15 4 9 12 13)) .nil))
    (by decide +kernel)

private theorem derived569 : CNF.Clause.eval v [(1691,true),(2493,true),(873,true)] = true :=
  infer_clause
    (.cons (derived70 v basis) (.cons (basis (.jk 3 13 4 6 9 11)) .nil))
    (by decide +kernel)

private theorem derived570 : CNF.Clause.eval v [(2220,true),(2492,false),(1930,true)] = true :=
  infer_clause
    (.cons (derived152 v basis) (.cons (basis (.jj 7 12 9 11 8 10)) .nil))
    (by decide +kernel)

private theorem derived571 : CNF.Clause.eval v [(1436,true),(325,true),(1113,true)] = true :=
  infer_clause
    (.cons (derived72 v basis) (.cons (basis (.ca 0 1 4 5 9 12)) .nil))
    (by decide +kernel)

private theorem derived572 : CNF.Clause.eval v [(89,false),(70,true)] = true :=
  infer_clause
    (.cons (derived76 v basis) (.cons (derived62 v basis) .nil))
    (by decide +kernel)

private theorem derived573 : CNF.Clause.eval v [(1128,false),(568,true)] = true :=
  infer_clause
    (.cons (basis (.f4)) (.cons (derived78 v basis) (.cons (basis (.jj 1 8 4 6 2 3)) .nil)))
    (by decide +kernel)

private theorem derived574 : CNF.Clause.eval v [(1197,false),(888,true),(1933,true)] = true :=
  infer_clause
    (.cons (derived69 v basis) (.cons (basis (.jj 3 13 4 10 7 8)) .nil))
    (by decide +kernel)

private theorem derived575 : CNF.Clause.eval v [(1980,true),(1659,true),(871,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (basis (.jk 3 12 4 6 7 11)) .nil))
    (by decide +kernel)

private theorem derived576 : CNF.Clause.eval v [(2236,true),(888,true),(1931,true)] = true :=
  infer_clause
    (.cons (derived85 v basis) (.cons (basis (.jk 3 12 4 7 8 11)) .nil))
    (by decide +kernel)

private theorem derived577 : CNF.Clause.eval v [(2253,true),(2478,false),(3294,true)] = true :=
  infer_clause
    (.cons (derived122 v basis) (.cons (basis (.jj 8 14 9 10 12 13)) .nil))
    (by decide +kernel)

private theorem derived578 : CNF.Clause.eval v [(1980,true),(3021,true),(3294,true)] = true :=
  infer_clause
    (.cons (derived156 v basis) (.cons (basis (.jk 7 14 9 11 12 13)) .nil))
    (by decide +kernel)

private theorem derived579 : CNF.Clause.eval v [(2543,false),(3295,true),(2253,true)] = true :=
  infer_clause
    (.cons (derived157 v basis) (.cons (basis (.jj 8 15 9 14 12 13)) .nil))
    (by decide +kernel)

private theorem derived580 : CNF.Clause.eval v [(2270,true),(2526,false)] = true :=
  infer_clause
    (.cons (derived117 v basis) (.cons (basis (.p20 8 9 13 14)) .nil))
    (by decide +kernel)

private theorem derived581 : CNF.Clause.eval v [(2237,true),(3038,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived280 v basis) (.cons (basis (.jk 8 15 9 11 13 14)) .nil))
    (by decide +kernel)

private theorem derived582 : CNF.Clause.eval v [(3022,true),(2748,true),(1963,true)] = true :=
  infer_clause
    (.cons (derived156 v basis) (.cons (basis (.jk 7 14 9 10 11 12)) .nil))
    (by decide +kernel)

private theorem derived583 : CNF.Clause.eval v [(1434,true),(615,true),(2479,true),(1113,true)] = true :=
  infer_clause
    (.cons (basis (.ca 0 4 5 9 10 15)) (.cons (derived429 v basis) (.cons (derived469 v basis) (.cons (derived447 v basis) .nil))))
    (by decide +kernel)

private theorem derived584 : CNF.Clause.eval v [(2475,false),(1434,false),(1931,true),(1180,false),(1384,true)] = true :=
  infer_clause
    (.cons (derived376 v basis) (.cons (derived532 v basis) (.cons (basis (.jj 5 11 9 10 6 8)) (.cons (derived224 v basis) (.cons (basis (.p11 4 9 10 12)) (.cons (basis (.cu 6 8 11 12 13)) (.cons (derived475 v basis) .nil)))))))
    (by decide +kernel)

private theorem derived585 : CNF.Clause.eval v [(2476,false),(569,false),(2475,true),(3294,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived516 v basis) (.cons (basis (.cu 2 3 9 10 12)) (.cons (basis (.jk 10 15 11 12 13 14)) (.cons (derived478 v basis) .nil))))
    (by decide +kernel)

private theorem derived586 : CNF.Clause.eval v [(2476,true),(2219,false),(2509,true),(3294,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (basis (.ca 4 9 12 13 14 15)) (.cons (derived22 v basis) (.cons (derived430 v basis) (.cons (derived488 v basis) (.cons (basis (.cu 2 3 8 10 11)) (.cons (derived494 v basis) (.cons (derived406 v basis) (.cons (basis (.jk 9 15 11 12 13 14)) (.cons (derived383 v basis) (.cons (derived100 v basis) (.cons (basis (.cu 2 6 7 12 13)) (.cons (derived329 v basis) (.cons (basis (.ca 4 5 9 12 13 14)) (.cons (derived366 v basis) (.cons (derived295 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived94 v basis) (.cons (basis (.ca 9 10 12 13 14 15)) (.cons (basis (.p11 4 9 10 12)) (.cons (basis (.cu 6 8 10 12 13)) (.cons (derived546 v basis) (.cons (derived526 v basis) (.cons (basis (.cu 6 7 10 12 13)) (.cons (basis (.cu 2 3 6 8 12)) (.cons (basis (.cu 2 3 6 8 13)) (.cons (derived460 v basis) (.cons (basis (.jj 5 12 9 11 6 8)) (.cons (derived333 v basis) (.cons (basis (.jj 5 13 7 12 6 8)) (.cons (basis (.cu 2 3 7 10 11)) (.cons (basis (.ca 9 11 12 13 14 15)) (.cons (derived404 v basis) (.cons (derived492 v basis) (.cons (basis (.cu 8 10 11 12 13)) (.cons (basis (.cu 2 3 5 7 10)) (.cons (basis (.jk 5 12 9 7 10 11)) .nil)))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived587 : CNF.Clause.eval v [(2476,false),(2475,true),(3294,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived516 v basis) (.cons (derived541 v basis) (.cons (derived585 v basis) (.cons (basis (.jk 10 15 11 12 13 14)) (.cons (derived88 v basis) (.cons (basis (.ca 0 4 9 10 11 15)) .nil))))))
    (by decide +kernel)

private theorem derived588 : CNF.Clause.eval v [(565,false),(1709,true),(1400,false),(1180,false),(1997,false),(854,false)] = true :=
  infer_clause
    (.cons (basis (.cu 2 3 5 6 10)) (.cons (basis (.cu 2 3 5 7 8)) (.cons (basis (.jj 5 13 7 12 6 10)) (.cons (derived492 v basis) .nil))))
    (by decide +kernel)

private theorem derived589 : CNF.Clause.eval v [(2509,true),(3294,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived536 v basis) (.cons (derived86 v basis) (.cons (derived383 v basis) (.cons (derived366 v basis) (.cons (derived295 v basis) (.cons (derived522 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived94 v basis) (.cons (derived406 v basis) (.cons (derived512 v basis) (.cons (basis (.jk 9 15 10 12 13 14)) (.cons (basis (.jk 9 15 11 12 13 14)) (.cons (basis (.ca 4 9 12 13 14 15)) (.cons (derived100 v basis) (.cons (derived386 v basis) (.cons (basis (.cu 2 6 7 12 13)) (.cons (derived119 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (derived329 v basis) (.cons (derived583 v basis) (.cons (derived584 v basis) (.cons (derived587 v basis) (.cons (basis (.ca 9 10 12 13 14 15)) (.cons (basis (.p11 4 9 10 12)) (.cons (derived586 v basis) (.cons (derived546 v basis) (.cons (basis (.jk 5 11 9 7 8 10)) (.cons (basis (.jk 7 12 9 8 10 11)) (.cons (basis (.jk 5 11 9 6 8 10)) (.cons (basis (.cu 6 7 10 12 13)) (.cons (basis (.cu 6 8 10 12 13)) (.cons (derived570 v basis) (.cons (basis (.ca 9 11 12 13 14 15)) (.cons (basis (.p11 4 9 11 12)) (.cons (basis (.cu 6 10 11 12 13)) (.cons (derived515 v basis) (.cons (basis (.cu 2 3 6 10 13)) (.cons (derived588 v basis) (.cons (derived385 v basis) (.cons (derived404 v basis) (.cons (derived469 v basis) (.cons (basis (.cu 3 5 7 12 13)) (.cons (derived331 v basis) .nil))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived590 : CNF.Clause.eval v [(69,true),(1436,true),(2476,true),(3294,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived589 v basis) (.cons (derived498 v basis) (.cons (derived366 v basis) (.cons (derived295 v basis) (.cons (derived406 v basis) (.cons (basis (.p11 0 4 5 9)) (.cons (basis (.ca 0 4 5 9 10 12)) (.cons (basis (.ca 0 4 5 9 12 14)) (.cons (basis (.jk 0 12 11 4 5 9)) (.cons (basis (.ca 0 4 5 9 12 15)) (.cons (basis (.p11 0 4 9 12)) (.cons (basis (.ca 0 11 12 13 14 15)) (.cons (basis (.ca 0 4 12 13 14 15)) (.cons (derived503 v basis) (.cons (derived339 v basis) (.cons (basis (.ca 0 4 5 9 11 12)) .nil))))))))))))))))
    (by decide +kernel)

private theorem derived591 : CNF.Clause.eval v [(857,false),(2219,true),(3294,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived432 v basis) (.cons (derived587 v basis) (.cons (derived589 v basis) (.cons (derived366 v basis) (.cons (derived295 v basis) (.cons (derived512 v basis) (.cons (basis (.cu 3 5 9 12 13)) (.cons (derived590 v basis) (.cons (derived469 v basis) (.cons (derived447 v basis) (.cons (derived3 v basis) (.cons (derived10 v basis) (.cons (derived19 v basis) (.cons (basis (.p31 7 8 10 11)) (.cons (basis (.jj 7 13 9 12 8 10)) (.cons (derived95 v basis) (.cons (derived555 v basis) (.cons (basis (.ca 4 5 6 8 10 11)) (.cons (basis (.cu 2 6 7 10 13)) (.cons (basis (.cu 6 8 10 13 14)) (.cons (derived451 v basis) .nil)))))))))))))))))))))
    (by decide +kernel)

private theorem derived592 : CNF.Clause.eval v [(1930,true),(1435,false),(2492,true),(2219,true),(2509,false),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived366 v basis) (.cons (derived295 v basis) (.cons (basis (.jk 5 11 9 6 8 10)) (.cons (derived512 v basis) (.cons (basis (.cu 2 7 9 12 13)) (.cons (derived22 v basis) (.cons (derived430 v basis) (.cons (derived488 v basis) (.cons (basis (.jj 7 13 9 12 8 10)) (.cons (basis (.p11 7 8 10 11)) (.cons (basis (.jk 7 12 9 8 10 11)) (.cons (basis (.cu 2 3 8 10 13)) (.cons (basis (.cu 6 8 10 13 14)) (.cons (basis (.p31 7 8 10 11)) (.cons (derived338 v basis) (.cons (derived451 v basis) (.cons (basis (.jj 10 15 11 12 13 14)) (.cons (derived88 v basis) (.cons (derived58 v basis) (.cons (derived519 v basis) (.cons (basis (.jj 2 11 3 9 7 10)) (.cons (basis (.cu 1 2 7 10 13)) .nil))))))))))))))))))))))
    (by decide +kernel)

private theorem derived593 : CNF.Clause.eval v [(1436,true),(2219,true),(3294,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived591 v basis) (.cons (derived512 v basis) (.cons (derived589 v basis) (.cons (basis (.cu 2 7 9 12 13)) (.cons (derived498 v basis) (.cons (derived102 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived378 v basis) (.cons (derived455 v basis) (.cons (derived471 v basis) (.cons (basis (.ca 4 11 12 13 14 15)) (.cons (basis (.jj 8 15 9 12 13 14)) (.cons (derived503 v basis) (.cons (derived14 v basis) (.cons (derived521 v basis) (.cons (derived592 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (derived97 v basis) (.cons (basis (.ca 0 4 12 13 14 15)) (.cons (derived388 v basis) (.cons (basis (.p11 0 4 9 12)) (.cons (basis (.jj 2 13 3 12 7 8)) (.cons (derived58 v basis) (.cons (basis (.cu 1 2 7 8 10)) .nil)))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived594 : CNF.Clause.eval v [(1931,true),(2270,true),(632,true),(569,false),(2492,true),(888,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived576 v basis) (.cons (basis (.jj 2 11 3 9 7 8)) (.cons (basis (.jj 8 15 11 12 13 14)) (.cons (derived519 v basis) .nil))))
    (by decide +kernel)

private theorem derived595 : CNF.Clause.eval v [(2270,true),(632,true),(569,false),(2492,true),(618,true),(888,true),(2749,false),(3567,true)] = true :=
  infer_clause
    (.cons (derived580 v basis) (.cons (derived508 v basis) (.cons (derived594 v basis) (.cons (derived45 v basis) (.cons (derived496 v basis) (.cons (derived581 v basis) (.cons (basis (.p11 3 9 11 13)) (.cons (basis (.cu 6 10 11 13 14)) (.cons (basis (.jj 2 11 3 9 6 10)) .nil)))))))))
    (by decide +kernel)

private theorem derived596 : CNF.Clause.eval v [(73,false),(618,true),(888,true),(1930,false),(2749,false),(633,true),(3294,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived536 v basis) (.cons (derived86 v basis) (.cons (derived481 v basis) (.cons (basis (.ca 4 11 12 13 14 15)) (.cons (derived503 v basis) (.cons (derived102 v basis) (.cons (derived88 v basis) (.cons (derived58 v basis) (.cons (basis (.cu 1 2 7 8 10)) (.cons (derived595 v basis) (.cons (derived14 v basis) (.cons (derived97 v basis) (.cons (basis (.jj 2 13 3 12 7 8)) (.cons (basis (.ca 0 4 12 13 14 15)) (.cons (derived388 v basis) .nil)))))))))))))))
    (by decide +kernel)

private theorem derived597 : CNF.Clause.eval v [(2237,true),(1181,false),(618,true),(2749,false),(568,false),(3567,true)] = true :=
  infer_clause
    (.cons (derived581 v basis) (.cons (derived489 v basis) (.cons (basis (.cu 6 10 11 13 14)) (.cons (basis (.jj 2 11 3 8 6 10)) .nil))))
    (by decide +kernel)

private theorem derived598 : CNF.Clause.eval v [(1930,false),(2219,true),(3294,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived366 v basis) (.cons (derived522 v basis) (.cons (derived591 v basis) (.cons (derived404 v basis) (.cons (basis (.cu 2 3 5 6 10)) (.cons (derived589 v basis) (.cons (derived593 v basis) (.cons (basis (.jj 5 13 9 12 6 10)) (.cons (derived512 v basis) (.cons (derived378 v basis) (.cons (basis (.jj 8 13 9 12 10 11)) (.cons (basis (.cu 2 7 9 12 13)) (.cons (derived498 v basis) (.cons (derived536 v basis) (.cons (derived86 v basis) (.cons (derived22 v basis) (.cons (derived430 v basis) (.cons (derived488 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived10 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (derived415 v basis) (.cons (derived481 v basis) (.cons (basis (.cu 1 2 6 10 13)) (.cons (basis (.ca 4 11 12 13 14 15)) (.cons (derived503 v basis) (.cons (derived596 v basis) (.cons (basis (.p11 0 4 9 12)) (.cons (basis (.ca 0 4 12 13 14 15)) (.cons (derived97 v basis) (.cons (derived14 v basis) (.cons (derived580 v basis) (.cons (basis (.ca 0 4 9 13 14 15)) (.cons (derived597 v basis) (.cons (derived45 v basis) (.cons (derived559 v basis) (.cons (derived576 v basis) (.cons (basis (.ca 0 4 9 11 12 15)) (.cons (basis (.jj 8 15 11 12 13 14)) .nil))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived599 : CNF.Clause.eval v [(2219,true),(3294,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived589 v basis) (.cons (derived366 v basis) (.cons (derived295 v basis) (.cons (derived94 v basis) (.cons (derived432 v basis) (.cons (derived587 v basis) (.cons (basis (.p21 9 10 12 13)) (.cons (derived591 v basis) (.cons (derived593 v basis) (.cons (basis (.jj 5 13 9 12 6 8)) (.cons (basis (.cu 2 3 6 8 13)) (.cons (derived518 v basis) (.cons (basis (.cu 6 8 10 12 13)) (.cons (derived598 v basis) (.cons (derived570 v basis) (.cons (derived521 v basis) (.cons (derived592 v basis) .nil)))))))))))))))))
    (by decide +kernel)

private theorem derived600 : CNF.Clause.eval v [(2476,true),(2749,true),(1675,false),(1674,false),(1930,true),(2509,false),(1948,false),(3567,true)] = true :=
  infer_clause
    (.cons (basis (.p21 9 10 12 13)) (.cons (basis (.cu 6 8 10 12 13)) (.cons (derived399 v basis) (.cons (derived119 v basis) (.cons (basis (.jj 7 13 9 12 8 11)) (.cons (basis (.cu 6 8 11 13 14)) (.cons (basis (.ca 9 10 11 13 14 15)) (.cons (basis (.jk 10 15 12 11 13 14)) (.cons (derived532 v basis) (.cons (derived461 v basis) (.cons (basis (.ca 0 4 9 10 12 15)) (.cons (basis (.cu 2 3 9 10 11)) (.cons (derived88 v basis) .nil)))))))))))))
    (by decide +kernel)

private theorem derived601 : CNF.Clause.eval v [(1674,false),(3021,false),(2219,false),(2509,false),(3294,true),(1948,false),(3567,true)] = true :=
  infer_clause
    (.cons (derived0 v basis) (.cons (derived536 v basis) (.cons (derived86 v basis) (.cons (basis (.p10 6 8 10 11)) (.cons (basis (.cu 6 8 10 11 13)) (.cons (basis (.cu 6 8 11 12 13)) (.cons (derived600 v basis) (.cons (derived516 v basis) (.cons (derived475 v basis) (.cons (basis (.ca 4 10 12 13 14 15)) (.cons (derived119 v basis) (.cons (derived421 v basis) .nil))))))))))))
    (by decide +kernel)

private theorem derived602 : CNF.Clause.eval v [(2476,false),(872,true),(2748,true),(3021,false),(3294,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived536 v basis) (.cons (derived86 v basis) (.cons (derived516 v basis) (.cons (basis (.ca 4 10 12 13 14 15)) (.cons (derived421 v basis) (.cons (basis (.p11 4 10 11 12)) (.cons (derived119 v basis) (.cons (derived476 v basis) (.cons (derived475 v basis) (.cons (basis (.cu 6 8 11 12 13)) .nil))))))))))
    (by decide +kernel)

private theorem derived603 : CNF.Clause.eval v [(2749,true),(3038,true),(2476,true),(1178,true),(3567,true)] = true :=
  infer_clause
    (.cons (basis (.ca 9 10 11 13 14 15)) (.cons (basis (.jk 10 15 12 11 13 14)) (.cons (derived461 v basis) (.cons (basis (.ca 0 4 9 10 12 15)) (.cons (basis (.cu 2 3 9 10 11)) (.cons (derived88 v basis) .nil))))))
    (by decide +kernel)

private theorem derived604 : CNF.Clause.eval v [(2475,true),(616,true),(1178,true),(1674,true),(2748,true)] = true :=
  infer_clause
    (.cons (derived433 v basis) (.cons (basis (.ca 0 4 9 10 11 12)) (.cons (basis (.jj 2 10 3 9 6 8)) (.cons (derived88 v basis) .nil))))
    (by decide +kernel)

private theorem derived605 : CNF.Clause.eval v [(2475,false),(2237,false),(1434,false),(2476,true),(1178,true),(1384,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived465 v basis) (.cons (basis (.jj 5 11 9 10 6 8)) (.cons (derived603 v basis) (.cons (basis (.cu 6 8 11 13 14)) .nil))))
    (by decide +kernel)

private theorem derived606 : CNF.Clause.eval v [(2475,true),(1178,true),(1677,false),(1674,true),(2748,true),(1930,true),(633,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived433 v basis) (.cons (basis (.ca 0 4 9 10 11 12)) (.cons (derived604 v basis) (.cons (derived88 v basis) (.cons (derived58 v basis) (.cons (basis (.cu 2 6 8 13 14)) (.cons (basis (.jj 2 10 3 9 7 8)) (.cons (derived565 v basis) (.cons (basis (.cu 1 2 7 8 13)) .nil)))))))))
    (by decide +kernel)

private theorem derived607 : CNF.Clause.eval v [(73,false),(1931,false),(2475,false),(2476,true),(2220,false),(633,true),(3294,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived119 v basis) (.cons (derived102 v basis) (.cons (derived88 v basis) (.cons (derived58 v basis) (.cons (basis (.cu 2 3 9 10 11)) (.cons (basis (.cu 1 2 7 8 11)) (.cons (derived461 v basis) (.cons (basis (.jj 8 15 10 12 13 14)) (.cons (derived14 v basis) (.cons (derived97 v basis) (.cons (basis (.jj 2 13 3 12 7 8)) (.cons (basis (.ca 0 4 12 13 14 15)) (.cons (derived388 v basis) .nil)))))))))))))
    (by decide +kernel)

private theorem derived608 : CNF.Clause.eval v [(1436,false),(857,true),(3021,false),(3294,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived512 v basis) (.cons (derived589 v basis) (.cons (derived599 v basis) (.cons (derived601 v basis) (.cons (basis (.cu 8 10 11 12 13)) (.cons (derived0 v basis) (.cons (basis (.cu 2 7 9 12 13)) (.cons (derived498 v basis) (.cons (derived366 v basis) (.cons (derived295 v basis) (.cons (derived94 v basis) (.cons (basis (.jj 5 13 9 12 6 8)) (.cons (basis (.cu 2 3 6 8 13)) (.cons (basis (.jk 5 12 9 6 8 10)) (.cons (derived526 v basis) (.cons (derived602 v basis) (.cons (derived417 v basis) (.cons (derived606 v basis) (.cons (derived605 v basis) (.cons (basis (.jj 7 13 9 12 8 11)) (.cons (derived119 v basis) (.cons (derived607 v basis) (.cons (basis (.p11 0 4 9 12)) (.cons (basis (.ca 0 4 9 10 12 15)) (.cons (basis (.ca 0 4 12 13 14 15)) (.cons (basis (.jj 8 15 10 12 13 14)) (.cons (derived97 v basis) (.cons (derived14 v basis) .nil))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived609 : CNF.Clause.eval v [(2475,false),(2220,false),(1178,true),(1434,false),(1933,true),(2476,true),(3294,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived512 v basis) (.cons (derived589 v basis) (.cons (basis (.cu 2 7 9 12 13)) (.cons (derived498 v basis) (.cons (derived366 v basis) (.cons (derived295 v basis) (.cons (derived605 v basis) (.cons (basis (.jj 7 13 9 12 8 11)) (.cons (derived119 v basis) (.cons (derived607 v basis) (.cons (derived97 v basis) (.cons (basis (.p11 0 4 9 12)) (.cons (basis (.ca 0 4 12 13 14 15)) .nil)))))))))))))
    (by decide +kernel)

private theorem derived610 : CNF.Clause.eval v [(872,true),(1435,false),(857,true),(3021,false),(3294,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived608 v basis) (.cons (derived439 v basis) (.cons (basis (.ca 4 10 12 13 14 15)) (.cons (derived516 v basis) (.cons (derived417 v basis) (.cons (derived512 v basis) (.cons (derived378 v basis) (.cons (derived471 v basis) (.cons (basis (.jj 8 15 9 12 13 14)) (.cons (derived14 v basis) (.cons (derived589 v basis) (.cons (derived599 v basis) (.cons (derived601 v basis) (.cons (basis (.cu 8 10 11 12 13)) (.cons (derived0 v basis) (.cons (basis (.cu 2 7 9 12 13)) (.cons (derived102 v basis) (.cons (derived366 v basis) (.cons (derived295 v basis) (.cons (derived522 v basis) (.cons (derived526 v basis) (.cons (derived530 v basis) (.cons (derived609 v basis) (.cons (derived433 v basis) (.cons (basis (.p11 4 9 10 11)) (.cons (basis (.ca 0 4 9 10 11 12)) (.cons (derived606 v basis) (.cons (derived88 v basis) (.cons (derived58 v basis) (.cons (basis (.jj 5 13 9 10 6 8)) (.cons (basis (.jj 5 13 9 11 6 8)) (.cons (basis (.ca 4 9 10 13 14 15)) (.cons (basis (.ca 4 9 11 13 14 15)) (.cons (basis (.cu 8 10 11 13 14)) (.cons (basis (.jj 7 13 9 12 10 11)) (.cons (basis (.jk 4 13 12 9 10 11)) (.cons (basis (.cu 1 2 7 10 11)) (.cons (basis (.ca 0 4 12 13 14 15)) (.cons (derived388 v basis) (.cons (basis (.jk 0 12 4 3 5 9)) (.cons (basis (.jj 2 13 3 12 7 10)) (.cons (derived60 v basis) (.cons (basis (.cu 6 7 10 13 14)) (.cons (derived19 v basis) (.cons (basis (.jj 2 10 3 9 6 7)) .nil)))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived611 : CNF.Clause.eval v [(1178,true),(1963,false),(2749,true),(2782,false),(2475,true),(1436,true),(857,true),(2748,true),(633,true),(3294,true),(854,false),(3567,true)] = true :=
  infer_clause
    (.cons (derived433 v basis) (.cons (derived102 v basis) (.cons (basis (.ca 0 4 9 10 11 12)) (.cons (basis (.jk 4 13 12 9 10 11)) (.cons (derived88 v basis) (.cons (derived58 v basis) (.cons (basis (.ca 0 4 12 13 14 15)) (.cons (basis (.cu 1 2 7 10 11)) (.cons (derived388 v basis) (.cons (basis (.jk 0 12 4 3 5 9)) (.cons (basis (.jj 2 13 3 12 7 10)) (.cons (derived60 v basis) (.cons (basis (.cu 6 7 10 13 14)) (.cons (derived19 v basis) (.cons (basis (.jj 2 10 3 9 6 7)) .nil)))))))))))))))
    (by decide +kernel)

private theorem derived612 : CNF.Clause.eval v [(857,true),(2492,true),(3294,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived599 v basis) (.cons (basis (.ca 9 11 12 13 14 15)) (.cons (basis (.cu 8 10 11 12 13)) (.cons (derived512 v basis) (.cons (derived589 v basis) (.cons (basis (.cu 2 7 9 12 13)) (.cons (derived498 v basis) (.cons (derived102 v basis) (.cons (derived366 v basis) (.cons (derived295 v basis) (.cons (derived522 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived94 v basis) (.cons (derived521 v basis) (.cons (derived608 v basis) (.cons (derived439 v basis) (.cons (derived471 v basis) (.cons (basis (.ca 4 10 12 13 14 15)) (.cons (derived516 v basis) (.cons (derived417 v basis) (.cons (derived610 v basis) (.cons (basis (.cu 2 3 6 8 11)) (.cons (basis (.cu 2 3 6 8 13)) (.cons (basis (.jj 5 11 9 10 6 8)) (.cons (basis (.jj 5 13 9 10 6 8)) (.cons (basis (.jj 5 13 9 11 6 8)) (.cons (basis (.jk 9 15 12 10 13 14)) (.cons (basis (.jk 9 15 12 11 13 14)) (.cons (basis (.cu 8 10 11 13 14)) (.cons (basis (.jj 7 13 9 12 10 11)) (.cons (basis (.cu 2 3 7 10 11)) (.cons (derived611 v basis) (.cons (derived546 v basis) (.cons (basis (.cu 6 7 10 13 14)) (.cons (derived413 v basis) (.cons (basis (.ca 0 4 12 13 14 15)) (.cons (derived388 v basis) (.cons (basis (.p11 0 4 9 12)) (.cons (basis (.jj 2 13 3 12 7 10)) (.cons (derived58 v basis) (.cons (basis (.cu 1 2 7 10 11)) .nil))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived613 : CNF.Clause.eval v [(2475,true),(2492,true),(3294,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived589 v basis) (.cons (derived612 v basis) (.cons (basis (.cu 3 5 9 12 13)) (.cons (derived599 v basis) (.cons (basis (.ca 9 11 12 13 14 15)) (.cons (basis (.cu 8 10 11 12 13)) (.cons (derived406 v basis) (.cons (derived587 v basis) (.cons (basis (.ca 4 5 9 10 11 12)) (.cons (derived590 v basis) (.cons (basis (.cu 2 3 5 9 10)) (.cons (derived469 v basis) .nil))))))))))))
    (by decide +kernel)

private theorem derived614 : CNF.Clause.eval v [(1434,false),(857,false),(3294,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived589 v basis) (.cons (basis (.cu 3 5 9 12 13)) (.cons (basis (.cu 2 3 5 9 10)) (.cons (basis (.cu 3 5 9 10 12)) (.cons (derived469 v basis) (.cons (derived590 v basis) .nil))))))
    (by decide +kernel)

private theorem derived615 : CNF.Clause.eval v [(2476,true),(2492,true),(3294,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived613 v basis) (.cons (derived428 v basis) (.cons (derived589 v basis) (.cons (derived612 v basis) (.cons (basis (.cu 3 5 9 12 13)) (.cons (derived498 v basis) (.cons (derived22 v basis) (.cons (derived111 v basis) (.cons (derived590 v basis) (.cons (basis (.cu 2 6 9 10 11)) (.cons (derived469 v basis) (.cons (derived447 v basis) (.cons (derived19 v basis) (.cons (basis (.cu 2 6 7 10 11)) (.cons (derived81 v basis) (.cons (derived340 v basis) (.cons (basis (.p11 0 4 9 12)) (.cons (basis (.cu 2 6 7 13 14)) (.cons (basis (.ca 0 4 12 13 14 15)) (.cons (derived499 v basis) .nil))))))))))))))))))))
    (by decide +kernel)

private theorem derived616 : CNF.Clause.eval v [(2492,true),(3294,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived599 v basis) (.cons (derived383 v basis) (.cons (derived366 v basis) (.cons (derived295 v basis) (.cons (derived94 v basis) (.cons (basis (.ca 9 11 12 13 14 15)) (.cons (basis (.cu 8 10 11 12 13)) (.cons (derived612 v basis) (.cons (derived615 v basis) (.cons (derived516 v basis) (.cons (derived602 v basis) (.cons (basis (.ca 4 10 12 13 14 15)) (.cons (basis (.cu 2 3 6 8 12)) (.cons (derived445 v basis) (.cons (derived333 v basis) (.cons (basis (.cu 2 6 7 12 13)) .nil))))))))))))))))
    (by decide +kernel)

private theorem derived617 : CNF.Clause.eval v [(3294,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived366 v basis) (.cons (derived295 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived94 v basis) (.cons (derived406 v basis) (.cons (derived536 v basis) (.cons (derived383 v basis) (.cons (derived86 v basis) (.cons (derived589 v basis) (.cons (derived599 v basis) (.cons (derived616 v basis) (.cons (derived503 v basis) (.cons (derived224 v basis) (.cons (basis (.ca 4 11 12 13 14 15)) (.cons (basis (.ca 0 11 12 13 14 15)) (.cons (derived376 v basis) (.cons (basis (.cu 6 8 10 11 12)) (.cons (derived405 v basis) (.cons (derived481 v basis) (.cons (derived587 v basis) (.cons (basis (.cu 2 6 7 12 13)) (.cons (basis (.cu 2 3 7 8 13)) (.cons (derived453 v basis) (.cons (derived327 v basis) (.cons (derived565 v basis) (.cons (derived614 v basis) (.cons (derived455 v basis) (.cons (basis (.jj 5 13 9 12 6 8)) (.cons (basis (.cu 2 3 6 8 13)) (.cons (basis (.cu 2 6 8 13 14)) (.cons (derived526 v basis) (.cons (basis (.jj 2 10 3 9 6 8)) (.cons (basis (.jk 0 12 11 4 9 10)) (.cons (derived88 v basis) .nil)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived618 : CNF.Clause.eval v [(1178,true),(2219,false),(615,true),(2492,false),(2476,true),(857,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived617 v basis) (.cons (derived503 v basis) (.cons (derived224 v basis) (.cons (basis (.p10 8 10 11 12)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (derived84 v basis) (.cons (basis (.cu 6 8 10 11 12)) (.cons (derived0 v basis) (.cons (derived54 v basis) (.cons (derived415 v basis) (.cons (derived417 v basis) (.cons (derived512 v basis) (.cons (basis (.cu 7 9 12 13 14)) (.cons (basis (.p01 9 10 12 13)) (.cons (derived366 v basis) (.cons (derived295 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived406 v basis) (.cons (basis (.ca 4 9 10 13 14 15)) (.cons (basis (.ca 0 4 9 10 12 13)) (.cons (derived88 v basis) (.cons (derived58 v basis) (.cons (derived277 v basis) (.cons (basis (.jj 2 10 3 9 6 8)) (.cons (basis (.jj 2 10 3 9 6 7)) (.cons (derived557 v basis) (.cons (basis (.cu 1 2 6 8 12)) (.cons (basis (.cu 6 7 10 13 14)) (.cons (basis (.jj 5 12 9 11 6 8)) (.cons (basis (.p31 7 10 11 13)) (.cons (derived274 v basis) (.cons (basis (.cu 8 10 11 13 14)) .nil)))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived619 : CNF.Clause.eval v [(2219,false),(615,true),(2492,false),(2476,true),(857,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived54 v basis) (.cons (derived503 v basis) (.cons (derived224 v basis) (.cons (derived512 v basis) (.cons (derived617 v basis) (.cons (basis (.cu 7 9 12 13 14)) (.cons (basis (.p01 9 10 12 13)) (.cons (derived366 v basis) (.cons (derived295 v basis) (.cons (derived522 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived94 v basis) (.cons (derived406 v basis) (.cons (derived0 v basis) (.cons (basis (.cu 6 8 10 11 12)) (.cons (basis (.p10 8 10 11 12)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (derived618 v basis) (.cons (derived407 v basis) (.cons (derived546 v basis) (.cons (derived526 v basis) (.cons (derived154 v basis) (.cons (basis (.cu 2 3 6 8 12)) (.cons (basis (.jj 5 12 9 11 6 8)) (.cons (derived470 v basis) (.cons (derived490 v basis) (.cons (derived328 v basis) (.cons (derived282 v basis) (.cons (derived58 v basis) .nil))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived620 : CNF.Clause.eval v [(3038,true),(2765,true),(296,false),(295,false),(569,false),(2219,true),(2492,false),(857,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived543 v basis) (.cons (derived369 v basis) (.cons (derived503 v basis) (.cons (derived366 v basis) (.cons (derived522 v basis) (.cons (derived404 v basis) (.cons (basis (.cu 2 3 5 6 10)) (.cons (derived617 v basis) (.cons (derived295 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.ca 4 9 11 13 14 15)) (.cons (derived271 v basis) (.cons (derived467 v basis) (.cons (derived18 v basis) .nil)))))))))))))))
    (by decide +kernel)

private theorem derived621 : CNF.Clause.eval v [(1930,false),(1931,true),(2253,true),(2526,false),(1708,false),(3039,false),(567,false)] = true :=
  infer_clause
    (.cons (derived18 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (derived567 v basis) (.cons (derived484 v basis) (.cons (derived444 v basis) (.cons (basis (.cu 6 10 12 14 15)) (.cons (derived1 v basis) (.cons (basis (.jj 8 15 11 13 12 14)) .nil))))))))
    (by decide +kernel)

private theorem derived622 : CNF.Clause.eval v [(2765,true),(73,false),(615,true),(2492,false),(2476,true),(857,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived88 v basis) (.cons (basis (.cu 2 3 9 11 12)) (.cons (derived450 v basis) (.cons (derived47 v basis) (.cons (derived34 v basis) (.cons (derived54 v basis) (.cons (derived58 v basis) (.cons (derived619 v basis) (.cons (derived531 v basis) (.cons (derived366 v basis) (.cons (derived522 v basis) (.cons (derived404 v basis) (.cons (basis (.cu 2 3 5 6 10)) (.cons (derived617 v basis) (.cons (derived295 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived406 v basis) (.cons (derived84 v basis) (.cons (basis (.jj 2 10 3 9 6 7)) (.cons (derived620 v basis) (.cons (derived490 v basis) (.cons (derived470 v basis) (.cons (derived520 v basis) (.cons (basis (.p11 3 9 11 13)) (.cons (basis (.jj 5 12 9 11 6 8)) (.cons (basis (.jj 5 12 9 11 6 10)) (.cons (derived508 v basis) (.cons (basis (.cu 6 8 12 13 14)) (.cons (derived440 v basis) (.cons (derived108 v basis) (.cons (derived621 v basis) (.cons (derived441 v basis) (.cons (derived325 v basis) .nil))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived623 : CNF.Clause.eval v [(73,false),(615,true),(2492,false),(2476,true),(857,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived54 v basis) (.cons (derived366 v basis) (.cons (derived522 v basis) (.cons (derived404 v basis) (.cons (basis (.cu 2 3 5 6 10)) (.cons (derived617 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived406 v basis) (.cons (derived58 v basis) (.cons (derived622 v basis) (.cons (basis (.cu 8 10 12 13 14)) (.cons (basis (.cu 6 10 12 13 14)) (.cons (derived570 v basis) (.cons (basis (.jj 5 12 9 11 6 10)) (.cons (basis (.cu 2 3 7 8 10)) (.cons (basis (.cu 1 2 7 8 10)) (.cons (derived470 v basis) (.cons (derived329 v basis) (.cons (derived490 v basis) (.cons (derived463 v basis) (.cons (derived542 v basis) (.cons (derived14 v basis) (.cons (basis (.jj 2 13 3 11 7 8)) (.cons (derived539 v basis) (.cons (derived554 v basis) (.cons (basis (.ca 0 4 11 13 14 15)) .nil)))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived624 : CNF.Clause.eval v [(73,true),(2492,false),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived369 v basis) (.cons (derived503 v basis) (.cons (derived617 v basis) (.cons (derived326 v basis) (.cons (derived328 v basis) (.cons (derived96 v basis) .nil))))))
    (by decide +kernel)

private theorem derived625 : CNF.Clause.eval v [(2492,false),(2476,true),(857,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived617 v basis) (.cons (derived366 v basis) (.cons (derived295 v basis) (.cons (derived522 v basis) (.cons (derived406 v basis) (.cons (derived22 v basis) (.cons (derived503 v basis) (.cons (derived624 v basis) (.cons (basis (.p11 0 4 5 9)) (.cons (derived623 v basis) (.cons (derived10 v basis) (.cons (derived12 v basis) (.cons (derived19 v basis) (.cons (derived35 v basis) (.cons (derived570 v basis) (.cons (derived60 v basis) (.cons (derived95 v basis) (.cons (derived81 v basis) (.cons (basis (.cu 8 10 12 13 14)) (.cons (basis (.cu 2 6 8 10 12)) (.cons (basis (.jk 4 10 9 5 6 8)) (.cons (basis (.cu 2 6 9 11 12)) (.cons (basis (.jk 4 13 11 9 10 12)) (.cons (derived569 v basis) (.cons (derived490 v basis) (.cons (derived275 v basis) (.cons (basis (.ca 0 4 11 13 14 15)) (.cons (basis (.jk 0 11 4 3 5 9)) .nil))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived626 : CNF.Clause.eval v [(73,false),(615,false),(2476,true),(857,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived366 v basis) (.cons (derived522 v basis) (.cons (derived19 v basis) (.cons (derived60 v basis) (.cons (derived35 v basis) (.cons (derived10 v basis) (.cons (derived3 v basis) (.cons (derived625 v basis) (.cons (derived521 v basis) (.cons (derived22 v basis) (.cons (derived551 v basis) (.cons (derived111 v basis) (.cons (derived512 v basis) (.cons (derived617 v basis) (.cons (basis (.cu 7 9 12 13 14)) (.cons (derived442 v basis) (.cons (derived404 v basis) (.cons (derived295 v basis) (.cons (derived55 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived406 v basis) (.cons (basis (.p11 0 4 5 9)) (.cons (derived81 v basis) (.cons (basis (.jk 0 9 4 3 5 7)) (.cons (derived95 v basis) (.cons (basis (.cu 2 6 9 10 11)) (.cons (basis (.p10 2 6 9 10)) (.cons (basis (.cu 2 6 9 11 13)) (.cons (basis (.cu 2 3 5 7 8)) (.cons (basis (.jk 5 12 9 7 8 10)) (.cons (basis (.jk 5 11 9 7 8 10)) (.cons (basis (.jk 5 12 9 7 8 11)) (.cons (basis (.cu 2 6 8 10 12)) (.cons (basis (.cu 8 11 12 13 14)) (.cons (basis (.jk 4 10 9 5 6 8)) (.cons (derived224 v basis) (.cons (derived277 v basis) (.cons (basis (.p11 4 9 10 11)) (.cons (basis (.cu 2 6 10 11 12)) (.cons (derived557 v basis) (.cons (basis (.ca 4 9 11 13 14 15)) (.cons (basis (.cu 8 10 11 13 14)) (.cons (basis (.p31 7 10 11 13)) (.cons (derived396 v basis) (.cons (basis (.cu 2 3 7 10 13)) (.cons (basis (.p01 3 6 7 10)) .nil)))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived627 : CNF.Clause.eval v [(615,false),(2476,true),(857,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived512 v basis) (.cons (derived617 v basis) (.cons (basis (.cu 7 9 12 13 14)) (.cons (derived442 v basis) (.cons (derived366 v basis) (.cons (derived295 v basis) (.cons (derived94 v basis) (.cons (derived10 v basis) (.cons (derived35 v basis) (.cons (derived626 v basis) (.cons (derived328 v basis) (.cons (derived349 v basis) (.cons (basis (.cu 8 10 11 13 14)) (.cons (basis (.cu 2 6 8 10 11)) (.cons (basis (.jk 5 12 9 6 8 10)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (basis (.ca 0 4 9 10 12 13)) (.cons (derived546 v basis) (.cons (derived526 v basis) (.cons (basis (.cu 2 6 7 10 13)) (.cons (basis (.cu 2 3 6 8 11)) (.cons (basis (.p31 7 10 11 13)) (.cons (basis (.jk 5 12 9 6 8 11)) (.cons (derived557 v basis) (.cons (basis (.cu 8 11 12 13 14)) (.cons (derived311 v basis) .nil))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived628 : CNF.Clause.eval v [(3021,true),(73,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived617 v basis) (.cons (derived328 v basis) (.cons (derived96 v basis) (.cons (derived326 v basis) (.cons (derived311 v basis) (.cons (derived410 v basis) .nil))))))
    (by decide +kernel)

private theorem derived629 : CNF.Clause.eval v [(1659,true),(2236,true),(871,true)] = true :=
  infer_clause
    (.cons (derived16 v basis) (.cons (derived575 v basis) (.cons (basis (.p21 7 8 11 12)) .nil)))
    (by decide +kernel)

private theorem derived630 : CNF.Clause.eval v [(2220,false),(2766,false),(872,true),(73,true),(2476,true),(3294,false)] = true :=
  infer_clause
    (.cons (basis (.cu 8 10 12 13 14)) (.cons (basis (.cu 6 8 10 12 14)) (.cons (basis (.ca 0 4 9 10 12 13)) (.cons (derived526 v basis) .nil))))
    (by decide +kernel)

private theorem derived631 : CNF.Clause.eval v [(2220,true),(1931,true),(73,true),(1436,false),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived22 v basis) (.cons (derived430 v basis) (.cons (derived488 v basis) (.cons (derived617 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived628 v basis) (.cons (basis (.cu 8 11 12 13 14)) (.cons (derived576 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (derived349 v basis) (.cons (basis (.cu 2 3 8 10 11)) (.cons (derived366 v basis) (.cons (derived295 v basis) (.cons (basis (.jk 5 12 9 6 8 11)) (.cons (derived512 v basis) (.cons (basis (.cu 7 9 12 13 14)) (.cons (derived414 v basis) (.cons (basis (.jk 5 12 9 6 8 10)) (.cons (derived494 v basis) (.cons (basis (.cu 6 8 10 11 14)) (.cons (basis (.p11 4 9 12 13)) (.cons (basis (.ca 0 4 9 12 13 15)) (.cons (basis (.jj 10 15 12 13 11 14)) (.cons (basis (.ca 0 4 9 13 14 15)) (.cons (basis (.cu 6 8 11 14 15)) (.cons (derived472 v basis) .nil)))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived632 : CNF.Clause.eval v [(1931,true),(73,true),(2476,true),(857,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived94 v basis) (.cons (derived512 v basis) (.cons (derived617 v basis) (.cons (basis (.cu 7 9 12 13 14)) (.cons (derived442 v basis) (.cons (derived366 v basis) (.cons (derived295 v basis) (.cons (derived628 v basis) (.cons (basis (.cu 8 11 12 13 14)) (.cons (basis (.jk 5 12 9 6 8 11)) (.cons (basis (.cu 2 3 6 8 11)) (.cons (basis (.cu 6 11 12 13 14)) (.cons (derived522 v basis) (.cons (derived404 v basis) (.cons (basis (.cu 2 3 5 6 11)) (.cons (derived22 v basis) (.cons (derived430 v basis) (.cons (derived488 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived576 v basis) (.cons (basis (.jk 5 12 9 7 8 11)) (.cons (basis (.cu 2 3 7 8 10)) (.cons (basis (.cu 2 3 5 7 8)) (.cons (derived349 v basis) (.cons (basis (.cu 2 3 8 10 11)) (.cons (derived631 v basis) (.cons (basis (.cu 8 10 12 13 14)) (.cons (derived630 v basis) (.cons (basis (.ca 0 4 9 10 12 13)) (.cons (derived526 v basis) (.cons (derived523 v basis) (.cons (basis (.jj 5 12 7 10 6 11)) (.cons (derived408 v basis) (.cons (derived401 v basis) (.cons (basis (.cu 2 3 7 10 13)) (.cons (basis (.ca 0 4 9 13 14 15)) (.cons (derived451 v basis) (.cons (derived437 v basis) (.cons (basis (.cu 6 8 10 13 14)) .nil))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived633 : CNF.Clause.eval v [(2220,false),(888,true),(73,true),(2476,true),(3294,false)] = true :=
  infer_clause
    (.cons (derived18 v basis) (.cons (basis (.cu 8 10 12 13 14)) (.cons (derived407 v basis) (.cons (basis (.ca 0 4 9 10 12 13)) .nil))))
    (by decide +kernel)

private theorem derived634 : CNF.Clause.eval v [(2750,false),(1658,false),(888,true),(2238,true),(1707,false),(1724,true),(2748,true),(73,true),(1387,true),(1436,false),(565,false),(2509,true)] = true :=
  infer_clause
    (.cons (basis (.cu 6 7 10 11 14)) (.cons (basis (.cu 6 10 11 14 15)) (.cons (basis (.jk 5 12 9 7 10 11)) (.cons (basis (.cu 2 3 5 7 10)) (.cons (derived113 v basis) (.cons (basis (.jj 5 12 7 8 6 11)) (.cons (derived484 v basis) (.cons (derived386 v basis) (.cons (basis (.jj 8 15 12 13 11 14)) (.cons (basis (.ca 0 4 9 12 13 15)) .nil))))))))))
    (by decide +kernel)

private theorem derived635 : CNF.Clause.eval v [(73,true),(2476,true),(857,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived366 v basis) (.cons (derived522 v basis) (.cons (derived404 v basis) (.cons (basis (.cu 2 3 5 6 10)) (.cons (basis (.cu 2 3 5 6 11)) (.cons (derived512 v basis) (.cons (derived617 v basis) (.cons (basis (.cu 7 9 12 13 14)) (.cons (derived442 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived628 v basis) (.cons (basis (.cu 10 11 12 13 14)) (.cons (basis (.cu 6 11 12 13 14)) (.cons (basis (.jk 5 12 9 6 10 11)) (.cons (derived632 v basis) (.cons (derived5 v basis) (.cons (derived119 v basis) (.cons (derived633 v basis) (.cons (derived399 v basis) (.cons (derived0 v basis) (.cons (derived2 v basis) (.cons (derived30 v basis) (.cons (derived466 v basis) (.cons (basis (.cu 6 7 10 13 14)) (.cons (derived634 v basis) (.cons (derived379 v basis) (.cons (basis (.ca 0 4 9 13 14 15)) (.cons (derived517 v basis) (.cons (basis (.p11 4 9 12 13)) (.cons (basis (.cu 2 3 7 10 11)) (.cons (derived386 v basis) (.cons (basis (.jk 5 12 9 7 10 11)) (.cons (basis (.jj 5 12 7 8 6 11)) (.cons (basis (.cu 2 3 5 7 10)) (.cons (derived113 v basis) .nil))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived636 : CNF.Clause.eval v [(1400,false),(298,false),(1932,false),(925,false),(3038,false),(1931,false),(569,false),(1386,true),(1387,true),(3294,false)] = true :=
  infer_clause
    (.cons (basis (.jj 5 12 7 8 6 11)) (.cons (basis (.jj 5 11 7 8 6 10)) (.cons (basis (.cu 6 11 12 13 14)) (.cons (basis (.cu 6 10 11 13 14)) (.cons (derived224 v basis) (.cons (basis (.jj 2 13 3 9 10 11)) (.cons (basis (.cu 1 2 10 11 12)) .nil)))))))
    (by decide +kernel)

private theorem derived637 : CNF.Clause.eval v [(2526,true),(1931,false),(2476,true),(857,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived16 v basis) (.cons (derived45 v basis) (.cons (derived581 v basis) (.cons (basis (.cu 6 7 11 13 14)) (.cons (derived627 v basis) (.cons (derived54 v basis) (.cons (derived635 v basis) (.cons (derived58 v basis) (.cons (basis (.cu 1 2 7 8 11)) (.cons (derived88 v basis) (.cons (derived512 v basis) (.cons (derived617 v basis) (.cons (basis (.cu 7 9 12 13 14)) (.cons (basis (.p01 9 10 12 13)) (.cons (derived366 v basis) (.cons (derived522 v basis) (.cons (derived404 v basis) (.cons (basis (.cu 2 3 5 6 10)) (.cons (basis (.cu 2 3 5 6 11)) (.cons (derived442 v basis) (.cons (derived406 v basis) (.cons (derived508 v basis) (.cons (basis (.ca 4 5 9 13 14 15)) (.cons (basis (.p11 3 9 12 13)) (.cons (basis (.p11 3 9 10 13)) (.cons (basis (.jj 2 13 3 9 7 11)) (.cons (basis (.jj 2 12 3 9 7 8)) (.cons (basis (.jj 2 10 3 9 7 8)) (.cons (basis (.jj 2 10 3 9 6 7)) (.cons (basis (.cu 1 2 7 11 12)) (.cons (derived30 v basis) (.cons (derived466 v basis) (.cons (basis (.cu 6 7 10 13 14)) (.cons (basis (.jj 2 13 3 9 7 10)) (.cons (basis (.p10 1 2 7 10)) (.cons (basis (.cu 1 2 7 10 11)) (.cons (derived636 v basis) (.cons (derived113 v basis) (.cons (basis (.cu 2 3 5 7 11)) (.cons (basis (.cu 2 3 5 7 10)) (.cons (basis (.jk 5 13 9 7 11 12)) (.cons (basis (.jk 5 12 9 7 10 11)) (.cons (basis (.cu 10 11 12 13 14)) .nil)))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived638 : CNF.Clause.eval v [(1930,true),(632,true),(888,true),(569,false),(2476,true),(3294,false)] = true :=
  infer_clause
    (.cons (derived399 v basis) (.cons (basis (.jj 2 10 3 9 7 8)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (derived84 v basis) .nil))))
    (by decide +kernel)

private theorem derived639 : CNF.Clause.eval v [(2748,false),(2526,false),(888,true),(2236,true),(2237,true),(294,false),(1386,true),(857,true),(3294,false),(568,false)] = true :=
  infer_clause
    (.cons (basis (.cu 10 11 12 13 14)) (.cons (derived420 v basis) (.cons (basis (.p31 8 11 12 13)) (.cons (derived310 v basis) (.cons (derived484 v basis) (.cons (derived1 v basis) .nil))))))
    (by decide +kernel)

private theorem derived640 : CNF.Clause.eval v [(1931,false),(2476,true),(857,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived627 v basis) (.cons (derived54 v basis) (.cons (derived635 v basis) (.cons (derived58 v basis) (.cons (derived88 v basis) (.cons (derived415 v basis) (.cons (derived366 v basis) (.cons (derived522 v basis) (.cons (derived404 v basis) (.cons (basis (.cu 2 3 5 6 10)) (.cons (basis (.cu 2 3 5 6 11)) (.cons (derived512 v basis) (.cons (derived617 v basis) (.cons (basis (.cu 7 9 12 13 14)) (.cons (derived442 v basis) (.cons (derived22 v basis) (.cons (derived430 v basis) (.cons (derived488 v basis) (.cons (derived5 v basis) (.cons (derived45 v basis) (.cons (derived108 v basis) (.cons (derived119 v basis) (.cons (basis (.cu 1 2 7 8 11)) (.cons (derived637 v basis) (.cons (derived638 v basis) (.cons (derived0 v basis) (.cons (derived2 v basis) (.cons (derived379 v basis) (.cons (basis (.cu 6 7 10 11 14)) (.cons (derived639 v basis) (.cons (derived224 v basis) (.cons (basis (.jk 5 12 9 6 10 11)) (.cons (basis (.jk 5 12 9 7 10 11)) (.cons (basis (.cu 6 11 12 13 14)) (.cons (basis (.cu 6 10 11 14 15)) (.cons (basis (.cu 2 3 5 7 10)) (.cons (derived113 v basis) (.cons (basis (.jj 5 12 7 8 6 11)) (.cons (derived484 v basis) (.cons (basis (.jj 2 12 3 9 7 8)) (.cons (basis (.jj 8 15 12 13 11 14)) (.cons (derived568 v basis) .nil))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived641 : CNF.Clause.eval v [(3021,true),(1931,true),(73,false),(615,true),(2492,true),(3294,false),(567,false)] = true :=
  infer_clause
    (.cons (derived54 v basis) (.cons (derived58 v basis) (.cons (derived88 v basis) (.cons (derived394 v basis) (.cons (basis (.jj 2 11 3 9 6 7)) (.cons (basis (.jj 2 11 3 9 7 8)) (.cons (derived277 v basis) (.cons (basis (.cu 1 2 7 8 10)) .nil))))))))
    (by decide +kernel)

private theorem derived642 : CNF.Clause.eval v [(1674,true),(616,true),(569,false),(2476,true),(1436,false),(3294,false),(1384,true)] = true :=
  infer_clause
    (.cons (basis (.jk 5 12 9 6 8 10)) (.cons (basis (.jj 2 10 3 9 6 8)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (derived84 v basis) .nil))))
    (by decide +kernel)

private theorem derived643 : CNF.Clause.eval v [(2238,false),(2750,true),(1674,false),(1930,true),(3022,false),(1675,false),(2236,true),(296,false),(569,false),(2476,true),(2509,true)] = true :=
  infer_clause
    (.cons (basis (.cu 1 2 8 11 14)) (.cons (basis (.cu 6 8 11 14 15)) (.cons (basis (.jj 2 12 3 9 8 11)) (.cons (basis (.p20 11 12 14 15)) (.cons (derived568 v basis) (.cons (derived552 v basis) (.cons (basis (.p21 9 10 12 14)) (.cons (basis (.cu 6 8 10 12 14)) (.cons (derived414 v basis) (.cons (basis (.jj 10 15 12 13 11 14)) .nil))))))))))
    (by decide +kernel)

private theorem derived644 : CNF.Clause.eval v [(2476,true),(857,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived366 v basis) (.cons (derived522 v basis) (.cons (derived404 v basis) (.cons (basis (.cu 2 3 5 6 11)) (.cons (derived512 v basis) (.cons (derived617 v basis) (.cons (basis (.cu 7 9 12 13 14)) (.cons (derived442 v basis) (.cons (derived295 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.p01 9 10 12 13)) (.cons (derived625 v basis) (.cons (derived627 v basis) (.cons (derived450 v basis) (.cons (derived415 v basis) (.cons (derived47 v basis) (.cons (derived635 v basis) (.cons (derived88 v basis) (.cons (derived34 v basis) (.cons (derived640 v basis) (.cons (derived641 v basis) (.cons (basis (.cu 8 11 12 13 14)) (.cons (basis (.cu 10 11 12 13 14)) (.cons (basis (.cu 6 11 12 13 14)) (.cons (basis (.jk 5 12 9 6 8 11)) (.cons (derived576 v basis) (.cons (basis (.jk 5 12 9 7 8 11)) (.cons (derived468 v basis) (.cons (basis (.cu 1 2 6 8 11)) (.cons (basis (.cu 2 3 7 8 10)) (.cons (basis (.cu 2 3 5 7 8)) (.cons (basis (.jk 7 12 9 8 10 11)) (.cons (basis (.cu 1 2 8 10 11)) (.cons (derived642 v basis) (.cons (basis (.cu 6 8 10 11 14)) (.cons (derived643 v basis) (.cons (derived472 v basis) (.cons (derived508 v basis) (.cons (basis (.p11 3 9 12 13)) (.cons (basis (.jj 2 13 3 9 8 10)) (.cons (basis (.jj 2 12 3 9 8 10)) (.cons (basis (.cu 6 8 10 13 14)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (derived451 v basis) (.cons (basis (.ca 4 9 10 13 14 15)) (.cons (basis (.cu 2 3 7 10 13)) (.cons (derived523 v basis) (.cons (derived408 v basis) (.cons (basis (.jj 5 12 7 10 6 11)) .nil))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived645 : CNF.Clause.eval v [(73,true),(857,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived644 v basis) (.cons (derived541 v basis) (.cons (derived366 v basis) (.cons (derived522 v basis) (.cons (derived404 v basis) (.cons (basis (.cu 2 3 5 6 11)) (.cons (derived617 v basis) (.cons (derived628 v basis) (.cons (basis (.p11 0 4 9 10)) (.cons (basis (.cu 8 11 12 13 14)) (.cons (basis (.cu 6 11 12 13 14)) (.cons (derived475 v basis) (.cons (basis (.jj 5 12 9 10 6 11)) (.cons (derived119 v basis) (.cons (derived454 v basis) (.cons (derived429 v basis) (.cons (derived448 v basis) (.cons (derived387 v basis) (.cons (basis (.ca 0 4 10 13 14 15)) (.cons (derived14 v basis) (.cons (derived574 v basis) .nil)))))))))))))))))))))
    (by decide +kernel)

private theorem derived646 : CNF.Clause.eval v [(633,false),(2476,false),(873,true)] = true :=
  infer_clause
    (.cons (derived452 v basis) (.cons (derived42 v basis) (.cons (derived547 v basis) (.cons (basis (.cu 2 6 9 10 12)) .nil))))
    (by decide +kernel)

private theorem derived647 : CNF.Clause.eval v [(2475,true),(2219,false),(857,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived645 v basis) (.cons (derived22 v basis) (.cons (derived644 v basis) (.cons (derived646 v basis) (.cons (derived58 v basis) (.cons (derived88 v basis) (.cons (basis (.cu 2 3 9 10 12)) (.cons (derived541 v basis) (.cons (derived617 v basis) (.cons (derived366 v basis) (.cons (derived295 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived464 v basis) (.cons (derived511 v basis) (.cons (basis (.p11 4 9 10 11)) (.cons (derived478 v basis) (.cons (basis (.jj 5 12 9 10 6 8)) (.cons (basis (.cu 8 10 11 13 14)) (.cons (basis (.jj 8 15 10 11 13 14)) (.cons (basis (.cu 6 8 12 13 14)) (.cons (basis (.ca 4 9 11 13 14 15)) (.cons (derived14 v basis) (.cons (derived491 v basis) (.cons (derived273 v basis) .nil)))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived648 : CNF.Clause.eval v [(3021,false),(295,false),(2476,false),(1387,true),(857,true),(3294,false),(3567,true)] = true :=
  infer_clause
    (.cons (basis (.cu 8 11 12 13 14)) (.cons (basis (.cu 6 11 12 13 14)) (.cons (derived475 v basis) (.cons (basis (.jj 5 12 9 10 6 11)) (.cons (derived119 v basis) (.cons (basis (.cu 1 2 7 8 11)) (.cons (derived454 v basis) (.cons (derived429 v basis) (.cons (derived448 v basis) (.cons (derived387 v basis) (.cons (derived403 v basis) (.cons (derived14 v basis) (.cons (basis (.jj 2 13 3 10 7 8)) (.cons (derived574 v basis) (.cons (derived457 v basis) (.cons (basis (.ca 0 4 10 13 14 15)) .nil))))))))))))))))
    (by decide +kernel)

private theorem derived649 : CNF.Clause.eval v [(857,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived617 v basis) (.cons (derived366 v basis) (.cons (derived295 v basis) (.cons (derived522 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived406 v basis) (.cons (derived22 v basis) (.cons (derived404 v basis) (.cons (basis (.cu 2 3 5 6 11)) (.cons (basis (.cu 2 3 5 6 10)) (.cons (derived644 v basis) (.cons (derived516 v basis) (.cons (derived645 v basis) (.cons (derived88 v basis) (.cons (basis (.cu 2 3 9 10 12)) (.cons (derived646 v basis) (.cons (derived58 v basis) (.cons (derived648 v basis) (.cons (derived224 v basis) (.cons (derived376 v basis) (.cons (derived547 v basis) (.cons (basis (.p01 9 10 11 12)) (.cons (derived464 v basis) (.cons (derived511 v basis) (.cons (basis (.p11 3 9 10 11)) (.cons (derived647 v basis) (.cons (basis (.cu 2 6 9 10 12)) (.cons (derived531 v basis) (.cons (basis (.jj 5 12 9 10 6 8)) (.cons (derived47 v basis) (.cons (basis (.cu 6 8 12 13 14)) (.cons (derived34 v basis) (.cons (derived620 v basis) (.cons (derived490 v basis) (.cons (derived470 v basis) (.cons (derived520 v basis) (.cons (basis (.p11 3 9 11 13)) (.cons (basis (.jj 5 12 9 11 6 10)) (.cons (derived508 v basis) (.cons (derived440 v basis) (.cons (derived108 v basis) (.cons (basis (.p31 7 8 10 11)) (.cons (derived621 v basis) (.cons (derived555 v basis) (.cons (derived325 v basis) .nil))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived650 : CNF.Clause.eval v [(73,false),(2476,false),(857,false),(3294,false),(1113,true),(873,true)] = true :=
  infer_clause
    (.cons (basis (.p11 0 4 5 9)) (.cons (derived469 v basis) (.cons (derived447 v basis) (.cons (derived3 v basis) (.cons (derived19 v basis) (.cons (derived475 v basis) (.cons (derived81 v basis) (.cons (basis (.cu 8 11 12 13 14)) (.cons (basis (.cu 2 6 9 10 12)) (.cons (derived224 v basis) (.cons (derived547 v basis) (.cons (derived376 v basis) .nil))))))))))))
    (by decide +kernel)

private theorem derived651 : CNF.Clause.eval v [(2476,false),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived649 v basis) (.cons (derived617 v basis) (.cons (derived406 v basis) (.cons (derived22 v basis) (.cons (derived541 v basis) (.cons (basis (.cu 3 5 9 10 12)) (.cons (derived650 v basis) (.cons (derived628 v basis) (.cons (basis (.p11 0 4 9 10)) (.cons (basis (.cu 8 11 12 13 14)) (.cons (derived475 v basis) (.cons (derived3 v basis) (.cons (derived119 v basis) (.cons (derived447 v basis) (.cons (derived583 v basis) (.cons (derived469 v basis) (.cons (derived387 v basis) (.cons (basis (.ca 0 4 5 9 10 13)) (.cons (derived14 v basis) (.cons (derived448 v basis) (.cons (derived574 v basis) (.cons (basis (.ca 0 4 10 13 14 15)) .nil))))))))))))))))))))))
    (by decide +kernel)

private theorem derived652 : CNF.Clause.eval v [(1931,false),(69,true),(73,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived649 v basis) (.cons (derived406 v basis) (.cons (derived651 v basis) (.cons (basis (.ca 0 4 5 9 10 12)) (.cons (basis (.jj 3 10 5 9 6 7)) (.cons (derived512 v basis) (.cons (derived617 v basis) (.cons (basis (.cu 7 9 12 13 14)) (.cons (basis (.ca 0 4 5 9 12 13)) (.cons (derived628 v basis) (.cons (basis (.cu 10 11 12 13 14)) (.cons (derived366 v basis) (.cons (derived55 v basis) (.cons (basis (.p11 3 5 7 9)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived119 v basis) (.cons (basis (.cu 3 5 7 8 11)) (.cons (basis (.jj 3 10 5 9 7 8)) (.cons (derived49 v basis) (.cons (derived0 v basis) (.cons (derived30 v basis) (.cons (derived371 v basis) (.cons (derived466 v basis) (.cons (basis (.jk 5 12 9 7 10 11)) (.cons (basis (.cu 6 7 10 13 14)) (.cons (basis (.cu 2 3 7 10 11)) (.cons (basis (.cu 6 7 10 11 14)) (.cons (derived517 v basis) (.cons (derived379 v basis) (.cons (basis (.ca 0 4 9 13 14 15)) .nil)))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived653 : CNF.Clause.eval v [(2526,false),(2766,true),(3022,false),(1931,true),(1675,false),(69,true),(2476,true),(857,false),(1113,true)] = true :=
  infer_clause
    (.cons (basis (.cu 3 5 9 13 14)) (.cons (derived472 v basis) (.cons (basis (.ca 0 4 5 9 13 15)) (.cons (basis (.cu 6 8 11 14 15)) (.cons (basis (.jk 9 15 13 10 12 14)) (.cons (basis (.p20 11 12 14 15)) .nil))))))
    (by decide +kernel)

private theorem derived654 : CNF.Clause.eval v [(565,true),(73,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived617 v basis) (.cons (derived628 v basis) (.cons (basis (.cu 10 11 12 13 14)) (.cons (basis (.cu 8 11 12 13 14)) (.cons (derived512 v basis) (.cons (basis (.cu 7 9 12 13 14)) (.cons (derived651 v basis) (.cons (basis (.p01 9 10 12 13)) (.cons (derived649 v basis) (.cons (derived366 v basis) (.cons (derived295 v basis) (.cons (derived22 v basis) (.cons (derived430 v basis) (.cons (derived488 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived94 v basis) (.cons (derived406 v basis) (.cons (derived469 v basis) (.cons (basis (.ca 0 4 5 9 12 13)) (.cons (basis (.jk 5 12 9 6 8 11)) (.cons (basis (.cu 2 3 6 8 11)) (.cons (derived652 v basis) (.cons (derived631 v basis) (.cons (derived468 v basis) (.cons (basis (.jk 5 12 9 7 8 11)) (.cons (basis (.cu 8 10 12 13 14)) (.cons (basis (.cu 2 3 8 10 12)) (.cons (derived630 v basis) (.cons (derived501 v basis) (.cons (basis (.ca 0 4 9 10 12 13)) (.cons (derived526 v basis) (.cons (derived653 v basis) (.cons (basis (.ca 0 4 9 13 14 15)) (.cons (derived437 v basis) (.cons (basis (.cu 6 8 10 13 14)) (.cons (derived451 v basis) (.cons (basis (.ca 0 9 10 13 14 15)) (.cons (basis (.cu 2 3 7 10 13)) (.cons (derived197 v basis) (.cons (derived558 v basis) .nil)))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived655 : CNF.Clause.eval v [(73,true),(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived651 v basis) (.cons (derived649 v basis) (.cons (derived617 v basis) (.cons (derived406 v basis) (.cons (derived628 v basis) (.cons (basis (.cu 10 11 12 13 14)) (.cons (derived654 v basis) (.cons (derived447 v basis) (.cons (basis (.cu 2 3 5 9 10)) (.cons (basis (.ca 4 5 9 10 12 13)) (.cons (basis (.ca 4 5 9 10 11 12)) (.cons (basis (.cu 7 10 12 13 14)) (.cons (derived428 v basis) (.cons (derived497 v basis) (.cons (basis (.cu 2 6 7 10 11)) .nil)))))))))))))))
    (by decide +kernel)

private theorem derived656 : CNF.Clause.eval v [(871,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived22 v basis) (.cons (derived406 v basis) (.cons (derived617 v basis) (.cons (derived649 v basis) (.cons (derived651 v basis) (.cons (derived111 v basis) (.cons (derived655 v basis) (.cons (basis (.p11 0 4 5 9)) (.cons (derived469 v basis) (.cons (derived447 v basis) (.cons (basis (.cu 2 3 5 9 11)) (.cons (basis (.cu 2 3 5 9 10)) (.cons (derived10 v basis) (.cons (derived19 v basis) (.cons (basis (.ca 4 5 9 10 12 13)) (.cons (derived81 v basis) (.cons (basis (.cu 8 10 12 13 14)) (.cons (basis (.cu 2 6 9 10 11)) (.cons (derived570 v basis) (.cons (basis (.ca 4 5 9 10 11 12)) (.cons (basis (.ca 4 5 9 11 12 13)) (.cons (basis (.cu 10 11 12 13 14)) .nil))))))))))))))))))))))
    (by decide +kernel)

private theorem derived657 : CNF.Clause.eval v [(565,false),(857,false),(566,true)] = true :=
  infer_clause
    (.cons (basis (.cu 2 3 5 9 10)) (.cons (basis (.p10 2 3 5 6)) (.cons (derived533 v basis) (.cons (derived522 v basis) (.cons (basis (.p11 3 5 7 9)) (.cons (derived53 v basis) (.cons (basis (.cu 2 3 5 7 8)) .nil)))))))
    (by decide +kernel)

private theorem derived658 : CNF.Clause.eval v [(2476,true),(1434,true),(565,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived656 v basis) (.cons (derived17 v basis) (.cons (derived505 v basis) (.cons (derived373 v basis) (.cons (derived469 v basis) (.cons (derived377 v basis) (.cons (derived456 v basis) (.cons (derived412 v basis) (.cons (derived487 v basis) (.cons (derived480 v basis) (.cons (derived109 v basis) (.cons (basis (.p11 0 5 6 11)) (.cons (derived537 v basis) (.cons (derived435 v basis) (.cons (basis (.p01 0 5 6 7)) (.cons (derived4 v basis) (.cons (derived292 v basis) (.cons (derived501 v basis) (.cons (basis (.ca 0 5 7 8 10 11)) (.cons (derived479 v basis) (.cons (derived572 v basis) (.cons (derived13 v basis) (.cons (derived438 v basis) (.cons (derived415 v basis) (.cons (derived89 v basis) (.cons (derived528 v basis) (.cons (derived550 v basis) (.cons (basis (.cu 3 6 9 10 11)) (.cons (basis (.ca 0 5 9 10 11 13)) (.cons (basis (.cu 8 10 11 13 14)) (.cons (basis (.cu 3 6 10 11 13)) (.cons (basis (.ca 0 5 9 11 13 14)) (.cons (basis (.ca 0 5 11 13 14 15)) (.cons (basis (.ca 0 5 6 10 11 12)) (.cons (basis (.cu 3 6 9 11 13)) (.cons (basis (.jk 5 13 11 9 10 12)) (.cons (basis (.cu 8 10 11 12 13)) (.cons (basis (.p10 8 10 11 12)) (.cons (derived495 v basis) (.cons (basis (.cu 8 10 12 13 14)) (.cons (derived544 v basis) (.cons (basis (.ca 0 11 12 13 14 15)) (.cons (basis (.cu 2 6 7 12 13)) (.cons (derived434 v basis) .nil))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived659 : CNF.Clause.eval v [(2476,false),(3567,true)] = true :=
  infer_clause
    (.cons (derived656 v basis) (.cons (derived13 v basis) (.cons (derived438 v basis) (.cons (derived415 v basis) (.cons (derived17 v basis) (.cons (derived89 v basis) (.cons (derived537 v basis) (.cons (derived40 v basis) (.cons (derived516 v basis) (.cons (basis (.cu 3 6 9 10 12)) (.cons (derived475 v basis) (.cons (derived374 v basis) (.cons (derived376 v basis) (.cons (derived224 v basis) (.cons (basis (.cu 8 11 12 13 14)) (.cons (derived383 v basis) (.cons (basis (.ca 0 10 12 13 14 15)) (.cons (basis (.cu 2 6 7 12 13)) (.cons (derived462 v basis) .nil)))))))))))))))))))
    (by decide +kernel)

private theorem derived660 : CNF.Clause.eval v [(3294,true),(2509,true),(3567,true)] = true :=
  infer_clause
    (.cons (derived656 v basis) (.cons (derived13 v basis) (.cons (derived438 v basis) (.cons (derived415 v basis) (.cons (derived17 v basis) (.cons (derived537 v basis) (.cons (derived383 v basis) (.cons (basis (.ca 0 9 12 13 14 15)) (.cons (basis (.cu 2 6 7 12 13)) (.cons (derived106 v basis) .nil))))))))))
    (by decide +kernel)

private theorem derived661 : CNF.Clause.eval v [(857,false),(3567,true)] = true :=
  infer_clause
    (.cons (derived659 v basis) (.cons (derived656 v basis) (.cons (derived17 v basis) (.cons (derived537 v basis) (.cons (derived504 v basis) (.cons (derived40 v basis) (.cons (derived657 v basis) (.cons (derived505 v basis) (.cons (derived469 v basis) (.cons (derived292 v basis) (.cons (derived373 v basis) (.cons (derived377 v basis) (.cons (derived501 v basis) (.cons (derived456 v basis) (.cons (derived658 v basis) (.cons (derived423 v basis) (.cons (derived561 v basis) (.cons (derived571 v basis) (.cons (basis (.cu 3 5 9 13 14)) (.cons (basis (.cu 3 5 9 12 13)) (.cons (basis (.jk 5 12 9 7 8 11)) (.cons (derived660 v basis) (.cons (derived321 v basis) (.cons (basis (.cu 8 11 12 13 14)) .nil))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived662 : CNF.Clause.eval v [(1965,false),(3567,true)] = true :=
  infer_clause
    (.cons (derived656 v basis) (.cons (derived17 v basis) (.cons (derived89 v basis) (.cons (derived537 v basis) (.cons (derived659 v basis) (.cons (derived550 v basis) (.cons (derived661 v basis) (.cons (derived404 v basis) (.cons (basis (.p10 2 3 5 6)) (.cons (derived522 v basis) (.cons (derived53 v basis) (.cons (basis (.cu 2 3 5 7 8)) (.cons (basis (.jj 3 10 6 9 5 7)) (.cons (basis (.cu 3 6 9 10 13)) (.cons (basis (.cu 5 6 7 10 13)) (.cons (basis (.cu 5 7 10 13 14)) (.cons (derived427 v basis) (.cons (basis (.ca 0 9 10 13 14 15)) .nil))))))))))))))))))
    (by decide +kernel)

private theorem derived663 : CNF.Clause.eval v [(1181,false),(2221,true),(1674,true),(2219,false)] = true :=
  infer_clause
    (.cons (derived437 v basis) (.cons (basis (.jk 4 13 9 6 8 10)) (.cons (basis (.cu 2 3 8 10 11)) (.cons (derived573 v basis) .nil))))
    (by decide +kernel)

private theorem derived664 : CNF.Clause.eval v [(3021,false),(3294,false),(3567,true)] = true :=
  infer_clause
    (.cons (derived656 v basis) (.cons (derived17 v basis) (.cons (derived537 v basis) (.cons (derived474 v basis) (.cons (basis (.cu 7 9 12 13 14)) (.cons (derived112 v basis) (.cons (derived662 v basis) (.cons (derived392 v basis) (.cons (basis (.cu 3 6 7 10 11)) (.cons (derived451 v basis) (.cons (derived89 v basis) (.cons (derived661 v basis) (.cons (derived404 v basis) (.cons (basis (.p10 2 3 5 6)) (.cons (basis (.p21 3 5 6 9)) (.cons (derived114 v basis) (.cons (derived659 v basis) (.cons (derived550 v basis) (.cons (basis (.cu 3 6 9 10 11)) (.cons (derived504 v basis) (.cons (derived4 v basis) (.cons (basis (.cu 8 11 12 13 14)) (.cons (basis (.cu 10 11 12 13 14)) (.cons (basis (.jj 5 12 6 9 8 11)) (.cons (basis (.jk 7 12 9 8 10 11)) (.cons (basis (.ca 0 4 9 10 11 12)) (.cons (basis (.cu 2 3 5 8 11)) (.cons (basis (.cu 5 6 8 10 11)) (.cons (derived400 v basis) (.cons (basis (.cu 5 8 10 11 14)) (.cons (basis (.cu 5 8 10 13 14)) (.cons (derived663 v basis) (.cons (derived459 v basis) (.cons (basis (.ca 0 4 9 13 14 15)) .nil))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived665 : CNF.Clause.eval v [(3294,false),(3567,true)] = true :=
  infer_clause
    (.cons (derived656 v basis) (.cons (derived17 v basis) (.cons (derived537 v basis) (.cons (derived662 v basis) (.cons (derived392 v basis) (.cons (basis (.cu 3 6 7 10 12)) (.cons (derived661 v basis) (.cons (derived404 v basis) (.cons (basis (.p10 2 3 5 6)) (.cons (derived522 v basis) (.cons (derived53 v basis) (.cons (basis (.cu 2 3 5 7 8)) (.cons (derived504 v basis) (.cons (derived89 v basis) (.cons (derived4 v basis) (.cons (derived664 v basis) (.cons (derived315 v basis) (.cons (basis (.ca 0 4 9 11 12 13)) (.cons (derived311 v basis) (.cons (derived321 v basis) (.cons (basis (.p11 9 11 12 13)) (.cons (derived449 v basis) (.cons (derived446 v basis) (.cons (basis (.p21 9 11 13 14)) (.cons (basis (.cu 5 7 11 13 14)) .nil)))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived666 : CNF.Clause.eval v [(3567,true)] = true :=
  infer_clause
    (.cons (derived656 v basis) (.cons (derived4 v basis) (.cons (derived17 v basis) (.cons (derived537 v basis) (.cons (derived89 v basis) (.cons (derived474 v basis) (.cons (derived661 v basis) (.cons (derived404 v basis) (.cons (basis (.p10 2 3 5 6)) (.cons (derived522 v basis) (.cons (basis (.p21 3 5 6 9)) (.cons (derived53 v basis) (.cons (basis (.cu 2 3 5 7 8)) (.cons (derived662 v basis) (.cons (derived451 v basis) (.cons (derived392 v basis) (.cons (basis (.cu 3 6 7 10 11)) (.cons (derived665 v basis) (.cons (derived383 v basis) (.cons (derived660 v basis) (.cons (basis (.cu 5 6 7 12 13)) (.cons (basis (.jj 7 13 9 12 8 10)) (.cons (basis (.jj 7 13 9 12 10 11)) (.cons (derived434 v basis) (.cons (basis (.cu 5 8 10 13 14)) (.cons (basis (.ca 0 11 12 13 14 15)) (.cons (derived503 v basis) (.cons (derived524 v basis) (.cons (basis (.jj 3 11 6 9 5 7)) (.cons (basis (.jj 5 11 6 9 8 10)) (.cons (basis (.cu 5 7 11 12 13)) (.cons (basis (.cu 8 10 11 13 14)) (.cons (derived91 v basis) (.cons (derived367 v basis) (.cons (basis (.cu 5 6 7 11 13)) .nil)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived667 : CNF.Clause.eval v [(2526,false)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived436 v basis) .nil))
    (by decide +kernel)

private theorem derived668 : CNF.Clause.eval v [(2221,true),(565,false),(2237,false),(873,false),(70,true),(3021,false),(3294,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived22 v basis) (.cons (derived17 v basis) (.cons (basis (.p10 2 3 5 6)) (.cons (basis (.p21 3 5 6 9)) (.cons (derived52 v basis) (.cons (basis (.cu 3 6 8 11 13)) (.cons (derived503 v basis) (.cons (derived524 v basis) (.cons (derived474 v basis) (.cons (basis (.p00 8 10 11 13)) (.cons (basis (.jj 7 13 9 12 8 10)) (.cons (basis (.jj 5 11 6 9 8 10)) (.cons (basis (.ca 0 4 9 12 13 14)) (.cons (basis (.cu 2 3 5 8 10)) (.cons (basis (.jj 3 11 6 9 5 8)) (.cons (basis (.cu 5 8 11 12 13)) (.cons (basis (.ca 0 4 6 8 11 12)) (.cons (derived425 v basis) (.cons (derived573 v basis) (.cons (basis (.cu 2 3 8 11 13)) .nil))))))))))))))))))))
    (by decide +kernel)

private theorem derived669 : CNF.Clause.eval v [(2219,true),(2221,false),(565,false),(1675,true),(1179,false),(873,false),(70,true),(3021,false)] = true :=
  infer_clause
    (.cons (derived22 v basis) (.cons (derived17 v basis) (.cons (basis (.p10 2 3 5 6)) (.cons (basis (.p21 3 5 6 9)) (.cons (derived503 v basis) (.cons (derived524 v basis) (.cons (derived393 v basis) (.cons (basis (.jj 5 11 6 9 8 10)) (.cons (basis (.cu 2 3 8 10 13)) (.cons (basis (.cu 2 3 5 8 10)) (.cons (derived573 v basis) (.cons (basis (.jj 3 11 6 9 5 8)) (.cons (basis (.ca 0 4 6 8 11 12)) (.cons (basis (.cu 5 8 11 12 13)) .nil))))))))))))))
    (by decide +kernel)

private theorem derived670 : CNF.Clause.eval v [(2749,false),(939,false),(2748,true),(874,false),(70,true)] = true :=
  infer_clause
    (.cons (basis (.cu 3 6 10 11 13)) (.cons (basis (.ca 0 4 6 10 11 12)) (.cons (derived431 v basis) (.cons (basis (.cu 2 3 10 11 13)) .nil))))
    (by decide +kernel)

private theorem derived671 : CNF.Clause.eval v [(855,true),(3038,true),(873,false),(70,true),(3021,false),(3294,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived22 v basis) (.cons (derived52 v basis) (.cons (derived40 v basis) (.cons (derived566 v basis) (.cons (basis (.cu 3 6 8 11 13)) (.cons (derived503 v basis) (.cons (derived524 v basis) (.cons (basis (.cu 3 6 9 11 13)) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (derived17 v basis) (.cons (derived528 v basis) (.cons (derived474 v basis) (.cons (derived385 v basis) (.cons (basis (.jj 3 11 6 9 5 7)) (.cons (basis (.p10 2 3 5 6)) (.cons (basis (.cu 5 7 11 12 13)) (.cons (derived522 v basis) (.cons (derived91 v basis) (.cons (basis (.cu 5 6 7 11 13)) (.cons (basis (.jj 7 14 9 12 11 13)) (.cons (derived556 v basis) (.cons (derived509 v basis) (.cons (derived382 v basis) (.cons (basis (.cu 3 6 9 10 11)) (.cons (derived668 v basis) (.cons (derived669 v basis) (.cons (basis (.cu 8 10 11 12 13)) (.cons (basis (.jj 3 12 6 9 10 11)) (.cons (derived670 v basis) (.cons (derived507 v basis) (.cons (basis (.ca 0 9 10 11 13 14)) (.cons (derived120 v basis) .nil))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived672 : CNF.Clause.eval v [(565,false),(855,false),(566,true)] = true :=
  infer_clause
    (.cons (basis (.p10 2 3 5 6)) (.cons (basis (.cu 2 3 5 7 8)) (.cons (derived522 v basis) (.cons (derived53 v basis) .nil))))
    (by decide +kernel)

private theorem derived673 : CNF.Clause.eval v [(2749,true),(2475,true),(3038,true),(871,false)] = true :=
  infer_clause
    (.cons (basis (.ca 0 9 10 11 13 14)) (.cons (derived507 v basis) (.cons (derived120 v basis) .nil)))
    (by decide +kernel)

private theorem derived674 : CNF.Clause.eval v [(3038,true),(873,false),(70,true),(3021,false),(3294,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived435 v basis) (.cons (derived22 v basis) (.cons (derived17 v basis) (.cons (derived480 v basis) (.cons (basis (.p01 0 5 6 7)) (.cons (derived528 v basis) (.cons (derived52 v basis) (.cons (derived40 v basis) (.cons (derived503 v basis) (.cons (derived524 v basis) (.cons (basis (.cu 3 6 9 11 13)) (.cons (derived572 v basis) (.cons (derived566 v basis) (.cons (basis (.ca 0 5 9 11 13 14)) (.cons (basis (.cu 3 6 8 11 13)) (.cons (derived487 v basis) (.cons (derived671 v basis) (.cons (derived672 v basis) (.cons (derived505 v basis) (.cons (derived469 v basis) (.cons (derived292 v basis) (.cons (derived373 v basis) (.cons (derived377 v basis) (.cons (derived501 v basis) (.cons (derived295 v basis) (.cons (derived479 v basis) (.cons (derived456 v basis) (.cons (derived412 v basis) (.cons (basis (.jj 5 11 9 10 6 8)) (.cons (derived673 v basis) (.cons (basis (.ca 0 5 7 8 10 11)) (.cons (basis (.cu 3 6 10 11 13)) (.cons (basis (.cu 8 10 11 12 13)) (.cons (basis (.ca 0 5 6 10 11 12)) .nil))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived675 : CNF.Clause.eval v [(2765,true),(2476,true),(2748,true),(871,false),(3294,true)] = true :=
  infer_clause
    (.cons (derived485 v basis) (.cons (basis (.ca 0 9 10 12 13 14)) (.cons (basis (.p11 7 10 11 12)) (.cons (derived120 v basis) .nil))))
    (by decide +kernel)

private theorem derived676 : CNF.Clause.eval v [(873,false),(70,true),(3021,false),(3294,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived572 v basis) (.cons (derived474 v basis) (.cons (derived22 v basis) (.cons (derived13 v basis) (.cons (derived17 v basis) (.cons (derived40 v basis) (.cons (derived438 v basis) (.cons (derived32 v basis) (.cons (derived674 v basis) (.cons (basis (.cu 10 11 13 14 15)) (.cons (basis (.cu 8 11 13 14 15)) (.cons (derived441 v basis) (.cons (basis (.p10 10 11 12 13)) (.cons (basis (.p10 8 11 12 13)) (.cons (basis (.jj 7 13 9 12 8 11)) (.cons (derived398 v basis) (.cons (basis (.cu 2 6 8 10 11)) (.cons (derived475 v basis) (.cons (derived112 v basis) (.cons (basis (.ca 0 4 9 12 13 14)) (.cons (derived545 v basis) (.cons (basis (.p11 4 9 10 12)) (.cons (basis (.cu 3 6 9 10 11)) (.cons (basis (.ca 0 5 9 10 11 13)) (.cons (derived423 v basis) (.cons (basis (.ca 4 5 9 12 13 14)) (.cons (basis (.jk 5 12 9 7 8 11)) (.cons (derived501 v basis) (.cons (derived292 v basis) (.cons (basis (.p10 2 3 5 6)) (.cons (basis (.p21 3 5 6 9)) (.cons (basis (.jj 5 12 6 9 8 11)) (.cons (basis (.cu 2 3 5 8 11)) (.cons (derived400 v basis) (.cons (derived675 v basis) (.cons (basis (.cu 5 8 10 12 13)) (.cons (derived494 v basis) (.cons (basis (.jk 4 12 9 6 8 10)) (.cons (basis (.cu 2 3 8 10 11)) (.cons (derived573 v basis) .nil)))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived677 : CNF.Clause.eval v [(2475,true),(1963,false),(2237,false),(1180,true),(2765,false),(2236,true),(2748,true),(2749,true),(871,true),(89,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 2 3 7 10 11)) (.cons (basis (.cu 8 11 13 14 15)) (.cons (derived406 v basis) (.cons (basis (.ca 0 5 9 10 11 13)) (.cons (basis (.jk 9 14 12 10 11 13)) (.cons (basis (.ca 0 4 9 10 11 12)) (.cons (basis (.ca 0 4 9 12 14 15)) (.cons (derived546 v basis) (.cons (basis (.cu 5 6 7 10 11)) (.cons (basis (.cu 6 7 10 12 13)) (.cons (derived295 v basis) (.cons (derived486 v basis) (.cons (basis (.jj 10 15 12 14 11 13)) (.cons (basis (.cu 6 8 11 13 15)) (.cons (basis (.jk 5 12 9 6 8 11)) (.cons (derived553 v basis) (.cons (basis (.ca 0 4 5 9 12 14)) (.cons (basis (.cu 2 3 5 9 10)) (.cons (derived469 v basis) .nil))))))))))))))))))))))
    (by decide +kernel)

private theorem derived678 : CNF.Clause.eval v [(2510,false),(1434,false),(2477,false),(3038,true),(1933,true),(1659,false),(1948,false)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (basis (.jj 7 14 9 12 11 13)) (.cons (basis (.jj 7 14 9 12 8 13)) (.cons (basis (.cu 5 6 7 11 13)) (.cons (basis (.cu 6 8 13 14 15)) (.cons (derived295 v basis) (.cons (basis (.jj 5 13 9 10 6 8)) .nil)))))))
    (by decide +kernel)

private theorem derived679 : CNF.Clause.eval v [(1383,false),(2766,false),(3038,true),(1963,false),(1659,false),(871,true)] = true :=
  infer_clause
    (.cons (basis (.cu 5 6 7 11 13)) (.cons (basis (.cu 5 6 7 10 11)) (.cons (basis (.jj 7 14 10 12 11 13)) (.cons (derived497 v basis) .nil))))
    (by decide +kernel)

private theorem derived680 : CNF.Clause.eval v [(1981,true),(2766,false),(1963,false),(2237,false),(1180,true),(2236,true),(2749,true),(871,true),(1948,false),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived629 v basis) (.cons (basis (.cu 8 11 13 14 15)) (.cons (derived679 v basis) (.cons (derived295 v basis) (.cons (derived406 v basis) (.cons (basis (.jj 7 14 9 12 11 13)) (.cons (basis (.jj 7 14 10 12 11 13)) (.cons (basis (.ca 0 4 9 12 14 15)) (.cons (derived497 v basis) (.cons (basis (.jj 10 15 12 14 11 13)) (.cons (basis (.cu 2 6 7 10 11)) (.cons (basis (.cu 6 8 11 13 15)) (.cons (basis (.jk 5 12 9 6 8 11)) (.cons (derived553 v basis) (.cons (basis (.ca 0 4 5 9 12 14)) (.cons (derived447 v basis) (.cons (derived469 v basis) .nil))))))))))))))))))
    (by decide +kernel)

private theorem derived681 : CNF.Clause.eval v [(2510,true),(1436,true),(615,true),(1113,true)] = true :=
  infer_clause
    (.cons (derived553 v basis) (.cons (basis (.ca 0 4 5 9 12 14)) (.cons (derived447 v basis) (.cons (derived469 v basis) .nil))))
    (by decide +kernel)

private theorem derived682 : CNF.Clause.eval v [(1434,true),(615,true),(2476,true),(1113,true)] = true :=
  infer_clause
    (.cons (derived417 v basis) (.cons (basis (.ca 0 4 5 9 10 12)) (.cons (derived447 v basis) (.cons (derived469 v basis) .nil))))
    (by decide +kernel)

private theorem derived683 : CNF.Clause.eval v [(2765,false),(2236,true),(1418,false),(1931,true),(906,true),(2748,true),(2749,true),(871,true),(89,true),(1948,false),(3294,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived576 v basis) (.cons (basis (.cu 2 3 7 8 13)) (.cons (derived629 v basis) (.cons (derived475 v basis) (.cons (derived406 v basis) (.cons (basis (.cu 5 8 10 12 13)) (.cons (derived494 v basis) (.cons (basis (.ca 0 4 9 12 13 14)) (.cons (basis (.jj 7 13 9 12 8 10)) (.cons (basis (.jj 7 13 9 12 8 11)) (.cons (basis (.jj 7 13 9 12 10 11)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (basis (.cu 8 11 13 14 15)) (.cons (derived677 v basis) (.cons (derived532 v basis) (.cons (derived118 v basis) (.cons (basis (.ca 0 4 9 10 12 14)) (.cons (derived679 v basis) (.cons (derived295 v basis) (.cons (derived680 v basis) (.cons (basis (.cu 2 6 7 11 13)) (.cons (derived682 v basis) (.cons (derived678 v basis) (.cons (basis (.jj 5 11 9 10 6 8)) (.cons (basis (.ca 0 4 9 12 14 15)) (.cons (basis (.cu 6 8 11 13 15)) (.cons (basis (.jj 10 15 12 14 11 13)) .nil))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived684 : CNF.Clause.eval v [(2236,true),(1418,false),(1931,true),(2749,true),(70,true),(3021,false),(3294,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived676 v basis) (.cons (derived430 v basis) (.cons (derived488 v basis) (.cons (derived441 v basis) (.cons (basis (.cu 2 3 8 10 11)) (.cons (basis (.p10 10 11 12 13)) (.cons (derived89 v basis) (.cons (derived17 v basis) (.cons (derived406 v basis) (.cons (derived572 v basis) (.cons (derived474 v basis) (.cons (derived475 v basis) (.cons (derived683 v basis) (.cons (derived485 v basis) (.cons (basis (.p21 9 10 12 13)) (.cons (basis (.ca 4 9 10 12 13 14)) (.cons (basis (.ca 0 9 10 12 13 14)) (.cons (basis (.p11 7 10 11 12)) (.cons (basis (.ca 0 4 9 12 13 14)) (.cons (basis (.ca 4 5 9 12 13 14)) (.cons (derived546 v basis) (.cons (derived425 v basis) (.cons (basis (.jk 5 12 9 7 8 11)) (.cons (basis (.cu 5 6 7 10 11)) (.cons (basis (.cu 2 3 8 11 13)) (.cons (derived501 v basis) (.cons (derived522 v basis) (.cons (derived566 v basis) (.cons (derived197 v basis) (.cons (basis (.cu 6 11 13 14 15)) (.cons (basis (.cu 2 3 5 6 11)) (.cons (basis (.cu 2 3 5 7 8)) (.cons (basis (.p10 6 11 12 13)) (.cons (basis (.jj 5 12 7 10 6 11)) (.cons (derived523 v basis) .nil))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived685 : CNF.Clause.eval v [(2476,true),(1963,false),(3038,true),(2765,true),(1419,true),(3295,true),(1418,false),(871,true),(3021,false),(3294,true),(73,true)] = true :=
  infer_clause
    (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived406 v basis) (.cons (derived503 v basis) (.cons (basis (.p21 9 10 12 13)) (.cons (basis (.ca 4 9 10 12 13 14)) (.cons (basis (.ca 0 9 10 12 13 14)) (.cons (basis (.jk 9 15 14 10 12 13)) (.cons (basis (.ca 0 4 9 12 13 14)) (.cons (derived546 v basis) (.cons (basis (.p11 4 9 11 12)) (.cons (basis (.p10 6 7 10 11)) (.cons (derived391 v basis) (.cons (basis (.cu 6 7 11 12 13)) (.cons (basis (.cu 2 3 5 8 10)) (.cons (derived563 v basis) (.cons (derived469 v basis) (.cons (derived197 v basis) (.cons (basis (.cu 2 3 7 11 13)) (.cons (basis (.ca 0 4 5 9 14 15)) (.cons (derived104 v basis) (.cons (basis (.jk 5 14 9 7 11 13)) .nil))))))))))))))))))))))
    (by decide +kernel)

private theorem derived686 : CNF.Clause.eval v [(1418,false),(1931,true),(2749,true),(70,true),(3021,false),(3294,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived441 v basis) (.cons (derived676 v basis) (.cons (derived89 v basis) (.cons (derived17 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived406 v basis) (.cons (derived684 v basis) (.cons (basis (.cu 8 11 12 13 15)) (.cons (basis (.cu 5 8 11 12 13)) (.cons (basis (.p00 8 10 11 12)) (.cons (basis (.p10 8 11 12 13)) (.cons (basis (.cu 5 8 10 12 13)) (.cons (basis (.cu 8 11 13 14 15)) (.cons (basis (.p21 10 12 13 14)) (.cons (derived507 v basis) (.cons (derived685 v basis) (.cons (derived541 v basis) (.cons (basis (.p11 0 4 9 10)) (.cons (basis (.ca 0 4 9 10 13 14)) (.cons (basis (.ca 0 4 10 11 13 14)) (.cons (basis (.ca 0 4 10 12 13 14)) (.cons (derived107 v basis) (.cons (basis (.cu 6 7 11 12 13)) (.cons (derived529 v basis) (.cons (basis (.cu 2 3 7 11 13)) (.cons (derived426 v basis) (.cons (derived556 v basis) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (derived391 v basis) (.cons (basis (.cu 2 3 5 8 10)) (.cons (derived404 v basis) (.cons (derived469 v basis) (.cons (basis (.cu 3 5 9 10 13)) (.cons (basis (.ca 0 4 5 9 10 14)) .nil))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived687 : CNF.Clause.eval v [(565,true),(2478,true),(2477,false),(1113,true)] = true :=
  infer_clause
    (.cons (derived404 v basis) (.cons (derived469 v basis) (.cons (basis (.cu 3 5 9 10 13)) (.cons (basis (.ca 0 4 5 9 10 14)) .nil))))
    (by decide +kernel)

private theorem derived688 : CNF.Clause.eval v [(2476,false),(2236,false),(2749,true),(566,false),(89,true),(3021,false),(3294,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (basis (.p10 8 11 12 13)) (.cons (basis (.cu 8 11 13 14 15)) (.cons (basis (.p21 10 11 13 14)) (.cons (derived507 v basis) (.cons (basis (.cu 6 8 11 12 13)) (.cons (basis (.cu 8 11 12 13 15)) (.cons (derived17 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived406 v basis) (.cons (derived516 v basis) (.cons (derived541 v basis) (.cons (basis (.p11 0 4 9 10)) (.cons (basis (.ca 0 4 9 10 13 14)) (.cons (basis (.ca 0 4 10 11 13 14)) (.cons (basis (.ca 0 4 10 12 13 14)) (.cons (derived107 v basis) (.cons (derived476 v basis) (.cons (derived445 v basis) (.cons (basis (.cu 6 7 11 12 13)) (.cons (basis (.cu 2 3 6 8 12)) (.cons (derived529 v basis) (.cons (basis (.cu 2 3 7 11 13)) (.cons (derived426 v basis) (.cons (derived556 v basis) (.cons (basis (.ca 0 5 9 11 13 14)) (.cons (basis (.ca 0 4 9 10 14 15)) (.cons (derived687 v basis) (.cons (basis (.cu 2 3 5 9 11)) (.cons (derived87 v basis) (.cons (basis (.jj 5 12 9 10 6 8)) (.cons (derived295 v basis) (.cons (basis (.cu 5 6 7 12 13)) (.cons (basis (.cu 5 6 7 10 11)) (.cons (basis (.jj 7 15 10 14 12 13)) (.cons (derived506 v basis) .nil)))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived689 : CNF.Clause.eval v [(1178,true),(2476,true),(3038,true),(2220,false),(1931,true),(2749,true),(871,true),(1948,false),(73,true)] = true :=
  infer_clause
    (.cons (basis (.p21 10 11 13 14)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived406 v basis) (.cons (basis (.p11 0 4 9 10)) (.cons (basis (.ca 0 4 9 10 13 14)) (.cons (basis (.p11 4 9 10 12)) (.cons (basis (.ca 0 4 9 10 12 14)) (.cons (basis (.ca 0 4 10 11 13 14)) (.cons (basis (.cu 8 10 12 14 15)) (.cons (derived107 v basis) (.cons (derived80 v basis) (.cons (basis (.ca 0 4 9 12 14 15)) (.cons (basis (.cu 2 3 7 8 13)) (.cons (basis (.jj 7 14 9 12 11 13)) (.cons (derived678 v basis) (.cons (basis (.cu 2 6 7 11 13)) (.cons (derived682 v basis) .nil))))))))))))))))))
    (by decide +kernel)

private theorem derived690 : CNF.Clause.eval v [(565,false),(2543,true),(1981,true),(1435,false),(855,false),(3038,true)] = true :=
  infer_clause
    (.cons (basis (.cu 2 3 5 9 11)) (.cons (basis (.cu 2 3 5 7 11)) (.cons (derived564 v basis) (.cons (basis (.jk 5 14 9 7 11 13)) .nil))))
    (by decide +kernel)

private theorem derived691 : CNF.Clause.eval v [(2236,false),(1931,true),(2219,false),(2749,true),(566,false),(89,true),(1948,false),(3021,false),(3294,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived17 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived406 v basis) (.cons (basis (.cu 8 11 12 13 15)) (.cons (basis (.p00 8 10 11 12)) (.cons (basis (.cu 6 8 11 12 13)) (.cons (basis (.p10 8 11 12 13)) (.cons (basis (.p10 6 8 10 11)) (.cons (basis (.cu 8 11 13 14 15)) (.cons (derived507 v basis) (.cons (basis (.cu 2 3 7 10 11)) (.cons (derived688 v basis) (.cons (derived689 v basis) (.cons (derived532 v basis) (.cons (derived546 v basis) (.cons (derived526 v basis) (.cons (basis (.ca 0 9 10 11 13 14)) (.cons (basis (.jk 9 14 12 10 11 13)) (.cons (basis (.cu 5 6 7 10 11)) (.cons (basis (.cu 2 6 7 10 11)) (.cons (basis (.p10 6 7 10 11)) (.cons (basis (.cu 2 3 6 8 13)) (.cons (derived295 v basis) (.cons (derived681 v basis) (.cons (basis (.cu 6 7 11 12 13)) (.cons (basis (.jj 5 11 7 10 6 8)) (.cons (basis (.jj 5 13 9 12 6 8)) (.cons (derived523 v basis) (.cons (basis (.ca 0 4 9 12 13 14)) (.cons (basis (.p30 9 11 12 13)) (.cons (derived563 v basis) (.cons (derived460 v basis) (.cons (basis (.ca 0 5 9 11 13 14)) (.cons (basis (.cu 2 3 7 11 13)) (.cons (basis (.cu 6 7 10 12 13)) (.cons (basis (.jk 9 15 14 10 12 13)) (.cons (derived690 v basis) (.cons (derived469 v basis) (.cons (derived197 v basis) (.cons (basis (.ca 0 4 5 9 14 15)) (.cons (derived104 v basis) (.cons (basis (.jk 5 14 9 7 11 13)) .nil))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived692 : CNF.Clause.eval v [(3038,true),(2236,true),(1931,true),(2748,true),(2749,true),(871,true),(568,false),(89,true),(1948,false),(3294,true),(73,true)] = true :=
  infer_clause
    (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived576 v basis) (.cons (basis (.cu 2 3 7 8 13)) (.cons (derived629 v basis) (.cons (derived475 v basis) (.cons (derived406 v basis) (.cons (derived566 v basis) (.cons (derived507 v basis) (.cons (basis (.p21 10 11 13 14)) (.cons (basis (.cu 2 3 8 11 13)) (.cons (derived425 v basis) (.cons (basis (.ca 0 4 9 12 13 14)) (.cons (basis (.p21 9 10 12 13)) (.cons (derived677 v basis) (.cons (derived532 v basis) (.cons (derived118 v basis) (.cons (basis (.ca 0 4 9 10 12 14)) (.cons (derived680 v basis) (.cons (derived679 v basis) (.cons (basis (.cu 2 6 7 11 13)) (.cons (derived295 v basis) (.cons (derived682 v basis) (.cons (derived678 v basis) (.cons (basis (.jj 5 11 9 10 6 8)) (.cons (basis (.ca 0 4 9 12 14 15)) (.cons (basis (.cu 6 8 11 13 15)) (.cons (basis (.jj 10 15 12 14 11 13)) .nil))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived693 : CNF.Clause.eval v [(1383,false),(856,false),(1660,false),(2236,true)] = true :=
  infer_clause
    (.cons (derived373 v basis) (.cons (basis (.jj 5 12 6 7 8 11)) (.cons (derived505 v basis) (.cons (basis (.cu 2 3 5 8 11)) .nil))))
    (by decide +kernel)

private theorem derived694 : CNF.Clause.eval v [(1931,true),(2749,true),(70,true),(3021,false),(3294,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived676 v basis) (.cons (derived430 v basis) (.cons (derived488 v basis) (.cons (derived441 v basis) (.cons (basis (.cu 2 3 8 10 11)) (.cons (basis (.p10 10 11 12 13)) (.cons (derived89 v basis) (.cons (derived17 v basis) (.cons (derived406 v basis) (.cons (derived572 v basis) (.cons (derived474 v basis) (.cons (derived686 v basis) (.cons (derived691 v basis) (.cons (derived475 v basis) (.cons (derived692 v basis) (.cons (basis (.cu 8 11 13 14 15)) (.cons (basis (.cu 6 11 13 14 15)) (.cons (basis (.jj 7 13 9 12 8 11)) (.cons (basis (.p10 6 11 12 13)) (.cons (basis (.ca 0 4 9 12 13 14)) (.cons (basis (.ca 4 5 9 12 13 14)) (.cons (derived100 v basis) (.cons (basis (.p11 4 9 10 12)) (.cons (derived494 v basis) (.cons (basis (.jk 5 12 9 7 8 11)) (.cons (derived400 v basis) (.cons (derived501 v basis) (.cons (derived693 v basis) (.cons (derived522 v basis) (.cons (derived295 v basis) (.cons (basis (.jk 5 12 9 6 8 11)) (.cons (basis (.cu 2 3 6 8 11)) (.cons (derived526 v basis) (.cons (basis (.cu 6 8 10 12 13)) (.cons (derived485 v basis) (.cons (basis (.ca 0 9 10 12 13 14)) (.cons (basis (.p11 7 10 11 12)) (.cons (derived197 v basis) (.cons (basis (.cu 2 3 5 6 11)) (.cons (basis (.cu 2 3 5 7 8)) (.cons (basis (.jj 5 12 7 10 6 11)) (.cons (derived523 v basis) .nil)))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived695 : CNF.Clause.eval v [(1180,false),(2477,false),(1178,true),(2222,false),(854,false),(888,true),(1113,true),(3021,false),(3294,true),(73,true)] = true :=
  infer_clause
    (.cons (derived503 v basis) (.cons (derived386 v basis) (.cons (basis (.p11 4 9 10 12)) (.cons (basis (.p11 4 9 11 12)) (.cons (derived86 v basis) (.cons (basis (.p21 4 5 9 11)) (.cons (derived577 v basis) (.cons (basis (.ca 0 4 9 10 14 15)) (.cons (derived687 v basis) (.cons (basis (.jj 8 15 10 14 12 13)) (.cons (basis (.cu 2 3 5 9 11)) (.cons (basis (.cu 2 3 5 6 11)) (.cons (basis (.cu 6 11 12 13 15)) (.cons (derived87 v basis) (.cons (basis (.jj 5 12 9 10 6 11)) .nil)))))))))))))))
    (by decide +kernel)

private theorem derived696 : CNF.Clause.eval v [(1931,false),(70,true),(3021,false),(3294,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived676 v basis) (.cons (derived89 v basis) (.cons (derived17 v basis) (.cons (derived406 v basis) (.cons (derived474 v basis) (.cons (derived378 v basis) (.cons (derived3 v basis) (.cons (derived45 v basis) (.cons (derived59 v basis) (.cons (derived119 v basis) (.cons (derived522 v basis) (.cons (derived482 v basis) (.cons (derived79 v basis) (.cons (derived399 v basis) (.cons (derived407 v basis) (.cons (basis (.cu 8 10 13 14 15)) (.cons (basis (.p11 0 4 9 10)) (.cons (basis (.ca 0 4 9 10 13 14)) (.cons (derived695 v basis) (.cons (basis (.ca 0 4 9 12 13 14)) (.cons (derived538 v basis) (.cons (derived86 v basis) (.cons (derived421 v basis) (.cons (basis (.ca 0 4 10 12 13 14)) (.cons (derived516 v basis) (.cons (derived682 v basis) (.cons (basis (.ca 0 4 9 10 12 14)) (.cons (basis (.jj 3 10 5 9 7 8)) (.cons (basis (.cu 8 10 12 14 15)) (.cons (derived404 v basis) (.cons (basis (.ca 0 4 9 12 14 15)) (.cons (basis (.cu 2 3 5 6 11)) (.cons (basis (.jj 8 14 9 12 11 13)) (.cons (basis (.jj 5 13 9 10 6 11)) (.cons (basis (.cu 6 11 13 14 15)) .nil))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived697 : CNF.Clause.eval v [(1178,true),(3038,true),(2475,true),(871,true),(1948,false),(3021,false),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived503 v basis) (.cons (basis (.p01 9 10 11 12)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived406 v basis) (.cons (basis (.ca 0 4 9 10 11 12)) (.cons (basis (.p11 4 9 10 11)) (.cons (basis (.p11 4 9 10 12)) (.cons (basis (.cu 8 10 11 12 13)) (.cons (basis (.cu 7 10 11 12 13)) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (basis (.ca 0 4 9 11 12 14)) (.cons (derived409 v basis) (.cons (derived555 v basis) (.cons (derived560 v basis) (.cons (basis (.cu 10 11 12 14 15)) (.cons (basis (.cu 2 3 7 8 13)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (basis (.ca 0 4 9 12 14 15)) (.cons (basis (.ca 0 4 9 10 13 14)) (.cons (basis (.jj 7 14 9 12 10 13)) (.cons (basis (.jj 7 14 9 12 8 13)) (.cons (basis (.cu 5 6 7 10 13)) (.cons (basis (.cu 2 6 7 10 13)) (.cons (basis (.cu 6 8 13 14 15)) (.cons (derived295 v basis) (.cons (derived327 v basis) (.cons (basis (.jj 5 13 9 10 6 8)) .nil)))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived698 : CNF.Clause.eval v [(1179,true),(3311,false),(2510,true),(1384,true),(1178,false),(2749,false),(566,false),(1948,false),(2492,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (basis (.cu 10 11 13 14 15)) (.cons (derived17 v basis) (.cons (derived406 v basis) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (basis (.ca 0 4 9 11 12 14)) (.cons (derived426 v basis) (.cons (basis (.cu 10 11 12 14 15)) (.cons (basis (.cu 8 11 12 14 15)) (.cons (basis (.jk 7 12 9 8 10 11)) (.cons (derived629 v basis) (.cons (basis (.cu 6 8 10 11 13)) (.cons (basis (.cu 2 6 7 11 13)) (.cons (derived526 v basis) (.cons (derived681 v basis) (.cons (basis (.cu 2 3 6 8 11)) (.cons (basis (.jk 5 12 9 6 8 11)) .nil)))))))))))))))))
    (by decide +kernel)

private theorem derived699 : CNF.Clause.eval v [(2510,true),(1384,true),(906,true),(1180,true),(2749,false),(566,false),(1948,false),(3021,false),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived17 v basis) (.cons (derived465 v basis) (.cons (basis (.cu 10 11 13 14 15)) (.cons (derived697 v basis) (.cons (derived546 v basis) (.cons (basis (.cu 6 7 10 11 13)) (.cons (derived406 v basis) (.cons (derived503 v basis) (.cons (basis (.ca 0 4 9 12 14 15)) (.cons (derived698 v basis) (.cons (basis (.p21 4 5 9 11)) (.cons (derived393 v basis) (.cons (basis (.cu 8 10 11 12 13)) (.cons (basis (.cu 6 8 10 11 13)) (.cons (derived582 v basis) (.cons (derived526 v basis) (.cons (basis (.cu 8 11 12 14 15)) (.cons (basis (.cu 2 3 6 8 11)) (.cons (basis (.jk 5 12 9 6 8 11)) (.cons (derived553 v basis) (.cons (basis (.ca 0 4 5 9 12 14)) (.cons (basis (.cu 2 3 5 9 11)) (.cons (derived469 v basis) .nil))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived700 : CNF.Clause.eval v [(1384,true),(906,true),(2782,true),(1180,true),(2749,false),(566,false),(1948,false),(3021,false),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived17 v basis) (.cons (derived465 v basis) (.cons (basis (.cu 10 11 13 14 15)) (.cons (derived697 v basis) (.cons (derived546 v basis) (.cons (basis (.cu 6 7 10 11 13)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived407 v basis) (.cons (basis (.cu 2 3 7 8 13)) (.cons (derived406 v basis) (.cons (derived503 v basis) (.cons (derived699 v basis) (.cons (basis (.jj 7 14 9 12 10 13)) (.cons (basis (.jj 7 14 9 12 8 13)) (.cons (basis (.cu 2 3 7 10 13)) (.cons (basis (.cu 2 6 7 10 13)) (.cons (basis (.cu 6 8 13 14 15)) (.cons (derived395 v basis) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (basis (.jj 5 13 9 11 6 8)) (.cons (derived521 v basis) (.cons (basis (.ca 0 4 5 9 11 12)) (.cons (derived447 v basis) (.cons (derived469 v basis) .nil))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived701 : CNF.Clause.eval v [(1179,true),(3311,false),(1383,false),(3038,true),(871,true),(2492,true),(73,true)] = true :=
  infer_clause
    (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (basis (.ca 0 4 9 11 12 14)) (.cons (derived426 v basis) (.cons (basis (.cu 8 11 12 14 15)) (.cons (basis (.cu 5 6 7 11 13)) (.cons (derived629 v basis) .nil))))))
    (by decide +kernel)

private theorem derived702 : CNF.Clause.eval v [(1180,true),(70,true),(3021,false),(3294,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived676 v basis) (.cons (derived89 v basis) (.cons (derived17 v basis) (.cons (derived474 v basis) (.cons (derived696 v basis) (.cons (derived694 v basis) (.cons (derived465 v basis) (.cons (basis (.cu 10 11 13 14 15)) (.cons (derived697 v basis) (.cons (derived546 v basis) (.cons (derived430 v basis) (.cons (derived488 v basis) (.cons (derived503 v basis) (.cons (basis (.ca 0 4 9 12 13 14)) (.cons (derived473 v basis) (.cons (basis (.jj 7 13 9 12 8 10)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (basis (.cu 2 3 8 10 13)) (.cons (derived700 v basis) (.cons (derived295 v basis) (.cons (basis (.cu 5 6 7 12 13)) (.cons (basis (.cu 5 6 7 10 13)) (.cons (derived458 v basis) (.cons (basis (.jj 7 14 9 12 10 13)) (.cons (basis (.ca 0 4 9 12 14 15)) (.cons (derived701 v basis) (.cons (derived410 v basis) (.cons (derived393 v basis) (.cons (basis (.cu 5 6 7 11 13)) (.cons (basis (.cu 8 10 11 13 15)) (.cons (basis (.jj 7 15 12 14 11 13)) .nil))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived703 : CNF.Clause.eval v [(70,true),(3021,false),(3294,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived503 v basis) (.cons (derived474 v basis) (.cons (derived676 v basis) (.cons (derived430 v basis) (.cons (derived89 v basis) (.cons (derived488 v basis) (.cons (derived17 v basis) (.cons (derived38 v basis) (.cons (derived406 v basis) (.cons (derived93 v basis) (.cons (derived696 v basis) (.cons (derived694 v basis) (.cons (derived465 v basis) (.cons (basis (.cu 10 11 13 14 15)) (.cons (derived566 v basis) (.cons (basis (.cu 2 3 8 11 13)) (.cons (derived697 v basis) (.cons (derived546 v basis) (.cons (basis (.cu 6 7 10 11 13)) (.cons (derived702 v basis) (.cons (basis (.p11 4 9 11 12)) (.cons (derived425 v basis) (.cons (derived410 v basis) (.cons (basis (.p21 4 5 9 11)) (.cons (derived395 v basis) (.cons (basis (.cu 5 8 11 12 13)) (.cons (basis (.cu 6 8 11 12 13)) (.cons (basis (.p10 2 3 7 10)) (.cons (derived391 v basis) (.cons (derived534 v basis) (.cons (basis (.cu 2 3 10 11 13)) (.cons (basis (.cu 2 3 6 8 10)) (.cons (derived424 v basis) (.cons (basis (.cu 8 10 11 12 13)) (.cons (basis (.jk 5 11 9 6 8 10)) (.cons (derived295 v basis) (.cons (derived373 v basis) (.cons (basis (.jj 5 11 6 7 8 10)) (.cons (derived505 v basis) (.cons (basis (.cu 2 3 5 8 10)) .nil)))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived704 : CNF.Clause.eval v [(2749,false),(1383,false),(1180,false),(871,true),(3021,false)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived373 v basis) (.cons (derived505 v basis) (.cons (derived59 v basis) (.cons (derived503 v basis) (.cons (basis (.p11 4 9 11 12)) (.cons (derived410 v basis) (.cons (derived22 v basis) (.cons (derived430 v basis) (.cons (derived488 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived465 v basis) (.cons (basis (.cu 10 11 13 14 15)) (.cons (basis (.p11 4 9 10 11)) (.cons (derived566 v basis) (.cons (derived546 v basis) (.cons (basis (.cu 2 3 8 11 13)) (.cons (basis (.cu 6 7 10 11 13)) (.cons (derived425 v basis) (.cons (derived395 v basis) (.cons (basis (.cu 5 8 11 12 13)) (.cons (basis (.p10 2 3 7 10)) (.cons (derived391 v basis) (.cons (basis (.cu 2 3 10 11 13)) (.cons (basis (.cu 2 3 5 8 10)) (.cons (derived424 v basis) (.cons (basis (.jj 5 11 6 7 8 10)) (.cons (basis (.cu 8 10 11 12 13)) .nil)))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived705 : CNF.Clause.eval v [(3038,true),(1383,false),(1180,false),(871,true),(3021,false),(73,true)] = true :=
  infer_clause
    (.cons (derived704 v basis) (.cons (derived100 v basis) (.cons (basis (.cu 5 6 7 12 13)) (.cons (derived59 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived503 v basis) (.cons (basis (.p11 4 9 11 12)) (.cons (derived410 v basis) (.cons (basis (.cu 6 7 11 12 13)) (.cons (derived563 v basis) (.cons (basis (.cu 2 3 7 11 13)) (.cons (derived22 v basis) (.cons (derived430 v basis) (.cons (derived488 v basis) (.cons (derived566 v basis) (.cons (derived507 v basis) (.cons (derived556 v basis) (.cons (basis (.cu 2 3 8 11 13)) (.cons (basis (.cu 5 6 7 10 11)) (.cons (derived425 v basis) (.cons (derived546 v basis) (.cons (derived506 v basis) (.cons (basis (.cu 8 11 12 13 15)) (.cons (basis (.ca 0 4 9 10 14 15)) (.cons (basis (.jj 7 15 10 14 12 13)) .nil))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived706 : CNF.Clause.eval v [(1383,false),(1180,false),(3021,false),(3294,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived703 v basis) (.cons (derived537 v basis) (.cons (derived17 v basis) (.cons (derived100 v basis) (.cons (derived22 v basis) (.cons (derived430 v basis) (.cons (derived488 v basis) (.cons (derived381 v basis) (.cons (derived59 v basis) (.cons (derived540 v basis) (.cons (derived704 v basis) (.cons (derived441 v basis) (.cons (basis (.cu 2 3 8 10 11)) (.cons (derived494 v basis) (.cons (basis (.p00 8 10 12 13)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (derived705 v basis) (.cons (basis (.cu 8 11 13 14 15)) (.cons (basis (.p10 8 11 12 13)) (.cons (derived398 v basis) (.cons (derived693 v basis) (.cons (basis (.ca 0 4 9 10 13 14)) (.cons (derived400 v basis) (.cons (derived546 v basis) (.cons (basis (.cu 5 8 10 12 13)) (.cons (basis (.cu 5 6 7 10 12)) (.cons (derived485 v basis) .nil))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived707 : CNF.Clause.eval v [(1931,true),(872,true),(1724,true),(2236,true),(2220,false),(2748,true),(854,false),(1436,false),(1180,false),(3294,true)] = true :=
  infer_clause
    (.cons (derived475 v basis) (.cons (basis (.jk 5 12 9 7 8 11)) (.cons (basis (.p11 4 9 10 12)) (.cons (derived501 v basis) (.cons (derived526 v basis) (.cons (basis (.cu 6 8 10 12 13)) (.cons (derived485 v basis) (.cons (basis (.ca 0 9 10 12 13 14)) (.cons (basis (.p11 7 10 11 12)) (.cons (derived197 v basis) (.cons (basis (.cu 2 3 5 6 11)) (.cons (basis (.cu 2 3 5 7 8)) (.cons (basis (.jj 5 12 7 10 6 11)) (.cons (derived523 v basis) .nil))))))))))))))
    (by decide +kernel)

private theorem derived708 : CNF.Clause.eval v [(888,true),(1180,false),(3021,false),(3294,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived706 v basis) (.cons (derived522 v basis) (.cons (derived703 v basis) (.cons (derived537 v basis) (.cons (derived17 v basis) (.cons (derived406 v basis) (.cons (derived482 v basis) (.cons (derived79 v basis) (.cons (derived407 v basis) (.cons (basis (.cu 8 10 13 14 15)) (.cons (derived695 v basis) (.cons (basis (.ca 0 4 9 10 13 14)) .nil)))))))))))))
    (by decide +kernel)

private theorem derived709 : CNF.Clause.eval v [(1178,true),(2782,true),(2748,true),(1931,true),(1384,true),(1981,true),(1435,false),(1180,false),(1113,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (basis (.ca 0 4 9 10 11 12)) (.cons (basis (.ca 0 4 9 10 13 14)) (.cons (derived584 v basis) (.cons (derived398 v basis) (.cons (basis (.cu 8 11 13 14 15)) (.cons (derived556 v basis) (.cons (derived687 v basis) (.cons (derived87 v basis) (.cons (basis (.cu 2 3 5 9 11)) .nil))))))))))
    (by decide +kernel)

private theorem derived710 : CNF.Clause.eval v [(2237,false),(1658,false),(1178,false),(2749,true),(1384,true),(1981,true),(1180,false),(568,false),(567,false),(1113,true),(3021,false)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived541 v basis) (.cons (derived532 v basis) (.cons (derived503 v basis) (.cons (basis (.p11 4 9 11 12)) (.cons (basis (.p21 4 5 9 11)) (.cons (basis (.cu 8 11 13 14 15)) (.cons (basis (.cu 2 3 8 11 13)) (.cons (derived507 v basis) (.cons (basis (.ca 0 9 10 11 13 14)) (.cons (derived425 v basis) (.cons (basis (.cu 2 3 7 10 11)) (.cons (basis (.cu 8 11 12 13 15)) (.cons (basis (.cu 6 8 11 12 13)) (.cons (derived460 v basis) (.cons (basis (.jj 5 11 7 10 6 8)) (.cons (basis (.cu 6 7 10 12 13)) (.cons (derived523 v basis) (.cons (basis (.jk 9 15 14 10 12 13)) (.cons (derived690 v basis) (.cons (derived469 v basis) (.cons (derived197 v basis) (.cons (basis (.ca 0 4 5 9 14 15)) (.cons (derived104 v basis) (.cons (basis (.jk 5 14 9 7 11 13)) .nil)))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived711 : CNF.Clause.eval v [(2749,true),(1180,false),(3021,false),(3294,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived708 v basis) (.cons (derived154 v basis) (.cons (derived540 v basis) (.cons (derived119 v basis) (.cons (derived706 v basis) (.cons (derived295 v basis) (.cons (derived522 v basis) (.cons (derived703 v basis) (.cons (derived537 v basis) (.cons (derived17 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived503 v basis) (.cons (basis (.p11 4 9 11 12)) (.cons (derived410 v basis) (.cons (basis (.cu 6 7 11 12 13)) (.cons (derived563 v basis) (.cons (basis (.cu 2 3 7 11 13)) (.cons (derived406 v basis) (.cons (basis (.p21 4 5 9 11)) (.cons (derived498 v basis) (.cons (basis (.ca 4 5 9 12 13 14)) (.cons (derived22 v basis) (.cons (derived430 v basis) (.cons (derived488 v basis) (.cons (derived441 v basis) (.cons (basis (.p10 10 11 12 13)) (.cons (basis (.cu 2 3 8 10 11)) (.cons (derived494 v basis) (.cons (basis (.p00 8 10 12 13)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (derived709 v basis) (.cons (derived546 v basis) (.cons (derived710 v basis) (.cons (basis (.p10 8 11 12 13)) (.cons (derived566 v basis) (.cons (basis (.jk 5 12 9 6 8 11)) (.cons (basis (.cu 6 11 13 14 15)) (.cons (basis (.cu 2 3 6 8 11)) (.cons (basis (.p10 6 11 12 13)) (.cons (derived707 v basis) .nil))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived712 : CNF.Clause.eval v [(1180,false),(3021,false),(3294,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived703 v basis) (.cons (derived537 v basis) (.cons (derived17 v basis) (.cons (derived22 v basis) (.cons (derived430 v basis) (.cons (derived488 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived406 v basis) (.cons (derived503 v basis) (.cons (basis (.p11 4 9 11 12)) (.cons (basis (.p21 4 5 9 11)) (.cons (derived706 v basis) (.cons (derived295 v basis) (.cons (derived708 v basis) (.cons (derived119 v basis) (.cons (derived711 v basis) (.cons (derived465 v basis) (.cons (basis (.cu 10 11 13 14 15)) (.cons (basis (.p11 4 9 10 11)) (.cons (derived566 v basis) (.cons (derived546 v basis) (.cons (basis (.cu 2 3 8 11 13)) (.cons (basis (.cu 6 7 10 11 13)) (.cons (derived425 v basis) (.cons (derived395 v basis) (.cons (basis (.cu 6 8 11 12 13)) (.cons (basis (.p10 2 3 7 10)) (.cons (derived534 v basis) (.cons (basis (.cu 2 3 10 11 13)) (.cons (basis (.cu 2 3 6 8 10)) (.cons (derived424 v basis) (.cons (basis (.jk 5 11 9 6 8 10)) (.cons (basis (.cu 8 10 11 12 13)) .nil)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived713 : CNF.Clause.eval v [(2749,false),(1658,false),(3038,true),(906,true),(2782,true),(1997,false),(1180,true),(566,false),(3021,false),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived17 v basis) (.cons (derived512 v basis) (.cons (derived503 v basis) (.cons (derived700 v basis) (.cons (derived295 v basis) (.cons (basis (.cu 5 6 7 12 13)) (.cons (basis (.cu 5 6 7 10 13)) (.cons (derived458 v basis) (.cons (basis (.jj 7 14 9 12 10 13)) (.cons (basis (.ca 0 4 9 12 14 15)) (.cons (derived701 v basis) (.cons (derived410 v basis) (.cons (derived393 v basis) (.cons (basis (.cu 5 6 7 11 13)) (.cons (basis (.cu 8 10 11 13 15)) (.cons (basis (.jj 7 15 12 14 11 13)) .nil))))))))))))))))
    (by decide +kernel)

private theorem derived714 : CNF.Clause.eval v [(1178,false),(2237,false),(2509,false),(1180,true),(566,false),(3021,false),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (basis (.cu 8 11 13 14 15)) (.cons (derived17 v basis) (.cons (derived22 v basis) (.cons (derived430 v basis) (.cons (derived488 v basis) (.cons (derived512 v basis) (.cons (basis (.jj 7 13 9 12 8 10)) (.cons (basis (.cu 2 3 8 10 13)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (derived473 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived406 v basis) (.cons (derived532 v basis) (.cons (derived541 v basis) (.cons (derived546 v basis) (.cons (basis (.p21 9 10 12 13)) (.cons (basis (.cu 6 7 10 12 13)) (.cons (derived713 v basis) (.cons (derived441 v basis) (.cons (basis (.jj 7 13 9 12 10 11)) (.cons (basis (.jk 9 14 12 10 11 13)) (.cons (basis (.cu 2 3 7 10 11)) (.cons (basis (.cu 5 6 7 10 11)) (.cons (basis (.cu 2 6 7 10 11)) (.cons (basis (.ca 0 4 9 12 14 15)) (.cons (derived486 v basis) (.cons (derived295 v basis) (.cons (derived681 v basis) (.cons (basis (.jj 10 15 12 14 11 13)) (.cons (basis (.cu 8 10 12 14 15)) (.cons (basis (.cu 6 8 11 13 15)) (.cons (basis (.p00 8 10 11 12)) (.cons (basis (.jk 5 12 9 6 8 11)) .nil)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived715 : CNF.Clause.eval v [(2510,true),(615,true),(1384,true),(2749,true),(1178,true),(1931,true),(2509,false),(1180,true),(566,false),(3021,false),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived17 v basis) (.cons (derived512 v basis) (.cons (basis (.jj 7 13 9 12 8 11)) (.cons (basis (.cu 8 11 13 14 15)) (.cons (basis (.p11 0 4 9 10)) (.cons (basis (.ca 0 4 10 11 13 14)) (.cons (derived406 v basis) (.cons (basis (.ca 0 4 9 12 14 15)) (.cons (derived681 v basis) (.cons (basis (.jj 5 13 9 12 6 8)) (.cons (basis (.cu 2 3 6 8 13)) (.cons (derived476 v basis) (.cons (basis (.cu 6 8 11 13 15)) (.cons (basis (.cu 6 8 11 12 13)) (.cons (basis (.jj 10 15 12 14 11 13)) (.cons (derived475 v basis) (.cons (basis (.ca 0 4 9 10 12 14)) .nil))))))))))))))))))
    (by decide +kernel)

private theorem derived716 : CNF.Clause.eval v [(615,true),(1384,true),(2749,true),(2477,false),(1178,true),(1931,true),(1180,true),(566,false),(3021,false),(3294,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived17 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.ca 0 4 9 12 13 14)) (.cons (derived512 v basis) (.cons (basis (.jj 7 13 9 12 8 11)) (.cons (basis (.cu 8 11 13 14 15)) (.cons (basis (.p11 0 4 9 10)) (.cons (basis (.ca 0 4 10 11 13 14)) (.cons (derived80 v basis) (.cons (basis (.cu 2 3 7 8 13)) (.cons (derived107 v basis) (.cons (basis (.cu 6 7 11 12 13)) (.cons (derived406 v basis) (.cons (derived715 v basis) (.cons (basis (.jj 7 14 9 12 11 13)) (.cons (derived678 v basis) (.cons (basis (.cu 2 3 7 11 13)) (.cons (derived682 v basis) (.cons (derived529 v basis) (.cons (derived516 v basis) (.cons (basis (.ca 0 4 10 12 13 14)) .nil)))))))))))))))))))))))
    (by decide +kernel)

private theorem derived717 : CNF.Clause.eval v [(615,false),(1659,false),(1963,false),(1178,true),(3038,true),(1997,false),(871,true),(3294,true),(73,true)] = true :=
  infer_clause
    (.cons (basis (.p11 0 4 9 10)) (.cons (basis (.cu 2 6 7 11 13)) (.cons (basis (.cu 2 6 7 12 13)) (.cons (basis (.cu 2 6 7 10 11)) (.cons (derived445 v basis) (.cons (derived497 v basis) (.cons (basis (.ca 0 4 10 12 13 14)) (.cons (basis (.jj 7 14 10 12 11 13)) (.cons (derived516 v basis) (.cons (basis (.ca 0 4 9 10 12 14)) .nil))))))))))
    (by decide +kernel)

private theorem derived718 : CNF.Clause.eval v [(1931,true),(3021,false),(3294,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived703 v basis) (.cons (derived537 v basis) (.cons (derived17 v basis) (.cons (derived512 v basis) (.cons (derived712 v basis) (.cons (basis (.ca 0 4 9 12 13 14)) (.cons (basis (.jj 7 13 9 12 8 10)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (derived473 v basis) (.cons (basis (.jj 7 13 9 12 8 11)) (.cons (basis (.cu 8 11 13 14 15)) (.cons (derived714 v basis) (.cons (basis (.p11 0 4 9 10)) (.cons (derived697 v basis) (.cons (basis (.ca 0 4 9 10 13 14)) (.cons (derived465 v basis) (.cons (derived428 v basis) (.cons (basis (.ca 0 4 10 11 13 14)) (.cons (derived107 v basis) (.cons (derived717 v basis) (.cons (derived716 v basis) (.cons (derived295 v basis) (.cons (basis (.cu 5 6 7 12 13)) (.cons (derived679 v basis) (.cons (derived445 v basis) (.cons (basis (.ca 0 4 9 10 12 14)) (.cons (basis (.ca 0 4 10 12 13 14)) (.cons (derived516 v basis) .nil)))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived719 : CNF.Clause.eval v [(3021,false),(3294,true),(73,true),(1930,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived703 v basis) (.cons (derived537 v basis) (.cons (derived17 v basis) (.cons (derived512 v basis) (.cons (derived406 v basis) (.cons (derived378 v basis) (.cons (derived712 v basis) (.cons (basis (.ca 0 4 9 12 13 14)) (.cons (derived538 v basis) (.cons (basis (.jj 7 13 9 12 8 10)) (.cons (derived86 v basis) (.cons (basis (.cu 8 10 13 14 15)) (.cons (derived718 v basis) (.cons (derived3 v basis) (.cons (derived45 v basis) (.cons (derived59 v basis) (.cons (derived119 v basis) (.cons (derived522 v basis) (.cons (derived399 v basis) (.cons (derived407 v basis) (.cons (derived421 v basis) (.cons (basis (.p11 0 4 9 10)) (.cons (basis (.ca 0 4 9 10 13 14)) (.cons (basis (.ca 0 4 10 12 13 14)) (.cons (derived516 v basis) (.cons (basis (.ca 0 4 9 10 12 14)) (.cons (derived682 v basis) (.cons (basis (.cu 8 10 12 14 15)) (.cons (basis (.jj 3 10 5 9 7 8)) (.cons (basis (.ca 0 4 9 12 14 15)) (.cons (derived404 v basis) (.cons (basis (.jj 8 14 9 12 11 13)) (.cons (basis (.cu 2 3 5 6 11)) (.cons (basis (.cu 6 11 13 14 15)) (.cons (basis (.jj 5 13 9 10 6 11)) .nil))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived720 : CNF.Clause.eval v [(871,true),(2477,false),(1212,false),(2493,false),(1178,true),(1997,false),(3021,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived224 v basis) (.cons (derived376 v basis) (.cons (derived512 v basis) (.cons (derived38 v basis) (.cons (derived406 v basis) (.cons (derived405 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 2 6 7 12 13)) (.cons (basis (.cu 5 6 7 12 13)) (.cons (derived327 v basis) (.cons (derived522 v basis) (.cons (basis (.cu 3 5 9 10 13)) (.cons (derived246 v basis) (.cons (derived404 v basis) .nil)))))))))))))))
    (by decide +kernel)

private theorem derived721 : CNF.Clause.eval v [(1178,true),(1997,false),(3294,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived719 v basis) (.cons (derived224 v basis) (.cons (derived376 v basis) (.cons (derived397 v basis) (.cons (basis (.p21 11 12 13 14)) (.cons (basis (.p01 4 9 10 11)) (.cons (basis (.p11 0 4 9 11)) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (basis (.ca 0 4 11 12 13 14)) (.cons (derived560 v basis) (.cons (basis (.cu 8 10 13 14 15)) (.cons (basis (.ca 0 4 9 10 13 14)) (.cons (derived720 v basis) (.cons (derived17 v basis) (.cons (derived537 v basis) (.cons (derived89 v basis) (.cons (derived374 v basis) (.cons (basis (.cu 3 6 9 10 13)) .nil)))))))))))))))))))
    (by decide +kernel)

private theorem derived722 : CNF.Clause.eval v [(566,true),(2509,false),(3021,true),(3294,true),(1930,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived224 v basis) (.cons (derived376 v basis) (.cons (derived262 v basis) (.cons (derived537 v basis) (.cons (derived89 v basis) (.cons (derived94 v basis) (.cons (derived474 v basis) (.cons (derived572 v basis) (.cons (derived500 v basis) (.cons (derived374 v basis) (.cons (derived13 v basis) (.cons (basis (.jj 7 13 9 12 8 10)) (.cons (basis (.ca 0 9 11 12 13 14)) (.cons (basis (.cu 3 6 9 10 13)) (.cons (derived438 v basis) (.cons (basis (.cu 8 10 13 14 15)) (.cons (basis (.cu 3 6 9 11 12)) (.cons (basis (.ca 0 5 9 10 13 14)) (.cons (derived415 v basis) (.cons (derived495 v basis) (.cons (derived423 v basis) (.cons (derived514 v basis) (.cons (basis (.cu 2 6 7 10 13)) (.cons (derived98 v basis) (.cons (basis (.cu 5 7 10 11 12)) (.cons (basis (.jj 3 10 6 9 5 7)) (.cons (derived672 v basis) (.cons (derived404 v basis) (.cons (derived505 v basis) (.cons (derived469 v basis) (.cons (basis (.cu 3 5 9 12 13)) (.cons (derived373 v basis) (.cons (derived377 v basis) (.cons (derived571 v basis) (.cons (derived456 v basis) .nil))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived723 : CNF.Clause.eval v [(2509,false),(3294,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived719 v basis) (.cons (basis (.p21 11 12 13 14)) (.cons (derived477 v basis) (.cons (derived108 v basis) (.cons (derived566 v basis) (.cons (derived224 v basis) (.cons (derived227 v basis) (.cons (derived262 v basis) (.cons (derived578 v basis) (.cons (derived473 v basis) (.cons (derived721 v basis) (.cons (derived541 v basis) (.cons (basis (.p21 9 10 12 13)) (.cons (derived722 v basis) (.cons (derived17 v basis) (.cons (derived22 v basis) (.cons (derived38 v basis) (.cons (derived406 v basis) (.cons (derived410 v basis) (.cons (derived546 v basis) (.cons (derived430 v basis) (.cons (derived93 v basis) (.cons (basis (.p11 0 4 9 11)) (.cons (derived488 v basis) (.cons (basis (.ca 0 4 11 12 13 14)) (.cons (derived405 v basis) (.cons (basis (.cu 2 6 7 12 13)) (.cons (basis (.cu 5 6 7 12 13)) (.cons (derived241 v basis) .nil))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived724 : CNF.Clause.eval v [(1178,false),(1658,false),(1383,true),(615,true),(566,false),(3294,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived719 v basis) (.cons (derived262 v basis) (.cons (basis (.p10 6 7 10 11)) (.cons (derived295 v basis) (.cons (derived17 v basis) (.cons (derived22 v basis) (.cons (derived430 v basis) (.cons (derived488 v basis) (.cons (derived723 v basis) (.cons (basis (.ca 0 4 9 12 13 14)) (.cons (derived410 v basis) (.cons (basis (.p11 4 9 11 12)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived406 v basis) (.cons (basis (.p21 11 12 13 14)) (.cons (derived477 v basis) (.cons (derived108 v basis) (.cons (derived566 v basis) (.cons (derived224 v basis) (.cons (derived227 v basis) (.cons (derived578 v basis) (.cons (derived541 v basis) (.cons (derived241 v basis) (.cons (derived485 v basis) (.cons (basis (.jk 9 14 11 10 12 13)) (.cons (basis (.cu 2 3 7 10 12)) (.cons (derived236 v basis) (.cons (basis (.ca 0 4 9 11 14 15)) (.cons (derived562 v basis) (.cons (derived447 v basis) (.cons (derived251 v basis) (.cons (derived548 v basis) (.cons (basis (.jj 5 12 9 11 6 8)) .nil)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived725 : CNF.Clause.eval v [(1178,true),(854,false),(615,true),(2493,false),(567,false),(1113,true),(1948,false),(1180,false),(3021,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived224 v basis) (.cons (derived376 v basis) (.cons (derived327 v basis) (.cons (basis (.p11 4 9 10 12)) (.cons (derived246 v basis) (.cons (basis (.cu 3 5 9 10 12)) (.cons (derived404 v basis) .nil))))))))
    (by decide +kernel)

private theorem derived726 : CNF.Clause.eval v [(1383,true),(615,true),(566,false),(3294,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived719 v basis) (.cons (basis (.p21 11 12 13 14)) (.cons (derived262 v basis) (.cons (derived17 v basis) (.cons (derived410 v basis) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived406 v basis) (.cons (derived512 v basis) (.cons (derived723 v basis) (.cons (basis (.ca 0 4 9 12 13 14)) (.cons (derived522 v basis) (.cons (derived725 v basis) (.cons (derived546 v basis) (.cons (derived724 v basis) .nil)))))))))))))))))
    (by decide +kernel)

private theorem derived727 : CNF.Clause.eval v [(1383,false),(2220,false),(1660,false),(1179,true),(1982,false),(871,true),(2475,true),(3294,true),(73,true)] = true :=
  infer_clause
    (.cons (basis (.cu 5 6 7 12 13)) (.cons (derived544 v basis) (.cons (basis (.ca 0 4 9 11 14 15)) (.cons (basis (.jj 7 15 11 14 12 13)) (.cons (basis (.cu 8 10 12 13 15)) (.cons (derived485 v basis) (.cons (basis (.cu 5 6 7 10 12)) (.cons (derived555 v basis) (.cons (derived546 v basis) (.cons (basis (.jj 7 14 10 11 12 13)) (.cons (basis (.ca 0 4 9 10 11 14)) .nil)))))))))))
    (by decide +kernel)

private theorem derived728 : CNF.Clause.eval v [(566,false),(3294,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived723 v basis) (.cons (basis (.ca 0 4 9 12 13 14)) (.cons (derived719 v basis) (.cons (derived224 v basis) (.cons (derived376 v basis) (.cons (derived262 v basis) (.cons (derived17 v basis) (.cons (derived406 v basis) (.cons (derived418 v basis) (.cons (derived410 v basis) (.cons (derived100 v basis) (.cons (basis (.p11 4 9 11 12)) (.cons (derived570 v basis) (.cons (derived727 v basis) (.cons (derived295 v basis) (.cons (derived726 v basis) (.cons (derived12 v basis) (.cons (derived19 v basis) (.cons (derived35 v basis) (.cons (basis (.cu 2 6 7 12 13)) (.cons (derived540 v basis) (.cons (basis (.cu 2 6 8 12 13)) (.cons (basis (.cu 2 6 8 10 12)) (.cons (derived544 v basis) (.cons (basis (.jj 5 12 9 11 6 8)) (.cons (derived236 v basis) (.cons (basis (.ca 0 4 9 11 14 15)) (.cons (derived548 v basis) (.cons (basis (.ca 0 4 5 9 11 14)) (.cons (basis (.cu 2 3 5 9 10)) (.cons (derived95 v basis) (.cons (basis (.p21 4 5 9 10)) (.cons (basis (.ca 4 5 6 8 10 11)) (.cons (basis (.ca 0 4 9 10 11 14)) (.cons (basis (.cu 8 10 11 14 15)) .nil))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived729 : CNF.Clause.eval v [(3294,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived719 v basis) (.cons (derived224 v basis) (.cons (basis (.p21 11 12 13 14)) (.cons (derived262 v basis) (.cons (derived376 v basis) (.cons (derived728 v basis) (.cons (derived537 v basis) (.cons (derived89 v basis) (.cons (derived94 v basis) (.cons (derived572 v basis) (.cons (derived500 v basis) (.cons (derived374 v basis) (.cons (derived7 v basis) (.cons (derived13 v basis) (.cons (basis (.ca 0 9 11 12 13 14)) (.cons (basis (.cu 3 6 9 10 13)) (.cons (derived540 v basis) (.cons (derived438 v basis) (.cons (derived369 v basis) (.cons (derived570 v basis) (.cons (basis (.cu 3 6 9 11 12)) (.cons (derived415 v basis) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (basis (.p00 8 10 12 13)) (.cons (derived495 v basis) (.cons (basis (.cu 8 10 13 14 15)) (.cons (derived514 v basis) (.cons (basis (.ca 0 5 9 10 13 14)) (.cons (basis (.cu 2 6 7 10 13)) (.cons (derived423 v basis) (.cons (derived98 v basis) (.cons (basis (.cu 5 7 10 11 12)) (.cons (basis (.jj 3 10 6 9 5 7)) (.cons (derived672 v basis) (.cons (derived404 v basis) (.cons (derived505 v basis) (.cons (derived469 v basis) (.cons (basis (.cu 3 5 9 11 13)) (.cons (derived373 v basis) (.cons (derived377 v basis) (.cons (derived443 v basis) (.cons (derived456 v basis) .nil)))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived730 : CNF.Clause.eval v [(566,true),(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived667 v basis) (.cons (derived666 v basis) (.cons (derived729 v basis) (.cons (basis (.cu 10 12 13 14 15)) (.cons (derived414 v basis) (.cons (basis (.cu 11 12 13 14 15)) (.cons (derived262 v basis) (.cons (basis (.cu 8 12 13 14 15)) (.cons (derived537 v basis) (.cons (derived94 v basis) (.cons (derived446 v basis) (.cons (derived158 v basis) (.cons (basis (.cu 7 11 13 14 15)) .nil)))))))))))))
    (by decide +kernel)

private theorem derived731 : CNF.Clause.eval v [(1930,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived729 v basis) (.cons (basis (.cu 11 12 13 14 15)) (.cons (basis (.cu 8 12 13 14 15)) (.cons (derived224 v basis) (.cons (derived262 v basis) (.cons (derived376 v basis) (.cons (derived730 v basis) (.cons (derived17 v basis) (.cons (derived512 v basis) (.cons (derived38 v basis) (.cons (derived406 v basis) (.cons (derived557 v basis) (.cons (derived410 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 7 11 13 14 15)) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (derived491 v basis) (.cons (derived381 v basis) (.cons (derived12 v basis) (.cons (derived154 v basis) (.cons (derived522 v basis) (.cons (derived327 v basis) (.cons (derived407 v basis) (.cons (basis (.jj 3 10 5 9 7 8)) (.cons (derived246 v basis) (.cons (derived404 v basis) .nil)))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived732 : CNF.Clause.eval v [(565,true),(2492,true),(2493,false),(1113,true)] = true :=
  infer_clause
    (.cons (derived404 v basis) (.cons (derived469 v basis) (.cons (basis (.cu 3 5 9 11 13)) (.cons (basis (.ca 0 4 5 9 11 12)) .nil))))
    (by decide +kernel)

private theorem derived733 : CNF.Clause.eval v [(1659,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived731 v basis) (.cons (derived4 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived92 v basis) (.cons (derived522 v basis) (.cons (derived406 v basis) (.cons (derived30 v basis) (.cons (derived18 v basis) (.cons (derived10 v basis) (.cons (derived557 v basis) (.cons (derived410 v basis) (.cons (derived629 v basis) (.cons (basis (.cu 7 11 13 14 15)) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (derived467 v basis) (.cons (basis (.cu 10 12 13 14 15)) (.cons (derived235 v basis) (.cons (derived503 v basis) (.cons (basis (.ca 0 4 9 11 12 14)) (.cons (basis (.jj 8 14 11 12 10 13)) (.cons (basis (.cu 6 10 13 14 15)) (.cons (derived732 v basis) (.cons (basis (.cu 2 3 5 6 10)) (.cons (derived447 v basis) (.cons (basis (.jj 5 13 9 11 6 10)) (.cons (derived521 v basis) .nil))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived734 : CNF.Clause.eval v [(1179,true),(3038,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived733 v basis) (.cons (derived262 v basis) (.cons (derived503 v basis) (.cons (derived731 v basis) (.cons (derived4 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (derived92 v basis) (.cons (derived522 v basis) (.cons (derived406 v basis) (.cons (derived30 v basis) (.cons (derived10 v basis) (.cons (basis (.ca 0 4 9 11 13 14)) (.cons (basis (.ca 0 4 9 11 12 14)) (.cons (derived496 v basis) (.cons (derived732 v basis) (.cons (derived45 v basis) (.cons (basis (.cu 2 3 5 6 10)) (.cons (derived447 v basis) (.cons (derived576 v basis) (.cons (derived521 v basis) (.cons (basis (.jj 8 14 11 12 10 13)) (.cons (basis (.jj 5 13 9 11 6 10)) (.cons (basis (.cu 6 10 13 14 15)) .nil))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived735 : CNF.Clause.eval v [(1180,false),(565,false),(3038,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived731 v basis) (.cons (derived92 v basis) (.cons (derived522 v basis) (.cons (basis (.cu 2 3 5 6 10)) (.cons (derived0 v basis) (.cons (derived368 v basis) (.cons (derived4 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived2 v basis) (.cons (basis (.cu 6 7 10 11 13)) (.cons (derived734 v basis) (.cons (derived395 v basis) (.cons (basis (.p10 2 3 7 10)) (.cons (basis (.cu 2 3 10 11 13)) (.cons (basis (.cu 2 3 7 8 10)) (.cons (derived559 v basis) (.cons (derived406 v basis) (.cons (basis (.p21 4 5 9 11)) (.cons (derived733 v basis) (.cons (derived262 v basis) (.cons (basis (.cu 6 7 11 12 13)) (.cons (derived386 v basis) (.cons (derived563 v basis) (.cons (derived424 v basis) (.cons (derived86 v basis) (.cons (basis (.cu 2 3 7 11 13)) (.cons (basis (.cu 10 11 12 13 15)) (.cons (basis (.cu 6 10 11 12 13)) (.cons (derived579 v basis) (.cons (basis (.jj 5 11 7 8 6 10)) (.cons (derived690 v basis) (.cons (derived113 v basis) .nil))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived736 : CNF.Clause.eval v [(565,false),(3038,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived731 v basis) (.cons (derived4 v basis) (.cons (derived406 v basis) (.cons (derived10 v basis) (.cons (derived512 v basis) (.cons (derived378 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (derived734 v basis) (.cons (derived559 v basis) (.cons (derived45 v basis) (.cons (basis (.jj 8 14 9 12 11 13)) (.cons (derived681 v basis) (.cons (derived0 v basis) (.cons (derived368 v basis) (.cons (derived733 v basis) (.cons (derived262 v basis) (.cons (basis (.cu 11 12 13 14 15)) (.cons (derived92 v basis) (.cons (derived522 v basis) (.cons (derived94 v basis) (.cons (basis (.cu 2 3 5 6 10)) (.cons (derived735 v basis) (.cons (basis (.ca 0 4 9 12 13 14)) (.cons (basis (.ca 0 4 9 12 14 15)) (.cons (derived538 v basis) (.cons (basis (.jj 5 13 9 12 6 10)) (.cons (derived86 v basis) (.cons (basis (.cu 2 3 6 10 13)) (.cons (derived416 v basis) (.cons (derived515 v basis) (.cons (basis (.jj 8 15 12 14 11 13)) (.cons (basis (.cu 6 10 11 13 15)) .nil)))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived737 : CNF.Clause.eval v [(3038,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived733 v basis) (.cons (derived262 v basis) (.cons (basis (.cu 11 12 13 14 15)) (.cons (basis (.cu 6 7 11 12 13)) (.cons (derived731 v basis) (.cons (derived4 v basis) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (derived512 v basis) (.cons (derived378 v basis) (.cons (derived406 v basis) (.cons (derived10 v basis) (.cons (derived2 v basis) (.cons (derived0 v basis) (.cons (derived368 v basis) (.cons (basis (.cu 6 7 10 11 13)) (.cons (derived734 v basis) (.cons (derived559 v basis) (.cons (derived395 v basis) (.cons (derived45 v basis) (.cons (basis (.p10 2 3 7 10)) (.cons (basis (.jj 8 14 9 12 11 13)) (.cons (basis (.cu 2 3 10 11 13)) (.cons (derived681 v basis) (.cons (derived736 v basis) (.cons (derived385 v basis) (.cons (derived404 v basis) (.cons (derived469 v basis) (.cons (basis (.cu 3 5 7 8 11)) (.cons (basis (.cu 3 5 9 12 13)) (.cons (basis (.jj 3 12 5 9 7 8)) (.cons (derived49 v basis) (.cons (basis (.ca 0 4 9 12 13 14)) (.cons (derived86 v basis) (.cons (derived104 v basis) (.cons (derived563 v basis) (.cons (derived424 v basis) (.cons (basis (.cu 2 3 7 11 13)) (.cons (basis (.cu 10 11 12 13 15)) (.cons (basis (.jk 5 14 9 7 11 13)) (.cons (derived579 v basis) (.cons (basis (.ca 0 4 5 9 14 15)) .nil))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived738 : CNF.Clause.eval v [(565,true),(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived731 v basis) (.cons (derived4 v basis) (.cons (derived406 v basis) (.cons (derived733 v basis) (.cons (derived262 v basis) (.cons (basis (.cu 11 12 13 14 15)) (.cons (derived0 v basis) (.cons (derived512 v basis) (.cons (derived378 v basis) (.cons (derived737 v basis) (.cons (basis (.cu 10 11 13 14 15)) (.cons (basis (.jj 8 13 9 12 10 11)) (.cons (basis (.ca 4 5 9 12 13 14)) (.cons (basis (.p10 10 11 12 13)) (.cons (derived38 v basis) (.cons (derived93 v basis) (.cons (derived2 v basis) (.cons (derived18 v basis) (.cons (derived422 v basis) (.cons (basis (.cu 6 7 10 12 13)) (.cons (basis (.ca 0 4 9 12 13 14)) (.cons (derived460 v basis) (.cons (basis (.cu 2 3 7 10 11)) (.cons (basis (.jk 5 12 9 7 10 11)) (.cons (derived371 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (basis (.cu 8 11 13 14 15)) (.cons (derived444 v basis) (.cons (derived385 v basis) (.cons (derived469 v basis) (.cons (basis (.cu 3 5 7 8 11)) (.cons (derived49 v basis) .nil)))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived739 : CNF.Clause.eval v [(73,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived731 v basis) (.cons (derived0 v basis) (.cons (derived2 v basis) (.cons (derived4 v basis) (.cons (derived18 v basis) (.cons (derived92 v basis) (.cons (derived512 v basis) (.cons (derived38 v basis) (.cons (derived406 v basis) (.cons (derived522 v basis) (.cons (derived378 v basis) (.cons (derived93 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (derived733 v basis) (.cons (derived262 v basis) (.cons (basis (.cu 11 12 13 14 15)) (.cons (derived422 v basis) (.cons (basis (.cu 6 7 10 12 13)) (.cons (derived737 v basis) (.cons (basis (.cu 10 11 13 14 15)) (.cons (basis (.cu 6 11 13 14 15)) (.cons (basis (.p10 10 11 12 13)) (.cons (basis (.jj 8 13 9 12 10 11)) (.cons (basis (.p10 6 11 12 13)) (.cons (basis (.ca 0 4 9 12 13 14)) (.cons (basis (.ca 4 5 9 12 13 14)) (.cons (derived386 v basis) (.cons (derived460 v basis) (.cons (basis (.cu 2 3 7 10 11)) (.cons (basis (.jk 5 12 9 7 10 11)) (.cons (derived738 v basis) (.cons (basis (.cu 2 3 5 6 11)) (.cons (basis (.cu 2 3 5 7 10)) (.cons (basis (.jj 5 12 7 8 6 11)) (.cons (derived113 v basis) .nil))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived740 : CNF.Clause.eval v [(70,true)] = true :=
  infer_clause
    (.cons (derived739 v basis) (.cons (derived504 v basis) .nil))
    (by decide +kernel)

private theorem derived741 : CNF.Clause.eval v [(569,true)] = true :=
  infer_clause
    (.cons (derived739 v basis) (.cons (derived88 v basis) .nil))
    (by decide +kernel)

private theorem derived742 : CNF.Clause.eval v [(566,true)] = true :=
  infer_clause
    (.cons (derived740 v basis) (.cons (derived537 v basis) .nil))
    (by decide +kernel)

private theorem derived743 : CNF.Clause.eval v [(871,false)] = true :=
  infer_clause
    (.cons (derived742 v basis) (.cons (derived17 v basis) .nil))
    (by decide +kernel)

private theorem derived744 : CNF.Clause.eval v [(873,false)] = true :=
  infer_clause
    (.cons (derived743 v basis) (.cons (derived22 v basis) .nil))
    (by decide +kernel)

private theorem derived745 : CNF.Clause.eval v [(1948,true)] = true :=
  infer_clause
    (.cons (derived743 v basis) (.cons (derived512 v basis) .nil))
    (by decide +kernel)

private theorem derived746 : CNF.Clause.eval v [(889,false)] = true :=
  infer_clause
    (.cons (derived743 v basis) (.cons (derived38 v basis) .nil))
    (by decide +kernel)

private theorem derived747 : CNF.Clause.eval v [(1113,false)] = true :=
  infer_clause
    (.cons (derived743 v basis) (.cons (derived406 v basis) .nil))
    (by decide +kernel)

private theorem derived748 : CNF.Clause.eval v [(54,true)] = true :=
  infer_clause
    (.cons (derived743 v basis) (.cons (derived739 v basis) (.cons (derived56 v basis) .nil)))
    (by decide +kernel)

private theorem derived749 : CNF.Clause.eval v [(2204,true)] = true :=
  infer_clause
    (.cons (derived745 v basis) (.cons (derived378 v basis) .nil))
    (by decide +kernel)

private theorem derived750 : CNF.Clause.eval v [(567,true)] = true :=
  infer_clause
    (.cons (derived746 v basis) (.cons (derived93 v basis) .nil))
    (by decide +kernel)

private theorem derived751 : CNF.Clause.eval v [(69,true)] = true :=
  infer_clause
    (.cons (derived747 v basis) (.cons (derived739 v basis) (.cons (basis (.p11 0 4 5 9)) .nil)))
    (by decide +kernel)

private theorem derived752 : CNF.Clause.eval v [(565,true)] = true :=
  infer_clause
    (.cons (derived751 v basis) (.cons (derived469 v basis) .nil))
    (by decide +kernel)

private theorem derived753 : CNF.Clause.eval v [(3038,false),(1400,false),(1931,false)] = true :=
  infer_clause
    (.cons (derived752 v basis) (.cons (derived739 v basis) (.cons (derived749 v basis) (.cons (derived745 v basis) (.cons (derived741 v basis) (.cons (derived666 v basis) (.cons (derived747 v basis) (.cons (derived3 v basis) (.cons (derived54 v basis) (.cons (derived58 v basis) (.cons (basis (.cu 1 2 7 8 11)) (.cons (derived59 v basis) (.cons (derived522 v basis) (.cons (basis (.cu 2 3 5 6 11)) (.cons (derived16 v basis) (.cons (derived262 v basis) (.cons (basis (.cu 11 12 13 14 15)) (.cons (derived119 v basis) (.cons (basis (.cu 10 11 13 14 15)) (.cons (basis (.cu 6 11 13 14 15)) (.cons (basis (.p10 6 11 12 13)) (.cons (basis (.jj 5 12 7 8 6 11)) (.cons (derived421 v basis) (.cons (basis (.jj 2 12 3 9 7 8)) (.cons (derived411 v basis) (.cons (basis (.jj 8 13 9 12 10 11)) (.cons (derived0 v basis) (.cons (basis (.jj 7 13 9 12 8 10)) (.cons (basis (.jj 2 10 3 9 7 8)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (derived390 v basis) (.cons (basis (.jj 5 13 9 10 6 11)) (.cons (derived682 v basis) (.cons (derived516 v basis) (.cons (derived493 v basis) (.cons (basis (.ca 0 4 10 12 13 14)) (.cons (basis (.jj 2 12 3 10 7 8)) (.cons (derived457 v basis) .nil))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived754 : CNF.Clause.eval v [(1932,true),(1400,false),(1931,false)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived739 v basis) (.cons (derived667 v basis) (.cons (derived749 v basis) (.cons (derived741 v basis) (.cons (derived750 v basis) (.cons (derived752 v basis) (.cons (derived45 v basis) (.cons (derived753 v basis) (.cons (basis (.jj 8 14 9 12 11 13)) (.cons (derived59 v basis) (.cons (derived522 v basis) (.cons (basis (.cu 2 3 5 6 10)) (.cons (basis (.jj 5 11 7 8 6 10)) (.cons (derived295 v basis) (.cons (derived3 v basis) (.cons (derived447 v basis) (.cons (derived384 v basis) (.cons (basis (.jk 5 13 9 6 8 11)) (.cons (derived54 v basis) (.cons (derived58 v basis) (.cons (basis (.cu 1 2 7 8 11)) (.cons (derived16 v basis) (.cons (derived262 v basis) (.cons (basis (.cu 11 12 13 14 15)) (.cons (derived119 v basis) (.cons (derived416 v basis) (.cons (basis (.jj 2 12 3 9 7 8)) (.cons (derived552 v basis) (.cons (basis (.jj 8 15 12 14 11 13)) (.cons (basis (.cu 6 10 11 13 15)) (.cons (derived368 v basis) (.cons (derived0 v basis) (.cons (derived399 v basis) (.cons (basis (.jj 2 10 3 9 7 8)) (.cons (basis (.cu 8 10 12 14 15)) (.cons (derived389 v basis) (.cons (derived516 v basis) (.cons (derived177 v basis) .nil)))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived755 : CNF.Clause.eval v [(1930,true),(1400,false),(1931,false)] = true :=
  infer_clause
    (.cons (derived739 v basis) (.cons (derived752 v basis) (.cons (derived666 v basis) (.cons (derived741 v basis) (.cons (derived16 v basis) (.cons (derived262 v basis) (.cons (derived59 v basis) (.cons (derived522 v basis) (.cons (basis (.cu 2 3 5 6 11)) (.cons (derived754 v basis) (.cons (basis (.jj 5 12 7 8 6 11)) (.cons (basis (.cu 6 11 12 13 15)) (.cons (basis (.cu 11 12 13 14 15)) (.cons (derived86 v basis) (.cons (derived577 v basis) (.cons (derived3 v basis) (.cons (derived54 v basis) (.cons (derived58 v basis) (.cons (basis (.cu 1 2 7 8 11)) (.cons (derived119 v basis) (.cons (derived79 v basis) (.cons (basis (.jj 2 10 3 9 7 8)) (.cons (basis (.jj 8 15 10 14 12 13)) (.cons (derived380 v basis) .nil))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived756 : CNF.Clause.eval v [(1400,false),(1931,false)] = true :=
  infer_clause
    (.cons (derived739 v basis) (.cons (derived666 v basis) (.cons (derived752 v basis) (.cons (derived741 v basis) (.cons (derived59 v basis) (.cons (derived522 v basis) (.cons (basis (.cu 2 3 5 6 10)) (.cons (derived16 v basis) (.cons (derived262 v basis) (.cons (basis (.cu 11 12 13 14 15)) (.cons (derived3 v basis) (.cons (derived54 v basis) (.cons (derived58 v basis) (.cons (derived45 v basis) (.cons (derived496 v basis) (.cons (basis (.jj 5 11 7 8 6 10)) (.cons (basis (.cu 6 10 11 12 13)) (.cons (derived753 v basis) (.cons (derived370 v basis) (.cons (derived754 v basis) (.cons (derived86 v basis) (.cons (derived538 v basis) (.cons (derived411 v basis) (.cons (basis (.jj 2 12 3 9 10 11)) (.cons (derived755 v basis) (.cons (derived0 v basis) (.cons (derived2 v basis) (.cons (derived368 v basis) (.cons (basis (.cu 6 7 10 11 13)) (.cons (basis (.cu 1 2 10 11 13)) (.cons (basis (.jj 2 11 3 9 7 10)) (.cons (basis (.p10 1 2 7 10)) .nil))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived757 : CNF.Clause.eval v [(2253,true),(1964,true),(1931,false)] = true :=
  infer_clause
    (.cons (derived739 v basis) (.cons (derived667 v basis) (.cons (derived747 v basis) (.cons (derived741 v basis) (.cons (derived666 v basis) (.cons (derived752 v basis) (.cons (derived756 v basis) (.cons (derived113 v basis) (.cons (basis (.cu 2 3 5 7 10)) (.cons (derived16 v basis) (.cons (derived262 v basis) (.cons (basis (.cu 11 12 13 14 15)) (.cons (derived45 v basis) (.cons (derived496 v basis) (.cons (derived3 v basis) (.cons (derived447 v basis) (.cons (derived470 v basis) (.cons (derived384 v basis) (.cons (derived54 v basis) (.cons (derived58 v basis) (.cons (basis (.cu 6 7 11 12 13)) (.cons (derived538 v basis) (.cons (derived411 v basis) (.cons (basis (.ca 4 5 9 12 13 14)) (.cons (basis (.jj 2 12 3 9 7 11)) (.cons (basis (.jj 2 12 3 9 7 10)) (.cons (basis (.cu 1 2 7 11 13)) (.cons (basis (.cu 1 2 7 10 11)) (.cons (basis (.jk 5 12 9 7 10 11)) (.cons (basis (.jk 5 13 9 7 10 11)) (.cons (basis (.cu 10 11 12 13 15)) (.cons (basis (.cu 10 11 13 14 15)) (.cons (derived579 v basis) (.cons (derived690 v basis) .nil))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived758 : CNF.Clause.eval v [(2219,true),(1931,false)] = true :=
  infer_clause
    (.cons (derived739 v basis) (.cons (derived752 v basis) (.cons (derived666 v basis) (.cons (derived749 v basis) (.cons (derived747 v basis) (.cons (derived741 v basis) (.cons (derived756 v basis) (.cons (derived113 v basis) (.cons (basis (.cu 2 3 5 7 10)) (.cons (derived3 v basis) (.cons (derived54 v basis) (.cons (derived58 v basis) (.cons (basis (.cu 1 2 7 8 11)) (.cons (derived59 v basis) (.cons (derived522 v basis) (.cons (basis (.cu 2 3 5 6 10)) (.cons (derived16 v basis) (.cons (derived262 v basis) (.cons (basis (.cu 11 12 13 14 15)) (.cons (derived45 v basis) (.cons (derived496 v basis) (.cons (derived415 v basis) (.cons (derived119 v basis) (.cons (derived409 v basis) (.cons (derived2 v basis) (.cons (derived18 v basis) (.cons (derived422 v basis) (.cons (basis (.cu 6 7 10 12 13)) (.cons (derived757 v basis) (.cons (derived86 v basis) (.cons (basis (.jj 2 12 3 9 7 8)) (.cons (derived411 v basis) (.cons (basis (.jj 8 13 9 12 10 11)) (.cons (basis (.cu 10 11 13 14 15)) (.cons (basis (.cu 6 7 10 11 13)) (.cons (basis (.jj 8 14 9 12 11 13)) (.cons (derived370 v basis) (.cons (derived681 v basis) (.cons (basis (.jj 5 13 9 12 6 10)) (.cons (basis (.jk 5 12 9 7 10 11)) (.cons (basis (.cu 1 2 6 10 13)) (.cons (basis (.cu 6 10 11 12 13)) (.cons (basis (.jj 2 11 3 9 6 10)) .nil)))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived759 : CNF.Clause.eval v [(3038,true),(924,true),(1931,false)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived667 v basis) (.cons (derived739 v basis) (.cons (derived741 v basis) (.cons (derived749 v basis) (.cons (derived750 v basis) (.cons (derived752 v basis) (.cons (derived3 v basis) (.cons (derived54 v basis) (.cons (derived58 v basis) (.cons (basis (.cu 1 2 7 8 11)) (.cons (derived758 v basis) (.cons (derived0 v basis) (.cons (basis (.jj 2 10 3 9 7 8)) (.cons (derived119 v basis) (.cons (derived399 v basis) (.cons (derived45 v basis) (.cons (derived59 v basis) (.cons (derived295 v basis) (.cons (derived447 v basis) (.cons (derived384 v basis) (.cons (basis (.jk 5 13 9 6 8 11)) (.cons (derived16 v basis) (.cons (derived262 v basis) (.cons (basis (.cu 11 12 13 14 15)) (.cons (basis (.jj 8 14 9 12 11 13)) (.cons (derived552 v basis) (.cons (basis (.cu 8 10 12 14 15)) (.cons (derived389 v basis) (.cons (derived516 v basis) (.cons (derived177 v basis) .nil)))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived760 : CNF.Clause.eval v [(1932,true),(1931,false)] = true :=
  infer_clause
    (.cons (derived752 v basis) (.cons (derived739 v basis) (.cons (derived741 v basis) (.cons (derived666 v basis) (.cons (derived747 v basis) (.cons (derived3 v basis) (.cons (derived54 v basis) (.cons (derived58 v basis) (.cons (basis (.cu 1 2 7 8 11)) (.cons (derived758 v basis) (.cons (derived0 v basis) (.cons (basis (.jj 2 10 3 9 7 8)) (.cons (derived119 v basis) (.cons (derived482 v basis) (.cons (basis (.cu 8 10 13 14 15)) (.cons (derived390 v basis) (.cons (derived59 v basis) (.cons (derived522 v basis) (.cons (basis (.cu 2 3 5 6 11)) (.cons (derived16 v basis) (.cons (derived262 v basis) (.cons (basis (.cu 11 12 13 14 15)) (.cons (derived421 v basis) (.cons (basis (.jj 2 12 3 9 7 8)) (.cons (derived759 v basis) (.cons (basis (.cu 6 11 13 14 15)) (.cons (basis (.jj 5 13 9 10 6 11)) (.cons (derived682 v basis) (.cons (derived516 v basis) (.cons (derived493 v basis) (.cons (basis (.ca 0 4 10 12 13 14)) (.cons (basis (.jj 2 12 3 10 7 8)) (.cons (derived457 v basis) .nil)))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived761 : CNF.Clause.eval v [(1931,false)] = true :=
  infer_clause
    (.cons (derived739 v basis) (.cons (derived752 v basis) (.cons (derived741 v basis) (.cons (derived666 v basis) (.cons (derived3 v basis) (.cons (derived16 v basis) (.cons (derived59 v basis) (.cons (derived119 v basis) (.cons (derived54 v basis) (.cons (derived447 v basis) (.cons (derived262 v basis) (.cons (derived522 v basis) (.cons (derived58 v basis) (.cons (basis (.cu 11 12 13 14 15)) (.cons (basis (.cu 2 3 5 6 11)) (.cons (basis (.cu 1 2 7 8 11)) (.cons (derived758 v basis) (.cons (derived0 v basis) (.cons (derived482 v basis) (.cons (derived79 v basis) (.cons (basis (.jj 2 10 3 9 7 8)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (derived390 v basis) (.cons (derived760 v basis) (.cons (derived86 v basis) (.cons (derived538 v basis) (.cons (derived577 v basis) (.cons (basis (.p01 9 10 12 13)) (.cons (derived87 v basis) (.cons (derived380 v basis) (.cons (basis (.jj 5 12 9 10 6 11)) (.cons (basis (.jj 8 15 10 14 12 13)) (.cons (basis (.cu 6 11 12 13 15)) .nil)))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived762 : CNF.Clause.eval v [(1932,false),(1930,true),(2509,true),(3294,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived739 v basis) (.cons (derived666 v basis) (.cons (derived745 v basis) (.cons (derived752 v basis) (.cons (derived750 v basis) (.cons (derived741 v basis) (.cons (derived761 v basis) (.cons (derived381 v basis) (.cons (derived12 v basis) (.cons (derived154 v basis) (.cons (derived522 v basis) (.cons (derived54 v basis) (.cons (derived447 v basis) (.cons (derived407 v basis) (.cons (derived58 v basis) (.cons (derived254 v basis) (.cons (basis (.cu 1 2 7 8 12)) (.cons (basis (.p30 9 11 12 13)) (.cons (basis (.jj 2 11 3 9 7 8)) (.cons (derived370 v basis) .nil))))))))))))))))))))
    (by decide +kernel)

private theorem derived763 : CNF.Clause.eval v [(2493,true),(1675,true),(2219,false),(2765,true),(3294,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived739 v basis) (.cons (derived743 v basis) (.cons (derived741 v basis) (.cons (basis (.p10 6 8 10 11)) (.cons (derived370 v basis) (.cons (derived175 v basis) (.cons (basis (.jj 2 11 3 9 6 8)) .nil)))))))
    (by decide +kernel)

private theorem derived764 : CNF.Clause.eval v [(615,true),(2750,false),(3021,true),(295,false),(857,true),(1178,true),(1964,false),(924,false),(3294,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived741 v basis) (.cons (derived745 v basis) (.cons (derived752 v basis) (.cons (derived750 v basis) (.cons (derived743 v basis) (.cons (basis (.jj 2 12 3 9 6 7)) (.cons (derived254 v basis) (.cons (derived522 v basis) (.cons (basis (.cu 5 6 7 12 13)) (.cons (basis (.cu 5 6 7 10 12)) (.cons (basis (.jj 7 14 10 11 12 13)) (.cons (derived555 v basis) .nil)))))))))))))
    (by decide +kernel)

private theorem derived765 : CNF.Clause.eval v [(615,false),(1690,false),(2765,true),(3294,true)] = true :=
  infer_clause
    (.cons (derived739 v basis) (.cons (derived743 v basis) (.cons (derived485 v basis) (.cons (derived19 v basis) (.cons (basis (.cu 2 6 7 10 12)) (.cons (derived81 v basis) (.cons (derived546 v basis) (.cons (basis (.cu 2 6 9 10 12)) (.cons (basis (.ca 4 9 10 12 13 14)) .nil)))))))))
    (by decide +kernel)

private theorem derived766 : CNF.Clause.eval v [(1178,true),(3021,true),(2765,true),(924,false),(3294,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived743 v basis) (.cons (derived739 v basis) (.cons (derived744 v basis) (.cons (derived752 v basis) (.cons (derived741 v basis) (.cons (derived224 v basis) (.cons (derived376 v basis) (.cons (derived547 v basis) (.cons (derived765 v basis) (.cons (derived447 v basis) (.cons (derived262 v basis) (.cons (derived410 v basis) (.cons (basis (.ca 4 9 11 12 13 14)) (.cons (basis (.cu 2 3 9 11 12)) (.cons (derived370 v basis) (.cons (derived402 v basis) (.cons (derived58 v basis) (.cons (derived485 v basis) (.cons (basis (.ca 4 9 10 12 13 14)) (.cons (derived764 v basis) (.cons (basis (.cu 2 3 9 10 12)) (.cons (derived103 v basis) .nil)))))))))))))))))))))))
    (by decide +kernel)

private theorem derived767 : CNF.Clause.eval v [(3021,true),(2765,true),(924,false),(3294,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived750 v basis) (.cons (derived744 v basis) (.cons (derived739 v basis) (.cons (derived743 v basis) (.cons (derived752 v basis) (.cons (derived666 v basis) (.cons (derived741 v basis) (.cons (derived742 v basis) (.cons (basis (.cu 2 3 9 12 13)) (.cons (derived422 v basis) (.cons (derived18 v basis) (.cons (derived762 v basis) (.cons (derived540 v basis) (.cons (basis (.p21 10 12 13 14)) (.cons (derived485 v basis) (.cons (basis (.cu 2 3 7 10 12)) (.cons (derived419 v basis) (.cons (derived224 v basis) (.cons (derived262 v basis) (.cons (derived376 v basis) (.cons (derived410 v basis) (.cons (derived547 v basis) (.cons (basis (.ca 4 9 11 12 13 14)) (.cons (basis (.cu 2 3 9 11 12)) (.cons (derived370 v basis) (.cons (derived402 v basis) (.cons (derived58 v basis) (.cons (derived765 v basis) (.cons (derived447 v basis) (.cons (derived766 v basis) (.cons (derived541 v basis) (.cons (derived546 v basis) (.cons (basis (.jk 9 14 11 10 12 13)) (.cons (basis (.cu 5 6 7 10 13)) (.cons (derived259 v basis) (.cons (derived522 v basis) .nil))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived768 : CNF.Clause.eval v [(2765,true),(924,false),(3294,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived745 v basis) (.cons (derived761 v basis) (.cons (derived741 v basis) (.cons (derived744 v basis) (.cons (derived739 v basis) (.cons (basis (.cu 2 3 9 12 13)) (.cons (derived566 v basis) (.cons (derived422 v basis) (.cons (derived18 v basis) (.cons (derived767 v basis) (.cons (basis (.p30 9 11 12 13)) (.cons (basis (.p20 10 11 12 13)) (.cons (basis (.jk 7 12 9 8 10 11)) (.cons (derived763 v basis) (.cons (basis (.cu 6 8 11 12 13)) (.cons (derived475 v basis) (.cons (basis (.jj 2 12 3 9 8 11)) (.cons (derived111 v basis) (.cons (basis (.cu 1 2 8 11 13)) (.cons (derived765 v basis) (.cons (derived34 v basis) (.cons (derived450 v basis) (.cons (derived47 v basis) .nil)))))))))))))))))))))))
    (by decide +kernel)

private theorem derived769 : CNF.Clause.eval v [(2748,true),(1930,true),(615,true),(2765,false),(924,false),(3038,true)] = true :=
  infer_clause
    (.cons (derived761 v basis) (.cons (derived739 v basis) (.cons (derived745 v basis) (.cons (derived666 v basis) (.cons (derived741 v basis) (.cons (derived54 v basis) (.cons (derived58 v basis) (.cons (basis (.cu 2 3 9 12 13)) (.cons (derived516 v basis) (.cons (basis (.p01 9 10 12 13)) (.cons (derived566 v basis) (.cons (basis (.jk 7 12 9 8 10 11)) (.cons (basis (.jj 2 12 3 9 10 11)) (.cons (basis (.p00 8 10 11 13)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (derived390 v basis) (.cons (basis (.jj 2 10 3 9 6 7)) (.cons (basis (.cu 6 7 10 12 13)) (.cons (basis (.jj 2 12 3 9 7 10)) (.cons (basis (.p10 1 2 7 10)) (.cons (basis (.cu 1 2 7 10 11)) (.cons (basis (.cu 1 2 10 11 13)) (.cons (derived507 v basis) .nil)))))))))))))))))))))))
    (by decide +kernel)

private theorem derived770 : CNF.Clause.eval v [(3021,false),(615,true),(2765,false),(924,false),(3038,true)] = true :=
  infer_clause
    (.cons (derived752 v basis) (.cons (derived739 v basis) (.cons (derived761 v basis) (.cons (derived741 v basis) (.cons (derived740 v basis) (.cons (derived566 v basis) (.cons (derived450 v basis) (.cons (derived47 v basis) (.cons (derived34 v basis) (.cons (basis (.cu 1 2 8 11 13)) (.cons (basis (.jj 2 12 3 9 8 11)) (.cons (derived54 v basis) (.cons (derived58 v basis) (.cons (derived447 v basis) (.cons (derived415 v basis) (.cons (basis (.cu 2 3 9 12 13)) (.cons (derived503 v basis) (.cons (basis (.p30 9 11 12 13)) (.cons (basis (.cu 5 8 11 12 13)) (.cons (basis (.cu 6 8 11 12 13)) (.cons (derived521 v basis) (.cons (derived370 v basis) (.cons (basis (.jj 2 11 3 9 5 8)) (.cons (basis (.jj 2 11 3 9 6 8)) (.cons (basis (.jj 2 11 3 9 7 8)) (.cons (basis (.jj 2 11 3 9 6 7)) (.cons (basis (.cu 1 2 6 8 10)) (.cons (basis (.cu 1 2 7 8 10)) (.cons (derived769 v basis) (.cons (basis (.cu 8 10 11 12 13)) (.cons (basis (.jk 5 11 9 6 8 10)) (.cons (derived295 v basis) (.cons (derived21 v basis) (.cons (basis (.jj 5 11 6 7 8 10)) (.cons (derived372 v basis) (.cons (basis (.cu 1 2 5 8 10)) .nil))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived771 : CNF.Clause.eval v [(1930,true),(2493,false),(3021,true),(1660,false),(615,true),(2765,false),(3294,true)] = true :=
  infer_clause
    (.cons (derived752 v basis) (.cons (derived739 v basis) (.cons (derived743 v basis) (.cons (derived666 v basis) (.cons (derived741 v basis) (.cons (derived745 v basis) (.cons (derived750 v basis) (.cons (derived262 v basis) (.cons (derived410 v basis) (.cons (basis (.ca 4 9 11 12 13 14)) (.cons (basis (.jj 2 11 3 9 6 7)) (.cons (derived418 v basis) (.cons (derived54 v basis) (.cons (derived58 v basis) (.cons (derived447 v basis) (.cons (derived570 v basis) (.cons (derived560 v basis) (.cons (basis (.cu 8 10 12 13 15)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (derived249 v basis) (.cons (derived295 v basis) (.cons (basis (.cu 5 6 7 12 13)) (.cons (derived544 v basis) (.cons (basis (.jj 7 15 11 14 12 13)) (.cons (derived510 v basis) .nil)))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived772 : CNF.Clause.eval v [(615,true),(924,false),(3294,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived741 v basis) (.cons (derived745 v basis) (.cons (derived752 v basis) (.cons (derived750 v basis) (.cons (derived739 v basis) (.cons (derived768 v basis) (.cons (derived54 v basis) (.cons (derived447 v basis) (.cons (basis (.jj 2 12 3 9 6 7)) (.cons (derived58 v basis) (.cons (derived770 v basis) (.cons (derived262 v basis) (.cons (basis (.jj 2 11 3 9 6 7)) (.cons (derived370 v basis) (.cons (derived771 v basis) (.cons (derived92 v basis) (.cons (derived256 v basis) (.cons (derived522 v basis) (.cons (derived86 v basis) (.cons (derived254 v basis) (.cons (derived255 v basis) .nil))))))))))))))))))))))
    (by decide +kernel)

private theorem derived773 : CNF.Clause.eval v [(3021,true),(295,false),(615,false),(2765,false),(924,false),(3294,true)] = true :=
  infer_clause
    (.cons (derived739 v basis) (.cons (derived744 v basis) (.cons (derived666 v basis) (.cons (derived747 v basis) (.cons (derived752 v basis) (.cons (derived743 v basis) (.cons (derived741 v basis) (.cons (derived740 v basis) (.cons (derived12 v basis) (.cons (derived540 v basis) (.cons (derived35 v basis) (.cons (basis (.cu 2 6 8 12 13)) (.cons (derived19 v basis) (.cons (derived81 v basis) (.cons (derived10 v basis) (.cons (basis (.cu 2 3 9 12 13)) (.cons (derived516 v basis) (.cons (basis (.p01 9 10 12 13)) (.cons (derived111 v basis) (.cons (derived262 v basis) (.cons (derived410 v basis) (.cons (basis (.ca 4 9 11 12 13 14)) (.cons (derived570 v basis) (.cons (basis (.cu 2 6 9 11 12)) (.cons (basis (.p00 8 10 12 13)) (.cons (derived525 v basis) (.cons (basis (.cu 8 10 13 14 15)) (.cons (derived544 v basis) (.cons (derived514 v basis) (.cons (basis (.ca 4 5 9 10 13 14)) (.cons (basis (.cu 2 6 7 12 13)) (.cons (basis (.cu 1 2 7 10 13)) (.cons (basis (.cu 2 3 5 9 10)) (.cons (derived405 v basis) (.cons (basis (.jj 2 12 3 9 7 10)) (.cons (basis (.ca 0 4 11 12 13 14)) (.cons (basis (.cu 5 7 10 12 13)) (.cons (basis (.jj 2 10 6 9 5 7)) (.cons (derived205 v basis) (.cons (derived522 v basis) (.cons (derived295 v basis) (.cons (derived60 v basis) (.cons (basis (.jj 5 12 9 11 6 8)) (.cons (basis (.jk 0 11 4 3 5 9)) .nil))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived774 : CNF.Clause.eval v [(1383,true),(1435,false),(3021,false),(618,false),(2475,true),(1676,true),(294,true),(1930,true),(1436,false),(3038,true)] = true :=
  infer_clause
    (.cons (derived751 v basis) (.cons (derived739 v basis) (.cons (derived752 v basis) (.cons (derived761 v basis) (.cons (derived95 v basis) (.cons (derived55 v basis) (.cons (derived522 v basis) (.cons (derived295 v basis) (.cons (basis (.cu 2 3 5 6 10)) (.cons (derived60 v basis) (.cons (basis (.jk 0 9 4 3 5 7)) (.cons (basis (.cu 2 3 5 7 8)) (.cons (basis (.jk 5 12 9 7 8 11)) (.cons (basis (.jk 5 11 9 7 8 10)) (.cons (basis (.p10 6 8 11 12)) (.cons (basis (.cu 8 10 11 12 13)) (.cons (basis (.p10 6 8 10 11)) (.cons (basis (.jk 5 12 9 6 10 11)) (.cons (basis (.jk 4 10 9 5 6 8)) (.cons (basis (.cu 2 6 10 11 13)) (.cons (basis (.ca 4 9 10 11 13 14)) .nil)))))))))))))))))))))
    (by decide +kernel)

private theorem derived775 : CNF.Clause.eval v [(295,false),(924,false),(3294,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived761 v basis) (.cons (derived739 v basis) (.cons (derived744 v basis) (.cons (derived747 v basis) (.cons (derived740 v basis) (.cons (derived743 v basis) (.cons (derived741 v basis) (.cons (derived748 v basis) (.cons (derived768 v basis) (.cons (derived516 v basis) (.cons (derived111 v basis) (.cons (derived772 v basis) (.cons (derived19 v basis) (.cons (derived81 v basis) (.cons (basis (.p10 2 6 9 10)) (.cons (basis (.cu 2 6 9 10 11)) (.cons (derived12 v basis) (.cons (derived540 v basis) (.cons (derived35 v basis) (.cons (basis (.cu 2 6 8 12 13)) (.cons (derived10 v basis) (.cons (basis (.cu 2 3 9 12 13)) (.cons (basis (.ca 4 5 9 12 13 14)) (.cons (derived566 v basis) (.cons (derived773 v basis) (.cons (basis (.p30 9 11 12 13)) (.cons (basis (.ca 4 5 9 11 13 14)) (.cons (derived370 v basis) (.cons (derived774 v basis) (.cons (derived373 v basis) (.cons (derived21 v basis) (.cons (derived205 v basis) (.cons (derived114 v basis) (.cons (derived372 v basis) (.cons (basis (.jj 2 10 6 9 5 7)) (.cons (basis (.jj 2 11 3 9 5 7)) (.cons (basis (.cu 5 6 8 11 13)) (.cons (basis (.cu 5 7 10 12 13)) (.cons (basis (.cu 5 7 11 12 13)) (.cons (derived497 v basis) (.cons (basis (.jj 2 12 3 9 7 10)) (.cons (derived575 v basis) (.cons (basis (.cu 2 6 7 10 11)) (.cons (basis (.p10 1 2 7 10)) (.cons (derived507 v basis) (.cons (basis (.cu 1 2 10 11 13)) (.cons (basis (.jj 2 12 3 9 10 11)) (.cons (basis (.cu 8 10 11 12 13)) (.cons (basis (.jj 5 11 6 7 8 10)) (.cons (basis (.cu 1 2 5 8 10)) (.cons (basis (.jj 2 11 3 9 5 8)) (.cons (basis (.cu 5 8 11 12 13)) (.cons (basis (.jj 2 12 3 9 8 11)) (.cons (derived502 v basis) (.cons (basis (.cu 1 2 8 11 13)) (.cons (derived61 v basis) .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived776 : CNF.Clause.eval v [(2236,true),(1675,true),(924,false),(2237,false)] = true :=
  infer_clause
    (.cons (derived741 v basis) (.cons (derived748 v basis) (.cons (basis (.jj 2 12 3 9 8 11)) (.cons (derived502 v basis) (.cons (basis (.cu 1 2 8 11 13)) (.cons (derived61 v basis) .nil))))))
    (by decide +kernel)

private theorem derived777 : CNF.Clause.eval v [(3021,false),(923,false),(1435,false),(1691,false),(1676,true),(615,false),(2765,false),(1436,false),(924,false),(3038,true)] = true :=
  infer_clause
    (.cons (derived761 v basis) (.cons (derived739 v basis) (.cons (derived744 v basis) (.cons (derived740 v basis) (.cons (derived743 v basis) (.cons (derived741 v basis) (.cons (derived748 v basis) (.cons (derived516 v basis) (.cons (derived111 v basis) (.cons (derived19 v basis) (.cons (derived81 v basis) (.cons (basis (.p10 2 6 9 10)) (.cons (basis (.cu 2 6 9 10 11)) (.cons (derived10 v basis) (.cons (derived566 v basis) (.cons (derived774 v basis) (.cons (derived373 v basis) (.cons (derived21 v basis) (.cons (derived205 v basis) (.cons (derived114 v basis) (.cons (derived372 v basis) (.cons (basis (.p21 2 5 6 9)) (.cons (basis (.jj 2 10 6 9 5 7)) (.cons (basis (.cu 5 6 8 11 13)) (.cons (basis (.cu 5 7 10 12 13)) (.cons (derived497 v basis) (.cons (basis (.cu 2 6 7 10 11)) (.cons (derived507 v basis) (.cons (basis (.cu 2 6 10 11 13)) (.cons (derived776 v basis) (.cons (basis (.cu 5 8 11 12 13)) (.cons (basis (.jj 2 11 3 9 5 8)) (.cons (basis (.cu 1 2 5 8 10)) (.cons (basis (.jj 5 11 6 9 8 10)) (.cons (basis (.cu 8 10 11 12 13)) (.cons (basis (.jj 2 12 3 9 10 11)) (.cons (derived375 v basis) (.cons (basis (.cu 1 2 10 11 13)) (.cons (derived41 v basis) .nil)))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived778 : CNF.Clause.eval v [(924,false),(3294,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived741 v basis) (.cons (derived739 v basis) (.cons (derived744 v basis) (.cons (derived747 v basis) (.cons (derived666 v basis) (.cons (derived743 v basis) (.cons (basis (.cu 2 3 9 12 13)) (.cons (basis (.ca 4 5 9 12 13 14)) (.cons (derived768 v basis) (.cons (derived772 v basis) (.cons (derived12 v basis) (.cons (derived19 v basis) (.cons (derived35 v basis) (.cons (derived540 v basis) (.cons (derived81 v basis) (.cons (basis (.cu 2 6 8 12 13)) (.cons (derived775 v basis) (.cons (derived58 v basis) (.cons (derived402 v basis) (.cons (derived569 v basis) (.cons (basis (.ca 4 5 9 11 13 14)) (.cons (derived370 v basis) (.cons (basis (.cu 2 6 9 11 12)) (.cons (derived777 v basis) (.cons (derived262 v basis) (.cons (basis (.ca 4 9 11 12 13 14)) (.cons (derived410 v basis) .nil)))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived779 : CNF.Clause.eval v [(615,false),(2765,false),(2782,true),(3021,true),(295,false),(2253,false),(1997,false),(3294,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived739 v basis) (.cons (derived743 v basis) (.cons (derived747 v basis) (.cons (derived744 v basis) (.cons (derived752 v basis) (.cons (derived740 v basis) (.cons (derived262 v basis) (.cons (derived410 v basis) (.cons (basis (.ca 4 9 11 12 13 14)) (.cons (derived224 v basis) (.cons (derived376 v basis) (.cons (derived547 v basis) (.cons (derived483 v basis) (.cons (derived19 v basis) (.cons (derived35 v basis) (.cons (basis (.cu 2 6 7 12 13)) (.cons (derived81 v basis) (.cons (basis (.cu 2 6 8 12 13)) (.cons (derived405 v basis) (.cons (basis (.cu 2 6 9 10 13)) (.cons (basis (.cu 2 6 9 11 12)) (.cons (basis (.ca 0 4 11 12 13 14)) (.cons (basis (.ca 4 5 9 10 13 14)) (.cons (derived525 v basis) (.cons (derived554 v basis) (.cons (basis (.cu 2 3 5 9 10)) (.cons (derived514 v basis) (.cons (basis (.cu 1 2 7 10 13)) (.cons (basis (.jj 2 12 3 11 7 10)) (.cons (basis (.cu 5 7 10 12 13)) (.cons (basis (.jj 2 10 6 9 5 7)) (.cons (derived205 v basis) (.cons (derived522 v basis) (.cons (derived295 v basis) (.cons (derived60 v basis) (.cons (basis (.jj 5 12 9 11 6 8)) (.cons (basis (.jk 0 11 4 3 5 9)) .nil))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived780 : CNF.Clause.eval v [(2765,false),(2493,false),(2782,true),(3021,true),(295,false),(2253,false),(1997,false),(3294,true)] = true :=
  infer_clause
    (.cons (derived750 v basis) (.cons (derived743 v basis) (.cons (derived86 v basis) (.cons (derived256 v basis) (.cons (derived483 v basis) (.cons (derived779 v basis) (.cons (derived771 v basis) (.cons (derived405 v basis) (.cons (basis (.jj 2 12 3 11 6 7)) (.cons (basis (.ca 0 4 11 12 13 14)) (.cons (derived554 v basis) .nil)))))))))))
    (by decide +kernel)

private theorem derived781 : CNF.Clause.eval v [(3021,true),(3294,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived739 v basis) (.cons (derived744 v basis) (.cons (derived666 v basis) (.cons (derived741 v basis) (.cons (derived745 v basis) (.cons (derived752 v basis) (.cons (derived750 v basis) (.cons (derived743 v basis) (.cons (derived778 v basis) (.cons (derived411 v basis) (.cons (basis (.cu 2 7 9 12 13)) (.cons (derived58 v basis) (.cons (derived538 v basis) (.cons (derived86 v basis) (.cons (derived473 v basis) (.cons (derived224 v basis) (.cons (derived483 v basis) (.cons (derived262 v basis) (.cons (derived256 v basis) (.cons (derived376 v basis) (.cons (derived410 v basis) (.cons (basis (.jj 7 13 9 12 8 10)) (.cons (derived547 v basis) (.cons (basis (.ca 4 9 11 12 13 14)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (basis (.cu 2 3 9 11 12)) (.cons (derived370 v basis) (.cons (derived780 v basis) (.cons (basis (.p21 9 10 12 13)) (.cons (derived765 v basis) (.cons (derived541 v basis) (.cons (derived447 v basis) (.cons (derived254 v basis) (.cons (derived522 v basis) (.cons (basis (.cu 5 6 7 12 13)) (.cons (derived405 v basis) (.cons (basis (.jj 2 12 3 11 6 7)) (.cons (basis (.ca 0 4 11 12 13 14)) (.cons (derived554 v basis) .nil)))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived782 : CNF.Clause.eval v [(1660,true),(615,true),(2765,true),(3294,true)] = true :=
  infer_clause
    (.cons (derived743 v basis) (.cons (derived493 v basis) (.cons (derived445 v basis) (.cons (basis (.jj 2 12 3 10 6 7)) (.cons (basis (.ca 0 4 10 12 13 14)) (.cons (derived457 v basis) .nil))))))
    (by decide +kernel)

private theorem derived783 : CNF.Clause.eval v [(2765,true),(3294,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived744 v basis) (.cons (derived761 v basis) (.cons (derived745 v basis) (.cons (derived739 v basis) (.cons (derived752 v basis) (.cons (derived742 v basis) (.cons (derived666 v basis) (.cons (derived781 v basis) (.cons (derived503 v basis) (.cons (derived551 v basis) (.cons (derived778 v basis) (.cons (derived411 v basis) (.cons (basis (.cu 2 7 9 12 13)) (.cons (derived58 v basis) (.cons (derived538 v basis) (.cons (derived86 v basis) (.cons (derived473 v basis) (.cons (derived493 v basis) (.cons (derived422 v basis) (.cons (basis (.p21 9 10 12 13)) (.cons (basis (.p20 10 11 12 13)) (.cons (derived18 v basis) (.cons (derived475 v basis) (.cons (basis (.p01 9 10 11 12)) (.cons (basis (.jk 7 12 9 8 10 11)) (.cons (basis (.cu 6 8 11 12 13)) (.cons (derived465 v basis) (.cons (derived763 v basis) (.cons (basis (.cu 2 6 9 11 13)) (.cons (derived81 v basis) (.cons (derived19 v basis) (.cons (derived447 v basis) (.cons (derived521 v basis) (.cons (derived782 v basis) (.cons (basis (.cu 5 6 7 12 13)) (.cons (derived295 v basis) (.cons (basis (.jj 5 11 9 10 6 8)) (.cons (basis (.jj 5 13 9 11 6 8)) (.cons (derived87 v basis) (.cons (basis (.cu 2 3 6 8 13)) (.cons (basis (.cu 6 8 13 14 15)) (.cons (derived476 v basis) (.cons (derived535 v basis) (.cons (basis (.ca 0 4 10 11 13 14)) (.cons (basis (.cu 1 2 7 8 13)) (.cons (derived457 v basis) (.cons (basis (.jj 2 12 3 10 7 8)) .nil)))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived784 : CNF.Clause.eval v [(2475,false),(3039,true),(3311,false),(2476,true)] = true :=
  infer_clause
    (.cons (derived741 v basis) (.cons (derived465 v basis) (.cons (basis (.cu 2 3 9 10 11)) (.cons (basis (.jj 10 15 12 14 11 13)) (.cons (derived389 v basis) .nil)))))
    (by decide +kernel)

private theorem derived785 : CNF.Clause.eval v [(1675,false),(2475,true),(616,true),(3311,false),(615,true),(3294,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived761 v basis) (.cons (derived745 v basis) (.cons (derived741 v basis) (.cons (derived750 v basis) (.cons (derived783 v basis) (.cons (derived781 v basis) (.cons (derived566 v basis) (.cons (basis (.cu 6 8 11 13 15)) (.cons (basis (.cu 6 8 11 12 13)) (.cons (derived468 v basis) (.cons (derived576 v basis) (.cons (basis (.cu 10 11 12 14 15)) (.cons (basis (.cu 2 3 7 8 10)) (.cons (basis (.jk 7 12 9 8 10 11)) (.cons (derived433 v basis) (.cons (basis (.jj 2 10 3 9 6 7)) (.cons (basis (.jj 2 10 3 9 6 8)) (.cons (basis (.cu 6 7 10 12 13)) (.cons (basis (.cu 6 8 10 11 13)) (.cons (derived507 v basis) (.cons (basis (.jj 10 15 12 14 11 13)) (.cons (basis (.cu 2 3 7 10 11)) (.cons (derived486 v basis) .nil)))))))))))))))))))))))
    (by decide +kernel)

private theorem derived786 : CNF.Clause.eval v [(1675,true),(616,true),(3311,false),(1436,false),(1384,true),(2492,true)] = true :=
  infer_clause
    (.cons (derived741 v basis) (.cons (basis (.jk 5 12 9 6 8 11)) (.cons (basis (.jj 2 11 3 9 6 8)) (.cons (basis (.cu 8 11 12 14 15)) (.cons (derived549 v basis) .nil)))))
    (by decide +kernel)

private theorem derived787 : CNF.Clause.eval v [(2510,true),(1384,true),(615,true),(3294,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived761 v basis) (.cons (derived747 v basis) (.cons (derived415 v basis) (.cons (derived783 v basis) (.cons (derived516 v basis) (.cons (derived781 v basis) (.cons (derived503 v basis) (.cons (derived778 v basis) (.cons (derived411 v basis) (.cons (derived566 v basis) (.cons (derived681 v basis) (.cons (derived552 v basis) (.cons (basis (.jj 5 13 9 12 6 8)) (.cons (basis (.cu 1 2 6 8 13)) (.cons (derived786 v basis) (.cons (basis (.cu 6 8 11 13 15)) (.cons (derived785 v basis) (.cons (derived784 v basis) .nil))))))))))))))))))
    (by decide +kernel)

private theorem derived788 : CNF.Clause.eval v [(923,false),(2749,false),(2475,true),(2510,false),(615,true),(2509,false)] = true :=
  infer_clause
    (.cons (derived739 v basis) (.cons (derived761 v basis) (.cons (derived666 v basis) (.cons (derived741 v basis) (.cons (derived745 v basis) (.cons (basis (.cu 2 7 9 12 13)) (.cons (derived58 v basis) (.cons (basis (.jj 2 11 3 9 7 8)) (.cons (basis (.p11 3 9 10 11)) (.cons (basis (.cu 1 2 7 8 10)) (.cons (basis (.jj 2 10 3 9 6 7)) (.cons (basis (.jj 7 13 9 12 8 10)) (.cons (basis (.cu 6 7 10 11 13)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (basis (.jj 2 11 3 9 7 10)) (.cons (basis (.jj 7 14 9 12 10 13)) (.cons (basis (.cu 1 2 7 10 13)) .nil)))))))))))))))))
    (by decide +kernel)

private theorem derived789 : CNF.Clause.eval v [(1675,true),(888,true),(2782,true),(616,true),(872,true),(3022,false),(2475,true),(3021,false)] = true :=
  infer_clause
    (.cons (derived502 v basis) (.cons (basis (.jj 8 14 11 12 10 13)) (.cons (derived30 v basis) (.cons (derived409 v basis) (.cons (derived407 v basis) (.cons (basis (.cu 8 10 11 12 13)) (.cons (basis (.p10 6 8 10 11)) (.cons (derived604 v basis) .nil))))))))
    (by decide +kernel)

private theorem derived790 : CNF.Clause.eval v [(888,true),(2782,true),(3021,false),(616,true),(872,true),(3022,false),(2475,true)] = true :=
  infer_clause
    (.cons (derived761 v basis) (.cons (derived789 v basis) (.cons (derived576 v basis) (.cons (basis (.cu 6 8 11 12 13)) .nil))))
    (by decide +kernel)

private theorem derived791 : CNF.Clause.eval v [(2475,true),(1383,true),(615,true),(3294,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived752 v basis) (.cons (derived742 v basis) (.cons (derived666 v basis) (.cons (derived745 v basis) (.cons (derived750 v basis) (.cons (derived295 v basis) (.cons (derived787 v basis) (.cons (derived522 v basis) (.cons (basis (.cu 2 3 5 6 10)) (.cons (derived781 v basis) (.cons (derived503 v basis) (.cons (derived447 v basis) (.cons (derived521 v basis) (.cons (derived415 v basis) (.cons (derived778 v basis) (.cons (derived411 v basis) (.cons (basis (.jk 9 14 12 10 11 13)) (.cons (derived788 v basis) (.cons (derived549 v basis) (.cons (derived370 v basis) (.cons (basis (.jj 5 13 9 11 6 8)) (.cons (basis (.jj 5 13 9 11 6 10)) (.cons (basis (.cu 2 3 6 8 13)) (.cons (basis (.cu 6 8 13 14 15)) (.cons (basis (.cu 1 2 6 8 13)) (.cons (basis (.cu 6 10 13 14 15)) (.cons (basis (.jj 7 14 9 12 8 13)) (.cons (basis (.cu 2 3 7 8 13)) (.cons (derived790 v basis) .nil)))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived792 : CNF.Clause.eval v [(1383,true),(615,true),(3294,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived747 v basis) (.cons (derived666 v basis) (.cons (derived761 v basis) (.cons (derived745 v basis) (.cons (derived750 v basis) (.cons (derived783 v basis) (.cons (derived516 v basis) (.cons (derived682 v basis) (.cons (derived781 v basis) (.cons (derived566 v basis) (.cons (derived295 v basis) (.cons (derived787 v basis) (.cons (derived791 v basis) (.cons (basis (.jj 5 11 9 10 6 8)) (.cons (basis (.p10 6 8 11 13)) (.cons (basis (.cu 6 8 11 12 13)) (.cons (basis (.cu 6 8 13 14 15)) (.cons (derived576 v basis) (.cons (basis (.jj 7 14 9 12 8 13)) (.cons (basis (.cu 2 3 7 8 13)) .nil))))))))))))))))))))
    (by decide +kernel)

private theorem derived793 : CNF.Clause.eval v [(2475,false),(1383,false),(615,true),(2476,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived741 v basis) (.cons (derived743 v basis) (.cons (derived465 v basis) (.cons (derived428 v basis) (.cons (basis (.cu 2 3 9 10 11)) (.cons (derived105 v basis) (.cons (derived389 v basis) (.cons (derived679 v basis) (.cons (derived107 v basis) (.cons (basis (.jj 2 11 3 10 6 7)) (.cons (basis (.ca 0 4 10 11 13 14)) (.cons (derived457 v basis) .nil))))))))))))
    (by decide +kernel)

private theorem derived794 : CNF.Clause.eval v [(2749,true),(2475,true),(1383,false),(615,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived741 v basis) (.cons (derived507 v basis) (.cons (derived511 v basis) (.cons (basis (.cu 5 6 7 10 11)) (.cons (basis (.jj 2 10 3 9 6 7)) .nil)))))
    (by decide +kernel)

private theorem derived795 : CNF.Clause.eval v [(1659,true),(3311,false),(615,true),(2492,true)] = true :=
  infer_clause
    (.cons (derived743 v basis) (.cons (derived741 v basis) (.cons (derived629 v basis) (.cons (basis (.jj 2 11 3 9 6 7)) (.cons (basis (.cu 8 11 12 14 15)) (.cons (derived549 v basis) .nil))))))
    (by decide +kernel)

private theorem derived796 : CNF.Clause.eval v [(3311,false),(2749,false),(650,true),(1998,false),(1383,false),(615,true),(2492,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived741 v basis) (.cons (derived795 v basis) (.cons (basis (.cu 5 6 7 11 13)) (.cons (derived426 v basis) (.cons (basis (.jj 7 15 12 14 11 13)) (.cons (derived370 v basis) (.cons (basis (.cu 8 10 11 13 15)) (.cons (basis (.jj 2 11 3 9 8 10)) .nil))))))))
    (by decide +kernel)

private theorem derived797 : CNF.Clause.eval v [(615,true),(3294,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived739 v basis) (.cons (derived666 v basis) (.cons (derived745 v basis) (.cons (derived743 v basis) (.cons (derived741 v basis) (.cons (derived783 v basis) (.cons (derived516 v basis) (.cons (derived781 v basis) (.cons (derived503 v basis) (.cons (derived778 v basis) (.cons (derived411 v basis) (.cons (derived473 v basis) (.cons (derived450 v basis) (.cons (derived47 v basis) (.cons (derived34 v basis) (.cons (derived792 v basis) (.cons (derived92 v basis) (.cons (basis (.cu 5 6 7 12 13)) (.cons (basis (.jj 7 13 9 12 8 10)) (.cons (derived458 v basis) (.cons (basis (.cu 8 10 13 14 15)) (.cons (basis (.cu 1 2 8 10 13)) (.cons (derived793 v basis) (.cons (derived794 v basis) (.cons (derived796 v basis) (.cons (derived552 v basis) (.cons (basis (.jj 7 14 9 12 10 13)) (.cons (basis (.cu 5 6 7 10 13)) (.cons (derived555 v basis) (.cons (basis (.jj 2 10 3 9 6 7)) (.cons (basis (.cu 7 10 11 12 13)) (.cons (derived433 v basis) .nil))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived798 : CNF.Clause.eval v [(2510,false),(3294,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived666 v basis) (.cons (derived739 v basis) (.cons (derived744 v basis) (.cons (derived745 v basis) (.cons (derived750 v basis) (.cons (derived743 v basis) (.cons (derived741 v basis) (.cons (derived781 v basis) (.cons (derived503 v basis) (.cons (derived551 v basis) (.cons (derived797 v basis) (.cons (derived19 v basis) (.cons (derived81 v basis) (.cons (basis (.cu 2 6 9 11 13)) (.cons (derived370 v basis) (.cons (derived783 v basis) (.cons (derived516 v basis) (.cons (derived111 v basis) (.cons (basis (.p10 2 6 9 10)) (.cons (basis (.cu 2 6 9 10 11)) (.cons (derived778 v basis) (.cons (derived411 v basis) (.cons (derived10 v basis) (.cons (basis (.jj 7 13 9 12 8 10)) (.cons (basis (.cu 8 10 13 14 15)) (.cons (basis (.cu 2 7 9 12 13)) (.cons (derived58 v basis) (.cons (basis (.jj 7 14 9 12 10 13)) (.cons (basis (.jk 9 14 12 10 11 13)) (.cons (basis (.cu 2 3 7 10 13)) (.cons (basis (.cu 1 2 7 10 13)) (.cons (basis (.cu 2 6 10 11 13)) (.cons (basis (.p01 3 6 7 10)) (.cons (basis (.jj 2 11 3 9 7 10)) (.cons (derived375 v basis) (.cons (basis (.cu 7 10 11 12 13)) .nil))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived799 : CNF.Clause.eval v [(3294,true),(3038,true)] = true :=
  infer_clause
    (.cons (derived741 v basis) (.cons (derived761 v basis) (.cons (derived745 v basis) (.cons (derived743 v basis) (.cons (derived740 v basis) (.cons (derived752 v basis) (.cons (derived747 v basis) (.cons (derived666 v basis) (.cons (derived739 v basis) (.cons (derived744 v basis) (.cons (derived778 v basis) (.cons (derived411 v basis) (.cons (derived473 v basis) (.cons (derived538 v basis) (.cons (derived781 v basis) (.cons (derived503 v basis) (.cons (derived551 v basis) (.cons (derived783 v basis) (.cons (derived516 v basis) (.cons (derived111 v basis) (.cons (derived797 v basis) (.cons (derived10 v basis) (.cons (derived19 v basis) (.cons (derived35 v basis) (.cons (basis (.cu 2 6 7 12 13)) (.cons (basis (.jj 7 13 9 12 8 10)) (.cons (derived81 v basis) (.cons (basis (.cu 2 6 8 12 13)) (.cons (derived458 v basis) (.cons (basis (.cu 8 10 13 14 15)) (.cons (basis (.cu 2 6 9 10 13)) (.cons (basis (.cu 2 6 9 10 11)) (.cons (basis (.p10 2 6 9 10)) (.cons (basis (.cu 2 6 9 11 13)) (.cons (basis (.ca 4 5 9 10 13 14)) (.cons (basis (.ca 4 5 9 11 13 14)) (.cons (derived370 v basis) (.cons (basis (.cu 2 3 5 9 10)) (.cons (derived798 v basis) (.cons (derived553 v basis) (.cons (derived552 v basis) (.cons (derived774 v basis) (.cons (derived21 v basis) (.cons (derived205 v basis) (.cons (derived372 v basis) (.cons (basis (.jj 2 10 6 9 5 7)) (.cons (basis (.jj 2 11 3 9 5 7)) (.cons (basis (.cu 5 7 10 12 13)) (.cons (basis (.cu 5 7 11 12 13)) (.cons (derived497 v basis) (.cons (derived575 v basis) (.cons (basis (.cu 2 6 7 10 11)) (.cons (basis (.cu 2 6 7 11 13)) (.cons (basis (.jj 7 13 9 12 10 11)) (.cons (basis (.jj 7 15 12 14 11 13)) (.cons (basis (.cu 8 10 11 13 15)) (.cons (basis (.jk 7 12 9 8 10 11)) (.cons (basis (.jj 5 11 6 7 8 10)) (.cons (basis (.cu 10 11 12 14 15)) (.cons (basis (.cu 1 2 5 8 10)) (.cons (derived468 v basis) (.cons (basis (.jj 2 11 3 9 5 8)) (.cons (basis (.cu 5 8 11 12 13)) .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived800 : CNF.Clause.eval v [(3038,true)] = true :=
  infer_clause
    (.cons (derived761 v basis) (.cons (derived750 v basis) (.cons (derived744 v basis) (.cons (derived747 v basis) (.cons (derived667 v basis) (.cons (derived752 v basis) (.cons (derived748 v basis) (.cons (derived739 v basis) (.cons (derived666 v basis) (.cons (derived741 v basis) (.cons (derived740 v basis) (.cons (derived743 v basis) (.cons (derived566 v basis) (.cons (derived799 v basis) (.cons (basis (.cu 11 12 13 14 15)) (.cons (basis (.cu 10 12 13 14 15)) (.cons (basis (.cu 8 12 13 14 15)) (.cons (derived167 v basis) (.cons (derived224 v basis) (.cons (derived262 v basis) (.cons (derived154 v basis) (.cons (basis (.cu 2 3 7 8 10)) (.cons (derived376 v basis) (.cons (derived491 v basis) (.cons (derived414 v basis) (.cons (derived547 v basis) (.cons (derived569 v basis) (.cons (basis (.ca 4 5 9 11 13 14)) (.cons (derived370 v basis) (.cons (basis (.cu 2 3 5 9 11)) (.cons (basis (.jj 2 11 3 9 6 7)) (.cons (basis (.p11 3 9 10 11)) (.cons (derived384 v basis) (.cons (derived19 v basis) (.cons (derived35 v basis) (.cons (basis (.jk 5 13 9 7 8 12)) (.cons (derived81 v basis) (.cons (basis (.cu 2 6 8 10 12)) (.cons (basis (.cu 2 3 5 7 8)) (.cons (derived170 v basis) (.cons (derived169 v basis) (.cons (basis (.p00 8 10 11 13)) (.cons (basis (.cu 5 8 10 11 12)) (.cons (derived522 v basis) (.cons (basis (.cu 8 10 13 14 15)) (.cons (basis (.jj 2 10 3 9 5 8)) (.cons (derived21 v basis) (.cons (derived205 v basis) (.cons (derived372 v basis) (.cons (basis (.jj 2 10 6 9 5 7)) (.cons (basis (.cu 1 2 5 8 12)) (.cons (basis (.cu 5 7 10 11 12)) (.cons (basis (.jj 5 13 6 7 8 12)) (.cons (derived555 v basis) (.cons (derived513 v basis) (.cons (basis (.cu 2 6 7 10 13)) (.cons (basis (.p21 7 10 13 14)) .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived801 : CNF.Clause.eval v [(2749,false)] = true :=
  infer_clause
    (.cons (derived800 v basis) (.cons (derived666 v basis) (.cons (basis (.cu 10 11 13 14 15)) .nil)))
    (by decide +kernel)

private theorem derived802 : CNF.Clause.eval v [(2237,false)] = true :=
  infer_clause
    (.cons (derived800 v basis) (.cons (derived666 v basis) (.cons (basis (.cu 8 11 13 14 15)) .nil)))
    (by decide +kernel)

private theorem derived803 : CNF.Clause.eval v [(1725,false)] = true :=
  infer_clause
    (.cons (derived800 v basis) (.cons (derived666 v basis) (.cons (basis (.cu 6 11 13 14 15)) .nil)))
    (by decide +kernel)

private theorem derived804 : CNF.Clause.eval v [(1981,false)] = true :=
  infer_clause
    (.cons (derived800 v basis) (.cons (derived666 v basis) (.cons (basis (.cu 7 11 13 14 15)) .nil)))
    (by decide +kernel)

private theorem derived805 : CNF.Clause.eval v [(2509,false)] = true :=
  infer_clause
    (.cons (derived802 v basis) (.cons (derived745 v basis) (.cons (derived761 v basis) (.cons (basis (.jj 7 13 9 12 8 11)) .nil))))
    (by decide +kernel)

private theorem derived806 : CNF.Clause.eval v [(2477,false)] = true :=
  infer_clause
    (.cons (derived802 v basis) (.cons (derived761 v basis) (.cons (derived398 v basis) .nil)))
    (by decide +kernel)

private theorem derived807 : CNF.Clause.eval v [(888,true)] = true :=
  infer_clause
    (.cons (derived802 v basis) (.cons (derived761 v basis) (.cons (derived444 v basis) .nil)))
    (by decide +kernel)

private theorem derived808 : CNF.Clause.eval v [(1659,true)] = true :=
  infer_clause
    (.cons (derived804 v basis) (.cons (derived743 v basis) (.cons (derived557 v basis) .nil)))
    (by decide +kernel)

private theorem derived809 : CNF.Clause.eval v [(1692,true)] = true :=
  infer_clause
    (.cons (derived805 v basis) (.cons (derived744 v basis) (.cons (derived101 v basis) .nil)))
    (by decide +kernel)

private theorem derived810 : CNF.Clause.eval v [(1690,true)] = true :=
  infer_clause
    (.cons (derived806 v basis) (.cons (derived744 v basis) (.cons (derived527 v basis) .nil)))
    (by decide +kernel)

private theorem derived811 : CNF.Clause.eval v [(1932,false)] = true :=
  infer_clause
    (.cons (derived807 v basis) (.cons (derived154 v basis) .nil))
    (by decide +kernel)

private theorem derived812 : CNF.Clause.eval v [(1930,false)] = true :=
  infer_clause
    (.cons (derived807 v basis) (.cons (derived750 v basis) (.cons (basis (.cu 2 3 7 8 10)) .nil)))
    (by decide +kernel)

private theorem derived813 : CNF.Clause.eval v [(3021,true)] = true :=
  infer_clause
    (.cons (derived808 v basis) (.cons (derived666 v basis) (.cons (derived262 v basis) .nil)))
    (by decide +kernel)

private theorem derived814 : CNF.Clause.eval v [(2219,true)] = true :=
  infer_clause
    (.cons (derived812 v basis) (.cons (derived801 v basis) (.cons (derived441 v basis) .nil)))
    (by decide +kernel)

private theorem derived815 : CNF.Clause.eval v [(3294,false)] = true :=
  infer_clause
    (.cons (derived813 v basis) (.cons (derived666 v basis) (.cons (basis (.cu 11 12 13 14 15)) .nil)))
    (by decide +kernel)

private theorem derived816 : CNF.Clause.eval v [(2748,false)] = true :=
  infer_clause
    (.cons (derived813 v basis) (.cons (derived801 v basis) (.cons (basis (.p10 10 11 12 13)) .nil)))
    (by decide +kernel)

private theorem derived817 : CNF.Clause.eval v [(2236,false)] = true :=
  infer_clause
    (.cons (derived813 v basis) (.cons (derived802 v basis) (.cons (basis (.p10 8 11 12 13)) .nil)))
    (by decide +kernel)

private theorem derived818 : CNF.Clause.eval v [(1724,false)] = true :=
  infer_clause
    (.cons (derived813 v basis) (.cons (derived803 v basis) (.cons (basis (.p10 6 11 12 13)) .nil)))
    (by decide +kernel)

private theorem derived819 : CNF.Clause.eval v [(924,true)] = true :=
  infer_clause
    (.cons (derived815 v basis) (.cons (derived805 v basis) (.cons (derived411 v basis) .nil)))
    (by decide +kernel)

private theorem derived820 : CNF.Clause.eval v [(1436,true)] = true :=
  infer_clause
    (.cons (derived815 v basis) (.cons (derived805 v basis) (.cons (derived747 v basis) (.cons (basis (.ca 4 5 9 12 13 14)) .nil))))
    (by decide +kernel)

private theorem derived821 : CNF.Clause.eval v [(2253,true)] = true :=
  infer_clause
    (.cons (derived815 v basis) (.cons (derived811 v basis) (.cons (derived540 v basis) .nil)))
    (by decide +kernel)

private theorem derived822 : CNF.Clause.eval v [(2476,false)] = true :=
  infer_clause
    (.cons (derived817 v basis) (.cons (derived761 v basis) (.cons (derived475 v basis) .nil)))
    (by decide +kernel)

private theorem derived823 : CNF.Clause.eval v [(1400,true)] = true :=
  infer_clause
    (.cons (derived817 v basis) (.cons (derived761 v basis) (.cons (derived820 v basis) (.cons (basis (.jk 5 12 9 7 8 11)) .nil))))
    (by decide +kernel)

private theorem derived824 : CNF.Clause.eval v [(855,false)] = true :=
  infer_clause
    (.cons (derived823 v basis) (.cons (derived752 v basis) (.cons (basis (.cu 2 3 5 7 8)) .nil)))
    (by decide +kernel)

private theorem derived825 : CNF.Clause.eval v [(2220,true),(1674,true)] = true :=
  infer_clause
    (.cons (derived741 v basis) (.cons (derived819 v basis) (.cons (derived814 v basis) (.cons (derived748 v basis) (.cons (basis (.jj 2 12 3 9 8 10)) (.cons (derived530 v basis) (.cons (basis (.cu 1 2 8 10 11)) (.cons (derived61 v basis) .nil))))))))
    (by decide +kernel)

private theorem derived826 : CNF.Clause.eval v [(598,true),(600,false),(617,false)] = true :=
  infer_clause
    (.cons (derived740 v basis) (.cons (derived817 v basis) (.cons (derived809 v basis) (.cons (derived372 v basis) (.cons (basis (.p21 2 5 6 9)) (.cons (basis (.cu 1 2 5 8 11)) (.cons (basis (.jj 5 12 6 9 8 11)) .nil)))))))
    (by decide +kernel)

private theorem derived827 : CNF.Clause.eval v [(615,false),(2765,false),(922,false)] = true :=
  infer_clause
    (.cons (derived814 v basis) (.cons (derived741 v basis) (.cons (derived739 v basis) (.cons (derived824 v basis) (.cons (derived19 v basis) (.cons (derived35 v basis) (.cons (derived81 v basis) (.cons (basis (.cu 2 6 8 10 11)) (.cons (derived825 v basis) (.cons (basis (.cu 5 8 10 12 13)) (.cons (basis (.jj 2 10 3 9 5 8)) (.cons (derived826 v basis) (.cons (derived21 v basis) (.cons (derived55 v basis) (.cons (derived522 v basis) (.cons (basis (.jk 0 9 4 3 5 7)) (.cons (derived60 v basis) .nil)))))))))))))))))
    (by decide +kernel)

private theorem derived828 : CNF.Clause.eval v [(2220,false),(2765,false),(2475,true)] = true :=
  infer_clause
    (.cons (derived747 v basis) (.cons (derived816 v basis) (.cons (derived752 v basis) (.cons (derived667 v basis) (.cons (derived801 v basis) (.cons (derived819 v basis) (.cons (derived741 v basis) (.cons (derived802 v basis) (.cons (derived817 v basis) (.cons (derived740 v basis) (.cons (derived511 v basis) (.cons (derived827 v basis) (.cons (basis (.jj 2 12 3 9 6 7)) (.cons (derived415 v basis) (.cons (basis (.ca 4 5 9 10 11 12)) (.cons (basis (.cu 2 3 5 9 10)) (.cons (derived384 v basis) (.cons (basis (.cu 5 8 10 12 13)) (.cons (basis (.cu 6 8 10 12 13)) (.cons (basis (.jj 2 10 3 9 5 8)) (.cons (basis (.jj 2 10 3 9 6 8)) (.cons (basis (.cu 1 2 6 8 11)) (.cons (basis (.jk 5 13 9 6 8 11)) (.cons (derived295 v basis) (.cons (derived21 v basis) (.cons (basis (.jj 5 12 6 7 8 11)) (.cons (derived372 v basis) (.cons (basis (.cu 1 2 5 8 11)) .nil))))))))))))))))))))))))))))
    (by decide +kernel)

private theorem derived829 : CNF.Clause.eval v [(2765,false),(2475,true)] = true :=
  infer_clause
    (.cons (derived801 v basis) (.cons (derived739 v basis) (.cons (derived814 v basis) (.cons (derived741 v basis) (.cons (derived819 v basis) (.cons (derived511 v basis) (.cons (derived827 v basis) (.cons (derived450 v basis) (.cons (derived47 v basis) (.cons (derived34 v basis) (.cons (derived828 v basis) (.cons (basis (.cu 1 2 8 10 11)) (.cons (basis (.jj 2 12 3 9 8 10)) .nil)))))))))))))
    (by decide +kernel)

private theorem derived830 : CNF.Clause.eval v [(2475,true)] = true :=
  infer_clause
    (.cons (derived801 v basis) (.cons (derived810 v basis) (.cons (derived822 v basis) (.cons (derived815 v basis) (.cons (derived741 v basis) (.cons (derived824 v basis) (.cons (derived818 v basis) (.cons (derived752 v basis) (.cons (derived511 v basis) (.cons (derived829 v basis) (.cons (derived485 v basis) (.cons (derived765 v basis) (.cons (basis (.ca 4 9 10 12 13 14)) (.cons (basis (.jj 2 10 3 9 6 7)) (.cons (derived523 v basis) (.cons (basis (.cu 5 6 7 10 12)) (.cons (basis (.jj 5 12 7 10 6 11)) (.cons (derived522 v basis) (.cons (basis (.cu 2 3 5 6 11)) .nil)))))))))))))))))))
    (by decide +kernel)

private theorem derived831 : CNF.Clause.eval v [(617,false)] = true :=
  infer_clause
    (.cons (derived830 v basis) (.cons (derived810 v basis) (.cons (basis (.cu 2 6 9 10 11)) .nil)))
    (by decide +kernel)

private theorem derived832 : CNF.Clause.eval v [(2782,true)] = true :=
  infer_clause
    (.cons (derived830 v basis) (.cons (derived806 v basis) (.cons (derived118 v basis) .nil)))
    (by decide +kernel)

private theorem derived833 : CNF.Clause.eval v [(649,false)] = true :=
  infer_clause
    (.cons (derived831 v basis) (.cons (derived47 v basis) .nil))
    (by decide +kernel)

private theorem derived834 : CNF.Clause.eval v [(2221,false)] = true :=
  infer_clause
    (.cons (derived832 v basis) (.cons (derived666 v basis) (.cons (basis (.cu 8 10 13 14 15)) .nil)))
    (by decide +kernel)

private theorem derived835 : CNF.Clause.eval v [(296,true)] = true :=
  infer_clause
    (.cons (derived833 v basis) (.cons (derived739 v basis) (.cons (derived34 v basis) .nil)))
    (by decide +kernel)

private theorem derived836 : CNF.Clause.eval v [(2220,false)] = true :=
  infer_clause
    (.cons (derived834 v basis) (.cons (derived821 v basis) (.cons (basis (.p00 8 10 12 13)) .nil)))
    (by decide +kernel)

private theorem derived837 : CNF.Clause.eval v [(650,false)] = true :=
  infer_clause
    (.cons (derived835 v basis) (.cons (derived814 v basis) (.cons (basis (.cu 1 2 8 10 11)) .nil)))
    (by decide +kernel)

private theorem derived838 : CNF.Clause.eval v [] = true :=
  infer_clause
    (.cons (derived837 v basis) (.cons (derived836 v basis) (.cons (derived819 v basis) (.cons (derived741 v basis) (.cons (basis (.jj 2 12 3 9 8 10)) .nil)))))
    (by decide +kernel)

end Certificate

private theorem contradiction (h : Coloring) (hp : PacketOn h) (hn : ¬ Shape h)
    (p0 : h 6 7 8 = true) (p1 : h 6 7 9 = false) (p2 : h 7 8 9 = false)
    (l0 : h 0 1 2 = false) (l1 : h 1 2 3 = false) (l2 : h 2 3 4 = false) : False := by
  exact Bool.noConfusion (derived838 (assignment h) (clauses_sound h hp hn p0 p1 p2 l0 l1 l2))

/-- The four configurations are forced using 91 of the 1,820 four-label tests. -/
theorem restricted_obstruction (h : Coloring) (hp : PacketOn h)
    (p0 : h 6 7 8 = true) (p1 : h 6 7 9 = false)
    (l0 : h 0 1 2 = false) (l1 : h 1 2 3 = false) (l2 : h 2 3 4 = false) : Shape h := by
  by_contra hn
  have central := hp 6 7 8 9 (by decide) (by decide) (by decide) (by decide)
  have p2 : h 7 8 9 = false := by grind
  exact contradiction h hp hn p0 p1 p2 l0 l1 l2

theorem tested_card : tested.toFinset.card = 91 := by decide +kernel
/-- This coloring passes the 91 checks and has the required fixed signs.
On quadruple (0,1,2,4) its signs are 0100. -/
def nonpacket (a b c : Fin 16) : Bool :=
  decide ((a = 6 ∧ b = 7 ∧ c = 8) ∨ (a = 0 ∧ b = 1 ∧ c = 4))

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem finite_check : ∀ a b c d : Fin 16, a<b → b<c → c<d → code a b c d ∈ tested →
    (nonpacket a b c = nonpacket a b d ∧ nonpacket a b d = nonpacket a c d) ∨
    (nonpacket a b c = nonpacket a b d ∧ nonpacket a c d = nonpacket b c d) ∨
    (nonpacket a b d = nonpacket a c d ∧ nonpacket a c d = nonpacket b c d) := by
  decide +kernel

theorem passes_tests_but_not_global :
    PacketOn nonpacket ∧ nonpacket 6 7 8 = true ∧ nonpacket 6 7 9 = false ∧
    nonpacket 7 8 9 = false ∧ nonpacket 0 1 2 = false ∧ nonpacket 1 2 3 = false ∧
    nonpacket 2 3 4 = false ∧
    ¬ ((nonpacket 0 1 2 = nonpacket 0 1 4 ∧ nonpacket 0 1 4 = nonpacket 0 2 4) ∨
       (nonpacket 0 1 2 = nonpacket 0 1 4 ∧ nonpacket 0 2 4 = nonpacket 1 2 4) ∨
       (nonpacket 0 1 4 = nonpacket 0 2 4 ∧ nonpacket 0 2 4 = nonpacket 1 2 4)) :=
  ⟨fun a b c d hm hab hbc hcd => finite_check a b c d hab hbc hcd hm,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

#print axioms restricted_obstruction
#print axioms passes_tests_but_not_global
end AnchoredSignature16
