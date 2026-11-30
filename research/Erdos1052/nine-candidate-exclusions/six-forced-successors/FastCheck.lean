namespace UnitaryPerfectCandidateBounds

private def checkPrimeWitnesses (nodes : List ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | q::qs, d::ds => (if d=0 then nodes.contains q else decide (1<d ∧ d<q ∧ q%d=0)) && checkPrimeWitnesses nodes qs ds
  | _, _ => false

private theorem checkPrimeWitnesses_sound (nodes qs ds : List ℕ) (h : checkPrimeWitnesses nodes qs ds=true)
    {q : ℕ} (hq : q∈qs) (hp : q.Prime) : q∈nodes := by
  induction qs generalizing ds with
  | nil => simp at hq
  | cons p rest ih =>
    cases ds with
    | nil => simp [checkPrimeWitnesses] at h
    | cons d ds =>
      simp only [checkPrimeWitnesses,Bool.and_eq_true] at h
      obtain ⟨head,tail⟩ := h
      rcases List.mem_cons.mp hq with eq | rem
      · subst p
        by_cases hd : d=0
        · simpa [hd] using head
        · have div : 1<d ∧ d<q ∧ q%d=0 := by simpa [hd] using head
          exact (Nat.not_prime_of_dvd_of_lt (Nat.dvd_iff_mod_eq_zero.mpr div.2.2) div.1 div.2.1 hp).elim
      · exact ih _ tail rem

private def validSuccessors (w : ℕ) (ys : List ℕ) : List ℕ :=
  ys.flatMap fun y => ((List.range 41).map fun i => 2^(i+1)*y-1).filter (fun q =>
    decide (2224 ≤ q ∧ q ≤ cutoff ∧ q%3 = 1 ∧ q≠w ∧ q≠3967))

/-- A slice of the odd parts and a kernel-checked list of proper-divisor witnesses. -/
private structure CertifiedSuccessors (w : ℕ) (nodes : List ℕ) where
  parts : List ℕ
  divisors : List ℕ
  checked : checkPrimeWitnesses nodes (validSuccessors w parts) divisors = true

private theorem validSuccessors_mem {w q i y : ℕ} {ys : List ℕ} (hy : y∈ys) (hi : i<41)
    (h : q=2^(i+1)*y-1) (lo : 2224≤q) (hi' : q≤cutoff) (hm : q%3=1)
    (hw : q≠w) (hr : q≠3967) : q∈validSuccessors w ys := by
  apply List.mem_flatMap.mpr
  refine ⟨y,hy,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i,List.mem_range.mpr hi,h.symm⟩,?_⟩⟩
  exact decide_eq_true ⟨lo,hi',hm,hw,hr⟩

end UnitaryPerfectCandidateBounds
