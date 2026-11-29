import OMAStatements.S_oeis_a077371
import OMAStatements.S_oeis_a077373

/-- A077373 is a subsequence of A077371. The internal-digit definitions
in the two registered problem statements agree definitionally. -/
theorem fibonacci_external_internal_corollary
    (h : type_of% @OMA.S_oeis_a077371.main) : type_of% @OMA.S_oeis_a077373.main := by
  apply h.subset
  rintro x ⟨hf, _, hi⟩
  exact ⟨hf, hi⟩

#print axioms fibonacci_external_internal_corollary
