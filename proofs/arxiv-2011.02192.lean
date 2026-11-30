import OMAStatements.S_arxiv_2011_02192
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_02192.main := by
  intro A _ P b h
  have := (Polynomial.dvd_iff_isRoot).2 h
  have h2 := map_dvd (expand A 2) this
  simpa [sub_eq_add_neg] using h2
