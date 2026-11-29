import FibonacciDigitDeletion
import OMAStatements.S_oeis_a077371
import OMAStatements.S_oeis_a077373

theorem exact_A077371 : type_of% @OMA.S_oeis_a077371.main :=
  FibonacciDigitDeletion.finite_fibonacci_interiors
theorem exact_A077373 : type_of% @OMA.S_oeis_a077373.main :=
  FibonacciDigitDeletion.finite_fibonacci_interiors_and_exteriors

#print axioms exact_A077371
#print axioms exact_A077373
