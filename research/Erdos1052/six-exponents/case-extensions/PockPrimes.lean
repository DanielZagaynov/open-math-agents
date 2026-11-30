import Mathlib

/-! Lucas certificates for the prime divisors of the known factor of P−1. -/

namespace Erdos15391Pock

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

private theorem prime_1239619 : Nat.Prime 1239619 := by
  refine lucas_primality 1239619 (2 : ZMod 1239619) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 1239619 - 1 = [2^1, 3^1, 206603^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_1519277 : Nat.Prime 1519277 := by
  refine lucas_primality 1519277 (2 : ZMod 1519277) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 1519277 - 1 = [2^2, 11^2, 43^1, 73^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_1557973 : Nat.Prime 1557973 := by
  refine lucas_primality 1557973 (2 : ZMod 1557973) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 1557973 - 1 = [2^2, 3^2, 13^1, 3329^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_1652897 : Nat.Prime 1652897 := by
  refine lucas_primality 1652897 (3 : ZMod 1652897) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 1652897 - 1 = [2^5, 7^1, 47^1, 157^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_1679033 : Nat.Prime 1679033 := by
  refine lucas_primality 1679033 (3 : ZMod 1679033) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 1679033 - 1 = [2^3, 41^1, 5119^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_1868569 : Nat.Prime 1868569 := by
  refine lucas_primality 1868569 (11 : ZMod 1868569) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 1868569 - 1 = [2^3, 3^1, 13^1, 53^1, 113^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_2290927 : Nat.Prime 2290927 := by
  refine lucas_primality 2290927 (3 : ZMod 2290927) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 2290927 - 1 = [2^1, 3^1, 11^1, 103^1, 337^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_3153203 : Nat.Prime 3153203 := by
  refine lucas_primality 3153203 (2 : ZMod 3153203) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 3153203 - 1 = [2^1, 13^2, 19^1, 491^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_11259607 : Nat.Prime 11259607 := by
  refine lucas_primality 11259607 (3 : ZMod 11259607) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 11259607 - 1 = [2^1, 3^1, 71^1, 26431^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_21269879 : Nat.Prime 21269879 := by
  refine lucas_primality 21269879 (7 : ZMod 21269879) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 21269879 - 1 = [2^1, 7^1, 1519277^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_1519277).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_45038429 : Nat.Prime 45038429 := by
  refine lucas_primality 45038429 (2 : ZMod 45038429) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 45038429 - 1 = [2^2, 11259607^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_11259607).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_47973421 : Nat.Prime 47973421 := by
  refine lucas_primality 47973421 (2 : ZMod 47973421) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 47973421 - 1 = [2^2, 3^2, 5^1, 11^1, 24229^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_49584761 : Nat.Prime 49584761 := by
  refine lucas_primality 49584761 (3 : ZMod 49584761) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 49584761 - 1 = [2^3, 5^1, 1239619^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_1239619).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_55027127 : Nat.Prime 55027127 := by
  refine lucas_primality 55027127 (5 : ZMod 55027127) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 55027127 - 1 = [2^1, 7^1, 11^1, 357319^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_63064061 : Nat.Prime 63064061 := by
  refine lucas_primality 63064061 (2 : ZMod 63064061) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 63064061 - 1 = [2^2, 5^1, 3153203^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_3153203).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_90076859 : Nat.Prime 90076859 := by
  refine lucas_primality 90076859 (2 : ZMod 90076859) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 90076859 - 1 = [2^1, 45038429^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_45038429).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_180153719 : Nat.Prime 180153719 := by
  refine lucas_primality 180153719 (7 : ZMod 180153719) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 180153719 - 1 = [2^1, 90076859^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_90076859).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_244014559 : Nat.Prime 244014559 := by
  refine lucas_primality 244014559 (3 : ZMod 244014559) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 244014559 - 1 = [2^1, 3^1, 97^1, 227^1, 1847^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_260216347 : Nat.Prime 260216347 := by
  refine lucas_primality 260216347 (3 : ZMod 260216347) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 260216347 - 1 = [2^1, 3^1, 13^1, 47^1, 70981^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_854850173 : Nat.Prime 854850173 := by
  refine lucas_primality 854850173 (2 : ZMod 854850173) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 854850173 - 1 = [2^2, 11^1, 31^1, 626723^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_888630263 : Nat.Prime 888630263 := by
  refine lucas_primality 888630263 (5 : ZMod 888630263) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 888630263 - 1 = [2^1, 13^1, 479^1, 71353^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_1977326851 : Nat.Prime 1977326851 := by
  refine lucas_primality 1977326851 (10 : ZMod 1977326851) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 1977326851 - 1 = [2^1, 3^1, 5^2, 149^1, 88471^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_5331781579 : Nat.Prime 5331781579 := by
  refine lucas_primality 5331781579 (2 : ZMod 5331781579) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 5331781579 - 1 = [2^1, 3^1, 888630263^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_888630263).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_6816539713 : Nat.Prime 6816539713 := by
  refine lucas_primality 6816539713 (10 : ZMod 6816539713) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 6816539713 - 1 = [2^6, 3^1, 19^1, 1868569^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_1868569).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_7733695591 : Nat.Prime 7733695591 := by
  refine lucas_primality 7733695591 (3 : ZMod 7733695591) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 7733695591 - 1 = [2^1, 3^3, 5^1, 17^1, 19^1, 71^1, 1249^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_11863961107 : Nat.Prime 11863961107 := by
  refine lucas_primality 11863961107 (2 : ZMod 11863961107) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 11863961107 - 1 = [2^1, 3^1, 1977326851^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_1977326851).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_14673125249 : Nat.Prime 14673125249 := by
  refine lucas_primality 14673125249 (3 : ZMod 14673125249) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 14673125249 - 1 = [2^7, 137^1, 419^1, 1997^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_67065025793 : Nat.Prime 67065025793 := by
  refine lucas_primality 67065025793 (3 : ZMod 67065025793) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 67065025793 - 1 = [2^8, 397^1, 659881^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_144114881851 : Nat.Prime 144114881851 := by
  refine lucas_primality 144114881851 (2 : ZMod 144114881851) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 144114881851 - 1 = [2^1, 3^2, 5^2, 4933^1, 64921^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_370992718381 : Nat.Prime 370992718381 := by
  refine lucas_primality 370992718381 (2 : ZMod 370992718381) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 370992718381 - 1 = [2^2, 3^1, 5^1, 2699^1, 2290927^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_2290927).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_3204432629117 : Nat.Prime 3204432629117 := by
  refine lucas_primality 3204432629117 (2 : ZMod 3204432629117) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 3204432629117 - 1 = [2^2, 16699^1, 47973421^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_47973421).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_5764595274041 : Nat.Prime 5764595274041 := by
  refine lucas_primality 5764595274041 (3 : ZMod 5764595274041) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 5764595274041 - 1 = [2^3, 5^1, 144114881851^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_144114881851).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_11817185373491 : Nat.Prime 11817185373491 := by
  refine lucas_primality 11817185373491 (2 : ZMod 11817185373491) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 11817185373491 - 1 = [2^1, 5^1, 7^1, 29^1, 349^1, 2689^1, 6203^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_64088652582341 : Nat.Prime 64088652582341 := by
  refine lucas_primality 64088652582341 (3 : ZMod 64088652582341) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 64088652582341 - 1 = [2^2, 5^1, 3204432629117^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_3204432629117).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_90955385312569 : Nat.Prime 90955385312569 := by
  refine lucas_primality 90955385312569 (11 : ZMod 90955385312569) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 90955385312569 - 1 = [2^3, 3^1, 7^1, 107^1, 223^1, 653^1, 34747^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_801813947455489 : Nat.Prime 801813947455489 := by
  refine lucas_primality 801813947455489 (13 : ZMod 801813947455489) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 801813947455489 - 1 = [2^11, 3^1, 11^1, 11863961107^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_11863961107).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_5821144660004417 : Nat.Prime 5821144660004417 := by
  refine lucas_primality 5821144660004417 (3 : ZMod 5821144660004417) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 5821144660004417 - 1 = [2^6, 90955385312569^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_90955385312569).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_6666074382053633 : Nat.Prime 6666074382053633 := by
  refine lucas_primality 6666074382053633 (3 : ZMod 6666074382053633) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 6666074382053633 - 1 = [2^8, 7^1, 13^1, 37^1, 7733695591^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_7733695591).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_23109623290285313 : Nat.Prime 23109623290285313 := by
  refine lucas_primality 23109623290285313 (3 : ZMod 23109623290285313) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 23109623290285313 - 1 = [2^8, 11^1, 45553^1, 180153719^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_180153719).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_26854840255883987 : Nat.Prime 26854840255883987 := by
  refine lucas_primality 26854840255883987 (2 : ZMod 26854840255883987) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 26854840255883987 - 1 = [2^1, 55027127^1, 244014559^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_55027127).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_244014559).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_9567572924371262046017 : Nat.Prime 9567572924371262046017 := by
  refine lucas_primality 9567572924371262046017 (3 : ZMod 9567572924371262046017) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 9567572924371262046017 - 1 = [2^6, 47^1, 59^1, 63064061^1, 854850173^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_63064061).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_854850173).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_61695423024738889427969 : Nat.Prime 61695423024738889427969 := by
  refine lucas_primality 61695423024738889427969 (3 : ZMod 61695423024738889427969) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 61695423024738889427969 - 1 = [2^10, 23^1, 191^1, 811^1, 795071^1, 21269879^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_21269879).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_122445075691330203409903 : Nat.Prime 122445075691330203409903 := by
  refine lucas_primality 122445075691330203409903 (3 : ZMod 122445075691330203409903) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 122445075691330203409903 - 1 = [2^1, 3^2, 4903^1, 260216347^1, 5331781579^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_260216347).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_5331781579).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_240354122126478440333921 : Nat.Prime 240354122126478440333921 := by
  refine lucas_primality 240354122126478440333921 (3 : ZMod 240354122126478440333921) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 240354122126478440333921 - 1 = [2^5, 5^1, 23^1, 113^1, 1557973^1, 370992718381^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_1557973).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_370992718381).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_348665017821592658425003049 : Nat.Prime 348665017821592658425003049 := by
  refine lucas_primality 348665017821592658425003049 (3 : ZMod 348665017821592658425003049) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 348665017821592658425003049 - 1 = [2^3, 19^1, 117437^1, 1652897^1, 11817185373491^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_1652897).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_11817185373491).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_92609553085585404807668167557233 : Nat.Prime 92609553085585404807668167557233 := by
  refine lucas_primality 92609553085585404807668167557233 (3 : ZMod 92609553085585404807668167557233) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 92609553085585404807668167557233 - 1 = [2^4, 15667^1, 5764595274041^1, 64088652582341^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_5764595274041).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_64088652582341).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_535416213312509542183690815920257 : Nat.Prime 535416213312509542183690815920257 := by
  refine lucas_primality 535416213312509542183690815920257 (7 : ZMod 535416213312509542183690815920257) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 535416213312509542183690815920257 - 1 = [2^7, 3^2, 67^1, 181^1, 313^1, 122445075691330203409903^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_122445075691330203409903).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_356063940232051511850588363095762012429634316295269 : Nat.Prime 356063940232051511850588363095762012429634316295269 := by
  refine lucas_primality 356063940232051511850588363095762012429634316295269 (2 : ZMod 356063940232051511850588363095762012429634316295269) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 356063940232051511850588363095762012429634316295269 - 1 = [2^2, 3^1, 17^1, 19^1, 9811^1, 26854840255883987^1, 348665017821592658425003049^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_26854840255883987).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_348665017821592658425003049).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

private theorem prime_347036209636062422126765701596624919383610384727682838909441 : Nat.Prime 347036209636062422126765701596624919383610384727682838909441 := by
  refine lucas_primality 347036209636062422126765701596624919383610384727682838909441 (37 : ZMod 347036209636062422126765701596624919383610384727682838909441) (by reduce_mod_char) (fun p hp hd => ?_)
  have fac : 347036209636062422126765701596624919383610384727682838909441 - 1 = [2^9, 3^1, 5^1, 11^1, 83^1, 139^1, 356063940232051511850588363095762012429634316295269^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨z,hz,hpz⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num1)).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp prime_356063940232051511850588363095762012429634316295269).mp (hp.dvd_of_dvd_pow hpz)]
    reduce_mod_char
    decide

def pockPs : List ℕ := [2, 3, 5, 13, 17, 19, 37, 149, 257, 293, 337, 2713, 3457, 14593, 93281, 1679033, 49584761, 6816539713, 14673125249, 67065025793, 801813947455489, 5821144660004417, 6666074382053633, 23109623290285313, 9567572924371262046017, 61695423024738889427969, 240354122126478440333921, 92609553085585404807668167557233, 535416213312509542183690815920257, 347036209636062422126765701596624919383610384727682838909441]

theorem pockPs_prime : ∀ p ∈ pockPs, Nat.Prime p := by
  intro p hp
  simp only [pockPs, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_1679033
  · exact prime_49584761
  · exact prime_6816539713
  · exact prime_14673125249
  · exact prime_67065025793
  · exact prime_801813947455489
  · exact prime_5821144660004417
  · exact prime_6666074382053633
  · exact prime_23109623290285313
  · exact prime_9567572924371262046017
  · exact prime_61695423024738889427969
  · exact prime_240354122126478440333921
  · exact prime_92609553085585404807668167557233
  · exact prime_535416213312509542183690815920257
  · exact prime_347036209636062422126765701596624919383610384727682838909441

end Erdos15391Pock

#print axioms Erdos15391Pock.pockPs_prime
