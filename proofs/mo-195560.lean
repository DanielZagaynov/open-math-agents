import OMAStatements.S_mo_195560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_195560.main := by
  intro X E S _ _ _ r p dx de ds H D K z h k t n m hK hH hrH hrD hdx hz hp hpz hn hm
  subst hK
  have h1 : (-5*H+D)^4 = (625:ℤ) • H^4
      + D * (-500*H^3 + 150*H^2*D - 20*H*D^2 + D^3) := by
    rw [zsmul_eq_mul]; push_cast; ring
  have hrQ : r (-500*H^3 + 150*H^2*D - 20*H*D^2 + D^3)
      = p (-500*h^3 - n*m + 20*h*m) + p (-150*h^2 - n^2 + 20*h*n + m) * z
        + (z^2 + p n*z + p m)*(p (n - 20*h) - z) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hrH, hrD]
    ring
  have hB : (-150*h^2 - n^2 + 20*h*n + m : S)
      = ((-65:ℤ) • h^2 + (15:ℤ) • (h*k)) - t := by
    rw [zsmul_eq_mul, zsmul_eq_mul]; subst hn; push_cast; linear_combination hm
  rw [h1, map_add, map_zsmul, hH, hdx, hrQ, hz, zero_mul, add_zero, map_add, hp, hpz, hB,
    map_sub, map_add, map_zsmul, map_zsmul]
  simp only [smul_eq_mul]
  ring
