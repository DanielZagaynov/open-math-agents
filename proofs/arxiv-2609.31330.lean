import OMAStatements.S_arxiv_2609_31330
import Mathlib

theorem OMA.cube_iff {G : Type*} [CommGroup G] [IsCyclic G] [Finite G]
    (h : 3 ∣ Nat.card G) (x : G) : (∃ y : G, y ^ 3 = x) ↔ x ^ (Nat.card G / 3) = 1 := by
  have hle : (powMonoidHom 3 : G →* G).range ≤ (powMonoidHom (Nat.card G / 3) : G →* G).ker := by
    rintro _ ⟨y, rfl⟩
    simp only [MonoidHom.mem_ker, powMonoidHom_apply]
    rw [← pow_mul, Nat.mul_div_cancel' h, pow_card_eq_one']
  have heq : (powMonoidHom 3 : G →* G).range = (powMonoidHom (Nat.card G / 3) : G →* G).ker := by
    apply Subgroup.eq_of_le_of_card_ge hle
    rw [IsCyclic.card_powMonoidHom_range, IsCyclic.card_powMonoidHom_ker,
      Nat.gcd_eq_right h, Nat.gcd_eq_right (Nat.div_dvd_of_dvd h)]
  have := congrArg (fun H : Subgroup G => x ∈ H) heq
  simpa [MonoidHom.mem_range, MonoidHom.mem_ker, powMonoidHom_apply] using this

theorem OMA.cube_all {G : Type*} [CommGroup G] [IsCyclic G] [Finite G]
    (h : Nat.Coprime (Nat.card G) 3) (x : G) : ∃ y : G, y ^ 3 = x := by
  have htop : (powMonoidHom 3 : G →* G).range = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [IsCyclic.card_powMonoidHom_range, h.gcd_eq_one, Nat.div_one]
  have hx : x ∈ (powMonoidHom 3 : G →* G).range := by rw [htop]; trivial
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, hy⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31330.main := by
  intro p hp hp3 a ha
  have h0 : (a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ha
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have hcube : (∃ b : ZMod p, b ^ 3 = (a : ZMod p)) ↔
      ∃ y : (ZMod p)ˣ, y ^ 3 = Units.mk0 (a : ZMod p) h0 := by
    constructor
    · rintro ⟨b, hb⟩
      have hb0 : b ≠ 0 := by
        rintro rfl; apply h0; rw [← hb]; simp
      exact ⟨Units.mk0 b hb0, Units.ext (by simp [hb])⟩
    · rintro ⟨y, hy⟩
      refine ⟨(y : ZMod p), ?_⟩
      have := congrArg Units.val hy
      simpa using this
  rw [hcube]
  have p2 := hp.out.two_le
  unfold OMA.S_arxiv_2609_31330.cubicSymbol
  by_cases h1 : p % 3 = 1
  · rw [if_pos h1, OMA.cube_iff (by rw [hcard]; omega), hcard]
    constructor
    · intro h; have := congrArg Units.val h; simpa using this
    · intro h; exact Units.ext (by simpa using h)
  · rw [if_neg h1]
    have h2 : p % 3 = 2 := by
      have : p % 3 ≠ 0 := by
        intro h0'
        have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0'
        rcases (Nat.dvd_prime hp.out).1 h3 with h | h <;> omega
      omega
    simp only [iff_true]
    apply OMA.cube_all
    rw [hcard, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    omega
