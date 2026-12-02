import Ordered197

/-! Soundness of the sparse base-16 valuation scan. -/
namespace Erdos1052FastRows
abbrev Entry := ℕ × ℕ × ℕ
def digit (bits index : ℕ) : ℕ := (bits >>> (4*index)) % 16

def scan (q bits : ℕ) : List Entry → Option ℕ
  | [] => some 0
  | e::es =>
    let v:=digit bits e.2.1
    if v=0 then scan q bits es
    else if q^v ∣ 1+e.1^e.2.2 then (scan q bits es).map (v+·)
    else none

theorem scan_sound (q bits : ℕ) {ds : List Entry} {tot : ℕ}
    (h : scan q bits ds=some tot) :
    (ds.map (fun e => digit bits e.2.1)).sum=tot ∧
    ∀ e∈ds, q^digit bits e.2.1 ∣ 1+e.1^e.2.2 := by
  induction ds generalizing tot with
  | nil => simpa [scan] using h
  | cons e es ih =>
    by_cases hz : digit bits e.2.1=0
    · have smaller : scan q bits es = some tot := by simpa [scan,hz] using h
      obtain ⟨hs,hd⟩ := ih smaller
      refine ⟨by simpa [hz] using hs,?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with eq | he
      · subst u; simp [hz]
      · exact hd u he
    · by_cases hv : q^digit bits e.2.1 ∣ 1+e.1^e.2.2
      · cases he : scan q bits es with
        | none => simp [scan,hz,hv,he] at h
        | some v =>
          obtain ⟨hs,hd⟩ := ih he
          have hh : digit bits e.2.1 + v = tot := by simpa [scan,hz,hv,he] using h
          refine ⟨by simp [hs,hh],?_⟩
          intro u hu
          rcases List.mem_cons.mp hu with eq | hmem
          · simpa [eq] using hv
          · exact hd u hmem
      · simp [scan,hz,hv] at h

end Erdos1052FastRows
#print axioms Erdos1052FastRows.scan_sound
