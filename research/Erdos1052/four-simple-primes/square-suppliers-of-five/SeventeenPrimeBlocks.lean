import SeventeenStates

/-! Every prime from 11 through 1000 lies in one of the supplied intervals. -/

namespace Erdos1052SeventeenStates

private def screened (p : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31].all fun q => decide (q∣p → q=1 ∨ q=p)

private theorem screened_prime {p : ℕ} (h : p.Prime) : screened p = true :=
  List.all_eq_true.mpr fun _ _ => decide_eq_true ((Nat.dvd_prime h).mp)

def pblock0 : List ℕ := [11, 13, 17, 19, 23, 29, 31, 37]

private theorem cover0 : ∀j∈Finset.range 40, 11≤j+0 → screened (j+0)=true → j+0∈pblock0 := by decide +kernel

def pblock1 : List ℕ := [41, 43, 47, 53, 59, 61, 67, 71, 73, 79]

private theorem cover1 : ∀j∈Finset.range 40, 11≤j+40 → screened (j+40)=true → j+40∈pblock1 := by decide +kernel

def pblock2 : List ℕ := [83, 89, 97, 101, 103, 107, 109, 113]

private theorem cover2 : ∀j∈Finset.range 40, 11≤j+80 → screened (j+80)=true → j+80∈pblock2 := by decide +kernel

def pblock3 : List ℕ := [127, 131, 137, 139, 149, 151, 157]

private theorem cover3 : ∀j∈Finset.range 40, 11≤j+120 → screened (j+120)=true → j+120∈pblock3 := by decide +kernel

def pblock4 : List ℕ := [163, 167, 173, 179, 181, 191, 193, 197, 199]

private theorem cover4 : ∀j∈Finset.range 40, 11≤j+160 → screened (j+160)=true → j+160∈pblock4 := by decide +kernel

def pblock5 : List ℕ := [211, 223, 227, 229, 233, 239]

private theorem cover5 : ∀j∈Finset.range 40, 11≤j+200 → screened (j+200)=true → j+200∈pblock5 := by decide +kernel

def pblock6 : List ℕ := [241, 251, 257, 263, 269, 271, 277]

private theorem cover6 : ∀j∈Finset.range 40, 11≤j+240 → screened (j+240)=true → j+240∈pblock6 := by decide +kernel

def pblock7 : List ℕ := [281, 283, 293, 307, 311, 313, 317]

private theorem cover7 : ∀j∈Finset.range 40, 11≤j+280 → screened (j+280)=true → j+280∈pblock7 := by decide +kernel

def pblock8 : List ℕ := [331, 337, 347, 349, 353, 359]

private theorem cover8 : ∀j∈Finset.range 40, 11≤j+320 → screened (j+320)=true → j+320∈pblock8 := by decide +kernel

def pblock9 : List ℕ := [367, 373, 379, 383, 389, 397]

private theorem cover9 : ∀j∈Finset.range 40, 11≤j+360 → screened (j+360)=true → j+360∈pblock9 := by decide +kernel

def pblock10 : List ℕ := [401, 409, 419, 421, 431, 433, 439]

private theorem cover10 : ∀j∈Finset.range 40, 11≤j+400 → screened (j+400)=true → j+400∈pblock10 := by decide +kernel

def pblock11 : List ℕ := [443, 449, 457, 461, 463, 467, 479]

private theorem cover11 : ∀j∈Finset.range 40, 11≤j+440 → screened (j+440)=true → j+440∈pblock11 := by decide +kernel

def pblock12 : List ℕ := [487, 491, 499, 503, 509]

private theorem cover12 : ∀j∈Finset.range 40, 11≤j+480 → screened (j+480)=true → j+480∈pblock12 := by decide +kernel

def pblock13 : List ℕ := [521, 523, 541, 547, 557]

private theorem cover13 : ∀j∈Finset.range 40, 11≤j+520 → screened (j+520)=true → j+520∈pblock13 := by decide +kernel

def pblock14 : List ℕ := [563, 569, 571, 577, 587, 593, 599]

private theorem cover14 : ∀j∈Finset.range 40, 11≤j+560 → screened (j+560)=true → j+560∈pblock14 := by decide +kernel

def pblock15 : List ℕ := [601, 607, 613, 617, 619, 631]

private theorem cover15 : ∀j∈Finset.range 40, 11≤j+600 → screened (j+600)=true → j+600∈pblock15 := by decide +kernel

def pblock16 : List ℕ := [641, 643, 647, 653, 659, 661, 673, 677]

private theorem cover16 : ∀j∈Finset.range 40, 11≤j+640 → screened (j+640)=true → j+640∈pblock16 := by decide +kernel

def pblock17 : List ℕ := [683, 691, 701, 709, 719]

private theorem cover17 : ∀j∈Finset.range 40, 11≤j+680 → screened (j+680)=true → j+680∈pblock17 := by decide +kernel

def pblock18 : List ℕ := [727, 733, 739, 743, 751, 757]

private theorem cover18 : ∀j∈Finset.range 40, 11≤j+720 → screened (j+720)=true → j+720∈pblock18 := by decide +kernel

def pblock19 : List ℕ := [761, 769, 773, 787, 797]

private theorem cover19 : ∀j∈Finset.range 40, 11≤j+760 → screened (j+760)=true → j+760∈pblock19 := by decide +kernel

def pblock20 : List ℕ := [809, 811, 821, 823, 827, 829, 839]

private theorem cover20 : ∀j∈Finset.range 40, 11≤j+800 → screened (j+800)=true → j+800∈pblock20 := by decide +kernel

def pblock21 : List ℕ := [853, 857, 859, 863, 877]

private theorem cover21 : ∀j∈Finset.range 40, 11≤j+840 → screened (j+840)=true → j+840∈pblock21 := by decide +kernel

def pblock22 : List ℕ := [881, 883, 887, 907, 911, 919]

private theorem cover22 : ∀j∈Finset.range 40, 11≤j+880 → screened (j+880)=true → j+880∈pblock22 := by decide +kernel

def pblock23 : List ℕ := [929, 937, 941, 947, 953]

private theorem cover23 : ∀j∈Finset.range 40, 11≤j+920 → screened (j+920)=true → j+920∈pblock23 := by decide +kernel

def pblock24 : List ℕ := [967, 971, 977, 983, 991, 997]

private theorem cover24 : ∀j∈Finset.range 40, 11≤j+960 → screened (j+960)=true → j+960∈pblock24 := by decide +kernel

def pblock25 : List ℕ := []

private theorem cover25 : ∀j∈Finset.range 1, 11≤j+1000 → screened (j+1000)=true → j+1000∈pblock25 := by decide +kernel

def pblocks : List (List ℕ) := [pblock0,pblock1,pblock2,pblock3,pblock4,pblock5,pblock6,pblock7,pblock8,pblock9,pblock10,pblock11,pblock12,pblock13,pblock14,pblock15,pblock16,pblock17,pblock18,pblock19,pblock20,pblock21,pblock22,pblock23,pblock24,pblock25]

theorem in_pblocks {p : ℕ} (lo : 11≤p) (hi : p<1001) (pr : p.Prime) : ∃ l∈pblocks, p∈l := by
  by_cases h0 : p<40
  · refine ⟨pblock0,by decide,?_⟩
    have eq : p-0+0=p := by omega
    have v := cover0 (p-0) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h1 : p<80
  · refine ⟨pblock1,by decide,?_⟩
    have eq : p-40+40=p := by omega
    have v := cover1 (p-40) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h2 : p<120
  · refine ⟨pblock2,by decide,?_⟩
    have eq : p-80+80=p := by omega
    have v := cover2 (p-80) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h3 : p<160
  · refine ⟨pblock3,by decide,?_⟩
    have eq : p-120+120=p := by omega
    have v := cover3 (p-120) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h4 : p<200
  · refine ⟨pblock4,by decide,?_⟩
    have eq : p-160+160=p := by omega
    have v := cover4 (p-160) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h5 : p<240
  · refine ⟨pblock5,by decide,?_⟩
    have eq : p-200+200=p := by omega
    have v := cover5 (p-200) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h6 : p<280
  · refine ⟨pblock6,by decide,?_⟩
    have eq : p-240+240=p := by omega
    have v := cover6 (p-240) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h7 : p<320
  · refine ⟨pblock7,by decide,?_⟩
    have eq : p-280+280=p := by omega
    have v := cover7 (p-280) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h8 : p<360
  · refine ⟨pblock8,by decide,?_⟩
    have eq : p-320+320=p := by omega
    have v := cover8 (p-320) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h9 : p<400
  · refine ⟨pblock9,by decide,?_⟩
    have eq : p-360+360=p := by omega
    have v := cover9 (p-360) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h10 : p<440
  · refine ⟨pblock10,by decide,?_⟩
    have eq : p-400+400=p := by omega
    have v := cover10 (p-400) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h11 : p<480
  · refine ⟨pblock11,by decide,?_⟩
    have eq : p-440+440=p := by omega
    have v := cover11 (p-440) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h12 : p<520
  · refine ⟨pblock12,by decide,?_⟩
    have eq : p-480+480=p := by omega
    have v := cover12 (p-480) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h13 : p<560
  · refine ⟨pblock13,by decide,?_⟩
    have eq : p-520+520=p := by omega
    have v := cover13 (p-520) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h14 : p<600
  · refine ⟨pblock14,by decide,?_⟩
    have eq : p-560+560=p := by omega
    have v := cover14 (p-560) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h15 : p<640
  · refine ⟨pblock15,by decide,?_⟩
    have eq : p-600+600=p := by omega
    have v := cover15 (p-600) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h16 : p<680
  · refine ⟨pblock16,by decide,?_⟩
    have eq : p-640+640=p := by omega
    have v := cover16 (p-640) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h17 : p<720
  · refine ⟨pblock17,by decide,?_⟩
    have eq : p-680+680=p := by omega
    have v := cover17 (p-680) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h18 : p<760
  · refine ⟨pblock18,by decide,?_⟩
    have eq : p-720+720=p := by omega
    have v := cover18 (p-720) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h19 : p<800
  · refine ⟨pblock19,by decide,?_⟩
    have eq : p-760+760=p := by omega
    have v := cover19 (p-760) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h20 : p<840
  · refine ⟨pblock20,by decide,?_⟩
    have eq : p-800+800=p := by omega
    have v := cover20 (p-800) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h21 : p<880
  · refine ⟨pblock21,by decide,?_⟩
    have eq : p-840+840=p := by omega
    have v := cover21 (p-840) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h22 : p<920
  · refine ⟨pblock22,by decide,?_⟩
    have eq : p-880+880=p := by omega
    have v := cover22 (p-880) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h23 : p<960
  · refine ⟨pblock23,by decide,?_⟩
    have eq : p-920+920=p := by omega
    have v := cover23 (p-920) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h24 : p<1000
  · refine ⟨pblock24,by decide,?_⟩
    have eq : p-960+960=p := by omega
    have v := cover24 (p-960) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  by_cases h25 : p<1001
  · refine ⟨pblock25,by decide,?_⟩
    have eq : p-1000+1000=p := by omega
    have v := cover25 (p-1000) (Finset.mem_range.mpr (by omega))
    simpa only [eq] using (v (by omega) (by rw [eq]; exact screened_prime pr))
  omega
end Erdos1052SeventeenStates
