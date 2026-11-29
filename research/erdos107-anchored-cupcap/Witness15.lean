import Mathlib

/-! A 15-label signature with the left negative chain, the central 1000 packet,
and no witness of any of the four cup-cap configurations. Search is unnecessary
for verification. The hexadecimal mask encodes the true triples, with bit
225 a + 15 b + c corresponding to the ordered triple (a,b,c). -/

namespace AnchoredSignature15

private def mask : Nat := 0x2000000000000000000000000000000000000000000000000000000010003000000000000000000000000000000000000000000000000000080018002000000000000000000000000000000000000000000000000400080000000000000000000000000000000000000000000000000002000600000000003e0000000000000000000000000000000000000001000300040000001f0026000000000000000000000000000000000000800180030006800f801b0036800000000000000000000000000000004000800100000005c00980134000000000000000000000000000000020004000800100026004c0088010002220000000000000000000000010002000400080013002600440080011103ff000000000000000000008001000200040009801300220040008881ff83ff00000000000000004000800100020004c00980134020004d40ffc1ff83ff00000000000020004000800100026004c00880100022204440888111022200000
def sign (a b c : Nat) : Bool := mask.testBit (225*a+15*b+c)

def Packet : Prop := ∀ a b c d : Fin 15, a<b → b<c → c<d →
  (sign a b c = sign a b d ∧ sign a b d = sign a c d) ∨
  (sign a b c = sign a b d ∧ sign a c d = sign b c d) ∨
  (sign a b d = sign a c d ∧ sign a c d = sign b c d)

def Shape : Prop :=
  (∃ a b c d e : Fin 15, a<b ∧ b<c ∧ c<d ∧ d<e ∧
     sign a b c = true ∧ sign b c d = true ∧ sign c d e = true) ∨
  (∃ a b c d e f : Fin 15, a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f ∧
     sign a b c = false ∧ sign b c d = false ∧ sign c d e = false ∧ sign d e f = false) ∨
  (∃ a b x y u v : Fin 15, a<x ∧ x<y ∧ y<b ∧ a<u ∧ u<v ∧ v<b ∧
     sign a x y = true ∧ sign x y b = true ∧ sign a u v = false ∧ sign u v b = false) ∨
  (∃ a b x u v w : Fin 15, a<x ∧ x<b ∧ a<u ∧ u<v ∧ v<w ∧ w<b ∧
     sign a x b = true ∧ sign a u v = false ∧ sign u v w = false ∧ sign v w b = false)

private def finish (s : Bool) (z a b : Nat) : Nat → Bool
  | 0 => b == z
  | k+1 => (List.range (z+1)).any fun c =>
    decide (b<c) && (sign a b c == s) && finish s z b c k

private def path (s : Bool) (z a extra : Nat) : Bool :=
  (List.range (z+1)).any fun b => decide (a<b) && finish s z a b extra

private theorem begin_path {s : Bool} {z a b extra : Nat}
    (h₁ : a < b) (h₂ : b ≤ z) (h₃ : finish s z a b extra = true) :
    path s z a extra = true := by
  apply List.any_eq_true.mpr
  exact ⟨b,List.mem_range.mpr (by omega),by simp [h₁,h₃]⟩

private theorem extend_path {s : Bool} {z a b c k : Nat}
    (h₁ : b < c) (h₂ : c ≤ z) (h₃ : sign a b c = s) (h₄ : finish s z b c k = true) :
    finish s z a b (k+1) = true := by
  apply List.any_eq_true.mpr
  exact ⟨c,List.mem_range.mpr (by omega),by simp [h₁,h₃,h₄]⟩

private theorem path3 {s : Bool} {a b c : Nat}
    (h0 : a<b) (h1 : b<c)
    (v0 : sign a b c = s) : path s c a 1 = true := by
  apply begin_path h0 (by omega)
  apply extend_path h1 (by omega) v0
  simp [finish]

private theorem path4 {s : Bool} {a b c d : Nat}
    (h0 : a<b) (h1 : b<c) (h2 : c<d)
    (v0 : sign a b c = s) (v1 : sign b c d = s) : path s d a 2 = true := by
  apply begin_path h0 (by omega)
  apply extend_path h1 (by omega) v0
  apply extend_path h2 (by omega) v1
  simp [finish]

private theorem path5 {s : Bool} {a b c d e : Nat}
    (h0 : a<b) (h1 : b<c) (h2 : c<d) (h3 : d<e)
    (v0 : sign a b c = s) (v1 : sign b c d = s) (v2 : sign c d e = s) : path s e a 3 = true := by
  apply begin_path h0 (by omega)
  apply extend_path h1 (by omega) v0
  apply extend_path h2 (by omega) v1
  apply extend_path h3 (by omega) v2
  simp [finish]

private theorem path6 {s : Bool} {a b c d e f : Nat}
    (h0 : a<b) (h1 : b<c) (h2 : c<d) (h3 : d<e) (h4 : e<f)
    (v0 : sign a b c = s) (v1 : sign b c d = s) (v2 : sign c d e = s) (v3 : sign d e f = s) : path s f a 4 = true := by
  apply begin_path h0 (by omega)
  apply extend_path h1 (by omega) v0
  apply extend_path h2 (by omega) v1
  apply extend_path h3 (by omega) v2
  apply extend_path h4 (by omega) v3
  simp [finish]

set_option maxHeartbeats 2500000 in
private theorem all_packets : Packet := by unfold Packet; decide +kernel

private def row (a b : Nat) : Bool :=
  !path true b a 3 && !path false b a 4 &&
    !(path true b a 2 && path false b a 2) &&
    !(path true b a 1 && path false b a 3)

set_option maxHeartbeats 4000000 in
private theorem all_rows : ∀ a b : Fin 15, row a b = true := by decide +kernel

private theorem absent : ¬Shape := by
  rintro (⟨a,b,c,d,e,ab,bc,cd,de,h₁,h₂,h₃⟩ |
    ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,h₁,h₂,h₃,h₄⟩ |
    ⟨a,b,x,y,u,v,ax,xy,yb,au,uv,vb,h₁,h₂,h₃,h₄⟩ |
    ⟨a,b,x,u,v,w,ax,xb,au,uv,vw,wb,h₁,h₂,h₃,h₄⟩)
  · have hp := path5 ab bc cd de h₁ h₂ h₃
    simpa [row,hp] using all_rows a e
  · have hp := path6 ab bc cd de ef h₁ h₂ h₃ h₄
    simpa [row,hp] using all_rows a f
  · have hp := path4 ax xy yb h₁ h₂
    have hn := path4 au uv vb h₃ h₄
    simpa [row,hp,hn] using all_rows a b
  · have hp := path3 ax xb h₁
    have hn := path5 au uv vw wb h₂ h₃ h₄
    simpa [row,hp,hn] using all_rows a b

theorem witness : Packet ∧ sign 6 7 8 = true ∧ sign 6 7 9 = false ∧
    sign 7 8 9 = false ∧ sign 0 1 2 = false ∧ sign 1 2 3 = false ∧
    sign 2 3 4 = false ∧ ¬Shape :=
  ⟨all_packets, by decide, by decide, by decide, by decide, by decide, by decide, absent⟩

#print axioms witness
end AnchoredSignature15
