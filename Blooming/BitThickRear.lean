import BitThickEndpoint

namespace FreeNet.BitGrid
open SaddleKin
noncomputable section

variable {t b : ℕ} {r f s j e : SaddleKin.V}
variable (a : Offset t b r 20 true) (d : Offset t b f 20 true) (m : Offset t b s 10 false)

def endpoint (x e : SaddleKin.V) := add x (rear a d m e)
def leafRhs (e j : SaddleKin.V) := dot j (rear a d m e)
def endpointCost (t b : ℕ) := 3*(b+rearCost t b)+2

theorem endpoint_bits {x : SaddleKin.V} (hx : Vec b x) (hr : Vec b r) (hf : Vec b f)
    (hs : Vec b s) (hj : Vec b j) (he : Vec b e) :
    Vec (endpointCost t b) (endpoint a d m x e) ∧
      Height (endpointCost t b) (leafRhs a d m e j) := by
  have z := rear_bits a d m hr hf hs he
  exact ⟨(hx.add z).mono (by unfold endpointCost; omega),hj.dot z⟩

theorem endpoint_slice (h : Transverse r f) (hr : dot r e = 0) (hf : dot f e = 0)
    (hs : Incident t s e) (j : SaddleKin.V) (p : ℝ) :
    let w := sm p (rear a d m e)
    dot r w = p*a.rhs ∧ dot f w = p*d.rhs ∧ dot s w = p*m.rhs ∧
      dot j w = p*leafRhs a d m e j := by
  obtain ⟨x,y,z⟩ := rear_ok a d m h.gram_ne hr hf hs.positive.ne'
  simp only [dot_scale,x,y,z,leafRhs,and_self]

theorem trapezoid {s' : SaddleKin.V} (m' : Offset t b s' 10 false)
    (h : Transverse r f) (hr : dot r e = 0) (hf : dot f e = 0)
    (hs : Incident t s e) (hs' : Incident t s' (sm (-1) e)) (p u : ℝ) :
    let w := sm p (add (sm (1-u) (rear a d m e)) (sm u (rear a d m' (sm (-1) e))))
    dot r w = p*a.rhs ∧ dot f w = p*d.rhs := by
  obtain ⟨x,y,_⟩ := rear_ok a d m h.gram_ne hr hf hs.positive.ne'
  obtain ⟨v,w,_⟩ := rear_ok a d m' h.gram_ne
    (show dot r (sm (-1) e) = 0 by rw [dot_scale,hr,mul_zero])
    (show dot f (sm (-1) e) = 0 by rw [dot_scale,hf,mul_zero]) hs'.positive.ne'
  simp only [dot_scale,dot_add,x,y,v,w]
  constructor <;> ring

theorem rational_join {x : SaddleKin.V} (hx : Vec b x) (hr : Vec b r) (hf : Vec b f)
    (hs : Vec b s) (hj : Vec b j) (he : Vec b e) (h : Transverse r f)
    (re : dot r e = 0) (fe : dot f e = 0) (se : Incident t s e) (je : Incident t j e) :
    let S := margin t^10
    ∃ v : SaddleKin.V, ∃ c : ℝ, Vec (endpointCost t b) (add x v) ∧ Height (endpointCost t b) c ∧
      (∀ p : ℝ, dot r (sm p v) = p*a.rhs ∧ dot f (sm p v) = p*d.rhs ∧
        dot s (sm p v) = p*m.rhs ∧ dot j (sm p v) = p*c) ∧
      S*margin t/3 < c/lengthV j ∧ c/lengthV j < 3*S/margin t := by
  have bits := endpoint_bits a d m hx hr hf hs hj he
  exact ⟨_,_,bits.1,bits.2,endpoint_slice a d m h re fe se j,
    (endpoint_bounds a d m h se je).2.2⟩

end
end FreeNet.BitGrid

#print axioms FreeNet.BitGrid.rational_join
#print axioms FreeNet.BitGrid.trapezoid
