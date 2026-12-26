import StripAimMirror

noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge
open SaddleKin SaddleMount SaddleMount.DividerPose DividerTree DividerSpine
open SaddleShell
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {U : Type} [TopologicalSpace U]

namespace Align
open Travel SaddleMount.Strip.Positive
variable {p q v w : V} {ε M : ℝ}


theorem turn (hv : sq v = 1) (hw : sq w = 1) (h : sep v w ≤ 1) :
    ∃ c : Carrier, c.f 0 = 0 ∧ c.f (coords v) = coords w ∧
      ∀ x, gap (c.f x) x ≤ 4*rad x*sep v w := by
  obtain ⟨pos,t⟩ := halfway hv hw h
  let c := (mirror hv).thenDo (mirror (normalizes pos))
  have e (p : Point) : c.f p =
      coords (reflect (SaddleKin.normalized (add v w)) (reflect v (Frame.xyz p))) := rfl
  refine ⟨c,?_,?_,?_⟩
  · rw [e]
    simp [coords,reflect,Frame.xyz,sm,sub,dot]
  · exact congrArg coords ((along hv hw pos).trans (by ext <;> simp [sm]))
  · intro p
    have k := reflect_error (normalizes pos) hv (reflect v (Frame.xyz p))
    rw [twice hv,reflect_len hv] at k
    exact k.trans (mul_le_mul_of_nonneg_left t (mul_nonneg (by norm_num) (nonneg _)))

def translate (o : Point) : Carrier where
  f := ⟨⟨fun x => x+o,fun x => x-o,fun _ => add_sub_cancel_right _ _,fun _ => sub_add_cancel _ _⟩,
    by fun_prop,by fun_prop⟩
  isom := by
    intro p q
    change sqDist (p+o) (q+o) = _
    simp [sqDist]

theorem move (p q : Point) (o : Point) :
    gap (p+o) (q+o) = gap p q := preserve (translate o).isom _ _

theorem recenter {p q : Point} (c : Carrier) (h : c.f 0 = 0) {v w : Point}
    (e : c.f v = w) (r : ℝ) (f : 0 ≤ r)
    (b : ∀ x, gap (c.f x) x ≤ 4*rad x*r) :
    ∃ t : Carrier, t.f p = q ∧ t.f (p+v) = q+w ∧
      ∀ x, gap (t.f x) x ≤ 4*(rad x+rad p)*r + gap q p := by
  let t := ((translate (-p)).thenDo c).thenDo (translate q)
  have u (x : Point) : t.f x = c.f (x-p)+q := by
    change c.f (x + -p)+q = _
    rw [sub_eq_add_neg]
  refine ⟨t,by rw [u,sub_self,h,zero_add],by rw [u,add_sub_cancel_left,e,add_comm],?_⟩
  intro x
  rw [u]
  apply (via _ (x-p+q) _).trans
  rw [move,show gap (x-p+q) x = gap q p by
    rw [← move q p (x-p),add_comm q,add_comm p,sub_add_cancel]]
  have z : rad (x-p) = gap x p := rfl
  exact add_le_add_left ((b (x-p)).trans (by rw [z];gcongr;exact Travel.size x p)) _

end Align
end FreeNet.Distributed.Twelve.Hinge
end
