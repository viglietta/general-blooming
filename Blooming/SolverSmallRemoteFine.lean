import SolverBookDefinite

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet.Distributed.Twelve hiding reach
open SaddleKin SaddleMount SaddleMount.DividerPose
open Attach Backbone Real
open scoped Classical
set_option maxHeartbeats 240000
set_option synthInstance.maxSize 512
variable {a b p q : V} {r θ : ℝ}

theorem Fine.half_shift (u : Fine r θ) (h : Backbone r a b)
    (x : |p.x-a.x| ≤ 4*reach r) (y : |p.y-a.y| ≤ 4*reach r) (z : |p.z-a.z| ≤ 4*reach r) :
    |((swing a b θ).move p).x-p.x| ≤ r^47/2 ∧
    |((swing a b θ).move p).y-p.y| ≤ r^47/2 ∧
    |((swing a b θ).move p).z-p.z| ≤ r^47/2 := by
  let v := sub p a
  have b' := Lever.box h.unit
  obtain ⟨f,g,k⟩ := vector_bound b' (x:=v) x y z
  obtain ⟨l,m,n⟩ := vector_bound b' f g k
  have c : 24 * r^90 * reach r ≤ r^47/2 := by
    have pr := h.pos
    rw [show 24 * r^90 * reach r = 24 * r^50 by unfold reach; field_simp]
    linarith only [h.drop 50 47,pow_pos pr 50]
  have e {i j o w : ℝ} (f : |i| ≤ 2*(4*reach r)) (l : |j| ≤ 2*(2*(4*reach r))) :
      |o + (w-o+(sin θ*i+(1-cos θ)*j))-w| ≤ r^47/2 := by
    have r₁ := Pair.abs_prod u.1 f
    have r₂ := Pair.abs_prod u.loss l
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp r₁,abs_le.mp r₂,c]
  exact ⟨e (o:=a.x) (w:=p.x) f l,e (o:=a.y) (w:=p.y) g m,e (o:=a.z) (w:=p.z) k n⟩

theorem Fine.half_row (u : Fine r θ) (h : Backbone r a b) (q : Cone .left a p)
    (m : p.y ≤ 2*(1/r)) :
    |((swing a b θ).move p).x-p.x| ≤ r^47/2 ∧
    |((swing a b θ).move p).y-p.y| ≤ r^47/2 ∧
    |((swing a b θ).move p).z-p.z| ≤ r^47/2 := by
  have f : p.y-a.y ≤ 4*reach r := by
    linarith only [m,h.ay,(Bridge.scale h.toSmall).tall,
      show reach r = 1/r^40 from rfl,reach_pos h.pos]
  exact u.half_shift h (p:=p)
    (q.width.trans (by change (p.y-a.y)/20 ≤ _; linarith only [f,reach_pos h.pos]))
    ((abs_of_nonneg (show 0 ≤ p.y-a.y from q.nonneg)).le.trans f)
    (q.depth.trans (by change (p.y-a.y)/20 ≤ _; linarith only [f,reach_pos h.pos]))

#print axioms Fine.half_row
end TriangleTree.Book.Clear
