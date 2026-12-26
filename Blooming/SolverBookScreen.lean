import SolverBookSwing
import SolverBookCone
import DividerAxis

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet.Distributed.Twelve hiding reach
open SaddleKin SaddleMount SaddleMount.DividerPose
open Attach Backbone Real
open scoped Classical
set_option maxHeartbeats 610000
set_option synthInstance.maxSize 512
variable {a b p q : V} {r θ : ℝ}

open Pair (abs_prod)

def wall (d : Side) (o p : V) := (d.X p-d.X o) + (d.Y p - d.Y o)/4

def Narrow (θ : ℝ) := |sin θ| ≤ 1/1000 ∧ |1-cos θ| ≤ 1/1000

theorem near_shift (h : Backbone r a b) (u : Narrow θ) {D : ℝ}
    (x : |p.x-a.x| ≤ D) (y : |p.y-a.y| ≤ D) (z : |p.z-a.z| ≤ D) :
    |((swing a b θ).move p).x-p.x| ≤ D/100 ∧
    |((swing a b θ).move p).y-p.y| ≤ D/100 := by
  let w := direction a b
  let v := sub p a
  have box := Lever.box h.unit
  obtain ⟨f,g,k⟩ := vector_bound box (x:=v) x y z
  obtain ⟨l,m,_⟩ := vector_bound box f g k
  have e {i j : ℝ} (f : |i| ≤ 2*D) (l : |j| ≤ 2*(2*D)) :
      |sin θ*i + (1-cos θ)*j| ≤ D/100 := by
    have m : 0 ≤ D := (abs_nonneg _).trans x
    exact (abs_add_le _ _).trans (by linarith only [abs_prod u.1 f,abs_prod u.2 l,m])
  have ex : ((swing a b θ).move p).x-p.x =
      sin θ*(cross w v).x + (1-cos θ)*(cross w (cross w v)).x := by
    simp only [swing,Pivot.move,transform,add,sm,v,w,sub]
    ring
  have ey : ((swing a b θ).move p).y-p.y =
      sin θ*(cross w v).y + (1-cos θ)*(cross w (cross w v)).y := by
    simp only [swing,Pivot.move,transform,add,sm,v,w,sub]
    ring
  rw [ex,ey]
  exact ⟨e f l,e g m⟩

theorem left_wall (h : Backbone r a b) (u : Narrow θ) (v : Cone .left a p) :
    0 ≤ wall .left a ((swing a b θ).move p) ∧
    (wall .left a ((swing a b θ).move p) ≤ 0 → p = a) := by
  have w : |p.x-a.x| ≤ (p.y-a.y)/20 := v.width
  have e : 0 ≤ p.y-a.y := v.nonneg
  obtain ⟨x,y⟩ := near_shift h u (p:=p) (D:=p.y-a.y)
    (w.trans (by linarith only [e])) (abs_of_nonneg e).le (v.depth.trans (by
      change (p.y-a.y)/20 ≤ _
      linarith only [e]))
  simp only [wall,Side.X,Side.Y]
  constructor
  · linarith only [abs_le.mp x,abs_le.mp y,abs_le.mp w,e]
  intro s
  apply v.apex
  change p.y-a.y ≤ 0
  linarith only [abs_le.mp x,abs_le.mp y,abs_le.mp w,s]

theorem right_wall (v : Cone .right b q) :
    0 ≤ wall .right b q ∧ (wall .right b q ≤ 0 → q = b) := by
  unfold wall
  constructor
  · linarith only [v.nonneg,abs_le.mp v.width]
  intro u
  exact v.apex (by linarith only [u,abs_le.mp v.width])

structure StripAt (d : Side) (r : ℝ) (o p : V) : Prop extends Cone d o p where
  close : d.Y p - d.Y o ≤ reach r/1000

theorem left_support_wall (h : Backbone r a b) (u : Narrow θ) (v : StripAt .left r a p) :
    wall .right b ((swing a b θ).move p) < 0 := by
  have w : |p.x-a.x| ≤ (p.y-a.y)/20 := v.width
  have m : |p.z-a.z| ≤ (p.y-a.y)/20 := v.depth
  have e : 0 ≤ p.y-a.y := v.nonneg
  have k : p.y-a.y ≤ reach r/1000 := v.close
  obtain ⟨x,y⟩ := near_shift h u (p:=p) (D:=p.y-a.y)
    (w.trans (by linarith only [e])) (abs_of_nonneg e).le (m.trans (by linarith only [e]))
  simp only [wall,Side.X,Side.Y]
  linarith only [k,reach_pos h.pos,h.ay,h.bx,abs_le.mp h.ax,abs_le.mp h.bySide,
    abs_le.mp x,abs_le.mp y,abs_le.mp w]

theorem right_support_wall (h : Backbone r a b) (v : StripAt .right r b q) :
    wall .left a q < 0 := by
  have w : |q.y-b.y| ≤ (q.x-b.x)/20 := v.width
  have k : q.x-b.x ≤ reach r/1000 := v.close
  simp only [wall,Side.X,Side.Y]
  linarith only [k,reach_pos h.pos,h.ay,h.bx,abs_le.mp h.ax,abs_le.mp h.bySide,abs_le.mp w]

open FanSample.Junction Crossing
theorem station_strip {n i : ℕ} {E : Type} [Fintype E] (G : Incidence E n)
    (S : Space r n) (d : Side) (h : i ≤ n) :
    StripAt d r (vertex (track G S d) d r n) (vertex (track G S d) d r i) := by
  refine ⟨station_cone G S d h,?_⟩
  simp only [vertex,transverse,travel,(track G S d).ends.2.1]
  linarith only [mul_le_mul_of_nonneg_left (times (track G S d) h).1 (reach_pos S.pos).le]

#print axioms left_wall
#print axioms right_wall
#print axioms left_support_wall
#print axioms right_support_wall
end TriangleTree.Book.Clear
