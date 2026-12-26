import SolverBookPressed
import SolverSampleClipBlade

noncomputable section
namespace TriangleTree.Book.Clear
open SaddleKin (V coords)
open SaddleShell (mix3)
open TriangleTree.Blade.Joint (Corner Segment line)
open FanSample
open FanSample.Clip (Interval)
set_option maxHeartbeats 155000

variable {m : ℕ} {D O : V} {p q : Face} {x y : ℝ}

theorem line_mix (D O : V) (x y t : ℝ) :
    mix3 (line D O x) (line D O y) t = line D O ((1-t)*x+t*y) := by
  ext <;> simp only [mix3,line,coords,SaddleKin.add,SaddleKin.sm] <;> ring

theorem shortened (F : Chart m) (s : Interval) (z : cyclic F.side F.corners)
    (ne : x ≠ y) (a : coords F.apex = line D O x) (b : coords F.pivot = line D O y)
    (h : q = (Clip.blade F s z).chain.face 0)
    (l : ∃ c : Corner, c.get p = coords (Attach.trim F.apex F.pivot s.l))
    (u : ∃ c : Corner, c.get p = coords (Attach.trim F.apex F.pivot s.u)) :
    Segment p q D O := by
  let v (t : ℝ) := (1-t)*x+t*y
  have f (t : ℝ) : coords (Attach.trim F.apex F.pivot t) = line D O (v t) := by
    change mix3 (coords F.apex) (coords F.pivot) t = _
    rw [a,b]
    exact line_mix D O x y t
  obtain ⟨i,c⟩ := l
  obtain ⟨j,e⟩ := u
  refine ⟨v s.l,v s.u,?_,⟨i,.apex,c.trans (f _),?_⟩,⟨j,.lo,e.trans (f _),?_⟩⟩
  · apply sub_ne_zero.mp
    rw [show v s.l-v s.u = (s.u-s.l)*(x-y) by unfold v; ring]
    exact mul_ne_zero (sub_ne_zero.mpr s.lt.ne') (sub_ne_zero.mpr ne)
  · rw [h]
    exact f s.l
  rw [h]
  change coords ((Clip.blade F s z).before 0) = _
  rw [Chart.before_zero]
  exact f s.u

#print axioms shortened
end TriangleTree.Book.Clear
