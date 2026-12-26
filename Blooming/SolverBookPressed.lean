import SolverFanJointEntry
import SolverBookPose

noncomputable section
namespace TriangleTree.Book.Clear
open SaddleKin (V coords)
open SaddleShell (Point Placement)
open Attach
open TriangleTree.Blade.Joint (Entry Corner Ends Segment Bound line spin_fixed)
open Crossing (transport)
open FreeNet (Spin)
set_option maxHeartbeats 145000

variable {ι : Type} {f g : ι → Face} {E G : Entry f}
    {r v t s : ℝ} {d o : V} {P : Placement}

theorem placed_fixed (d o : V) (t s : ℝ) : (rollPlace d o t).f (line d o s) = line d o s :=
  spin_fixed d o (SaddleKin.U d t,SaddleKin.B d t) s

theorem press_end (last : g G.label = transport (compose P (rollPlace d o t)) G.model)
    (s : ℝ) (c : Corner) (e : c.get G.model = line d o s) :
    c.get (g G.label) = P.f (line d o s) := by
  rw [last,Corner.placed,e]
  exact congrArg P.f (placed_fixed d o t s)

theorem pressed (a : Segment E.model G.model d o)
    (left : g E.label = transport P E.model)
    (right : g G.label = transport (compose P (rollPlace d o t)) G.model)
    (init : G.start = compose E.start (rollPlace d o (r^27*v/2))) :
    Bound g E G d o (Spin.dial d (r^27/2) v) := by
  have joint (s : ℝ) (h : Ends E.model G.model (line d o s)) :
      TriangleTree.Blade.Joint.Shared g E G (line d o s) := by
    obtain ⟨c,k,l,u⟩ := h
    refine ⟨c,k,l,u,?_⟩
    rw [left,Corner.placed,l]
    exact (press_end right s k u).symm
  obtain ⟨x,y,b,c,e⟩ := a
  refine ⟨⟨x,y,b,joint x c,joint y e⟩,?_⟩
  intro p
  rw [init,show r^27*v/2 = r^27/2*v by ring]
  rfl

#print axioms pressed
end TriangleTree.Book.Clear
