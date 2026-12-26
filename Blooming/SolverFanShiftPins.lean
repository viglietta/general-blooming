import SolverFanShiftAxis
import SolverBookClipped
import SolverFanClipSpokes

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleShell (Point Placement)
open SaddleKin (V coords)
open Crossing (transport Faithful)
open Crossing.Budget
open Error (Close)
set_option maxHeartbeats 360000
set_option maxRecDepth 4096

variable {ι : Type} {a b A B : ι → Face} {r ε : ℝ}
    {e f : Entry a} {p : Point} {d o : V} {z : FreeNet.Spin}
open Book.Attach (compose rollPlace trim)
open Book.Clear (placed_fixed line_mix)
open FanSample (Chart cyclic)
open FanSample.Clip (blade Moved Interval)
open FanSample.Deck (base vertices)

private theorem hinge_pin {i j : Corner} {l t : ℝ} {P : Placement}
    (h : Bound b e f d o z)
    (L : b e.label = transport P e.model)
    (R : b f.label = transport (compose P (rollPlace d o l)) f.model)
    (left : i.get e.model = line d o t) (right : j.get f.model = line d o t)
    (m : Close (line d o t - p) ε) : CloseShared b e f p ε := by
  refine ⟨i,j,by rwa [left],by rwa [right],?_,?_⟩
  · rw [← e.home,← f.home,Corner.placed,Corner.placed,left,right]
    have k := h.origin (SaddleKin.add o (SaddleKin.sm t d))
    rw [spin_fixed] at k
    exact k.symm
  rw [L,R,Corner.placed,Corner.placed,left,right]
  exact congrArg P.f (placed_fixed d o l t).symm

theorem trim_pins {m : ℕ} {C : Chart m} {s : Interval} {l x y : ℝ} {P : Placement}
    (u : cyclic C.side C.corners) (h : Bound b e f d o z)
    (L : b e.label = transport P e.model)
    (R : b f.label = transport (compose P (rollPlace d o l)) f.model)
    (a : coords C.apex = line d o x) (c : coords C.pivot = line d o y)
    (shape : f.model = (blade C s u).chain.face 0)
    (pins : base (blade C s u) ⊆ vertices e.model) (near : Moved ε C s) :
    CloseShared b e f (coords C.apex) ε ∧ CloseShared b e f (coords C.pivot) ε := by
  have g (t : ℝ) : coords (trim C.apex C.pivot t) = line d o ((1-t)*x+t*y) := by
    change SaddleShell.mix3 (coords C.apex) (coords C.pivot) t = _
    rw [a,c,line_mix]
  obtain ⟨i,w⟩ := Book.Clear.corner_of_vertex (pins (.inl rfl))
  obtain ⟨j,k⟩ := Book.Clear.corner_of_vertex (pins (.inr rfl))
  constructor
  · refine hinge_pin (j := .apex) h L R (w.trans (g s.l)) ?_ ?_
    · rw [shape]; exact g s.l
    rw [← g]
    exact near.first
  refine hinge_pin (j := .lo) h L R (k.trans (g s.u)) ?_ ?_
  · rw [shape]
    change coords ((blade C s u).before 0) = _
    rw [Chart.before_zero]
    exact g s.u
  rw [← g]
  exact near.last

#print axioms trim_pins
end TriangleTree.Blade.Joint
