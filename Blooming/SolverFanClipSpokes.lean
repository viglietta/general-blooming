import SolverFanNearJoint
import SolverSampleClipBlade
import SolverWingFaithful

noncomputable section
namespace TriangleTree.FanSample.Clip
open SaddleKin (V coords sub)
open SaddleShell (Point Placement)
open Blade.Joint (Corner Entry CloseShared NearJoint line)
open Blade.Joint.Error (Close)
open Crossing (Faithful transport)
open Book.Attach (trim)
set_option maxHeartbeats 350000
variable {m : ℕ} {C : Chart m} {s : Interval} {z : cyclic C.side C.corners}
    {ι : Type} {a b : ι → Face} {e f : Entry a} {ε r : ℝ}

structure Moved (ε : ℝ) (C : Chart m) (s : Interval) : Prop where
  first : Close (coords (trim C.apex C.pivot s.l) - coords C.apex) ε
  last : Close (coords (trim C.apex C.pivot s.u) - coords C.pivot) ε

theorem Moved.faithful (h : Moved ε C s) (z : cyclic C.side C.corners) (i : Fin (m+1)) :
    Faithful ε (C.chain.face i) ((blade C s z).chain.face i) := by
  have q (p : Point) := (Blade.Joint.Error.Close.same p).widen h.first.nonneg
  intro c
  cases c with
  | apex => exact h.first
  | hi => exact q (coords (C.sample i))
  | lo =>
    change Close (coords ((blade C s z).before i) - coords (C.before i)) ε
    cases i using Fin.cases with
    | zero => rw [Chart.before_zero,Chart.before_zero]; exact h.last
    | succ i => rw [Chart.before_succ,Chart.before_succ]; exact q _

theorem pin {p : Point} {c k : Corner} {T : Placement}
    (home : e.start = f.start)
    (l : b e.label = transport T e.model) (r : b f.label = transport T f.model)
    (same : c.get e.model = k.get f.model) (h : Close (c.get e.model - p) ε) :
    CloseShared b e f p ε := by
  refine ⟨c,k,h,by rw [← same]; exact h,?_,?_⟩
  · rw [← e.home,← f.home,Corner.placed,Corner.placed,home,same]
  rw [l,r,Corner.placed,Corner.placed,same]

theorem Moved.pins (h : Moved ε C s) (z : cyclic C.side C.corners) (i : Fin m)
    (before : e.model = (blade C s z).chain.face i.castSucc)
    (after : f.model = (blade C s z).chain.face i.succ)
    {T : Placement} (home : e.start = f.start)
    (l : b e.label = transport T e.model) (r : b f.label = transport T f.model) :
    CloseShared b e f (coords C.apex) ε ∧
    CloseShared b e f (coords (C.sample i.castSucc)) ε := by
  constructor
  · refine pin (c := .apex) (k := .apex) home l r ?_ ?_
    · rw [before,after]; rfl
    rw [before]
    exact h.first
  refine pin (c := .hi) (k := .lo) home l r ?_ ?_
  · rw [before,after]
    exact ((blade C s z).chain.joined i).symm
  rw [before]
  exact (Blade.Joint.Error.Close.same (coords (C.sample i.castSucc))).widen h.first.nonneg

#print axioms Moved.faithful
#print axioms Moved.pins
end TriangleTree.FanSample.Clip
