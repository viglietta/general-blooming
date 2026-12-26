import SolverFanPlan
import SolverWingBudget
import SolverWingItinerary

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleKin (V coords)
open SaddleShell (Point Placement)
open FreeNet (Spin turnAt)
open Error (Close allowance slope)
set_option maxHeartbeats 340000

variable {ι α : Type} {a b : ι → Face} {D : FiniteDrawing.Data α}
    {rule : SaddleShell.ContactPolicy} {j : ι → α}
    {e f : Entry a} {d o : V} {z : Spin} {W cost : ℝ}

variable {J : Type}
open Crossing.Budget

structure Link (a b : ι → Face) (r : ℝ) where
  before : Entry a
  after : Entry a
  d : V
  o : V
  z : Spin
  bound : NearJoint b before after d o z (window r) (toll r)
  origin : Close (coords o) (radius r)

def universal (a b : ι → Face) (r : ℝ) :
    Plan a b (Link a b r) (window r) (toll r) where
  before := Link.before
  after := Link.after
  d := Link.d
  o := Link.o
  z := Link.z
  proof := Link.bound

variable {r : ℝ}

def NearJoint.link (h : NearJoint b e f d o z (window r) (toll r))
    (u : Close (coords o) (radius r)) : Link a b r := ⟨e,f,d,o,z,h,u⟩

abbrev Walk (e : Entry a) (l : List (Link a b r)) (f : Entry a) :=
  Itinerary (universal a b r).before (universal a b r).after e l f

theorem Link.walk (i : Link a b r) : Walk i.before [i] i.after :=
  Itinerary.next Itinerary.done

theorem Walk.step {l : List (Link a b r)} (h : Walk e l f)
    (i : Link a b r) (left : i.before = f) :
    Walk e (l ++ [i]) i.after := by
  subst f
  exact Crossing.Strip.join h i.walk

#print axioms universal
#print axioms Walk.step
end TriangleTree.Blade.Joint
