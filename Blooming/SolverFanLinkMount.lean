import SolverFanLinks
import SolverFanPlanBlocks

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
variable {r : ℝ}

structure Mount (b : ι → Face) (r : ℝ) (e f : Entry a) (d o : V) (z : Spin) where
  strips : List (Link a b r)
  anchor : Entry a
  route : Walk e strips anchor
  flat : ∀ i ∈ strips, i.d = d ∧ i.o = o ∧ i.z = (0,0)
  joint : NearJoint b anchor f d o z (window r) (toll r)
  center : Close (coords o) (radius r)

namespace Mount
variable {g root : Entry a} (m : Mount b r e f d o z)

def single (h : NearJoint b e f d o z (window r) (toll r))
    (u : Close (coords o) (radius r)) : Mount b r e f d o z :=
  ⟨[],e,.done,by simp,h,u⟩

def prepend (h : NearJoint b g e d o (0,0) (window r) (toll r)) :
    Mount b r g f d o z where
  strips := h.link m.center :: m.strips
  anchor := m.anchor
  route := Itinerary.next (P := (universal a b r).before) (Q := (universal a b r).after)
    (j := h.link m.center) m.route
  flat i eq := by
    rcases List.mem_cons.mp eq with rfl|t
    · exact ⟨rfl,rfl,rfl⟩
    exact m.flat _ t
  joint := m.joint
  center := m.center

def path (l : List (Link a b r)) := (l ++ m.strips) ++ [m.joint.link m.center]

theorem walk {l : List (Link a b r)} (k : Walk root l e) :
    Walk root (m.path l) f :=
  Walk.step (Crossing.Strip.join k m.route) (m.joint.link m.center) rfl

theorem joins (root : Entry a) (l : List (Link a b r)) :
    (universal a b r).Joins root l (m.path l) d o z :=
  (universal a b r).joint_block root l m.strips (m.joint.link m.center)
    rfl rfl rfl m.flat

theorem count (l : List (Link a b r)) :
    (m.path l).length = l.length + m.strips.length + 1 := by simp [path,Nat.add_assoc]

#print axioms walk
#print axioms joins
end Mount
end TriangleTree.Blade.Joint
