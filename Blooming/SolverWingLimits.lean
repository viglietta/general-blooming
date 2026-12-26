import SolverWingJoint
import SolverFanJointEntry

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Blade.Joint (Entry NearJoint CloseShared line)
open Blade.Joint.Error (Close)
open SaddleShell (Point)
open SaddleKin (coords V)
namespace Budget
variable {ι : Type} {a b : ι → Face} {r ε : ℝ} {e f : Entry a} {d o : V} {p q : Point}

structure Axis (r : ℝ) (d o : V) (p q : Point) : Prop where
  direction : 0 < SaddleKin.sq d
  origin : Close (coords o) (radius r)
  first : Close p (radius r)
  axis : ∃ t u : ℝ, p = line d o t ∧ q = line d o u
  sep : 1 ≤ Book.Spine.sq (p-q)

namespace Axis

theorem still (k : Axis r d o p q) (h : SaddleMount.Pair.Small r)
    (hr : ε ≤ r^100) (i : e.start = f.start)
    (first : CloseShared b e f p ε) (last : CloseShared b e f q ε) :
    NearJoint b e f d o (0,0) (window r) (toll r) := by
  refine joint h hr k.direction (by simp [FreeNet.Spin.valid])
    ?_ k.axis k.sep k.origin k.first first last
  intro x
  have g : FreeNet.turnAt d (0,0) o x = x := by
    ext <;> simp [FreeNet.turnAt,SaddleKin.transform,SaddleKin.add,SaddleKin.sub,SaddleKin.sm]
  rw [g,i]

theorem opening (k : Axis r d o p q) (h : SaddleMount.Pair.Small r)
    (hr : ε ≤ r^100) {v : ℝ}
    (i : f.start = Book.Attach.compose e.start (Book.Attach.rollPlace d o (r^27*v/2)))
    (first : CloseShared b e f p ε) (last : CloseShared b e f q ε) :
    NearJoint b e f d o (FreeNet.Spin.dial d (r^27/2) v) (window r) (toll r) := by
  refine joint h hr k.direction (FreeNet.Spin.valid_dial _ _ _)
    ?_ k.axis k.sep k.origin k.first first last
  intro x
  rw [i,show r^27*v/2 = r^27/2*v by ring]
  rfl

theorem ray {x y : V}
    (u : Close (coords x) (radius r))
    (l : 1 ≤ Book.Spine.sq (coords x-coords y)) :
    Axis r (SaddleKin.sub y x) x (coords x) (coords y) := by
  have v : SaddleKin.sq (SaddleKin.sub y x) = Book.Spine.sq (coords x-coords y) := by
    rw [Book.Spine.square]
    simp only [SaddleKin.sq,SaddleKin.dot,SaddleKin.sub,SaddleShell.sqDist,coords]
    ring
  refine ⟨v.symm ▸ one_pos.trans_le l,u,u,⟨0,1,?_,?_⟩,l⟩
  · simp [line,coords,SaddleKin.add,SaddleKin.sm]
  simp [line,coords,SaddleKin.add,SaddleKin.sm,SaddleKin.sub]

#print axioms still
#print axioms opening
#print axioms ray
end Axis
end Budget
end TriangleTree.Crossing
