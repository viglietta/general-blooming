import SolverSmallArcFootprint
import SolverBookOutputCorners
import SolverBookWeights
import SolverSampleStatic

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

namespace SweepTest
open SaddleShell (Point)
variable {J ι : Type}

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
open SaddleKin (V)
open Book.Attach.Backbone (direction)
variable {X : Type} {s : X → Word}
set_option synthInstance.maxSize 512

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout Listed labels)

open SaddleShell (Placement)

open SaddleKin (Side)
open TriangleTree.Blade.Joint (Corner)
open FanSample

open Set
open FanSample.Deck (vertices weights_of_hull)
open SaddleKin (coords point)

def nodes (f : Face) (i : Corner) := i.get f

theorem region_nodes (f : Face) : region (nodes f) = convexHull ℝ (vertices f) := by
  apply congrArg (convexHull ℝ)
  ext x
  constructor
  · rintro ⟨(_|_|_),rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    exact .inr (.inr rfl)
  rintro (e|e|e)
  · exact ⟨.apex,e.symm⟩
  · exact ⟨.lo,e.symm⟩
  exact ⟨.hi,(Set.mem_singleton_iff.mp e).symm⟩

def panel {n : ℕ} (C : Chart n) := {p : Point | C.contains (point p)}

theorem tiled {n : ℕ} (C : Chart n) :
    Covers (panel C) (fun i => nodes (C.chain.face i)) := by
  rintro p ⟨i,u,w,e⟩
  have h : Book.Clear.Triangle C i (point p) := ⟨u,w,e⟩
  refine ⟨i,?_⟩
  rw [region_nodes]
  refine ⟨h.mem,?_⟩
  intro q k
  obtain ⟨v,l,rfl⟩ := weights_of_hull k
  exact ⟨i,v,l,rfl⟩

theorem nodes_read {f : X → Face} (v : Book.Attach.PageData s f) (j : Corner) :
    Spatial s (fun x => nodes (f x) j) := by
  cases j
  exacts [v.apex,v.lo,v.hi]

#print axioms tiled
#print axioms nodes_read

end SweepTest
end TriangleTree.SmallTest
