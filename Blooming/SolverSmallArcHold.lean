import SolverSmallArcWrite
import SolverSmallArcDomain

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

def hold (p : J → Point) := rotate ⟨0,0,0⟩ ⟨0,0,0⟩ 0 0 p

theorem held (p : J → Point) : swept (hold p) = region p := by
  ext y
  rw [hold,mem_rotate]
  simp only [Set.Icc_self,Set.mem_singleton_iff,exists_eq_left,SaddleKin.turn_origin]
  rfl

theorem compact_hold (p : J → Point) : IsCompact (domain (hold p).interval) :=
  compact_hinge _ _ _

theorem hold_data {p : X → J → Point} (h : ∀ j, Spatial s (fun x => p x j)) :
    StrokeData s (fun x => hold (p x)) := by
  have a : VectorData s (fun _ => ⟨0,0,0⟩) := ⟨Scalar.zero s,Scalar.zero s,Scalar.zero s⟩
  exact rotate_data a a (Scalar.zero s) (Scalar.zero s) h

#print axioms hold_data
#print axioms held

end SweepTest
end TriangleTree.SmallTest
