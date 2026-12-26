import SolverSmallArcNeighbor
import SolverSmallRemoteMove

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
open Book.Jacket (FrameData)

open SaddleKin (Side)
open TriangleTree.Blade.Joint (Corner)
open FanSample
open Book.Clear.Windows (Limits Phase)

open SaddleKin (point)
open Comparisons Comparisons.Wing
open Book.Attach (footL footR)
open Book.Clear (leftAt rightAt stopL stopR rowRate colRate opened)
open Book.Output (RowFan ColFan)
open Book.Jacket.Grid (Source)
open Set
set_option maxRecDepth 4096
set_option maxHeartbeats 340000

variable {n : ℕ} {I : SingleCut.Instance n} {r δ : ℝ}
variable (M : Source I r δ)

variable {F : Stroke Corner → Prop} {w θ μ : ℝ} {v : Blade I → ℝ}
open Book.Clear (Stage finish Fine Narrow)

open Book.Jacket (Mounted)
variable {M} (g : M.Sealed) (b : Blades M F) (a : Boards M F) (d : GapOn F w)
  (stage : Stage M.S M.T v) (fine : Fine r M.φ)
  (l : M.φ ≤ θ) (u : θ ≤ Real.pi) (ord : θ = M.φ ∨ v = finish M.S M.T)
  (cost : 400*SaddleShell.radius μ ≤ w)

include g b d stage cost

theorem row_wide (θ : ℝ) (i j : A I) (e : i ≠ j) :
    Mounted.Wide (M.row θ i (v (.inl i))) (M.row θ j (v (.inl j))) μ := by
  intro p hp q hq
  obtain ⟨P,c,rfl⟩ := M.row_move v θ i hp
  obtain ⟨Q,f,rfl⟩ := M.row_move v θ j hq
  let U := SaddleKin.coords (leftAt M.S i (v (.inl i)) P)
  let V := SaddleKin.coords (leftAt M.S j (v (.inl j)) Q)
  have z : w ≤ dist U V := by
    rcases lt_or_gt_of_ne (show (orderL I i).val ≠ (orderL I j).val from
        fun t => e ((orderL I).injective (Fin.ext t))) with o|o
    · rw [dist_comm]
      exact west_ordered g b d j i o (stage.limits (.inl j)) (stage.limits (.inl i))
        (stage.left_order j i o) f c
    exact west_ordered g b d i j o (stage.limits (.inl i)) (stage.limits (.inl j))
      (stage.left_order i j o) c f
  linarith only [z,cost,Book.Jacket.closer (opened M.base.back θ) U V]

theorem col_wide (i j : B I) (e : i ≠ j) :
    Mounted.Wide (M.col i (v (.inr i))) (M.col j (v (.inr j))) μ := by
  intro p hp q hq
  obtain ⟨P,c,rfl⟩ := M.col_move v i hp
  obtain ⟨Q,f,rfl⟩ := M.col_move v j hq
  let U := SaddleKin.coords (rightAt M.T i (v (.inr i)) P)
  let V := SaddleKin.coords (rightAt M.T j (v (.inr j)) Q)
  have z : w ≤ dist U V := by
    rcases lt_or_gt_of_ne (show (orderR I i).val ≠ (orderR I j).val from
        fun t => e ((orderR I).injective (Fin.ext t))) with o|o
    · rw [dist_comm]
      exact east_ordered g b d j i o (stage.limits (.inr j)) (stage.limits (.inr i))
        (stage.right_order j i o) f c
    exact east_ordered g b d i j o (stage.limits (.inr i)) (stage.limits (.inr j))
      (stage.right_order i j o) c f
  have a : 0 ≤ SaddleShell.radius μ := by unfold SaddleShell.radius; positivity
  exact le_trans (by linarith only [a,cost] : 200*SaddleShell.radius μ ≤ w) z

#print axioms row_wide
#print axioms col_wide

end SweepTest
end TriangleTree.SmallTest
