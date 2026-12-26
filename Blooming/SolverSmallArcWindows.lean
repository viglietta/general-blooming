import SolverSmallArcAcross
import SolverSmallRemoteStage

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

include b d stage l u ord fine
include g a in
theorem west_margin (i : A I) {P : V} {q : Point}
    (c : (M.rowsAt i).contains P) (e : q ∈ region M.east) :
    w ≤ dist ((opened M.base.back θ).f (SaddleKin.coords (leftAt M.S i (v (.inl i)) P))) q := by
  rcases ord with rfl|rfl
  · exact d.apart (b.lifted i) a.fixed (early_west M g fine i)
      ⟨_,⟨v (.inl i),Portion.whole (stage.limits (.inl i)),SaddleKin.coords P,c,rfl⟩,rfl⟩ e
  exact d.apart (b.late i) a.fixed (late_west M g i)
    ⟨θ,⟨l,u⟩,_,⟨SaddleKin.coords P,c,rfl⟩,rfl⟩ e

include g a in
theorem east_margin (j : B I) {p : Point} {Q : V}
    (e : p ∈ region M.west) (c : (M.colsAt j).contains Q) :
    w ≤ dist ((opened M.base.back θ).f p) (SaddleKin.coords (rightAt M.T j (v (.inr j)) Q)) := by
  rcases ord with rfl|rfl
  · exact d.apart a.early (b.eastern j .all) (early_east M g fine j) ⟨p,e,rfl⟩
      ⟨v (.inr j),Portion.whole (stage.limits (.inr j)),SaddleKin.coords Q,c,rfl⟩
  exact d.apart a.late (b.eastern j .flat) (late_east M g j) ⟨θ,⟨l,u⟩,p,e,rfl⟩
    ⟨stopR M.T j,⟨le_rfl,le_rfl⟩,SaddleKin.coords Q,c,rfl⟩

theorem cross_margin (lo : r^2 ≤ δ) (i : A I) (j : B I) {P Q : V}
    (c : (M.rowsAt i).contains P) (e : (M.colsAt j).contains Q) :
    min (r^47/2) w ≤ dist
      ((opened M.base.back θ).f (SaddleKin.coords (leftAt M.S i (v (.inl i)) P)))
      (SaddleKin.coords (rightAt M.T j (v (.inr j)) Q)) := by
  rcases ord with rfl|rfl
  · exact (min_le_left _ _).trans (Book.Clear.stage_room M.S M.T M.w lo i j
      (Book.Clear.rowOld M.S M.T M.w (s:=M.file.rows i) i c)
      (Book.Clear.colOld M.S M.T M.w (s:=M.file.cols j) j e) stage fine)
  refine (min_le_right _ _).trans (d.apart (b.late i) (b.eastern j .flat) (late_cross M i j) ?_ ?_)
  · exact ⟨θ,⟨l,u⟩,_,⟨SaddleKin.coords P,c,rfl⟩,rfl⟩
  exact ⟨stopR M.T j,⟨le_rfl,le_rfl⟩,SaddleKin.coords Q,e,rfl⟩

#print axioms west_margin
#print axioms east_margin
#print axioms cross_margin

end SweepTest
end TriangleTree.SmallTest
