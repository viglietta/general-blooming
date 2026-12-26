import SolverSampleShellClose
import SolverSmallArcZones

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

open Book.Clear.Windows (trimRows trimCols)

theorem limit_stop {x t : ℝ} (h : Limits r t x) : -(r^10) ≤ 2*t :=
  by linarith only [h.1,h.2]

variable {M} (g : M.Sealed) (b : Blades M F) (d : GapOn F w)
include g b d

theorem west_ordered (i j : A I) (l : (orderL I j).val < (orderL I i).val)
    {x y : ℝ} {P Q : V}
    (u : Limits r (stopL M.S i) x) (v : Limits r (stopL M.S j) y)
    (f : Phase r (stopL M.S i) x y)
    (p : (M.rowsAt i).contains P) (q : (M.rowsAt j).contains Q) :
    w ≤ dist (SaddleKin.coords (leftAt M.S i x P)) (SaddleKin.coords (leftAt M.S j y Q)) := by
  obtain ⟨m,n,e,h,k⟩ := Portion.boxes u v f
  refine d.apart (b.western i m) (b.western j n) ?_
    ⟨x,e,SaddleKin.coords P,p,rfl⟩ ⟨y,h,SaddleKin.coords Q,q,rfl⟩
  apply Set.disjoint_left.mpr
  rintro _ ⟨t,z,A,c,rfl⟩ ⟨s,o,B,j',a⟩
  exact trimRows (S:=M.S) (T:=M.T) M.w (s:=M.file.rows i) (t:=M.file.rows j)
    (P:=point A) (Q:=point B) i j l (g.rows j) (Portion.limits (limit_stop u) z)
    (Portion.limits (limit_stop v) o) (k t z s o) c j' (congrArg SaddleKin.point a.symm)

theorem east_ordered (i j : B I) (l : (orderR I j).val < (orderR I i).val)
    {x y : ℝ} {P Q : V}
    (u : Limits r (stopR M.T i) x) (v : Limits r (stopR M.T j) y)
    (f : Phase r (stopR M.T i) x y)
    (p : (M.colsAt i).contains P) (q : (M.colsAt j).contains Q) :
    w ≤ dist (SaddleKin.coords (rightAt M.T i x P)) (SaddleKin.coords (rightAt M.T j y Q)) := by
  obtain ⟨m,n,e,h,k⟩ := Portion.boxes u v f
  refine d.apart (b.eastern i m) (b.eastern j n) ?_
    ⟨x,e,SaddleKin.coords P,p,rfl⟩ ⟨y,h,SaddleKin.coords Q,q,rfl⟩
  apply Set.disjoint_left.mpr
  rintro _ ⟨t,z,A,c,rfl⟩ ⟨s,o,B,j',a⟩
  exact trimCols (S:=M.S) (T:=M.T) M.w (s:=M.file.cols i) (t:=M.file.cols j)
    (P:=point A) (Q:=point B) i j l (g.cols j) (Portion.limits (limit_stop u) z)
    (Portion.limits (limit_stop v) o) (k t z s o) c j' (congrArg SaddleKin.point a.symm)

#print axioms west_ordered
#print axioms east_ordered

end SweepTest
end TriangleTree.SmallTest
