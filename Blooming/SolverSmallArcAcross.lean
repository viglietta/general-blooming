import SolverSmallArcZones
import SolverSmallRemoteOpposite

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

variable (g : M.Sealed)
include g

theorem early_west (a : Fine r M.φ) (i : A I) :
    Disjoint (M.swing.f '' westTrail M i .all) (region M.east) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨_,⟨t,_,p,c,rfl⟩,rfl⟩ h
  exact M.row_against g i M.pos M.le_pi (.inl (a.narrow M.S.toSmall))
    (t:=t) (P:=point p) c h rfl

theorem late_west (i : A I) :
    Disjoint (carried M (westEnd M i)) (region M.east) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨θ,⟨l,u⟩,_,⟨p,c,rfl⟩,rfl⟩ h
  exact M.row_against g i (M.pos.trans_le l) u (.inr rfl) (P:=point p) c h rfl

theorem early_east (a : Fine r M.φ) (j : B I) :
    Disjoint (M.swing.f '' region M.west) (eastTrail M j .all) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,c,rfl⟩ ⟨t,_,q,d,e⟩
  exact M.against_col g j M.pos M.le_pi (.inl (a.narrow M.S.toSmall))
    (t:=t) (Q:=point q) d c e.symm

theorem late_east (j : B I) :
    Disjoint (carried M (region M.west)) (eastTrail M j .flat) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨θ,⟨l,u⟩,p,c,rfl⟩ ⟨t,k,q,d,e⟩
  have eq : t = stopR M.T j := le_antisymm k.2 k.1
  exact M.against_col g j (M.pos.trans_le l) u (.inr eq) (Q:=point q) d c e.symm

omit g in
theorem late_cross (i : A I) (j : B I) :
    Disjoint (carried M (westEnd M i)) (eastTrail M j .flat) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨θ,⟨l,u⟩,_,⟨p,c,rfl⟩,rfl⟩ ⟨t,k,q,d,e⟩
  have eq : t = stopR M.T j := le_antisymm k.2 k.1
  subst t
  have b := Book.Clear.final_turn M.S M.T M.w M.finish_stage (M.pos.trans_le l) u
  exact b.separate i j (point p) (point q)
    (Book.Clear.rowOld M.S M.T M.w (s:=M.file.rows i) i c)
    (Book.Clear.colOld M.S M.T M.w (s:=M.file.cols j) j d)
    (congrArg SaddleKin.point e.symm)

#print axioms early_west
#print axioms late_east
#print axioms late_cross

end SweepTest
end TriangleTree.SmallTest
