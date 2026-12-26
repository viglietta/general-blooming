import SolverWingCone
import SolverSampleSides
import SolverFanJointShared

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Pattern Comparisons.Wing
open Book.Attach Balance.Zigzag
open SaddleShell (Placement)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} {I : SingleCut.Instance k} {r H : ℝ}
  {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}

open Blade.Joint (Corner)
open Blade.Joint.Error (Close)
open SaddleKin (V coords)
open FanSample (rowChart colChart)
namespace Budget
variable {u : ℝ} (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (z : |u| ≤ 3)

theorem named {m : ℕ} (C : FanSample.Chart m) (j : Fin (m+1)) (c : Corner) :
    C.contains (SaddleKin.point (c.get (C.chain.face j))) := by
  cases c with
  | apex =>
    refine ⟨j,⟨1,0⟩,by norm_num [FanSample.Closed],?_⟩
    simp [Face.atPoint,Corner.get]
  | lo =>
    refine ⟨j,⟨0,1⟩,by norm_num [FanSample.Closed],?_⟩
    simp [Face.atPoint,Corner.get]
  | hi =>
    refine ⟨j,⟨0,0⟩,by norm_num [FanSample.Closed],?_⟩
    simp [Face.atPoint,Corner.get]

theorem row (i : A I) (j : Fin (FanSample.rowTurns i+1)) (c : Corner) :
    Close (c.get ((rowChart S T z i).chain.face j)) (radius r) := by
  have h := FanSample.Junction.rowSurface S T z i (named _ j c)
  have p := natural_cone (rows I) S .left (orderL I i).isLt h
  have l := binding I S T
  exact cone_in (d:=.left) (o:=footL I S) S.toSmall l.ax l.ay l.az p
    (cap S.toSmall (orderL I i).isLt h)

theorem col (j : B I) (i : Fin (FanSample.colTurns j+1)) (c : Corner) :
    Close (c.get ((colChart S T z j).chain.face i)) (radius r) := by
  have h := FanSample.Junction.colSurface S T z j (named _ i c)
  have p := natural_cone (cols I) T .right (orderR I j).isLt h
  have l := binding I S T
  exact cone_in (d:=.right) (o:=footR I T) T.toSmall l.bySide l.bx l.bz p
    (cap T.toSmall (orderR I j).isLt h)

include T in
theorem left_end {i : ℕ} (h : i ≤ Fintype.card (A I)) :
    Close (coords (vertex (leftChain (K:=I) S) .left r i)) (radius r) := by
  have l := binding I S T
  exact cone_in (d:=.left) (o:=footL I S) S.toSmall l.ax l.ay l.az
    (Book.Clear.station_cone (rows I) S .left h) (stationed (rows I) S .left h)

include S in
theorem right_end {j : ℕ} (h : j ≤ Fintype.card (B I)) :
    Close (coords (vertex (rightChain (K:=I) T) .right r j)) (radius r) := by
  have l := binding I S T
  exact cone_in (d:=.right) (o:=footR I T) T.toSmall l.bySide l.bx l.bz
    (Book.Clear.station_cone (cols I) T .right h) (stationed (cols I) T .right h)

#print axioms row
#print axioms col
#print axioms left_end
#print axioms right_end
end Budget
end TriangleTree.Crossing
