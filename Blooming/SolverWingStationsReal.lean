import SolverWingStation
import SolverSampleActual

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Pattern Comparisons.Wing Book.Attach
open SaddleKin (V)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} {I : SingleCut.Instance k} {r d : ℝ}
  (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
  (h : |d| ≤ 3) (i : A I) (j : B I)

def leftSite : Station (Edge (links I)) (Fintype.card (A I)) where
  G := rows I
  d := .left
  i := (orderL I i).val
  j := (orderR I j).val
  k := (orderL I i).val
  p := (Profile.station d i j).1
  r := r
  space := S
  blade := (orderL I i).isLt
  index := bounds T (orderR I j).isLt
  endpoint := .inl rfl
  fit := (FanSample.Fits.station i j h).1

def rightSite : Station (Edge (links I)) (Fintype.card (B I)) where
  G := cols I
  d := .right
  i := (orderR I j).val
  j := (orderL I i).val
  k := (orderR I j).val + 1
  p := (Profile.station d i j).2
  r := r
  space := T
  blade := (orderR I j).isLt
  index := bounds S (orderL I i).isLt
  endpoint := .inr rfl
  fit := (FanSample.Fits.station i j h).2

def world (v : V) : SaddleShell.Point := (v.x,v.y,v.z)

def leftTriangle {d : ℝ} : Face :=
  ⟨world (vertex (leftChain (K:=I) S) .left r (orderL I i).val),
    world (FanSample.rowPoint S d i j false),world (FanSample.rowPoint S d i j true)⟩

def rightTriangle {d : ℝ} : Face :=
  ⟨world (vertex (rightChain (K:=I) T) .right r ((orderR I j).val+1)),
    world (FanSample.colPoint T d i j false),world (FanSample.colPoint T d i j true)⟩

variable {t Z : ℝ}

theorem leftTriangle_eq (c : (Profile.station d i j).1.Covers t) (p : 0 < Z) :
    ((leftSite S T h i j).setup c p).triangle false = leftTriangle (d:=d) S i j :=
  rfl

theorem rightTriangle_eq (c : (Profile.station d i j).2.Covers t) (p : 0 < Z) :
    ((rightSite S T h i j).setup c p).triangle true = rightTriangle (d:=d) T i j := by
  let v := vertex (rightChain (K:=I) T) .right r ((orderR I j).val+1)
  have e : orient true (FanSample.expose .right v) = world v := by
    simp [orient,FanSample.expose,world]
  exact congrArg (fun x => Face.mk x (world (FanSample.colPoint T d i j false))
    (world (FanSample.colPoint T d i j true))) e

#print axioms leftTriangle_eq
#print axioms rightTriangle_eq
end TriangleTree.Crossing
