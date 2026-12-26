import SolverFanWriteNodes
import SolverSampleShellReady
import SolverBookAddressRim

noncomputable section
namespace TriangleTree.Book.Jacket
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.GateInit Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Serial (labels code Listed)
open Output (family vector_lift vector_cases vector_eq)
open SaddleShell (Point mix3)
open SaddleKin (V point coords)
open scoped Classical
set_option maxHeartbeats 230000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
variable {X : Type} {s : X → Word}
  {μ : X → ℝ} {n : X → ℕ}

open SaddleShell (Placement Side)
variable {Y : Type} {v : Y → Word} {m : X → ℕ} {φ : X → ℝ}
open Comparisons Comparisons.Wing FanSample
open SaddleKin (Frame)
open SaddlePolygon.Ortho (Slice)
open Paired (Spatial)
open Real
variable {r δ t : X → ℝ} {I : ∀ x, SingleCut.Instance (n x)}

namespace Grid.Source
open Clear.Writer
variable (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
  (M : ∀ x, Source (I x) (r x) (δ x))
  (a : Scalar s r) (c : Scalar s δ)
include h ord a c

theorem row_array {i : ∀ x, A (I x)} (u : Computes s (fun x => code (i x)))
    (l : Scalar s (fun x => ((M x).file.rows (i x)).l))
    (b : Scalar s (fun x => ((M x).file.rows (i x)).u)) :
    VectorData (family s (fun x => Fin (rowTurns (i x)+3)))
      (fun y => ((M y.1).rowsAt (i y.1)).corners y.2) := by
  let D := labels (fun x => Fin (rowTurns (i x)+3))
  have k := Computes.outer s D
  have z := rowChart_read (h.weaken D) (fun y => ord y.1)
    (fun y => (M y.1).S) (fun y => (M y.1).T) (fun y => (M y.1).w)
    (a.lift Sigma.fst k) (c.lift Sigma.fst k) (i:=fun y => i y.1) (u.weaken D)
  have e := clipped_read (b:=fun y => (M y.1).file.rows (i y.1))
    (l.lift Sigma.fst k) (b.lift Sigma.fst k) z
    (fun y => Clear.rowCycle (M y.1).S (M y.1).T (M y.1).w (i y.1))
  exact node_data e (i:=fun y => y.2) (Computes.inner s D)

theorem col_array {i : ∀ x, B (I x)} (u : Computes s (fun x => code (i x)))
    (l : Scalar s (fun x => ((M x).file.cols (i x)).l))
    (b : Scalar s (fun x => ((M x).file.cols (i x)).u)) :
    VectorData (family s (fun x => Fin (colTurns (i x)+3)))
      (fun y => ((M y.1).colsAt (i y.1)).corners y.2) := by
  let D := labels (fun x => Fin (colTurns (i x)+3))
  have k := Computes.outer s D
  have z := colChart_read (h.weaken D) (fun y => ord y.1)
    (fun y => (M y.1).S) (fun y => (M y.1).T) (fun y => (M y.1).w)
    (a.lift Sigma.fst k) (c.lift Sigma.fst k) (j:=fun y => i y.1) (u.weaken D)
  have e := clipped_read (b:=fun y => (M y.1).file.cols (i y.1))
    (l.lift Sigma.fst k) (b.lift Sigma.fst k) z
    (fun y => Clear.colCycle (M y.1).S (M y.1).T (M y.1).w (i y.1))
  exact node_data e (i:=fun y => y.2) (Computes.inner s D)

#print axioms row_array
#print axioms col_array
end Grid.Source
end TriangleTree.Book.Jacket
