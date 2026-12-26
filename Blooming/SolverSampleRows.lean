import SolverSampleActual
import SolverSampleSites

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Comparisons Comparisons.Wing Book.Attach

variable {k : ℕ} {K : SingleCut.Instance k} {r : ℝ}

def rowNodes (S : Space r (Fintype.card (A K))) (d : ℝ) (i : A K)
    (x : FanSample.Index (rowSize i)) : V :=
  rowPoint S d i (rowSite i (cell x)) (upper x)

def colNodes (S : Space r (Fintype.card (B K))) (d : ℝ) (j : B K)
    (x : FanSample.Index (colSize j)) : V :=
  colPoint S d (colSite j (cell x)) j (upper x)

theorem row_eq (S : Space r (Fintype.card (A K))) (d : ℝ) (i : A K) :
    rowNodes S d i = (rowStrip d i).node .left r (orderL K i).val
      ((leftChain (K:=K) S).slope (orderL K i).val / reach r) := rfl

theorem col_eq (S : Space r (Fintype.card (B K))) (d : ℝ) (j : B K) :
    colNodes S d j = (colStrip d j).node .right r (orderR K j).val
      ((rightChain (K:=K) S).slope (orderR K j).val / reach r) := rfl

theorem rowEndpoints (S : Space r (Fintype.card (A K))) (d : ℝ)
    (i : A K) (j : B K) (h : occupied K (plan K) i j) :
    let k := rowIndex K i ⟨j,h⟩
    rowNodes S d i (FanSample.low k) = rowPoint S d i j false ∧
      rowNodes S d i (high k) = rowPoint S d i j true := by
  intro k
  constructor
  · rw [rowNodes,(low_index k).1,(low_index k).2,rowAt i ⟨j,h⟩]
  · rw [rowNodes,(high_index k).1,(high_index k).2,rowAt i ⟨j,h⟩]

theorem colEndpoints (S : Space r (Fintype.card (B K))) (d : ℝ)
    (i : A K) (j : B K) (h : occupied K (plan K) i j) :
    let k := colIndex K j ⟨i,h⟩
    colNodes S d j (FanSample.low k) = colPoint S d i j false ∧
      colNodes S d j (high k) = colPoint S d i j true := by
  intro k
  constructor
  · rw [colNodes,(low_index k).1,(low_index k).2,colAt j ⟨i,h⟩]
  · rw [colNodes,(high_index k).1,(high_index k).2,colAt j ⟨i,h⟩]

#print axioms rowEndpoints
#print axioms colEndpoints

end TriangleTree.FanSample
