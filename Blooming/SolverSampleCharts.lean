import SolverSampleAssemble
import SolverSampleRows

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

variable {k : ℕ} {K : SingleCut.Instance k} {r d : ℝ}

abbrev rowTurns (i : A K) := 2*rowSize i - 1
abbrev colTurns (j : B K) := 2*colSize j - 1

theorem rowLen (i : A K) : rowTurns i + 1 = 2*rowSize i := by
  have h : 0 < rowSize i := (rowPlace_count K i).1
  unfold rowTurns
  omega

theorem colLen (j : B K) : colTurns j + 1 = 2*colSize j := by
  have h : 0 < colSize j := (colPlace_count K j).1
  unfold colTurns
  omega

theorem rowCount (i : A K) : rowTurns i + 1 ≤ 16 := by
  have h : rowSize i ≤ 8 := (rowPlace_count K i).2
  rw [rowLen]
  omega

theorem colCount (j : B K) : colTurns j + 1 ≤ 14 := by
  have h : colSize j ≤ 7 := (colPlace_count K j).2
  rw [colLen]
  omega

variable (S : Space r (Fintype.card (A K))) (T : Space r (Fintype.card (B K))) (z : |d| ≤ 3)

def rowChart (i : A K) : Chart (rowTurns i) :=
  assemble (rows K) S .left (orderL K i).isLt (rowStrip d i) (rowFits i z)
    (fun x => bounds T (orderR K (rowSite i x)).isLt) (rowLen i)

def colChart (j : B K) : Chart (colTurns j) :=
  assemble (cols K) T .right (orderR K j).isLt (colStrip d j) (colFits j z)
    (fun x => bounds S (orderL K (colSite j x)).isLt) (colLen j)

theorem rowSample (i : A K) (x : Fin (rowTurns i + 1)) :
    (rowChart S T z i).sample x = rowNodes S d i (Fin.cast (rowLen i) x) := rfl

theorem colSample (j : B K) (x : Fin (colTurns j + 1)) :
    (colChart S T z j).sample x = colNodes T d j (Fin.cast (colLen j) x) := rfl

theorem rowPlanar (i : A K) : Blade.Planar (rowChart S T z i).chain.pose :=
  (rowChart S T z i).planar

theorem colPlanar (j : B K) : Blade.Planar (colChart S T z j).chain.pose :=
  (colChart S T z j).planar

#print axioms rowPlanar
#print axioms colPlanar

end TriangleTree.FanSample
