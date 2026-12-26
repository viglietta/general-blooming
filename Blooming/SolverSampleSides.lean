import SolverSampleZone
import SolverBookScene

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
open Book.Clear

variable {k : ℕ} {K : SingleCut.Instance k} {r d : ℝ}
    (S : Space r (Fintype.card (A K))) (T : Space r (Fintype.card (B K))) (z : |d| ≤ 3)
    {P R : V} {x y : ℝ}
namespace Junction

theorem rowSurface (i : A K) (p : (rowChart S T z i).contains P) :
    Surface (leftChain (K:=K) S) .left r (orderL K i).val P :=
  surface (rows K) S T .left (orderL K i).isLt (rowStrip d i) (rowFits i z)
    (fun x => (orderR K (rowSite i x)).isLt) (rowLen i) p

theorem colSurface (i : B K) (p : (colChart S T z i).contains P) :
    Surface (rightChain (K:=K) T) .right r (orderR K i).val P :=
  surface (cols K) T S .right (orderR K i).isLt (colStrip d i) (colFits i z)
    (fun x => (orderL K (colSite i x)).isLt) (colLen i) p

theorem rows_separate (i j : A K) (l : (orderL K j).val < (orderL K i).val)
    (p : (rowChart S T z i).contains P) (q : (rowChart S T z j).contains R)
    (s : -(r^10) ≤ 2*x) (e : x ≤ stopL S i)
    (phase : 2*|y| ≤ r^10 ∨ x = stopL S i)
    (touch : leftAt S i x P = leftAt S j y R) :
    (orderL K i).val = (orderL K j).val + 1 ∧
      leftAt S i x P = vertex (leftChain (K:=K) S) .left r (orderL K i).val :=
  same_family (rows K) S .left (orderL K i).isLt l
    (rowSurface S T z i p) (rowSurface S T z j q) s e phase touch

theorem cols_separate (i j : B K) (l : (orderR K j).val < (orderR K i).val)
    (p : (colChart S T z i).contains P) (q : (colChart S T z j).contains R)
    (s : -(r^10) ≤ 2*x) (e : x ≤ stopR T i)
    (phase : 2*|y| ≤ r^10 ∨ x = stopR T i)
    (touch : rightAt T i x P = rightAt T j y R) :
    (orderR K i).val = (orderR K j).val + 1 ∧
      rightAt T i x P = vertex (rightChain (K:=K) T) .right r (orderR K i).val :=
  same_family (cols K) T .right (orderR K i).isLt l
    (colSurface S T z i p) (colSurface S T z j q) s e phase touch

theorem row_support (i : A K) (p : (rowChart S T z i).contains P)
    (s : -(r^10) ≤ 2*x) (e : x ≤ stopL S i)
    (v : coords (leftAt S i x P) ∈ deck (rows K) S T .left (cols K)) :
    onEdge (leftChain (K:=K) S) .left r (orderL K i).val P ∧ leftAt S i x P = P :=
  on_deck (rows K) S T .left (orderL K i).isLt (cols K) (rowSurface S T z i p) s e v

theorem col_support (i : B K) (p : (colChart S T z i).contains P)
    (s : -(r^10) ≤ 2*x) (e : x ≤ stopR T i)
    (v : coords (rightAt T i x P) ∈ deck (cols K) T S .right (rows K)) :
    onEdge (rightChain (K:=K) T) .right r (orderR K i).val P ∧ rightAt T i x P = P :=
  on_deck (cols K) T S .right (orderR K i).isLt (rows K) (colSurface S T z i p) s e v

#print axioms rows_separate
#print axioms cols_separate
#print axioms row_support
#print axioms col_support
end Junction

end TriangleTree.FanSample
