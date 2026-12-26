import SolverSamplePairs
import SolverWingStationsReal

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
    (S : Space r (Fintype.card (A K))) (T : Space r (Fintype.card (B K))) (z : |d| ≤ 3)
    (i : A K) (j : B K)

theorem rowTest (h : occupied K (plan K) i j) :
    (rowChart S T z i).chain.face (rowSlot i j h).succ = leftTriangle (d:=d) S i j :=
  rowFace S T z i j h

theorem colTest (h : occupied K (plan K) i j) :
    (colChart S T z j).chain.face (colSlot i j h).succ = rightTriangle (d:=d) T i j :=
  colFace S T z i j h

theorem rowTerminal :
    (rowChart S T z i).chain.face (Fin.last (rowTurns i)) =
        leftTriangle (d:=d) S i (rowEnd K i).val ∧
      Profile.good (Profile.station d i (rowEnd K i).val) := by
  rw [← rowLast i]
  exact ⟨rowTest S T z i _ (rowEnd K i).property,rowEnd_good K i (abs_le.mp z).2⟩

theorem colTerminal :
    (colChart S T z j).chain.face (Fin.last (colTurns j)) =
        rightTriangle (d:=d) T (colEnd K j).val j ∧
      Profile.good (Profile.station d (colEnd K j).val j) := by
  rw [← colLast j]
  exact ⟨colTest S T z _ j (colEnd K j).property,colEnd_good K j (abs_le.mp z).2⟩

#print axioms rowTerminal
#print axioms colTerminal

end TriangleTree.FanSample
