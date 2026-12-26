import SolverBookBalance
import SolverBookSource

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing Balance.Zigzag

variable {k : ℕ} (I : SingleCut.Instance k) {r : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))

def actual := model (plan I) (orderL I) (orderR I) S T (sign .left) (sign .right)

theorem actual_gap (α : Cut (Fintype.card (A I)) → ℝ) (β : Cut (Fintype.card (B I)) → ℝ)
    (z : ℝ) (t : Pattern.Edge (links I)) :
    (actual I S T).gap α β z t = 2 * (
      SaddleMount.AcyclicStress.lift (lever (orderL I) (leftChain (K:=I) S)) α ((plan I).l t) +
      SaddleMount.AcyclicStress.lift (lever (orderR I) (rightChain (K:=I) T)) β ((plan I).r t)) - z :=
  model_gap (plan I) (orderL I) (orderR I) S T (sign .left) (sign .right) α β z t

#print axioms actual_gap
end TriangleTree.Book.Attach
