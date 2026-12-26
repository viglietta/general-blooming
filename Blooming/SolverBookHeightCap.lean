import SolverBookWings
import SolverBookHeight

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleKin (V)
open Comparisons Comparisons.Wing Balance.Zigzag

variable {k : ℕ} (I : SingleCut.Instance k) {r σ : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    {α c : Cut (Fintype.card (A I)) → ℝ}
    {β d : Cut (Fintype.card (B I)) → ℝ} {p q : V}
    (x : A I) (y : B I)

theorem heightL_bound (a : ∀ k, |α k| ≤ 1) :
    |heightL I S α x| ≤ 2*((Fintype.card (A I):ℝ)+1)^2 :=
  cap_height (orderL I) (rows I) S (sign .left) α a x

theorem heightR_bound (a : ∀ k, |β k| ≤ 1) :
    |heightR I T β y| ≤ 2*((Fintype.card (B I):ℝ)+1)^2 :=
  cap_height (orderR I) (cols I) T (sign .right) β a y

#print axioms heightL_bound
#print axioms heightR_bound
end TriangleTree.Book.Attach
