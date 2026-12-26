import SolverBookBackbone
import SolverBookSource

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing
open SaddleKin (V)

variable {n k : ℕ} {r : ℝ} (I : SingleCut.Instance k)
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))

theorem long_chain (C : Balance.Chain n) : 0 < n := by
  cases n with
  | zero => simpa using C.sum
  | succ m => omega

def footL : V := vertex (leftChain (K:=I) S) .left r (Fintype.card (A I))
def footR : V := vertex (rightChain (K:=I) T) .right r (Fintype.card (B I))

theorem binding : Backbone r (footL I S) (footR I T) := by
  have l := far_bounds S.toSmall (far_end (rows I) S (sign .left)
    (long_chain (leftChain (K:=I) S)))
  have t := far_bounds T.toSmall (far_end (cols I) T (sign .right)
    (long_chain (rightChain (K:=I) T)))
  simp only [footL,footR,vertex,Balance.Chain.ends,travel,Attach.lift]
  exact ⟨S.toSmall,l.1,rfl,l.2.1,rfl,t.1,t.2.2⟩

#print axioms binding
end TriangleTree.Book.Attach
