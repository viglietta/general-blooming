import SolverTreeCensus
import SolverTreeCoverage

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

open Book Book.Clear.Order.Layout Book.Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096

open Book.Jacket Book.Jacket.Casing
open Blade.Joint (Corner)
open Fill (hubs index index_value rays)
namespace Cover
variable {k : ℕ} (I : SingleCut.Instance k)

theorem row_edge (i : A I) :
    edge (words I (.inl (.inl ⟨i,0⟩))) (words I (.inr (.inl (.bar (orderL I i))))) := by
  let a := Node.ray (0 : Fin (rowTurns i+1)) .apex
  let b := Node.ray (0 : Fin (rowTurns i+1)) .lo
  have l : a.val = 0 := by simp [a,Node.ray_zero]
  have m : b.val = 1 := by simp [b,Node.ray_one]
  have n := (rowID_inj I i).ne (show a ≠ b by omega)
  refine ⟨_,_,n,⟨⟨.apex,rfl⟩,.apex,?_⟩,⟨.lo,rfl⟩,.lo,?_⟩
  · simp only [rowID,l,ite_true]
    apply congrArg (leftID I)
    exact Fin.ext (index_value (show 2*(orderL I i).val ≤ 2*Fintype.card (A I)+3 by omega))
  simp only [rowID,m,ite_true,ite_eq_right (show (1:ℕ) ≠ 0 by decide)]
  apply congrArg (leftID I)
  exact Fin.ext (index_value (show 2*(orderL I i).val+1 ≤ 2*Fintype.card (A I)+3 by omega))

theorem col_edge (i : B I) :
    edge (words I (.inl (.inr ⟨i,0⟩))) (words I (.inr (.inr (.bar (orderR I i))))) := by
  let a := Node.ray (0 : Fin (colTurns i+1)) .apex
  let b := Node.ray (0 : Fin (colTurns i+1)) .lo
  have l : a.val = 0 := by simp [a,Node.ray_zero]
  have m : b.val = 1 := by simp [b,Node.ray_one]
  have n := (colID_inj I i).ne (show a ≠ b by omega)
  refine ⟨_,_,n,⟨⟨.apex,rfl⟩,.lo,?_⟩,⟨.lo,rfl⟩,.apex,?_⟩
  · simp only [colID,l,ite_true]
    apply congrArg (rightID I)
    exact Fin.ext (index_value (show 2*(orderR I i).val+1 ≤ 2*Fintype.card (B I)+3 by omega))
  simp only [colID,m,ite_true,ite_eq_right (show (1:ℕ) ≠ 0 by decide)]
  apply congrArg (rightID I)
  exact Fin.ext (index_value (show 2*(orderR I i).val ≤ 2*Fintype.card (B I)+3 by omega))

#print axioms row_edge
#print axioms col_edge
end Cover
end
end TriangleTree.Growth
