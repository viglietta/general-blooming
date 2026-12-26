import SolverTreeCensus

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

theorem seamID :
    edge (words I (.inr (.inr (spine .right _)))) (words I (.inr (.inl (spine .left _)))) := by
  let m := Fintype.card (A I)
  let n := Fintype.card (B I)
  let x : LeftIndex I := ⟨2*m+1,by omega⟩
  let y : LeftIndex I := ⟨2*m+2,by omega⟩
  have a : rightID I ⟨2*n,by omega⟩ = leftID I y := by simp [rightID,y,n,m]
  have b : rightID I ⟨2*n+1,by omega⟩ = leftID I x := by simp [rightID,x,n,m]
  refine ⟨_,_,(leftID_inj I).ne (show x ≠ y by
    intro e; have q := congrArg Fin.val e; dsimp [x,y] at q; omega),
    ⟨⟨.hi,?_⟩,.lo,?_⟩,⟨.lo,?_⟩,.hi,?_⟩
  · exact (congrArg (rightID I) (Fin.ext (index_value
      (show 2*n+1 ≤ 2*n+3 by omega)))).trans b
  · exact congrArg (leftID I) (Fin.ext (index_value (show 2*m+1 ≤ 2*m+3 by omega)))
  · exact (congrArg (rightID I) (Fin.ext (index_value
      (show 2*n ≤ 2*n+3 by omega)))).trans a
  exact congrArg (leftID I) (Fin.ext (index_value (show 2*m+2 ≤ 2*m+3 by omega)))

#print axioms seamID
end Cover
end
end TriangleTree.Growth
