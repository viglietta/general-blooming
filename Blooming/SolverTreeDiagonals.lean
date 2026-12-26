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

theorem page_step (i j : LTile I) (s : (Page.ordered .left (left_size I)).step i j) :
    edge (words I (.inr (.inl i))) (words I (.inr (.inl j))) :=
  shifted _ (leftID_inj I) (Node.shared _ s)

theorem page_stepR (i j : RTile I) (s : (Page.ordered .right (right_size I)).step i j) :
    edge (words I (.inr (.inr i))) (words I (.inr (.inr j))) :=
  shifted _ (rightID_inj I) (Node.shared _ s)

theorem row_step (i : A I) (j l : Fin (rowTurns i+1)) (s : (Rooted.line _).step j l) :
    edge (words I (.inl (.inl ⟨i,j⟩))) (words I (.inl (.inl ⟨i,l⟩))) :=
  shifted _ (rowID_inj I i) (Node.ray_shared s)

theorem col_step (i : B I) (j l : Fin (colTurns i+1)) (s : (Rooted.line _).step j l) :
    edge (words I (.inl (.inr ⟨i,j⟩))) (words I (.inl (.inr ⟨i,l⟩))) :=
  shifted _ (colID_inj I i) (Node.ray_shared s)

#print axioms row_step
#print axioms page_step
end Cover
end
end TriangleTree.Growth
