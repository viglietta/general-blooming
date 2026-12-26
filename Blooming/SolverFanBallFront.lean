import SolverFanBallListing
import SolverFanBallPoints

noncomputable section
namespace TriangleTree.Book.Jacket.Grid
open SaddleShell
open SaddleKin (V coords)
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FanSample Attach Comparisons Comparisons.Wing
open FanSample.Clip (Interval)
open Clear.Order.Layout (corner upper)
open scoped Classical
set_option maxHeartbeats 255000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {r δ : ℝ}

namespace Source
variable (X : Source I r δ)

open Growth Growth.Cover Casing Output
open TriangleTree.Blade.Joint (Corner)
open Clear.Order.Layout (Tile)
open Front (dial)
open FanSample.Deck (vertices)
open Crossing (transport)
open Set
variable {μ : ℝ} (f : X.model.Fits μ) (a : (X.model.wrap f).Closed)

def front := X.file.placed X.S X.T X.w (dial r (home I)) X.φ

theorem west_front (i : LTile I) :
    vertices (X.front (tag I (.inr (.inl i)))) =
      (X.model.wrap f).position '' patches I (Rim.top (tag I (.inr (.inl i)))) := by
  obtain ⟨p,q⟩ := X.file.leftName X.S X.T X.w i
  rw [front,CutBook.placed,p,q,top_set,page_set (left_size I)]
  apply congrArg Set.range
  funext c
  exact (X.left_point f (node (Fill.hubs .left (left_size I)) i c)).symm

include a

theorem east_front (i : RTile I) :
    vertices (X.front (tag I (.inr (.inr i)))) =
      (X.model.wrap f).position '' patches I (Rim.top (tag I (.inr (.inr i)))) := by
  obtain ⟨p,q⟩ := X.file.rightName X.S X.T X.w i
  rw [front,CutBook.placed,p,q,top_set,page_set (Cover.right_size I)]
  apply congrArg Set.range
  funext c
  exact (X.right_point f a (node (Fill.hubs .right (Cover.right_size I)) i c)).symm

theorem row_front (i : RowFan I) :
    vertices (X.front (tag I (.inl (.inl i)))) =
      (X.model.wrap f).position '' patches I (Rim.top (tag I (.inl (.inl i)))) := by
  obtain ⟨p,q⟩ := X.file.rowTag X.S X.T X.w i
  rw [front,CutBook.placed,p,q,top_set,fan_set]
  apply congrArg Set.range
  funext c
  exact (X.row_point f a i.1 (Node.ray i.2 c)).symm

theorem col_front (i : ColFan I) :
    vertices (X.front (tag I (.inl (.inr i)))) =
      (X.model.wrap f).position '' patches I (Rim.top (tag I (.inl (.inr i)))) := by
  obtain ⟨p,q⟩ := X.file.colTag X.S X.T X.w i
  rw [front,CutBook.placed,p,q,top_set,fan_set]
  apply congrArg Set.range
  funext c
  exact (X.col_point f a i.1 (Node.ray i.2 c)).symm

theorem front_labels (t : Tag I) :
    vertices (X.front t) = (X.model.wrap f).position '' patches I (Rim.top t) := by
  obtain ⟨i,h⟩ := (numbering I).symm.surjective t
  change tag I i = t at h
  subst t
  rcases i with (i|i)|(i|i)
  · exact X.row_front f a i
  · exact X.col_front f a i
  · exact X.west_front f i
  exact X.east_front f a i

#print axioms front_labels
end Source
end TriangleTree.Book.Jacket.Grid
