import SolverTreeSkin
import SolverTreeFit
import SolverFanBallEnds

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

def ids (t : Tag I) := range (faceIDs I t)
def words (t : Piece I) := range (pieceIDs I t)

theorem on_tag (t : Piece I) : ids I (tag I t) = words I t := by
  unfold ids words
  rw [face_tag]

theorem on_label (t : Board I) : ids I (labels I t) = words I (parts I t) :=
  on_tag I _

theorem proper (i : Tag I) : triangle (ids I i) := by
  let f := faceIDs I i
  have p := faceIDs_inj I i
  refine ⟨f .apex,f .lo,f .hi,p.ne (by intro e; cases e),
    p.ne (by intro e; cases e),p.ne (by intro e; cases e),?_⟩
  ext x
  constructor
  · rintro ⟨c,rfl⟩
    cases c
    · exact .inl rfl
    · exact .inr (.inl rfl)
    exact .inr (.inr rfl)
  rintro (rfl|rfl|rfl)
  · exact ⟨.apex,rfl⟩
  · exact ⟨.lo,rfl⟩
  exact ⟨.hi,rfl⟩

theorem census : Fintype.card (Identifier I) = Fintype.card (Tag I) + 2 := by
  rw [Fintype.card_congr (numbering I)]
  simp only [Piece,Identifier,LeftIndex,Fintype.card_sum,Fintype.card_fin,
    Book.Clear.Order.Layout.card .left (left_size I),
    Book.Clear.Order.Layout.card .right (right_size I)]
  omega

theorem shifted {X Y : Type} (f : X → Y) (e : Function.Injective f) {i j : Corner → X}
    (a : edge (range i) (range j)) : edge (range (f ∘ i)) (range (f ∘ j)) := by
  rw [Set.range_comp,Set.range_comp]
  exact a.map e

#print axioms proper
#print axioms census
end Cover
end
end TriangleTree.Growth
