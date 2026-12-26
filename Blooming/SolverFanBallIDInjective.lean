import SolverFanBallEdgeIDs

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

open Growth Growth.Cover Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open FanSample.Deck (vertices)
open Clear.Order.Layout (Tile)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

open TriangleTree.Blade.Joint (Corner)
namespace Casing
variable {k : ℕ} (I : SingleCut.Instance k)

theorem leftID_inj : Function.Injective (leftID I) := by
  intro i j h
  exact Sum.inl.inj (Sum.inr.inj h)

theorem rightID_inj : Function.Injective (rightID I) := by
  intro i j h
  unfold rightID leftID at h
  dsimp only at h
  apply Fin.ext
  split_ifs at h <;> simp at h <;> omega

theorem rowID_inj (i : A I) : Function.Injective (rowID I i) := by
  intro x y h
  unfold rowID leftID at h
  apply Fin.ext
  split_ifs at h <;> simp at h <;> omega

theorem colID_inj (i : B I) : Function.Injective (colID I i) := by
  intro x y h
  unfold colID at h
  apply Fin.ext
  have a : ∀ j : RightIndex I, ∀ p : Fans I, rightID I j ≠ Sum.inl p := by
    intro j p
    unfold rightID leftID
    dsimp only
    split_ifs <;> simp
  have b (v w : RightIndex I) : rightID I v = rightID I w ↔ v = w := (rightID_inj I).eq_iff
  have c (j : RightIndex I) (p : Fans I) := (a j p).symm
  split_ifs at h <;> simp [b,a,c] at h <;> omega

theorem node_inj {n : ℕ} {ι : Type} (D : Fill.Mesh ι n) (i : ι) :
    Function.Injective (node D i) := by
  obtain ⟨a,b,c⟩ := D.ordered i
  have x := Fill.index_ne a (b.le.trans c)
  have y := Fill.index_ne b c
  have z := Fill.index_ne (a.trans b) c
  rintro (_|_|_) (_|_|_) h <;>
    first | rfl | exact False.elim (x h) | exact False.elim (y h) |
      exact False.elim (z h) | exact False.elim (x.symm h) |
      exact False.elim (y.symm h) | exact False.elim (z.symm h)

theorem pieceIDs_inj (t : Piece I) : Function.Injective (pieceIDs I t) := by
  rcases t with (i|j)|(x|y)
  · exact (rowID_inj I i.1).comp (node_inj (Fill.rays (n:=rowTurns i.1+2) (by omega)) i.2)
  · exact (colID_inj I j.1).comp (node_inj (Fill.rays (n:=colTurns j.1+2) (by omega)) j.2)
  · exact (leftID_inj I).comp (node_inj (Fill.hubs .left (left_size I)) x)
  exact (rightID_inj I).comp (node_inj (Fill.hubs .right (right_size I)) y)

theorem faceIDs_inj (t : Tag I) : Function.Injective (faceIDs I t) :=
  pieceIDs_inj I _

#print axioms faceIDs_inj
end Casing
end TriangleTree.Book.Jacket
