import SolverFanBallMounted
import SolverFanBallLabelled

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
variable {k : ℕ} {I : SingleCut.Instance k} {μ z : ℝ} (C : Casing I μ)

theorem atNode {n : ℕ} {ι : Type} (M : Profile n μ) (D : Fill.Mesh ι n)
    (i : ι) (c : Corner) :
    c.get (Block.tile M D z i) = Block.mark M (node D i c) 0 z := by
  cases c <;> rfl

theorem read_piece (a : C.Closed) (h : z ∈ UnitRange) (x : Piece I) (c : Corner) :
    C.vertex z (pieceIDs I x c) = c.get (C.byPiece z x) := by
  rcases x with (i|j)|(u|v)
  · let D := Fill.rays (n:=rowTurns i.1+2) (by omega)
    exact (C.vertex_row a h i.1 (node D i.2 c)).trans (atNode (C.rows i.1) D i.2 c).symm
  · let D := Fill.rays (n:=colTurns j.1+2) (by omega)
    exact (C.vertex_col a h j.1 (node D j.2 c)).trans (atNode (C.cols j.1) D j.2 c).symm
  · exact (atNode C.L (Fill.hubs .left (left_size I)) u c).symm
  let D := Fill.hubs .right (right_size I)
  exact (C.vertex_right a h (node D v c)).trans (atNode C.R D v c).symm

theorem read_board (a : C.Closed) (h : z ∈ UnitRange) (t : Tag I) (c : Corner) :
    C.vertex z (faceIDs I t c) = c.get (C.board z t) :=
  C.read_piece a h (piece I t) c

#print axioms read_board
end Casing
end TriangleTree.Book.Jacket
