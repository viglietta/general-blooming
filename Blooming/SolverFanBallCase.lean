import SolverFanBallBook
import SolverFanBallBorder
import SolverFanBallCaps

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

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}

structure Casing (I : SingleCut.Instance k) (μ : ℝ) where
  L : Profile (2*Fintype.card (A I)+3) μ
  R : Profile (2*Fintype.card (B I)+3) μ
  rows : ∀ i : A I, Profile (rowTurns i+2) μ
  cols : ∀ j : B I, Profile (colTurns j+2) μ

namespace Casing
variable (C : Casing I μ)

def left : Page (A I) (2*Fintype.card (A I)+3) μ where
  root := C.L
  layout := Layout.support .left (orderL I)
  count i := rowTurns i+2
  large _ := by omega
  tip := C.rows
  reverse := false

def right : Page (B I) (2*Fintype.card (B I)+3) μ where
  root := C.R
  layout := Layout.support .right (orderR I)
  count j := colTurns j+2
  large _ := by omega
  tip := C.cols
  reverse := true

theorem left_size (I : SingleCut.Instance k) : 0 < Fintype.card (A I) :=
  Fintype.card_pos_iff.mpr ⟨.v⟩

def row (i : A I) (z : ℝ) : Fin (rowTurns i+1) → Face :=
  Block.tile (C.rows i) (Fill.rays (n:=rowTurns i+2) (by omega)) z

def col (j : B I) (z : ℝ) : Fin (colTurns j+1) → Face :=
  Block.tile (C.cols j) (Fill.rays (n:=colTurns j+2) (by omega)) z

def supportL (z : ℝ) : LTile I → Face :=
  Block.tile C.L (Fill.hubs .left (left_size I)) z

def supportR (z : ℝ) : RTile I → Face :=
  Block.tile C.R (Fill.hubs .right (right_size I)) z

def byPiece (z : ℝ) : Piece I → Face
  | .inl (.inl i) => C.row i.1 z i.2
  | .inl (.inr j) => C.col j.1 z j.2
  | .inr (.inl i) => C.supportL z i
  | .inr (.inr j) => C.supportR z j

def board (z : ℝ) (t : Tag I) := C.byPiece z (piece I t)

theorem board_tag (z : ℝ) (i : Piece I) :
    C.board z (tag I i) = C.byPiece z i :=
  congrArg (C.byPiece z) ((numbering I).right_inv i)

def carrier := C.left.skin ∪ C.right.skin

structure Closed : Prop where
  rows : C.left.Fits
  cols : C.right.Fits
  seam : ∀ u z, u ∈ UnitRange → z ∈ UnitRange →
      Block.mark C.L C.left.base u z = Block.mark C.R C.right.base (1-u) z
  contact : C.left.solid ∩ C.right.solid ⊆ Block.wall C.L C.left.base

theorem solid (a : C.Closed) : Deform.BoundsBall C.carrier :=
  C.left.ball C.right a.rows a.cols a.seam a.contact

#print axioms solid
end Casing
end TriangleTree.Book.Jacket
