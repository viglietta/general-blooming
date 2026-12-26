import SolverBookHingeTrack
import SolverFanBallRead

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}
open HingeTurn

open Growth Growth.Cover Output Set
open TriangleTree.Blade.Joint (Corner)
open Joint (endVal)
set_option synthInstance.maxHeartbeats 100000

namespace Casing
variable {C : Casing I μ} {z : ℝ}

structure JoinedAt (C : Casing I μ) (z : ℝ) : Prop where
  base : ∀ f, Block.mark C.R C.right.base (endVal (xor true f)) z =
    Block.mark C.L C.left.base (endVal f) z
  west : ∀ i f, Block.mark C.L (C.left.atEdge i) (endVal (xor false f)) z =
    Block.mark (C.rows i) 0 (endVal f) z
  east : ∀ j f, Block.mark C.R (C.right.atEdge j) (endVal (xor true f)) z =
    Block.mark (C.cols j) 0 (endVal f) z

namespace JoinedAt
variable (a : C.JoinedAt z) (h : z ∈ UnitRange)
include a h

theorem right_at (j : RightIndex I) : C.vertex z (rightID I j) = Block.mark C.R j 0 z := by
  let n := Fintype.card (A I)
  let m := Fintype.card (B I)
  unfold rightID
  dsimp only
  split
  · rename_i d
    change Block.mark C.R (insertR I _) 0 z = _
    rw [insertR,dite_eq_left d]
  split
  · rename_i e
    have k : j = C.right.base := Fin.ext e
    rw [k,vertex_left,linear_next C.L (j:=2*n+1) (by omega) h]
    exact (a.base true).symm
  split
  · rename_i e
    have k : j = ⟨2*m+1,by omega⟩ := Fin.ext e
    rw [k,vertex_left,linear_next C.R (j:=2*m) (by omega) h]
    exact (a.base false).symm
  rename_i d e f
  change Block.mark C.R (insertR I _) 0 z = _
  have t : 2*m+2 ≤ j.val := by omega
  rw [insertR,dite_eq_right (show ¬ j.val-2 < 2*m by omega)]
  congr 1
  exact Fin.ext (show j.val-2+2 = j.val by omega)

theorem row_at (i : A I) (x : Fin (rowTurns i+3)) :
    C.vertex z (rowID I i x) = Block.mark (C.rows i) x 0 z := by
  unfold rowID
  split
  · rename_i v
    rw [show x = 0 from Fin.ext v,vertex_left]
    exact a.west i false
  split
  · rename_i v
    rw [show x = ⟨0+1,by omega⟩ from Fin.ext v,vertex_left,
      linear_next C.L (j:=2*(orderL I i).val) (by omega) h,
      linear_next (C.rows i) (j:=0) (by omega) h]
    exact a.west i true
  rename_i l r
  change Block.mark (C.rows i) ⟨x.val-2+2,by omega⟩ 0 z = _
  rw [show (⟨x.val-2+2,by omega⟩ : Fin (rowTurns i+3)) = x from
    Fin.ext (show x.val-2+2 = x.val by omega)]

theorem col_at (i : B I) (x : Fin (colTurns i+3)) :
    C.vertex z (colID I i x) = Block.mark (C.cols i) x 0 z := by
  unfold colID
  split
  · rename_i v
    rw [show x = 0 from Fin.ext v,a.right_at h,
      linear_next C.R (j:=2*(orderR I i).val) (by omega) h]
    exact a.east i false
  split
  · rename_i v
    rw [show x = ⟨0+1,by omega⟩ from Fin.ext v,a.right_at h,
      linear_next (C.cols i) (j:=0) (by omega) h]
    exact a.east i true
  rename_i l r
  change Block.mark (C.cols i) ⟨x.val-2+2,by omega⟩ 0 z = _
  rw [show (⟨x.val-2+2,by omega⟩ : Fin (colTurns i+3)) = x from
    Fin.ext (show x.val-2+2 = x.val by omega)]

theorem at_piece (x : Piece I) (c : Corner) :
    C.vertex z (pieceIDs I x c) = c.get (C.byPiece z x) := by
  rcases x with (i|j)|(u|v)
  · let D := Fill.rays (n:=rowTurns i.1+2) (by omega)
    exact (a.row_at h i.1 (node D i.2 c)).trans (atNode (C.rows i.1) D i.2 c).symm
  · let D := Fill.rays (n:=colTurns j.1+2) (by omega)
    exact (a.col_at h j.1 (node D j.2 c)).trans (atNode (C.cols j.1) D j.2 c).symm
  · exact (atNode C.L (Fill.hubs .left (left_size I)) u c).symm
  let D := Fill.hubs .right (right_size I)
  exact (a.right_at h (node D v c)).trans (atNode C.R D v c).symm

#print axioms at_piece
end JoinedAt
end Casing

namespace Template.Track
variable (M : Template I) (f : M.Fits μ) (D : Track I) (z : ℝ)

def panel : Casing I μ where
  L := { (M.wrap f).L with E := D.west M f z }
  R := (M.wrap f).R
  rows i := { (M.wrap f).rows i with E := D.row M f z i }
  cols j := { (M.wrap f).cols j with E := D.col M f z j }

theorem joined (a : M.Bonded f D) : (D.panel M f z).JoinedAt z where
  base b := (M.spineArm f).edge a.spine same b z
  west i b := (M.rowArm f i).edge (a.west i) (D.bias_west M f z) b z
  east j b := (M.colArm f j).edge (a.east j) same b z

#print axioms joined
end Template.Track
end TriangleTree.Book.Jacket
