import SolverFanBallVertex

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

theorem vertex_row (a : C.Closed) (h : z ∈ UnitRange) (i : A I)
    (x : Fin (rowTurns i+3)) :
    C.vertex z (rowID I i x) = Block.mark (C.rows i) x 0 z := by
  unfold rowID
  split
  · rename_i v
    have e : x = 0 := Fin.ext v
    rw [e,vertex_left]
    exact a.rows.join i 0 z ⟨le_rfl,zero_le_one⟩ h
  split
  · rename_i v
    have e : x = ⟨0+1,by omega⟩ := Fin.ext v
    rw [e,vertex_left,linear_next C.L (j:=2*(orderL I i).val) (by omega) h,
      linear_next (C.rows i) (j:=0) (by omega) h]
    exact a.rows.join i 1 z ⟨zero_le_one,le_rfl⟩ h
  rename_i l r
  change Block.mark (C.rows i) ⟨x.val-2+2,by omega⟩ 0 z = _
  have e : (⟨x.val-2+2,by omega⟩ : Fin (rowTurns i+3)) = x :=
    Fin.ext (show x.val-2+2 = x.val by omega)
  rw [e]

theorem vertex_col (a : C.Closed) (h : z ∈ UnitRange) (i : B I)
    (x : Fin (colTurns i+3)) :
    C.vertex z (colID I i x) = Block.mark (C.cols i) x 0 z := by
  unfold colID
  split
  · rename_i v
    have e : x = 0 := Fin.ext v
    rw [e,C.vertex_right a h,linear_next C.R (j:=2*(orderR I i).val) (by omega) h]
    have p := a.cols.join i 1 z ⟨zero_le_one,le_rfl⟩ h
    change _ = Block.mark (C.cols i) 0 (1-1) z at p
    rw [sub_self] at p
    exact p
  split
  · rename_i v
    have e : x = ⟨0+1,by omega⟩ := Fin.ext v
    rw [e,C.vertex_right a h,linear_next (C.cols i) (j:=0) (by omega) h]
    have p := a.cols.join i 0 z ⟨le_rfl,zero_le_one⟩ h
    change _ = Block.mark (C.cols i) 0 (1-0) z at p
    rw [sub_zero] at p
    exact p
  rename_i l r
  change Block.mark (C.cols i) ⟨x.val-2+2,by omega⟩ 0 z = _
  have e : (⟨x.val-2+2,by omega⟩ : Fin (colTurns i+3)) = x :=
    Fin.ext (show x.val-2+2 = x.val by omega)
  rw [e]

#print axioms vertex_row
#print axioms vertex_col
end Casing
end TriangleTree.Book.Jacket
