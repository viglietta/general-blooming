import SolverFanBallEnds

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

private theorem inc {a n : ℕ} (h : a < n) :
    (⟨a,by omega⟩ : Fin (n+1)) + 1 = ⟨a+1,by omega⟩ := by
  have e : (⟨a,by omega⟩ : Fin (n+1)) ≠ Fin.last n :=
    fun q => h.ne (congrArg Fin.val q)
  apply Fin.ext
  rw [Fin.val_add_one,ite_eq_right e]

theorem row_seam (i : A I) (w : Bool) :
    leftID I (endpoint (C.left.atEdge i) w) = rowID I i (endpoint 0 w) := by
  let t := (orderL I i).val
  let n := Fintype.card (A I)
  have h : t < n := (orderL I i).isLt
  cases w
  · rfl
  change leftID I ((⟨2*t,by omega⟩ : Fin (2*n+3+1))+1) =
    rowID I i ((⟨0,by omega⟩ : Fin (rowTurns i+2+1))+1)
  rw [inc (by omega),inc (by omega)]
  rfl

theorem col_seam (j : B I) (w : Bool) :
    rightID I (endpoint (C.right.atEdge j) w) = colID I j (endpoint 0 (!w)) := by
  let t := (orderR I j).val
  let n := Fintype.card (B I)
  have h : t < n := (orderR I j).isLt
  cases w
  · change rightID I ⟨2*t,by omega⟩ = colID I j ((⟨0,by omega⟩ : Fin (colTurns j+2+1))+1)
    rw [inc (by omega)]
    rfl
  change rightID I ((⟨2*t,by omega⟩ : Fin (2*n+3+1))+1) = colID I j 0
  rw [inc (by omega)]
  rfl

theorem spine_seam (w : Bool) :
    leftID I (endpoint C.left.base w) = rightID I (endpoint C.right.base (!w)) := by
  let n := Fintype.card (A I)
  let m := Fintype.card (B I)
  cases w
  · change leftID I ⟨2*n+1,by omega⟩ =
      rightID I ((⟨2*m,by omega⟩ : Fin (2*m+3+1))+1)
    rw [inc (by omega)]
    simp [rightID,m,n]
  change leftID I ((⟨2*n+1,by omega⟩ : Fin (2*n+3+1))+1) = rightID I ⟨2*m,by omega⟩
  rw [inc (by omega)]
  simp [rightID,m,n]

#print axioms spine_seam
end Casing
end TriangleTree.Book.Jacket
