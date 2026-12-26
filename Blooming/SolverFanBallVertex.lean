import SolverFanBallIDs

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

def insertR (I : SingleCut.Instance k) (j : Fin (2*Fintype.card (B I)+2)) : RightIndex I :=
  if h : j.val < 2*Fintype.card (B I) then ⟨j.val,by omega⟩ else ⟨j.val+2,by omega⟩

def vertex (z : ℝ) : Identifier I → Point
  | .inl (.inl i) => Block.mark (C.rows i.1) ⟨i.2.val+2,by omega⟩ 0 z
  | .inl (.inr j) => Block.mark (C.cols j.1) ⟨j.2.val+2,by omega⟩ 0 z
  | .inr (.inl i) => Block.mark C.L i 0 z
  | .inr (.inr j) => Block.mark C.R (insertR I j) 0 z

theorem vertex_left (i : LeftIndex I) : C.vertex z (leftID I i) = Block.mark C.L i 0 z := rfl

theorem next_mark {n : ℕ} (M : Profile n μ) (i : Fin (n+1)) (h : z ∈ UnitRange) :
    Block.mark M (i+1) 0 z = Block.mark M i 1 z :=
  congrArg (Block.physical M) (Block.at_end M h i)

theorem linear_next {n j : ℕ} (M : Profile n μ) (a : j < n) (h : z ∈ UnitRange) :
    Block.mark M ⟨j+1,by omega⟩ 0 z = Block.mark M ⟨j,by omega⟩ 1 z := by
  rw [← next_mark M _ h]
  have t : (⟨j,by omega⟩ : Fin (n+1)) ≠ Fin.last n :=
    fun e => a.ne (congrArg Fin.val e)
  have e : (⟨j+1,by omega⟩ : Fin (n+1)) = ⟨j,by omega⟩ + 1 := by
    apply Fin.ext
    rw [Fin.val_add_one,ite_eq_right t]
  rw [e]

theorem vertex_right (a : C.Closed) (h : z ∈ UnitRange) (j : RightIndex I) :
    C.vertex z (rightID I j) = Block.mark C.R j 0 z := by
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
    have v := a.seam 1 z ⟨zero_le_one,le_rfl⟩ h
    rw [sub_self] at v
    exact v
  split
  · rename_i e
    have k : j = ⟨2*m+1,by omega⟩ := Fin.ext e
    rw [k,vertex_left,linear_next C.R (j:=2*m) (by omega) h]
    have v := a.seam 0 z ⟨le_rfl,zero_le_one⟩ h
    rw [sub_zero] at v
    exact v
  rename_i d e f
  change Block.mark C.R (insertR I _) 0 z = _
  have t : 2*m+2 ≤ j.val := by omega
  rw [insertR,dite_eq_right (show ¬ j.val-2 < 2*m by omega)]
  congr 1
  exact Fin.ext (show j.val-2+2 = j.val by omega)

#print axioms vertex_right
end Casing
end TriangleTree.Book.Jacket
