import SolverFanBallCase
import SolverFanJointShared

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

abbrev LeftIndex := Fin (2*Fintype.card (A I)+4)
abbrev RightIndex := Fin (2*Fintype.card (B I)+4)
abbrev Identifier :=
  Fans I ⊕ (LeftIndex I ⊕ Fin (2*Fintype.card (B I)+2))

def leftID (j : LeftIndex I) : Identifier I := .inr (.inl j)

def rightID (j : RightIndex I) : Identifier I :=
  let m := Fintype.card (B I)
  let n := Fintype.card (A I)
  if h : j.val < 2*m then .inr (.inr ⟨j.val,by omega⟩)
  else if j.val = 2*m then leftID I ⟨2*n+2,by omega⟩
  else if j.val = 2*m+1 then leftID I ⟨2*n+1,by omega⟩
  else .inr (.inr ⟨j.val-2,by omega⟩)

def rowID (i : A I) (x : Fin (rowTurns i+3)) : Identifier I :=
  if x.val = 0 then leftID I ⟨2*(orderL I i).val,by omega⟩
  else if x.val = 1 then leftID I ⟨2*(orderL I i).val+1,by omega⟩
  else .inl (.inl ⟨i,⟨x.val-2,by omega⟩⟩)

def colID (j : B I) (x : Fin (colTurns j+3)) : Identifier I :=
  if x.val = 0 then rightID I ⟨2*(orderR I j).val+1,by omega⟩
  else if x.val = 1 then rightID I ⟨2*(orderR I j).val,by omega⟩
  else .inl (.inr ⟨j,⟨x.val-2,by omega⟩⟩)

def node {n : ℕ} {ι : Type} (D : Fill.Mesh ι n) (x : ι) : Corner → Fin (n+1)
  | .apex => Fill.index n (D.tile x).a
  | .lo => Fill.index n (D.tile x).b
  | .hi => Fill.index n (D.tile x).c

def pieceIDs : Piece I → Corner → Identifier I
  | .inl (.inl i) => rowID I i.1 ∘ node (Fill.rays (n:=rowTurns i.1+2) (by omega)) i.2
  | .inl (.inr j) => colID I j.1 ∘ node (Fill.rays (n:=colTurns j.1+2) (by omega)) j.2
  | .inr (.inl i) => leftID I ∘ node (Fill.hubs .left (left_size I)) i
  | .inr (.inr j) => rightID I ∘ node (Fill.hubs .right (right_size I)) j

def faceIDs (t : Tag I) := pieceIDs I (piece I t)

theorem face_tag (x : Piece I) : faceIDs I (tag I x) = pieceIDs I x :=
  congrArg (pieceIDs I) ((numbering I).right_inv x)

#print axioms face_tag
end Casing
end TriangleTree.Book.Jacket
