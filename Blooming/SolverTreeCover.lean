import SolverTreeJoin
import SolverTreeMount
import SolverTreePivot
import SolverTreePatch
import SolverBookOutputNames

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

namespace Cover
variable {k : ℕ} (I : SingleCut.Instance k)

abbrev LTile := Tile .left (Fintype.card (A I))
abbrev RTile := Tile .right (Fintype.card (B I))
abbrev Left := LTile I ⊕ RowFan I
abbrev Right := RTile I ⊕ ColFan I
abbrev Board := Left I ⊕ Right I

def left : Rooted (Left I) :=
  (Page.ordered .left (n:=Fintype.card (A I)) (Fintype.card_pos_iff.mpr ⟨.v⟩)).mount
    (fun i : A I => Rooted.line (rowTurns i)) (fun i => Tile.bar (orderL I i))

theorem right_size : 0 < Fintype.card (B I) := by
  obtain ⟨a,b⟩ := counts I
  unfold B
  omega

def right : Rooted (Right I) :=
  (Page.ordered .right (right_size I)).mount
    (fun i : B I => Rooted.line (colTurns i)) (fun i => Tile.bar (orderR I i))

def front : Rooted (Board I) := (left I).join (right I) (left I).root

def parts : Board I ≃ Piece I where
  toFun
    | .inl (.inl i) => .inr (.inl i)
    | .inr (.inl j) => .inr (.inr j)
    | .inl (.inr i) => .inl (.inl i)
    | .inr (.inr j) => .inl (.inr j)
  invFun
    | .inr (.inl i) => .inl (.inl i)
    | .inr (.inr j) => .inr (.inl j)
    | .inl (.inl i) => .inl (.inr i)
    | .inl (.inr j) => .inr (.inr j)
  left_inv := by rintro ((_|_)|(_|_)) <;> rfl
  right_inv := by rintro ((_|_)|(_|_)) <;> rfl

def labels : Board I ≃ Tag I := (parts I).trans (numbering I).symm

def drawing : Rooted (Tag I) := (front I).rename (labels I)

theorem front_link :
    (front I).step (.inr (right I).root) (front I).root :=
  ((left I).join_link (right I) (left I).root _ _).mpr ⟨rfl,rfl⟩

theorem left_name : labels I (front I).root = .inl (.inr (.inl false)) := by
  change leftTag I (encode (spine .left _)) = _
  simp [spine,encode,leftTag]

theorem right_name : labels I (.inr (right I).root) = .inl (.inr (.inl true)) := by
  change rightTag I (encode (spine .right _)) = _
  simp [spine,encode,rightTag]

theorem joined :
    (drawing I).step (.inl (.inr (.inl true))) (.inl (.inr (.inl false))) := by
  rw [← left_name,← right_name]
  exact ((front I).renamed (labels I) _ _).mpr (front_link I)

#print axioms joined
end Cover
end
end TriangleTree.Growth
