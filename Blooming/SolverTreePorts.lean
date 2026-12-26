import SolverTreeCover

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

abbrev BorderL := Fin (Fintype.card (A I)) ⊕ (Unit ⊕ Bool)
abbrev BorderR := Fin (Fintype.card (B I)) ⊕ Bool
abbrev Outer := (Fans I ⊕ (A I ⊕ B I)) ⊕ (BorderL I ⊕ BorderR I)

def blades : Fans I ⊕ (A I ⊕ B I) → Bool × Piece I
  | .inl (.inl i) => (true,.inl (.inl i))
  | .inl (.inr j) => (false,.inl (.inr j))
  | .inr (.inl i) => (true,.inl (.inl ⟨i,Fin.last _⟩))
  | .inr (.inr j) => (false,.inl (.inr ⟨j,Fin.last _⟩))

def portL : BorderL I → Bool × LTile I
  | .inl i => (true, if i.val+1 = Fintype.card (A I) then .lip rfl else .bar i)
  | .inr (.inl _) => (false,.lip rfl)
  | .inr (.inr b) => (!b,extra .left _ true)

def portR : BorderR I → RTile I
  | .inl i => .bar i
  | .inr b => extra .right _ b

def part : Outer I → Bool × Piece I
  | .inl i => blades I i
  | .inr (.inl i) => ((portL I i).1,.inr (.inl (portL I i).2))
  | .inr (.inr j) => (false,.inr (.inr (portR I j)))

def select (k : Outer I) : Bool × Tag I := ((part I k).1,tag I (part I k).2)

theorem extra_count : Fintype.card (Outer I) = Fintype.card (Tag I) + 1 := by
  rw [Fintype.card_congr (numbering I)]
  simp only [Piece,Outer,BorderL,BorderR,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_unit,Fintype.card_bool,
    Book.Clear.Order.Layout.card .left (show 0 < Fintype.card (A I) from
      Fintype.card_pos_iff.mpr ⟨.v⟩),Book.Clear.Order.Layout.card .right (right_size I)]
  omega

#print axioms extra_count
end Cover
end
end TriangleTree.Growth
