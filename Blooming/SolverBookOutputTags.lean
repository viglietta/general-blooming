import SolverBookOutputNames

noncomputable section
namespace TriangleTree.Book.Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Attach
open Clear (Key ambient first finish rowTrim colTrim)
open Clear.Order.Layout (Tile face spine decode)
open FanSample.Deck (Pt vertices)
open FanSample.Clip (Interval)
open Crossing (transport)
open scoped Classical
set_option maxHeartbeats 170000
set_option synthInstance.maxSize 512
variable {k : ℕ} {I : SingleCut.Instance k} {r δ θ : ℝ} {z : |δ| ≤ 3}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}

open Clear.Order.Layout (Tags encode decode_encode)

namespace CutBook
variable (F : CutBook I) (S : Space r (Fintype.card (A I)))
    (T : Space r (Fintype.card (B I))) (z : |δ| ≤ 3)

theorem rowTag (i : RowFan I) :
    F.material S T z (tag I (.inl (.inl i))) = (rowTrim S T z i.1 (F.rows i.1)).chain.face i.2 ∧
    slot I (tag I (.inl (.inl i))) = .inl (some i.1) := ⟨rfl,rfl⟩

theorem colTag (i : ColFan I) :
    F.material S T z (tag I (.inl (.inr i))) = (colTrim S T z i.1 (F.cols i.1)).chain.face i.2 ∧
    slot I (tag I (.inl (.inr i))) = .inr (some i.1) := ⟨rfl,rfl⟩

theorem leftName (i : Tile .left (Fintype.card (A I))) :
    F.material S T z (tag I (.inr (.inl i))) = face F.left i ∧
    slot I (tag I (.inr (.inl i))) = .inl none := by
  have e (x : Tags (Fintype.card (A I))) :
      F.material S T z (leftTag I x) = face F.left (decode .left x) ∧
      slot I (leftTag I x) = .inl none := by
    rcases x with (_|j)|i <;> exact ⟨rfl,rfl⟩
  have y := e (encode i)
  rw [decode_encode] at y
  exact y

theorem rightName (i : Tile .right (Fintype.card (B I))) :
    F.material S T z (tag I (.inr (.inr i))) = face F.right i ∧
    slot I (tag I (.inr (.inr i))) = .inr none := by
  have e (x : Tags (Fintype.card (B I))) :
      F.material S T z (rightTag I x) = face F.right (decode .right x) ∧
      slot I (rightTag I x) = .inr none := by
    rcases x with (_|j)|i <;> exact ⟨rfl,rfl⟩
  have y := e (encode i)
  rw [decode_encode] at y
  exact y

#print axioms leftName
#print axioms rightName
end CutBook
end TriangleTree.Book.Output
