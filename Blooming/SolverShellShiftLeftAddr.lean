import SolverShellShiftAddrCost
import SolverShellShiftSlots

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Schedule
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (ord : ∀ x, BlockOrder (I x))

theorem leftLimit (x : Ω) :
    Fintype.card (Row (I x)) ≤ Fintype.card Unit + 4*groups (I x) := by
  rw [(counts (I x)).1,Fintype.card_unit]; unfold groups budget; omega

theorem leftSlot (b : Count s (fun x => Fintype.card (Bits (I x))))
    (l : ∀ x, Row (I x)) (t : Count s (fun x => SerialTag.tag (l x)))
    (r : Count s (fun x => (SerialTag.rank (l x)).val)) :
    Slot s (assigned ord) (fun x => .inl (l x)) := by
  have u := leftSeedCost ord b
  have p := SeedData.phaseCost (q:=fun x => groups (I x)) (H:=Unit)
    (A:=fun x => Row (I x)) (e:=leftKeys ord) (z:=l) (leftLimit (I:=I)) u t r false
  have q := SeedData.posCost (q:=fun x => groups (I x)) (H:=Unit)
    (A:=fun x => Row (I x)) (e:=leftKeys ord) (z:=l) (leftLimit (I:=I)) u t r (fun _ => false)
  constructor
  · simpa only [leftKeys,assigned,Schedule.fixed,Schedule.assignment,
      DividerTree.Assignment.mount,Sum.elim_inl] using p
  · simpa only [leftKeys,assigned,Schedule.fixed,Schedule.assignment,
      DividerTree.Assignment.position,Sum.elim_inl] using q

#print axioms leftSlot
end FreeNet.Distributed.Twelve.ShellScale.Code
