import SolverShellShiftAddrCost
import SolverShellShiftSlots

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Schedule
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (ord : ∀ x, BlockOrder (I x))

theorem rightLimit (x : Ω) :
    Fintype.card (Col (I x)) ≤ Fintype.card Bool + 4*groups (I x) := by
  rw [(counts (I x)).2,Fintype.card_bool]; unfold groups budget; omega

theorem rightSlot (b : Count s (fun x => Fintype.card (Bits (I x))))
    (k : ∀ x, Col (I x)) (t : Count s (fun x => SerialTag.tag (k x)))
    (r : Count s (fun x => (SerialTag.rank (k x)).val)) :
    Slot s (assigned ord) (fun x => .inr (k x)) := by
  have u := rightSeedCost ord b
  have p := SeedData.phaseCost (q:=fun x => groups (I x)) (H:=Bool)
    (A:=fun x => Col (I x)) (e:=rightKeys ord) (z:=k) (rightLimit (I:=I)) u t r true
  have q := SeedData.posCost (q:=fun x => groups (I x)) (H:=Bool)
    (A:=fun x => Col (I x)) (e:=rightKeys ord) (z:=k) (rightLimit (I:=I)) u t r id
  constructor
  · simpa only [rightKeys,assigned,Schedule.fixed,Schedule.assignment,
      DividerTree.Assignment.mount,Sum.elim_inr] using p
  · simpa only [rightKeys,assigned,Schedule.fixed,Schedule.assignment,
      DividerTree.Assignment.position,Sum.elim_inr] using q

#print axioms rightSlot
end FreeNet.Distributed.Twelve.ShellScale.Code
