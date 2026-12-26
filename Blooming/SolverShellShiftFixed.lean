import SolverShellShiftMiddle
import SolverShellShiftPlan

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Schedule
open DividerTree GuardPadding
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

variable {n : ℕ} (I : SingleCut.Instance n)

theorem freeHub : (L.s : Row I) ∉ Set.range (fromLeft I) := by
  rintro ⟨z,h⟩
  change rowLabel (V:=ForkTransfer.V I) (q:=extraV I)
    (SerialTag.pick (A:=Bits I) (roomL I) z) = .s at h
  revert h
  cases SerialTag.pick (A:=Bits I) (roomL I) z with
  | inl p =>
    obtain ⟨i,c⟩ := p
    simp [rowLabel,GuardSlots.stageL]
  | inr i =>
    simp [rowLabel,extraL]

def assignment (order : Ordered (Bits I) (Rows I)) : Assignment (plan I order) 2 where
  leftHub := .s
  fresh := freeHub I
  leftMid := SerialTag.middle (leftSeed (plan I order) .s (freeHub I)) (by
    rw [(counts I).1,Fintype.card_unit]; unfold groups budget; omega)
  rightMid := SerialTag.middle (rightSeed (plan I order)) (by
    rw [(counts I).2,Fintype.card_bool]; unfold groups budget; omega)

def fixed (order : Ordered (Bits I) (Rows I)) : Scheme I where
  P := plan I order
  D := assignment I order
  cheapL := fits_left _ (compatible I order)
    (occurrence (ForkTransfer.G I) _ _ (ForkTransfer.occurrence I))
  cheapR := fits_right _ (compatible I order)
    (unary (ForkTransfer.G I) _ _ (ForkTransfer.unary I))

#print axioms fixed
end FreeNet.Distributed.Twelve.ShellScale.Schedule
