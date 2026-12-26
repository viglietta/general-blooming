import SolverShellShiftEnds
import DividerBoard

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Schedule
open GuardSlots GuardPadding
open scoped Classical
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

variable {n : ℕ} (I : SingleCut.Instance n)

theorem roomL : 2*(groups I - Fintype.card (Bits I)) ≤ extraE I := by
  rw [card_bits]
  unfold extraE groups budget size
  omega

theorem roomR : 2*(groups I + 1 - Fintype.card (Rows I)) ≤ extraV I := by
  rw [card_rows]
  unfold extraV groups budget size
  omega

def fromLeft : Fin (groups I) × Bool ↪ Row I :=
  (SerialTag.selector (A:=Bits I) (roomL I)).trans ⟨rowLabel,rows_inj⟩

def fromRight : Fin (groups I + 1) × Bool ↪ Col I :=
  (SerialTag.selector (A:=Rows I) (roomR I)).trans ⟨colLabel,cols_inj⟩

theorem left_ok (i) : left (padded I) (selector I) (marked I) (fromLeft I i) :=
  rows_cheap (ForkTransfer.G I) (ForkTransfer.j₀ I) (Distributed.key I)
    (q:=extraV I) (SerialTag.pick (A:=Bits I) (roomL I) i)

theorem right_ok (j) : right (padded I) (selector I) (marked I) (fromRight I j) :=
  cols_cheap (ForkTransfer.G I) (ForkTransfer.j₀ I) (Distributed.key I)
    (p:=extraE I) (SerialTag.pick (A:=Rows I) (roomR I) j)

variable (order : Ordered (Bits I) (Rows I))
include order in
theorem cross_blank (i j) :
    entry I (fromLeft I i) (fromRight I j) = none :=
  vacant (ForkTransfer.G I) (ForkTransfer.j₀ I) (Distributed.key I) order
    (SerialTag.pick (A:=Bits I) (roomL I) i)
    (SerialTag.pick (A:=Rows I) (roomR I) j)

def plan (order : Ordered (Bits I) (Rows I)) : Twelve.Plan I where
  positive := by unfold groups; omega
  left := fromLeft I
  right := fromRight I
  lcap := by rw [(counts I).1]; unfold groups budget; omega
  rcap := by rw [(counts I).2]; unfold groups budget; omega
  leftCost := fun i => cheap.four (left_ok I i)
  rightCost := fun j => cheap.four (right_ok I j)
  incoming := fun _ _ => cross_blank I order _ _
  outgoing := fun _ _ => cross_blank I order _ _

include order

theorem compatible : Ends (plan I order) :=
  ⟨left_ok I,right_ok I⟩

theorem supports : ∃ Z : Scheme I, Z.P = plan I order := by
  obtain ⟨D⟩ := DividerTree.assign (plan I order)
    (by rw [(counts I).1]; unfold groups budget; omega)
    (by rw [(counts I).2]; unfold groups budget; omega)
  exact ⟨⟨plan I order,D,
    fits_left _ (compatible I order)
      (occurrence (ForkTransfer.G I) _ _ (ForkTransfer.occurrence I)),
    fits_right _ (compatible I order)
      (unary (ForkTransfer.G I) _ _ (ForkTransfer.unary I))⟩,rfl⟩

#print axioms plan
#print axioms supports
end FreeNet.Distributed.Twelve.ShellScale.Schedule
