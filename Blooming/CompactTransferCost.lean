import CompactTransfer
import CompactTransferSum
import CompactTransferWire
import RelayTransferCost

namespace FreeNet.CompactTransfer
open Complexity Source Source.Marked

theorem left_count (X : Type) [Fintype X] :
    Fintype.card (L X) = Fintype.card X + 5 :=
  RelayTransfer.left_count X

theorem right_count (X : Type) [Fintype X] :
    Fintype.card (R X) = Fintype.card X + 3 :=
  RelayTransfer.right_count X

variable {n : ℕ} (I : SingleCut.Instance n)

theorem pin_count :
    Fintype.card (Pin (E I) (V I)) =
      8 * CompactRelay.occurrences (net I) +
        Fintype.card (Edges I) + Fintype.card (Gates I) + 8 := by
  change Fintype.card (L (E I) ⊕ R (V I)) = _
  rw [Fintype.card_sum,left_count,right_count]
  unfold E V
  rw [CompactRelay.bit_cost,CompactRelay.gate_cost]
  omega

theorem pin_linear :
    Fintype.card (Pin (E I) (V I)) ≤
      Fintype.card (Edges I) + 25*Fintype.card (Gates I) + 8 := by
  rw [pin_count]
  have := CompactRelay.occurrences_le (net I)
  omega

theorem table_size :
    Fintype.card (Edges I) + Fintype.card (Gates I) ≤ 16*(Wire.wiring I).length :=
  RelayTransfer.table_size I

def pinLimit (m : ℕ) := m

theorem pinLimit_poly : PolynomialBound pinLimit := PolynomialBound.identity

theorem pinLimit_mono : Monotone pinLimit := fun _ _ h => h

theorem pin_bound :
    Fintype.card (Pin (E I) (V I)) ≤ pinLimit (Wire.wiring I).length :=
  (pin_linear I).trans (table_capacity I)

theorem pin_strict : Fintype.card (Pin (E I) (V I)) < (Wire.wiring I).length := by
  have h := pin_linear I
  rw [edges_card,gates_card] at h
  have := wiring_floor I
  omega

#print axioms pin_count
#print axioms pin_linear
#print axioms pinLimit_poly
#print axioms pin_bound
#print axioms pin_strict
end FreeNet.CompactTransfer
