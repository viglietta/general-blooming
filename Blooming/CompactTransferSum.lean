import CompactRelayCore
import SparseIncidenceBounds

namespace FreeNet.CompactRelay
noncomputable section
variable {E V : Type} [Fintype E] [Fintype V] (G : Network E V)

def occurrences := ∑ i, Fintype.card (Uses G i)

theorem by_gate : occurrences G = ∑ j, (G.gate j).support.ncard := by
  unfold occurrences Uses
  simp only [Fintype.card_subtype,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Nat.card_coe_set_eq]
  change _ = Nat.card {i // ((G.gate j).band i).isSome = true}
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]

theorem occurrences_le : occurrences G ≤ 3 * Fintype.card V := by
  rw [by_gate]
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => (G.gate j).support_size.2)
  simpa [Nat.mul_comm] using h

theorem link_cost : Fintype.card (Link G) = 2 * occurrences G := by
  simp [Link,Fintype.card_sigma,occurrences,Finset.mul_sum]

theorem bit_cost :
    Fintype.card (Edge G) = Fintype.card E + 4 * occurrences G := by
  have h : Fintype.card (Σ i, Slot G i) = 2 * occurrences G + Fintype.card E := by
    simp [Slot,Fintype.card_sigma,occurrences,Finset.sum_add_distrib,Finset.mul_sum]
  change Fintype.card ((Σ i, Slot G i) ⊕ Link G) = _
  rw [Fintype.card_sum,h,link_cost]
  omega

theorem gate_cost :
    Fintype.card (Row G) = Fintype.card V + 4 * occurrences G := by
  change Fintype.card (V ⊕ (Link G × Bool)) = _
  rw [Fintype.card_sum,Fintype.card_prod,link_cost,Fintype.card_bool]
  omega

#print axioms occurrences_le
#print axioms bit_cost
#print axioms gate_cost
end
end FreeNet.CompactRelay
