import SolverTreeLedger

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

namespace Ledger
variable {ι α : Type} [Fintype ι] [Fintype α] (L : Ledger ι α)

theorem count (q : Fintype.card {x // x ∈ L.corners L.root} = 3) :
    Fintype.card L.Slot = Fintype.card ι + 2 := by
  rw [Fintype.card_sum,Fintype.card_subtype_compl (fun i => i = L.root),q]
  simp
  have p := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨L.root⟩)
  omega

theorem exact_count (q : Fintype.card {x // x ∈ L.corners L.root} = 3)
    (full : ∀ x, ∃ i, x ∈ L.corners i) :
    Fintype.card α ≤ Fintype.card ι + 2 ∧
    (Fintype.card ι + 2 ≤ Fintype.card α → Function.Injective L.value) := by
  have s : Function.Surjective L.value := by
    intro x
    obtain ⟨i,a⟩ := full x
    obtain ⟨u,v,_⟩ := L.birth i x a
    exact ⟨u,v⟩
  have t := Fintype.card_le_of_surjective _ s
  rw [← L.count q]
  exact ⟨t,fun p => ((Fintype.bijective_iff_surjective_and_card L.value).mpr
    ⟨s,le_antisymm p t⟩).1⟩

def automatic (q : Fintype.card {x // x ∈ L.corners L.root} = 3)
    (full : ∀ x, ∃ i, x ∈ L.corners i)
    (large : Fintype.card ι + 2 ≤ Fintype.card α) : Patch ι α :=
  L.assemble ((L.exact_count q full).2 large)

#print axioms exact_count
#print axioms automatic
end Ledger
end
end TriangleTree.Growth
