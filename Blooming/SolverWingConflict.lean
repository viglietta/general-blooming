import SolverWingLookup
import SolverWingLabel

namespace TriangleTree.Comparisons.Local
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000

open TriangleTree.Comparisons.Pattern
variable {n : ℕ} {L R : Type}
    (le : 18 ≤ n+1) (f : Small n ≃ L) (g : Large n ≃ R)
    (taken : L → R → Prop)

def conflict (i j : Small n) : Prop :=
  ∃ e, src le e = i ∧ taken (f j) (g (dst e))

theorem sparse
    (across : L → Finset R) (along : R → Finset L)
    (left : ∀ i j, taken i j → j ∈ across i)
    (right : ∀ i j, taken i j → i ∈ along j)
    (cost : ∀ i, (across i).card ≤ 5) (price : ∀ j, (along j).card ≤ 5) :
    Sparse (conflict le f g taken) := by
  constructor
  · intro i
    refine le_trans ?_ (bound_union (cols i) (along ∘ g) (size_cols i)
      (fun j => price (g j)))
    apply card_le_card_of_injOn f
    · intro j hj
      obtain ⟨e,u,h⟩ := (mem_filter.mp hj).2
      exact mem_biUnion.mpr ⟨dst e,u ▸ (adjacency le e).1,right _ _ h⟩
    · exact f.injective.injOn
  · intro j
    refine le_trans ?_ (bound_union (across (f j)) (rows le ∘ g.symm) (cost (f j))
      (fun x => size_rows le (g.symm x)))
    apply card_le_card
    intro i hi
    obtain ⟨e,rfl,h⟩ := (mem_filter.mp hi).2
    refine mem_biUnion.mpr ⟨g (dst e),left _ _ h,?_⟩
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    exact (adjacency le e).2

#print axioms sparse
end
end TriangleTree.Comparisons.Local
