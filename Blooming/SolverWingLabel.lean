import SolverWingPattern

namespace TriangleTree.Comparisons.Pattern
open Finset
open scoped Classical
noncomputable section
variable {L R : Type} {n : ℕ} (le : 18 ≤ n+1)

theorem label (size : 25 < n+1) (init : Small n ≃ L) (g : Large n ≃ R)
    (across : L → Finset R) (along : R → Finset L)
    (mem : ∀ i j, j ∈ across i ↔ i ∈ along j)
    (cost : ∀ i, (across i).card ≤ 5) (price : ∀ j, (along j).card ≤ 5) :
    ∃ f : Small n ≃ L, ∀ e : Edge n, g (dst e) ∉ across (f (src le e)) := by
  let links := fun i => (cols i).filter fun j => i ∈ rows le j
  let bad := fun i => (links i).biUnion (along ∘ g)
  let slots := fun i => (across i).biUnion (rows le ∘ g.symm)
  have cover : ∀ i x, x ∈ bad i → i ∈ slots x := by
    intro i x h
    obtain ⟨j,hj,t⟩ := mem_biUnion.mp h
    refine mem_biUnion.mpr ⟨g j,(mem x _).mpr t,?_⟩
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    exact (mem_filter.mp hj).2
  have count : 25 < Fintype.card (Small n) := by simpa [Small] using size
  obtain ⟨f,ok⟩ := avoid init count bad slots cover
    (fun i => bound_union _ _ ((card_filter_le _ _).trans (size_cols i)) (fun j => price (g j)))
    (fun i => bound_union (across i) (rows le ∘ g.symm) (cost i) (fun j => size_rows le (g.symm j)))
  exact ⟨f,fun e h => ok _ (mem_biUnion.mpr ⟨dst e,mem_filter.mpr (adjacency le e),(mem _ _).mp h⟩)⟩

#print axioms label
end
end TriangleTree.Comparisons.Pattern
