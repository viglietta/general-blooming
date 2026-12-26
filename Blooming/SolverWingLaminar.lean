import SolverWingProbe

namespace TriangleTree.Balance
open Finset
noncomputable section

structure Splits (X J : Type) [DecidableEq X] (A : Stations X) where
  span : J → Finset X
  lo : J → Finset X
  hi : J → Finset X
  split : ∀ j, span j = lo j ∪ hi j
  low : ∀ j, (lo j).Nonempty
  high : ∀ j, (hi j).Nonempty
  order : ∀ j, ∀ i ∈ lo j, ∀ k ∈ hi j, A.atX i + 1 ≤ A.atX k
  unique : Function.Injective span
  nested : ∀ j k, span j ⊆ span k ∨ span k ⊆ lo j ∨ span k ⊆ hi j ∨ Disjoint (span j) (span k)

namespace Splits
variable {X J : Type} [DecidableEq X] {A : Stations X} (F : Splits X J A)

theorem left (j : J) : F.lo j ⊆ F.span j := by rw [F.split]; exact subset_union_left
theorem right (j : J) : F.hi j ⊆ F.span j := by rw [F.split]; exact subset_union_right

theorem occupied (j : J) : (F.span j).Nonempty := (F.low j).mono (F.left j)

theorem disjoint (j : J) : Disjoint (F.lo j) (F.hi j) := by
  apply disjoint_left.mpr
  intro i h g
  exact (lt_add_one _).not_ge (F.order j i h i g)

theorem above_linear {i j k : J} (u : F.span i ⊆ F.span j) (v : F.span i ⊆ F.span k) :
    F.span j ⊆ F.span k ∨ F.span k ⊆ F.span j := by
  rcases F.nested j k with h|h|h|h
  · exact .inl h
  · exact .inr (h.trans (F.left j))
  · exact .inr (h.trans (F.right j))
  · obtain ⟨x,hx⟩ := F.occupied i
    exact (disjoint_left.mp h (u hx) (v hx)).elim

variable [Fintype J] [DecidableEq J]

def above (i : J) := univ.filter (fun j => F.span i ⊆ F.span j)

omit [DecidableEq J] in
theorem mem {i j : J} : j ∈ F.above i ↔ F.span i ⊆ F.span j := by
  simp [above]

theorem step (i : J) :
    F.above i = {i} ∨ ∃ j, i ∉ F.above j ∧ F.above i = insert i (F.above j) := by
  by_cases more : ((F.above i).erase i).Nonempty
  · obtain ⟨j,hj,small⟩ := exists_min_image _ (fun j => (F.span j).card) more
    obtain ⟨ne,par⟩ := mem_erase.mp hj
    have ij := F.mem.mp par
    right
    refine ⟨j,fun h => ne (F.unique (Subset.antisymm (F.mem.mp h) ij)),?_⟩
    ext k
    rw [mem_insert,F.mem,F.mem]
    constructor
    · intro ik
      by_cases e : k = i
      · exact .inl e
      right
      rcases F.above_linear ij ik with h|h
      · exact h
      have le := small k (mem_erase.mpr ⟨e,F.mem.mpr ik⟩)
      rw [eq_of_subset_of_card_le h le]
    · rintro (rfl|h)
      · exact Subset.rfl
      · exact ij.trans h
  · left
    ext k
    rw [mem_singleton]
    refine ⟨fun h => by_contra fun e => more ⟨k,mem_erase.mpr ⟨e,h⟩⟩,?_⟩
    rintro rfl
    exact F.mem.mpr Subset.rfl

#print axioms step
end Splits
end
end TriangleTree.Balance
