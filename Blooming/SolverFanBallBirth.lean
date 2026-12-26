import SolverTreeFrame

namespace TriangleTree.Growth
open Set
open scoped Classical
noncomputable section
variable {ι α : Type}

namespace Ledger
variable (L : Ledger ι α) (q : Function.Injective L.value)
include q

theorem occurs (u : L.Slot) (i : ι) (h : L.value u ∈ L.corners i) :
    L.value u ∈ L.corners (L.source u) := by
  by_cases a : i = L.root
  · subst i
    have t : u = .inl ⟨_,h⟩ := q rfl
    rw [show L.source u = L.root from congrArg L.source t]
    exact h
  by_cases e : L.value u = L.tip i
  · have t : u = .inr ⟨i,a⟩ := q e
    rw [show L.source u = i from congrArg L.source t]
    exact h
  exact occurs u (L.parent i) (L.old i a _ h e)
termination_by L.rank i
decreasing_by exact L.drops i a

theorem different (full : ∀ x, ∃ i, x ∈ L.corners i) : Function.Injective L.corners := by
  intro i j e
  by_contra a
  change i ≠ j at a
  have k (i j : ι) (e : L.corners i = L.corners j) (a : i ≠ j) (n : i ≠ L.root)
      (d : L.rank j ≤ L.rank i) : False := by
    obtain ⟨t,c⟩ := full (L.tip i)
    have b : L.tip i ∈ L.corners i := L.occurs q (.inr ⟨i,n⟩) t c
    exact L.unique q i n j a.symm d (e ▸ b)
  by_cases u : i = L.root
  · exact k j i e.symm a.symm (fun l => a (u.trans l.symm)) (by rw [u,L.small]; omega)
  by_cases v : j = L.root
  · exact k i j e a u (by rw [v,L.small]; omega)
  exact (le_total (L.rank j) (L.rank i)).elim (k i j e a u) (k j i e.symm a.symm v)
end Ledger

theorem Frame.distinct [Fintype ι] [Fintype α] {T : Rooted ι} {s : ι → Set α}
    (h : Frame T s) (d : Fintype.card ι + 2 ≤ Fintype.card α) : Function.Injective s :=
  h.ledger.different ((h.ledger.exact_count (h.three T.root).size h.uses).2 d) h.uses

theorem triangle.full [Fintype α] {s t : Set α} (a : triangle s)
    (b : triangle t) (l : s ⊆ t) : s = t := by
  apply Subset.antisymm l
  by_contra z
  have lt := Fintype.card_lt_of_injective_not_surjective (Set.inclusion l)
    (inclusion_injective l) (by
      intro a
      apply z
      intro i r
      obtain ⟨j,e⟩ := a ⟨i,r⟩
      exact (show j.val = i from congrArg Subtype.val e) ▸ j.property)
  exact lt.not_ge ((b.size.trans a.size.symm).le)

#print axioms Frame.distinct
end
end TriangleTree.Growth
