import GateTriDegree

noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate.Tri
open TriangleTree TriangleTree.SmallTest
open TriangleTree.Book TriangleTree.Book.Jacket TriangleTree.Book.Jacket.Repaired
open TriangleTree.Growth TriangleTree.Growth.Cover TriangleTree.Growth.Valence
open Set Relation Output Casing
open SaddleShell FiniteDrawing
open scoped Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] {s : ι → Set α} {b : κ → Set α}
    {T : Rooted ι}

omit [Fintype α] in
theorem mem_group {i : ι} {x y : α} : i ∈ group s x y ↔ hits s x y i := by simp [group]

omit [Fintype α] in
theorem count_two {x y : α} (h : Two (hits s x y)) : (group s x y).card ≤ 2 := by
  by_cases t : 1 < (group s x y).card
  · obtain ⟨i,hi,j,hj,d⟩ := Finset.one_lt_card.mp t
    have u : group s x y ⊆ {i,j} := by
      intro k w
      have z := (h _ _ _ (mem_group.mp hi) (mem_group.mp hj) (mem_group.mp w)).resolve_left d
      simpa using z
    exact (Finset.card_le_card u).trans Finset.card_le_two
  omega

omit [Fintype α] in
theorem bisum (x y : α) :
    (group (Sum.elim s b) x y).card = (group s x y).card + (group b x y).card := by
  simp only [group,Finset.card_filter,Fintype.sum_sum_type,hits,Sum.elim_inl,Sum.elim_inr]
  congr 1

theorem tally_group (x : α) (n : ℕ) (h : ∀ i, (s i).toFinset.card = n+1) :
    (∑ y, if y = x then 0 else (group s x y).card) = (block s x).card * n := by
  have e (y : α) : (if y = x then 0 else (group s x y).card) =
      ∑ i, if y ≠ x ∧ hits s x y i then 1 else 0 := by
    by_cases d : y = x <;> simp [d,group]
  simp only [e]
  rw [Finset.sum_comm,block,Finset.card_filter,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases d : x ∈ s i
  · have f : (Finset.univ.filter fun y => y ≠ x ∧ hits s x y i) = (s i).toFinset.erase x := by
      ext y
      simp [hits,d]
    rw [←Finset.card_filter,f,Finset.card_erase_of_mem (Set.mem_toFinset.mpr d),h]
    simp [d]
  simp [d,hits]

theorem tally_block (n : ℕ) (h : ∀ i, (s i).toFinset.card = n) :
    (∑ x, (block s x).card) = Fintype.card ι * n := by
  simp only [block,Finset.card_filter]
  rw [Finset.sum_comm]
  have e (i : ι) : (∑ x, if x ∈ s i then 1 else 0) = n := by
    rw [←Finset.card_filter,←h i]
    congr 1
    ext x
    simp
  simp [e]

#print axioms tally_group
end ContinuousBlooming.Drawings.Integer.Gate.Tri
end
