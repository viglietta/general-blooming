import AcyclicStress

namespace TriangleTree.Comparisons
open Finset
open scoped Classical
noncomputable section

theorem avoid {A X : Type} [Fintype A] (init : A ≃ X) (room : 25 < Fintype.card A)
    (bad : A → Finset X) (slots : X → Finset A)
    (cover : ∀ i x, x ∈ bad i → i ∈ slots x)
    (rows : ∀ i, (bad i).card ≤ 15) (cols : ∀ x, (slots x).card ≤ 10) :
    ∃ f : A ≃ X, ∀ i, f i ∉ bad i := by
  have partial_ok (s : Finset A) : ∃ f : A ≃ X, ∀ i ∈ s, f i ∉ bad i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨init,by simp⟩
    | @insert a s _ ih =>
      obtain ⟨f,h⟩ := ih
      let T := (bad a).image f.symm
      have t : T.card ≤ 15 := card_image_le.trans (rows a)
      have lt : (T ∪ slots (f a)).card < (univ : Finset A).card := by
        rw [card_univ]
        exact lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add t (cols (f a)))) room
      obtain ⟨b,_,no⟩ := exists_mem_notMem_of_card_lt_card lt
      have first : f b ∉ bad a := fun e =>
        no (mem_union_left _ (mem_image.mpr ⟨_,e,f.symm_apply_apply b⟩))
      have second : f a ∉ bad b := fun e => no (mem_union_right _ (cover _ _ e))
      refine ⟨(Equiv.swap a b).trans f,?_⟩
      intro i hi
      by_cases ia : i = a
      · subst i
        simpa using first
      by_cases ib : i = b
      · subst i
        simpa using second
      rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ia ib]
      exact h i ((mem_insert.mp hi).resolve_left ia)
  obtain ⟨f,h⟩ := partial_ok univ
  exact ⟨f,fun i => h i (mem_univ _)⟩

theorem bound_union {A X : Type} [DecidableEq X] (s : Finset A) (f : A → Finset X) {m n : ℕ}
    (size : s.card ≤ m) (cost : ∀ i, (f i).card ≤ n) :
    (s.biUnion f).card ≤ m * n := by
  refine card_biUnion_le.trans ((sum_le_sum (fun i (_ : i ∈ s) => cost i)).trans ?_)
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ size

#print axioms avoid
end
end TriangleTree.Comparisons
