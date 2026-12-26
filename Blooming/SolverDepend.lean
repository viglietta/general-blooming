import SolverDegree

namespace FiniteDrawing.FiniteZero

theorem depend_of_card {X Y I : Type} [Fintype Y] [Fintype I]
    (g : Y → X → ℝ) (v : I → X → ℝ) (bound : Fintype.card Y < Fintype.card I)
    (inc : ∀ i, v i ∈ Submodule.span ℚ (Set.range g)) :
    ∃ c : I → ℚ, (∃ i, c i ≠ 0) ∧ ∀ x, (∑ i, (c i : ℝ) * v i x) = 0 := by
  classical
  have dep : ¬ LinearIndependent ℚ v := by
    intro h
    have sub : Set.range v ≤ Submodule.span ℚ (Set.range g) := by
      rintro _ ⟨i,rfl⟩
      exact inc i
    exact bound.not_ge ((linearIndependent_le_span_aux' v h _ sub).trans
      (Fintype.card_range_le g))
  obtain ⟨c,eq,ne⟩ := Fintype.not_linearIndependent_iff.mp dep
  refine ⟨c,ne,fun x => ?_⟩
  simpa only [Finset.sum_apply,Pi.smul_apply,Rat.smul_def,Pi.zero_apply] using congrFun eq x

theorem depend {X Y : Type} [Fintype Y] (N : ℕ) (g : Y → X → ℝ)
    (bound : Fintype.card Y ≤ (N^2+N+1)*N)
    (v : Fin (N^2+1) → Fin (N+1) → X → ℝ)
    (inc : ∀ a b, v a b ∈ Submodule.span ℚ (Set.range g)) :
    ∃ c : Fin (N^2+1) → Fin (N+1) → ℚ, (∃ a b, c a b ≠ 0) ∧
      ∀ x, (∑ a, ∑ b, (c a b : ℝ) * v a b x) = 0 := by
  have lt : Fintype.card Y < Fintype.card (Fin (N^2+1) × Fin (N+1)) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      show (N^2+1)*(N+1) = (N^2+N+1)*N+1 by ring]
    exact Nat.lt_succ_of_le bound
  obtain ⟨c,⟨⟨a,b⟩,ne⟩,eq⟩ := depend_of_card g (fun i => v i.1 i.2) lt
    (fun i => inc i.1 i.2)
  refine ⟨fun i j => c (i,j),⟨a,b,ne⟩,fun x => ?_⟩
  simpa only [Fintype.sum_prod_type] using eq x

#print axioms depend
end FiniteDrawing.FiniteZero
