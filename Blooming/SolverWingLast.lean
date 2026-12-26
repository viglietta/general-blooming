import SolverWingTier

namespace TriangleTree.Comparisons
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
noncomputable section
variable {k : ℕ} {I : SingleCut.Instance k}

variable {G : Design I}
set_option synthInstance.maxSize 512
theorem last_row {i : A I} {j : B I} (live : occupied I G i j)
    (last : ∀ y, occupied I G i y → orderR I y ≤ orderR I j) :
    guard I G i j ∨ broad i j := by
  by_cases h : guard I G i j
  · exact .inl h
  right
  by_contra b
  obtain ⟨⟨e,rfl⟩,side⟩ := broad_cases _ _ (live.resolve_right h) b
  let y : B I := .b (.inr (index (.inl e),false))
  have earlier : ¬lateR j := by
    rcases side with ⟨d,rfl⟩|rfl <;> simp [lateR]
  have lt : orderR I j < orderR I y :=
    first (p:=fun v : B I => ¬lateR v) earlier (by simp [y,lateR])
  exact lt.not_ge (last y (.inl (by simp [vacant,y,rect])))

theorem last_col {i : A I} {j : B I} (live : occupied I G i j)
    (last : ∀ x, occupied I G x j → orderL I x ≤ orderL I i) :
    guard I G i j ∨ broad i j := by
  by_cases h : guard I G i j
  · exact .inl h
  right
  by_contra b
  obtain ⟨⟨e,rfl⟩,side⟩ := broad_cases _ _ (live.resolve_right h) b
  obtain ⟨x,late,hit⟩ : ∃ x : A I, ¬earlyL x ∧ ¬vacant I x j := by
    rcases side with ⟨d,rfl⟩|rfl
    · exact ⟨.x (.inr (index (.inr d),false)),by simp [earlyL],by simp [vacant,rect]⟩
    · exact ⟨.s,by simp [earlyL],by simp [vacant,rect]⟩
  exact (first (p:=earlyL (I:=I)) (x:=.x (.inl e)) (by simp [earlyL]) late).not_ge
    (last x (.inl hit))

#print axioms last_row
#print axioms last_col
end
end TriangleTree.Comparisons
