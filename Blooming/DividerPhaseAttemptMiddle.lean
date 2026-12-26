import DividerTrial

noncomputable section
namespace FreeNet.Distributed.DividerTree.Slabs.Actual
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces Twelve
open scoped Classical
variable {q : ℕ} {B : Type} {μ t : ℝ} {m : B → Support q}
  {T : Tree (Panel q B) μ t} (X : Actual m T) (h0 : T.Safe 0) (h1 : T.Safe 1)

theorem forced_middle (G : T.Physical) (no : ¬ (X.trial h0 h1).clear) :
    ∃ s : Time, s.val ∈ Set.Ioo (1:ℝ) 2 ∧ ∃ d e, d ≠ e ∧
      ∃ P ∈ relativeInterior (X.polygon d), ∃ Q ∈ relativeInterior (X.polygon e),
        X.move d P s.val = X.move e Q s.val := by
  unfold Drawing.Attempt.clear at no
  push Not at no
  obtain ⟨s,d,e,ne,P,hp,Q,hq,eq⟩ := no
  change X.move d P s.val = X.move e Q s.val at eq
  refine ⟨s,?_,d,e,ne,P,hp,Q,hq,eq⟩
  by_contra out
  apply ne
  apply X.only G h0 hp
  have he : P = Q := by
    rcases s.property.1.eq_or_lt with h|h
    · rw [← h,X.at_start (member hp),X.at_start (member hq)] at eq
      exact eq
    exact ((X.outside_middle h0 h1 (member hp) (member hq) ⟨h,s.property.2⟩ out).mp eq).1
  exact he.symm ▸ member hq

#print axioms forced_middle
end FreeNet.Distributed.DividerTree.Slabs.Actual
