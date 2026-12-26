import SolverShellShiftPanelRange
import SolverShellShiftTrack
import DividerSpineDock

noncomputable section
namespace FreeNet.Distributed.Twelve.Scheme
open DividerSpine SaddlePolygon.Boundary
open DividerTree (Support)
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ} (Z : Scheme I) (S : Scale I r D)
    {p : Support (groups I)} {j : ℕ}

theorem rail_left (P : Outline (Z.support S p)) (hj : j ≤ S.leftChain.n)
    (u : ∀ i : Fin (groups I), i.val < DividerSpine.index false p ↔ (Z.rowCuts S).mark i < j)
    (v : DividerSpine.index true p = 0) :
    Trail.step P false (S.leftChain.nearEnd false j) (S.leftChain.farEnd false j) := by
  obtain ⟨l,hl⟩ := Z.row_number S hj
  have k : Z.rowNum l - 1 = j := by omega
  have e : p = Z.D.mount (.inl l) := by
    apply index_ext
    · apply compare_index
      intro i
      rw [u,Z.row_after,k]
      rfl
    rw [v]
    rcases Z.D.left_chain l with h|⟨a,h⟩ <;> rw [h] <;> rfl
  subst p
  have t := Z.row_consecutive S l P
  dsimp only at t
  rw [k] at t
  exact t

theorem rail_right (P : Outline (Z.support S p)) (hj : j ≤ S.rightChain.n)
    (u : ∀ i : Fin (groups I), i.val < DividerSpine.index true p ↔ (Z.colCuts S).mark i < j)
    (v : DividerSpine.index false p = 0) :
    Trail.step P true (S.rightChain.nearEnd true j) (S.rightChain.farEnd true j) := by
  obtain ⟨k,hk⟩ := Z.col_number S hj
  have t : Z.colNum k - 1 = j := by omega
  have e : p = Z.D.mount (.inr k) := by
    apply index_ext
    · rw [v]
      rcases Z.D.right_chain k with h|⟨a,h⟩ <;> rw [h] <;> rfl
    apply compare_index
    intro i
    rw [u,Z.col_after,t]
    rfl
  subst p
  have g := Z.col_consecutive S k P
  dsimp only at g
  rw [t] at g
  exact g

#print axioms rail_left
#print axioms rail_right
end FreeNet.Distributed.Twelve.Scheme
