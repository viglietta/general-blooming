import SolverSampleChain

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

namespace Chart

variable {m : ℕ} (C : Chart m) {i j : Fin (m+1)}

def test (p : V) (x : SaddleShell.Point) : ℝ :=
  area C.side C.apex p (SaddleKin.point x)

theorem expand (p : V) (j : Fin (m+1)) (w : Weights) :
    C.test p ((C.chain.face j).atPoint w) =
      w.b * area C.side C.apex p (C.before j) +
        (1-w.a-w.b) * area C.side C.apex p (C.sample j) := by
  change area C.side C.apex p (SaddleKin.point
    (w.a • coords C.apex + w.b • coords (C.before j) + (1-w.a-w.b) • coords (C.sample j))) = _
  cases C.side <;> simp [area,Side.base,Side.Y,SaddleKin.point,coords] <;> ring

theorem diagonal (p : V) : area C.side C.apex p p = 0 := by
  unfold area
  ring

theorem behind (i : Fin (m+1)) : area C.side C.apex (C.sample i) (C.before i) < 0 := by
  rw [show area C.side C.apex (C.sample i) (C.before i) =
    -area C.side C.apex (C.before i) (C.sample i) by unfold area; ring,neg_lt_zero]
  induction i using Fin.cases with
  | zero => rw [C.before_zero]; exact C.root 0
  | succ j => rw [C.before_succ]; exact C.turn _ _ j.castSucc_lt_succ

theorem following (lt : i < j) :
    (j.val = i.val + 1 ∧ C.before j = C.sample i) ∨
      0 < area C.side C.apex (C.sample i) (C.before j) := by
  induction j using Fin.cases with
  | zero => exact (Nat.not_lt_zero i.val lt).elim
  | succ k =>
    rw [C.before_succ]
    rcases (show i ≤ k.castSucc from Nat.le_of_lt_succ lt).eq_or_lt with e|l
    · left
      subst i
      exact ⟨rfl,rfl⟩
    exact Or.inr (C.turn _ _ l)

theorem sign_test (lt : i < j) :
    0 ≤ area C.side C.apex (C.sample i) (C.before j) := by
  rcases C.following lt with ⟨_,e⟩|h
  · rw [e,C.diagonal]
  exact h.le

#print axioms expand
#print axioms sign_test
end Chart

end TriangleTree.FanSample
