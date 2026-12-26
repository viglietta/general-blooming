import SolverSmallRow

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

variable {n : ℕ} {f : ℕ → ℝ} {t H : ℝ}

theorem separated (a : ∃ j ≤ n, f j ≠ 0) (p : 0 < t) (h : t*(1+H^2) < 1)
    (bound : cost n f ≤ H) : value n f t ≠ 0 := by
  intro z
  have u : t ≤ 1 := by nlinarith [mul_nonneg p.le (sq_nonneg H)]
  obtain ⟨k,kn,ne⟩ := a
  have w : ∃ j, f j ≠ 0 := ⟨k,ne⟩
  let j := Nat.find w
  have b : j ≤ n := (Nat.find_min' w ne).trans kn
  have lo (i : ℕ) (hi : i < j) : f i = 0 := by
    by_contra d
    exact Nat.not_le_of_lt hi (Nat.find_min' w d)
  have top := tail b p u lo z
  have m := cost_nn n f
  have r : 1 ≤ H*t*H := (lead b (Nat.find_spec w)).trans
    (mul_le_mul (top.trans (mul_le_mul_of_nonneg_right bound p.le))
      bound m (mul_nonneg (m.trans bound) p.le))
  nlinarith only [p,h,r]

#print axioms separated
end TriangleTree.SmallTest
