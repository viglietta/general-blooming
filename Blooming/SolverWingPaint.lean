import SolverWingAssembly

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Pattern Comparisons.Wing
open Book.Attach Balance.Zigzag
open SaddleShell (Placement)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} {I : SingleCut.Instance k} {r H : ℝ}
  {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}

theorem paint_bounds (t : BoardSize I r H) : |paint I r| ≤ 3 ∧ r^2 ≤ paint I r := by
  refine ⟨t.modest,?_⟩
  have s : 4*r ≤ quota I := t.slack_scale
  unfold paint offset
  linarith only [mul_le_mul_of_nonneg_right s t.pos.le]

#print axioms paint_bounds
end TriangleTree.Crossing
