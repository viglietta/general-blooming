import SolverSampleUniform
import SolverFanChart
import SolverFanInitial

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Comparisons Comparisons.Wing Book.Attach

private theorem cost_small {r H : ℝ} (s : SaddleMount.Pair.Small r) (p : 0 ≤ H)
    (h : H*r^20 ≤ 1/2) : 4*H^3*r^66 ≤ 1 := by
  have k := pow_le_pow_left₀ (mul_nonneg p (pow_pos s.pos 20).le) h 3
  have l := mul_le_mul_of_nonneg_right k (pow_pos s.pos 6).le
  linarith only [l,s.mono (by decide : 0 ≤ 6)]

variable {k : ℕ} {K : SingleCut.Instance k} {r d : ℝ}
    (S : Space r (Fintype.card (A K))) (T : Space r (Fintype.card (B K)))
    (z : |d| ≤ 3)

theorem rowAxes (i : A K) :
    (rowChart S T z i).chain.pose.axes false r (bound K) := by
  have p := rowProjection S T z i
  exact (rowChart S T z i).axes (rowProjected S T z i) p.rise p.rail.rate p.tilt
    (tilt_size (orderL K i).isLt)

theorem colAxes (j : B K) :
    (colChart S T z j).chain.pose.axes true r (bound K) := by
  have p := colProjection S T z j
  refine (colChart S T z j).axes (colProjected S T z j) p.rise p.rail.rate p.tilt ?_
  rw [bound,swap_size]
  exact tilt_size (orderR K j).isLt

theorem rowCost (i : A K) {P : Blade.Pose (rowTurns i)}
    (g : Blade.Rigid P (rowChart S T z i).chain.pose) (h : Blade.Planar P) :
    P.cost (1/r^40) (r^44) ≤ 1 :=
  ((rowProjected S T z i).budget.initial g h).trans
    (cost_small S.toSmall ((by norm_num : (0:ℝ) ≤ 210).trans (large _ _)) (budget_small S T))

theorem colCost (j : B K) {P : Blade.Pose (colTurns j)}
    (g : Blade.Rigid P (colChart S T z j).chain.pose) (h : Blade.Planar P) :
    P.cost (1/r^40) (r^44) ≤ 1 :=
  ((colProjected S T z j).budget.initial g h).trans
    (cost_small S.toSmall ((by norm_num : (0:ℝ) ≤ 210).trans (large _ _)) (budget_small S T))

#print axioms rowAxes
#print axioms colAxes
#print axioms rowCost
#print axioms colCost

end TriangleTree.FanSample
