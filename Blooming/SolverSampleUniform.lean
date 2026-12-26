import SolverSampleProjected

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

def budgetSize (p q : ℕ) : ℝ := 640*((p:ℝ)+q+1)

variable {p q m i : ℕ} {r : ℝ}

theorem large (p q : ℕ) : 210 ≤ budgetSize p q := by
  unfold budgetSize
  linarith only [Nat.cast_nonneg (α:=ℝ) p,Nat.cast_nonneg (α:=ℝ) q]

theorem budget_small (S : Space r p) (T : Space r q) : budgetSize p q*r^20 ≤ 1/2 := by
  have b : 1 ≤ 1/r := (le_div_iff₀ S.pos).mpr (by linarith only [S.tiny])
  have u := mul_le_mul_of_nonneg_right (add_le_add (add_le_add S.fits T.fits) b)
    (pow_pos S.pos 20).le
  rw [show (1/r + 1/r + 1/r)*r^20 = 3*r^19 by have := S.pos; field_simp; ring] at u
  unfold budgetSize
  linarith only [u,S.drop 19 0]

theorem budget_count (p : ℕ) (h : m+1 ≤ 16) : m * (2*allowance q) ≤ budgetSize p q := by
  have k : (m:ℝ) ≤ 15 := by exact_mod_cast (show m ≤ 15 by omega)
  unfold allowance budgetSize
  have e := mul_le_mul_of_nonneg_right k (Nat.cast_nonneg (α:=ℝ) q)
  linarith only [k,e,Nat.cast_nonneg (α:=ℝ) p,Nat.cast_nonneg (α:=ℝ) q]

theorem swap_size (p q : ℕ) : budgetSize p q = budgetSize q p := by unfold budgetSize; ring

theorem tilt_size {q : ℕ} (h : i < p) :
    |tangent r i| ≤ budgetSize p q * r^20 := by
  have t : (i:ℝ)+1 ≤ p := by exact_mod_cast h
  rw [tangent,abs_of_nonneg (by positivity : 0 ≤ 2*r^20*((i:ℝ)+1)),
    mul_right_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold budgetSize
  linarith only [t,Nat.cast_nonneg (α:=ℝ) p,Nat.cast_nonneg (α:=ℝ) q]

variable {k : ℕ} (K : SingleCut.Instance k)
abbrev bound := budgetSize (Fintype.card (A K)) (Fintype.card (B K))

variable {K} {d : ℝ} (S : Space r (Fintype.card (A K))) (T : Space r (Fintype.card (B K)))
    (z : |d| ≤ 3)

theorem rowProjected (i : A K) :
    Blade.Projected (rowChart S T z i).chain.pose false r
      ((leftChain (K:=K) S).time (orderL K i).val) 10
      (allowance (Fintype.card (B K))) (bound K) :=
  (rowProjection S T z i).projected (large _ _) (budget_small S T) (budget_count _ (rowCount i))

theorem colProjected (j : B K) :
    Blade.Projected (colChart S T z j).chain.pose true r
      ((rightChain (K:=K) T).time ((orderR K j).val+1)) 10
      (allowance (Fintype.card (A K))) (bound K) :=
  (colProjection S T z j).projected (large _ _) (budget_small S T)
    ((budget_count _ ((colCount j).trans (by decide : 14 ≤ 16))).trans_eq (swap_size _ _))

#print axioms rowProjected
#print axioms colProjected

end TriangleTree.FanSample
