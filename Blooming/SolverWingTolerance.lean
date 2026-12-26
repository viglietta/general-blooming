import SolverWingReadout

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Scale

structure Tolerance (r H Z ε : ℝ) : Prop extends SaddleMount.Pair.Small r where
  lower : 3*r^45 ≤ Z
  upper : Z ≤ r^44
  available : 2*(accuracy H+2)*r ≤ ε
  size : ε ≤ 1/20
  cost : 1 ≤ accuracy H

namespace Tolerance
variable {r H Z ε : ℝ} (e : Tolerance r H Z ε)
include e

theorem nonnegative : 0 ≤ ε := by
  have h := mul_le_mul_of_nonneg_right e.cost e.pos.le
  linarith only [h,e.available,e.pos]

theorem zoom : 0 < Z :=
  lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos e.pos _)) e.lower

theorem plane :
    accuracy H*r^27 + 2*r^39 ≤ r^26*ε/2 := by
  have b := mul_le_mul_of_nonneg_left e.available (pow_pos e.pos 26).le
  linarith only [b,e.mono (show 27 ≤ 39 by decide)]

theorem height {σ : ℝ} (a : 2*σ ≤ r^44) :
    accuracy H*r^46 + 2*σ*r^12 ≤ Z*ε/2 := by
  have b := mul_le_mul_of_nonneg_left e.available (pow_pos e.pos 45).le
  have c := mul_le_mul_of_nonneg_right a (pow_pos e.pos 12).le
  have d := mul_le_mul_of_nonneg_right e.lower e.nonnegative
  linarith only [b,c,d,e.mono (show 46 ≤ 56 by decide),mul_nonneg (pow_pos e.pos 45).le e.nonnegative,
    mul_le_mul_of_nonneg_right e.cost (pow_pos e.pos 46).le,pow_pos e.pos 46]

theorem shrink (n : ℕ) :
    accuracy H*r^(n+1) ≤ r^n := by
  have h := mul_le_mul_of_nonneg_left (show accuracy H*r ≤ 1 by
    linarith only [e.available,e.size,e.pos]) (pow_pos e.pos n).le
  rw [pow_succ]
  linarith only [h]

#print axioms height
end Tolerance
end TriangleTree.Crossing
