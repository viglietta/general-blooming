import SolverFanRotationError
import SolverWingTuning

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

open Blade.Joint.Error (Close slope allowance)
open SaddleShell (Point)
open SaddleKin (coords V)
open Blade.Joint (line)
namespace Budget
variable {r ε s t : ℝ}

def radius (r : ℝ) := 1/r^41
def arm (r : ℝ) := 1/r^42
def window (r : ℝ) := 1/r^44
def toll (r : ℝ) := r^55

variable (h : SaddleMount.Pair.Small r)
include h

theorem arm_upper : 2*radius r ≤ arm r := by
  have p := h.pos
  unfold radius arm
  field_simp
  linarith only [h.tiny]

theorem range {N : ℝ} (n : N ≤ 1/r) :
    radius r + (2*N+1)*radius r ≤ window r := by
  have p := h.pos
  have q : 0 < radius r := by unfold radius; positivity
  apply le_trans (b:=radius r+(2*(1/r)+1)*radius r)
  · exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith only [n]) q.le) _
  unfold radius window
  field_simp
  linarith only [h.drop 2 0,h.drop 3 0]

theorem pay {N : ℝ} (n : N ≤ 1/r) (a : ε ≤ r^100) :
    ε + N*toll r ≤ r^47 := by
  have p := h.pos
  have z := mul_le_mul_of_nonneg_right n (pow_pos p 55).le
  rw [show 1/r*r^55 = r^54 by field_simp] at z
  unfold toll
  linarith only [z,a,h.drop 100 47,h.drop 54 47,pow_pos p 47]

theorem tilt (a : ε ≤ r^100) (d : 1 ≤ |s-t|) :
    slope s t (ε+ε) ≤ 4*r^100 := by
  unfold slope
  rw [div_le_iff₀ (one_pos.trans_le d)]
  have e := pow_pos h.pos 100
  apply le_trans (b:=4*r^100) (by linarith only [a])
  exact le_mul_of_one_le_right (by positivity) d

theorem allowance_bound (a : ε ≤ r^100) (d : 1 ≤ |s-t|) (b : |s| ≤ arm r) :
    slope s t (ε+ε) ≤ 1/4 ∧ allowance s t (ε+ε) (window r) ≤ toll r := by
  have p := h.pos
  have w := tilt h a d
  refine ⟨by linarith only [w,h.drop 100 0],?_⟩
  have z : 0 ≤ |s|+5*window r := by unfold window; positivity
  have f := mul_le_mul_of_nonneg_left w z
  have g := mul_le_mul_of_nonneg_right b (pow_pos p 100).le
  unfold arm at g
  unfold window at f
  rw [show 1/r^42*r^100 = r^58 by field_simp] at g
  rw [show (|s|+5*(1/r^44))*(4*r^100) = 4*(|s| *r^100)+20*r^56 by
    field_simp; ring] at f
  unfold allowance toll window
  linarith only [f,g,a,h.drop 100 55,h.drop 58 55,h.drop 56 55,pow_pos p 55]

#print axioms range
#print axioms pay
#print axioms allowance_bound
end Budget
end TriangleTree.Crossing
