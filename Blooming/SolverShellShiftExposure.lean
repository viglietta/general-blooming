import SolverShellShiftSamples

noncomputable section
namespace FreeNet.Distributed.Twelve.Strip
open SaddlePolygon SaddleMount SaddleMount.GuardChord
set_option maxHeartbeats 350000

variable {J : Type} {r : ℝ}

private theorem tangent_gap {t x : ℝ} (large : 1 ≤ t ∨ t ≤ -1)
    (small : |x| ≤ 1/4) : 1/2 ≤ t^2 + 2*t*x := by
  rcases large with h|h
  · nlinarith only [h,sq_nonneg (t-1),
      mul_nonneg (show 0 ≤ t by linarith)
        (show 0 ≤ x+1/4 by linarith only [abs_le.mp small])]
  · nlinarith only [h,sq_nonneg (t+1),
      mul_nonneg (show 0 ≤ -t by linarith)
        (show 0 ≤ 1/4-x by linarith only [abs_le.mp small])]

variable (D : Strip r J)

def residual (j : J) (p : Point) := D.s*p.2 - (D.chordAt j).atX p.1

theorem residual_on (j : J) (x : ℝ) : D.residual j (D.dot j x) = 0 := by
  change D.s*(D.s*(D.chordAt j).atX x) - (D.chordAt j).atX x = 0
  rw [← mul_assoc,D.sign,one_mul,sub_self]

theorem residual_mix (j : J) (x y : Point) (s t : ℝ) (h : s+t=1) :
    D.residual j (s • x + t • y) = s*D.residual j x + t*D.residual j y := by
  simp only [residual,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Line.atX]
  linear_combination (D.chordAt j).b*h

theorem residual_eq (j k : J) (x : ℝ) :
    D.residual j (D.dot k x) =
      r^20*((D.site k-D.site j)^2 + 2*(D.site k-D.site j)*(x-D.site k)) +
      D.shift k - D.shift j := by
  change D.s*(D.s*(D.chordAt k).atX x) - (D.chordAt j).atX x = _
  rw [← mul_assoc,D.sign,one_mul,chordAt,chordAt,chord_at,chord_at]
  unfold h slopeAt
  ring

theorem residual_other {j k : J} (hj : j ∈ D.active) (hk : k ∈ D.active)
    (ne : j ≠ k) {x : ℝ} (dx : |x-D.site k| ≤ 5*r^24) :
    0 < D.residual j (D.dot k x) := by
  have g : 1 ≤ D.site k - D.site j ∨ D.site k - D.site j ≤ -1 := by
    rcases D.sep j k ne with e|e
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  have d : |x-D.site k| ≤ 1/4 := by linarith only [dx,D.small.drop 24 0]
  have h := mul_le_mul_of_nonneg_left (tangent_gap g d) (pow_pos D.small.pos 20).le
  rw [D.residual_eq]
  linarith only [h,abs_le.mp (D.small_shift hj),abs_le.mp (D.small_shift hk),
    D.small.drop 44 20,pow_pos D.small.pos 20]

theorem residual_joint {j : J} (hj : j ∈ D.active) {w : ℝ} (hw : |w| ≤ 1/2) :
    0 < D.residual j (D.joint w) := by
  obtain ⟨l,u⟩ := attachment_range D.small D.lo D.hi hw
  have a : |D.h j| ≤ 2*r^18 := saddle_bound D.small D.row (D.site_abs j)
  have b : |D.slopeAt j| ≤ 2*r^19 := tangent_bound D.small (D.site_abs j)
  have e := attachment_rise D.small D.sign D.intercept D.slope (D.site_abs j)
    a b (D.small_shift hj) l u
  exact lt_of_lt_of_le (by have hr := D.small.pos; unfold GuardChord.reach; positivity) e

#print axioms residual_other
#print axioms residual_joint
end FreeNet.Distributed.Twelve.Strip
