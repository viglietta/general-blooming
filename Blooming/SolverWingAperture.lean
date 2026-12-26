import SolverWingBalance

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Scale

structure Aperture (w : Window) (r Z level : ℝ) : Prop where
  scale : SaddleMount.Pair.Small r
  ceiling : Z ≤ r^44
  zoom : 0 < Z
  grade : |w.tilt*r^26| ≤ 1
  level_bound : |Z*(level-w.excess)| ≤ 40000*r^44
  deep : 1/2 ≤ r^30*(Z*w.depth)
  lower : r^40*|w.lo-w.tip| ≤ 3
  upper : r^40*|w.hi-w.tip| ≤ 3
  roomL : r^24/32 ≤ w.center-w.lo
  roomR : r^24/32 ≤ w.hi-w.center

namespace Aperture
variable {w : Window} {r Z level x z : ℝ} (a : Aperture w r Z level)
include a

theorem weight (hx : |x| ≤ 1) (hz : |z| ≤ 1) :
    |(w.weights (r^26*x) (level+z)).a| ≤ 100000*r^74 := by
  let t := w.tilt * (r^26*x)
  let b := (w.weights (r^26*x) (level+z)).a
  have v : |t| ≤ 1 := by
    unfold t
    rw [← mul_assoc,abs_mul]
    exact (mul_le_mul a.grade hx (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h : Z*w.depth*b = Z*(level-w.excess) + Z*z - Z*t := by
    have p : w.depth*b + w.excess + t = level + z := w.lifting _ _
    linear_combination Z * p
  have d (u : ℝ) (q : |u| ≤ 1) : |Z*u| ≤ r^44 := by
    rw [abs_mul,abs_of_pos a.zoom]
    exact (mul_le_of_le_one_right a.zoom.le q).trans a.ceiling
  have k : Z*w.depth*|b| ≤ 40002*r^44 := by
    rw [← abs_of_pos (mul_pos a.zoom w.behind),← abs_mul,h]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add a.level_bound (d z hz))) (d t v)).trans_eq ?_)
    ring
  have m := mul_le_mul_of_nonneg_left k (pow_nonneg a.scale.pos.le 30)
  have n := mul_le_mul_of_nonneg_right a.deep (abs_nonneg b)
  change |b| ≤ _
  rw [mul_assoc (r^30)] at n
  have f := n.trans m
  rw [mul_left_comm,← pow_add] at f
  change 1/2*|b| ≤ 40002*r^74 at f
  have g : 40002*r^74 ≤ 50000*r^74 :=
    mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg a.scale.pos.le 74)
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 1/2 by norm_num)).mp
  rw [← mul_assoc]
  norm_num
  exact f.trans g

theorem adjustment {u : ℝ} (h : r^40 * |u| ≤ 3) (hx : |x| ≤ 1) (hz : |z| ≤ 1) :
    |u * (w.weights (r^26*x) (level+z)).a| ≤ r^26 := by
  rw [abs_mul]
  have d := mul_le_mul_of_nonneg_left (a.weight hx hz) (abs_nonneg u)
  have c := mul_le_mul_of_nonneg_right h (pow_nonneg a.scale.pos.le 34)
  linarith only [d,c,a.scale.drop 34 26,pow_pos a.scale.pos 34]

#print axioms adjustment
end Aperture
end TriangleTree.Crossing
