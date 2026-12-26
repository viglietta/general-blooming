import SolverWingAperture
import SolverWingPoint

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Scale
namespace Aperture
variable {w : Window} {r Z level x z : ℝ} (a : Aperture w r Z level)
include a

theorem net {u : ℝ} (h : r^40 * |u| ≤ 3) (hx : |x| ≤ 1) (hz : |z| ≤ 1) :
    |r^26*x| + |u * (w.weights (r^26*x) (level+z)).a| ≤ 2*r^26 := by
  have d : |r^26*x| ≤ r^26 := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg a.scale.pos.le _)]
    exact mul_le_of_le_one_right (pow_nonneg a.scale.pos.le _) hx
  rw [two_mul]
  exact add_le_add d (a.adjustment h hx hz)

theorem fit (i j : Fin 4) :
    Sample.Clear ⟨w,i,j,r^26,level⟩ := by
  intro x u z v
  have l := a.net a.lower (show |x| ≤ 1 by linarith only [u]) (show |z| ≤ 1 by linarith only [v])
  have b := a.net a.upper (show |x| ≤ 1 by linarith only [u]) (show |z| ≤ 1 by linarith only [v])
  have c : 2*r^26 < r^24/32 := by
    linarith only [a.scale.drop 26 24,pow_pos a.scale.pos 26]
  exact ⟨l.trans_lt (c.trans_le a.roomL),b.trans_lt (c.trans_le a.roomR)⟩

theorem blend (hx : |x| ≤ 1) (hz : |z| ≤ 1) :
    let u := w.weights (r^26*x) (level+z)
    Blend r 32 u.b (1-u.a-u.b) w.fraction := by
  have t : 2*r^26 ≤ 32*r^2*(w.hi-w.lo) := by
    have d : r^24/16 ≤ w.hi-w.lo := by linarith only [a.roomL,a.roomR]
    linarith only [mul_le_mul_of_nonneg_left d (sq_nonneg r)]
  exact w.blend _ _ (by norm_num)
    (by linarith only [a.scale.drop 2 0,pow_pos a.scale.pos 2])
    (by linarith only [a.roomL,pow_pos a.scale.pos 24])
    (by linarith only [a.roomR,pow_pos a.scale.pos 24])
    ((a.net a.lower hx hz).trans t) ((a.net a.upper hx hz).trans t)

#print axioms blend
end Aperture
end TriangleTree.Crossing
