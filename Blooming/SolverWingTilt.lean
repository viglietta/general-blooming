import SolverWingDepth

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open FanSample (Fits)
open Book.Attach (tangent)
namespace Chart
variable (c : Chart)

theorem grade_bound (a : Fits c.p) (s : SaddleMount.Pair.Small c.r)
    (j : |(c.j:ℝ)+1| ≤ 1/c.r) : |c.grade| ≤ 3*c.r^19 := by
  have h : |tangent c.r c.j| ≤ 2*c.r^19 :=
    SaddleMount.GuardChord.tangent_bound s j
  refine (abs_add_le _ _).trans ((add_le_add h (show |c.r^20*c.p.slope| ≤ c.r^19 from ?_)).trans_eq ?_)
  · rw [abs_mul,abs_of_nonneg (pow_nonneg c.pos.le _)]
    exact (mul_le_of_le_one_right (pow_nonneg c.pos.le _) (by linarith only [a.slope])).trans
      (s.mono (by decide))
  · ring

theorem tilt (h : 0 < c.headroom) (a : Fits c.p) (s : SaddleMount.Pair.Small c.r)
    (j : |(c.j:ℝ)+1| ≤ 1/c.r) (zoom : 3*c.r^45 ≤ c.Z) :
    |(c.window h).tilt*c.r^26| ≤ 1 := by
  change |c.grade / c.Z * c.r^26| ≤ 1
  rw [div_mul_eq_mul_div,abs_div,abs_of_pos c.zoom,div_le_iff₀ c.zoom,one_mul,abs_mul,
    abs_of_nonneg (pow_nonneg c.pos.le _)]
  exact (mul_le_mul_of_nonneg_right (c.grade_bound a s j) (pow_nonneg c.pos.le _)).trans
    ((show 3*c.r^19*c.r^26 = 3*c.r^45 by ring).trans_le zoom)

theorem budget {u : ℝ} (h : 0 < c.headroom) (a : Fits c.p)
    (b : |c.Z*u| ≤ 30000*c.r^44) :
    |c.Z*(u-(c.window h).excess)| ≤ 40000*c.r^44 := by
  change |c.Z*(u-c.r^44*c.p.height c.t / c.Z)| ≤ _
  rw [mul_sub,mul_div_cancel₀ _ c.zoom.ne']
  refine (abs_sub _ _).trans ?_
  rw [abs_mul (c.r^44),abs_of_nonneg (pow_nonneg c.pos.le _)]
  linarith only [b,mul_le_mul_of_nonneg_left (a.value (c.abs_t a)) (pow_nonneg c.pos.le 44),
    pow_pos c.pos 44]

#print axioms budget
end Chart
end TriangleTree.Crossing
