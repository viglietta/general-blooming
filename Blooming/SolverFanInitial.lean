import SolverFanBudget

noncomputable section
namespace TriangleTree.Blade
open Scale
variable {m : ℕ} {r T u H : ℝ} {P Q : Pose m}

set_option maxRecDepth 4000 in
private theorem initial_bound {s : ℝ} (a : Bound r 50 H s)
    (b : Bound r 10 H (T*s)) :
    T*(4*s^3) ≤ 4*H^3*r^66*r^44 := by
  have l := (b.mul (a.mul a)).size
  calc
    _ = 4 * ((T * s) * (s * s)) := by ring
    _ ≤ 4 * (H * (H*H) * r ^ (10 + (50+50))) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans l) (by norm_num)
    _ = 4 * H^3 * r^66 * r^44 := by ring

set_option maxRecDepth 4000 in
theorem Budget.initial (a : Budget Q r T u H) (g : Rigid P Q)
    (plane : Planar P) : P.cost T (r^44) ≤ 4*H^3*r^66 := by
  have eq : P.rays.fan.span m = Q.rays.fan.span m := by
    rw [Fan.span,Fan.span,g.chords]
  have w := plane.energy (eq.trans_le a.short) a.time.le
  rw [eq] at w
  apply (div_le_iff₀ (pow_pos a.pos 44)).mpr
  exact w.trans (initial_bound a.span a.width)

end TriangleTree.Blade
