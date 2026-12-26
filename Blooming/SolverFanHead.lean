import SolverFanReach

noncomputable section
namespace TriangleTree.Blade
open Scale
variable {m : ℕ} {Q : Pose m} {b : Bool} {r T u D : ℝ}

theorem Pose.head_scaled (Q : Pose m) (b : Bool) (T : ℝ) :
    Q.scaled b T 0 = SaddleKin.sm (Q.rays.r 0 / T) (signed b Q.frame.e) := by
  have k : Q.rays.r 0 • Q.frame.e = Q.vector 0 := by
    have h := Q.frame.recover (Q.vector 0)
    change Q.frame.place (Q.rays.v 0) = Q.vector 0 at h
    rw [Q.rays.head,Frame.place] at h
    simpa only [zero_smul,add_zero] using h
  rw [scaled,ray,← k,signed_smul,div_eq_inv_mul]
  ext <;> simp only [SaddleKin.sm,mul_assoc]

private theorem divide {x t : ℝ} (a : Bound r 10 D (t*x)) (p : 1/2 ≤ t) :
    Bound r 10 (2*D) x := by
  have l := a.size
  rw [abs_mul,abs_of_pos (by linarith only [p] : 0 < t)] at l
  exact ⟨mul_nonneg (by norm_num) a.pos,
    by linarith only [l,mul_le_mul_of_nonneg_right p (abs_nonneg x)]⟩

theorem head_bounds (a : Reach (Q.scaled b T 0) r u D) (p : 0 < T) :
    0 ≤ (signed b Q.frame.e).y ∧ Bound r 10 (2*D) (signed b Q.frame.e).x ∧
      Bound r 10 (2*D) (signed b Q.frame.e).z := by
  have t := div_pos (Q.rays.positive 0) p
  have k := a.ahead.trans (length_y (Q.scaled_norm b T 0) t)
  rw [Q.head_scaled] at a
  have g : 0 < Q.rays.r 0 / T * (signed b Q.frame.e).y :=
    (by norm_num : (0:ℝ) < 1/2).trans_le a.ahead
  exact ⟨(pos_of_mul_pos_right g t.le).le,divide a.width k,divide a.height k⟩

end TriangleTree.Blade
