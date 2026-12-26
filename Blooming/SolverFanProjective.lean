import SolverFanSlope

noncomputable section
namespace TriangleTree.Blade
open SaddleKin (V)
open SaddleShell (Point)

theorem Frame.signed_norm (A : Frame) (b : Bool) (p q : Point) (r s : ℝ) :
    SaddleKin.sq (SaddleKin.sub (SaddleKin.sm r (A.read p)) (SaddleKin.sm s (A.read q))) =
    SaddleKin.sq (SaddleKin.sub (SaddleKin.sm r (signed b p)) (SaddleKin.sm s (signed b q))) := by
  rw [← A.read_scaled,← A.read_scaled,← A.difference,A.norm,
    ← signed_smul,← signed_smul,← signed_sub,signed_sq]

variable {m : ℕ} (Q : Pose m) (b : Bool)

def Pose.ray (i : ℕ) := signed b (Q.vector i)

theorem Pose.ray_radius (i : ℕ) : SaddleKin.sq (Q.ray b i) = (Q.rays.r i)^2 := by
  rw [← Q.rays.norm]
  exact (signed_sq b (Q.vector i)).trans (Q.frame.norm (Q.vector i)).symm

theorem Pose.ray_bound (i : ℕ) (p : 0 < (Q.ray b i).y)
    (q : 0 < (Q.ray b (i+1)).y) :
    (Q.rays.fan.chord i)^2 ≤
      SaddleKin.sq (SaddleKin.sub (slope (Q.ray b (i+1))) (slope (Q.ray b i))) := by
  change (Real.sqrt (SaddleKin.sq (SaddleKin.sub (Q.rays.unit (i+1)) (Q.rays.unit i))))^2 ≤ _
  rw [Real.sq_sqrt (SaddleKin.sq_nn _)]
  exact (Q.frame.signed_norm b (Q.vector (i+1)) (Q.vector i)
    (Q.rays.r (i+1))⁻¹ (Q.rays.r i)⁻¹).trans_le
      (contraction (Q.ray_radius b _) (Q.ray_radius b _)
        (Q.rays.positive _) (Q.rays.positive _) q p)

theorem slope_bound {p q : V} {C : ℝ} (u : 0 < p.y) (v : 0 < q.y)
    (x : |p.x/p.y - q.x/q.y| ≤ C) (z : |p.z/p.y - q.z/q.y| ≤ C) :
    SaddleKin.sq (SaddleKin.sub (slope p) (slope q)) ≤ (2*C)^2 := by
  have l := pow_le_pow_left₀ (abs_nonneg _) x 2
  have h := pow_le_pow_left₀ (abs_nonneg _) z 2
  rw [sq_abs,div_eq_inv_mul,div_eq_inv_mul] at l h
  simp only [SaddleKin.sq,SaddleKin.dot,SaddleKin.sub,slope,SaddleKin.sm,
    inv_mul_cancel₀ u.ne',inv_mul_cancel₀ v.ne']
  nlinarith only [l,h,sq_nonneg C]

end TriangleTree.Blade
