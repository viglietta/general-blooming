import SolverFanSpan
import SolverWingScale

noncomputable section
namespace TriangleTree.Blade
open SaddleKin (V)
open Scale

structure Reach (v : V) (r u D : ℝ) : Prop where
  ahead : 1/2 ≤ v.y
  width : Bound r 10 D v.x
  height : Bound r 10 D v.z
  along : Bound r 20 D (u-v.y)

variable {r u D H R T : ℝ} {v : V}

theorem Reach.radius (a : Reach v r u D) (p : 0 < R) (k : SaddleKin.sq v = R^2)
    (l : D + (D*D+D*D) ≤ H) (s : 0 ≤ r) :
    Bound r 20 H (u - R) := by
  have e := length_y k p
  have f : R-v.y ≤ v.x*v.x + v.z*v.z := by
    have g : 1 ≤ R+v.y := by linarith only [a.ahead,e]
    have h := mul_le_mul_of_nonneg_left g (sub_nonneg.mpr e)
    simp only [SaddleKin.sq,SaddleKin.dot] at k
    nlinarith only [k,h]
  have x := (a.width.mul a.width).add (a.height.mul a.height)
  have y : Bound r 20 (D*D+D*D) (R-v.y) :=
    x.le (by rw [abs_of_nonneg (sub_nonneg.mpr e)]; exact f)
  have w := a.along.sub y
  rw [sub_sub_sub_cancel_right] at w
  exact ⟨w.pos.trans l,w.size.trans (mul_le_mul_of_nonneg_right l (pow_nonneg s _))⟩

variable {m : ℕ} (Q : Pose m) (b : Bool)

def Pose.scaled (T : ℝ) (i : ℕ) := SaddleKin.sm T⁻¹ (Q.ray b i)

theorem Pose.scaled_norm (T : ℝ) (i : ℕ) :
    SaddleKin.sq (Q.scaled b T i) = (Q.rays.r i / T)^2 := by
  rw [scaled,Rays.sq_sm,Q.ray_radius,← mul_pow,div_eq_inv_mul]

variable {Q b}

theorem scaled_radius {i : ℕ} (a : Reach (Q.scaled b T i) r u D)
    (t : 0 < T) (s : 0 ≤ r) (l : D + (D*D+D*D) ≤ H)
    (h : u + H*r^20 ≤ 2) :
    Bound r 0 2 (Q.rays.r i / T) ∧ Bound r 20 H (u - Q.rays.r i / T) := by
  have p := div_pos (Q.rays.positive i) t
  have x := a.radius p (Q.scaled_norm b T i) l s
  refine ⟨Bound.const _ ?_,x⟩
  rw [abs_of_pos p]
  linarith only [h,(abs_le.mp x.size).1]

end TriangleTree.Blade
