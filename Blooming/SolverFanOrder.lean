import SolverFanWorld

noncomputable section
namespace TriangleTree.Blade
open SaddleShell (Point)
open Book.Spine (ip wedge)
open SaddleKin (V)

theorem rising {a b c d : ℝ} (l : a^2 + b^2 = 1) (r : c^2 + d^2 = 1)
    (p : 0 < a) (q : 0 < c) (cross : 0 ≤ a*d-b*c) : b ≤ d := by
  have u : 0 < 1 + a*c + b*d := by
    nlinarith only [l,r,sq_pos_of_pos (add_pos p q),sq_nonneg (b+d)]
  have g : (a*d-b*c)*(a+c) = (d-b)*(1+a*c+b*d) := by
    linear_combination d*l - b*r
  have w := mul_nonneg cross (add_pos p q).le
  rw [g] at w
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left w u)

def det2 (x y : V) := x.x*y.y - x.y*y.x

theorem Frame.read_det (A : Frame) (x y : Point) :
    det2 (A.read x) (A.read y) = ip A.b (wedge x y) := by
  rw [Frame.b,gram]
  simp only [det2,Frame.read]
  ring

theorem det2_scale (x y : V) (t u : ℝ) :
    det2 (SaddleKin.sm t x) (SaddleKin.sm u y) = t*u*det2 x y := by
  simp only [det2,SaddleKin.sm]
  ring

theorem rays_order {m : ℕ} (Q : Rays) (small : Q.fan.span m ≤ 1)
    (flat : ∀ i, (Q.v i).z = 0) (directed : ∀ i < m, 0 ≤ det2 (Q.v i) (Q.v (i+1)))
    (i : ℕ) (hi : i < m) :
    (Q.unit i).y ≤ (Q.unit (i+1)).y := by
  have h (j : ℕ) : (Q.unit j).x^2 + (Q.unit j).y^2 = 1 := by
    have g := Q.fan.unit j
    simpa [Rays.fan,Rays.unit,SaddleKin.sm,flat] using g
  have p (j : ℕ) (a : j ≤ m) : 0 < (Q.unit j).x :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (Q.fan.ray_small small a).1
  apply rising (h i) (h (i+1)) (p i hi.le) (p (i+1) hi)
  change 0 ≤ det2 (Q.unit i) (Q.unit (i+1))
  rw [Rays.unit,Rays.unit,det2_scale]
  exact mul_nonneg ((mul_pos (inv_pos.mpr (Q.positive _)) (inv_pos.mpr (Q.positive _))).le)
    (directed _ hi)

end TriangleTree.Blade
