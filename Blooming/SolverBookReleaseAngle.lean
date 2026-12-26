import SolverBookDevelopmentCost
import SolverSpineRotation

noncomputable section
namespace TriangleTree.Book.Development
open Growth (Rooted Patch)
open FreeNet (Spin turnAt)
open SaddleKin (point coords V)
open SaddleShell (Placement Point)
open Blade.Joint (chain chain_eq shadow shadow_eq rotation chain_cont ContinuousAtPoints)
open Crossing (transport)
open scoped Classical
set_option maxHeartbeats 195000
set_option synthInstance.maxSize 512
variable {ι α : Type} {T : Rooted ι} {P : Patch ι α} {i j : ι}

open Blade.Joint.Error (Close norm_add)
open Spine (ip wedge area)

private theorem perpendicular (x y : Point) : ip x (wedge x y) = 0 := by
  unfold ip wedge
  ring

private theorem cross_orth (x y : Point) : ip y (wedge x y) = 0 := by
  unfold ip wedge
  ring

private theorem impulse_size (u v : Point) (s c : ℝ) (e : Spine.sq u = 1) :
    Spine.sq (impulse u v s c) = (s^2+(1-c)^2) * area u v := by
  unfold impulse
  let w := wedge u v
  have k : Spine.sq (wedge u w) = area u v := by
    change area u (wedge u v) = _
    rw [Spine.lagrange,perpendicular,e]
    simp [area]
  change Blade.Joint.Error.norm2 (s • w + (1-c) • wedge u w) = _
  rw [norm_add,Spine.ip_scaled,cross_orth]
  simp only [Blade.Joint.Error.norm2,Spine.sq_smul,k]
  change s^2 * area u v + (1-c)^2 * area u v + _ = _
  ring

theorem unit_size {x : Point} (h : 0 < radius x) : Spine.sq (unit x) = 1 := by
  rw [unit,Spine.sq_smul,inv_pow,square_rad]
  exact inv_mul_cancel₀ (by rw [← square_rad]; positivity)

private theorem area_scaled (x y : Point) (r : ℝ) :
    area (r • x) y = r^2 * area x y := by
  have e : wedge (r • x) y = r • wedge x y := by
    ext <;> simp [wedge] <;> ring
  rw [area,e,Spine.sq_smul]
  rfl

theorem angle_length (d a p : Point) (z : Spin) (h : 0 < radius d) :
    let u := angle d z
    let v := coords (turnAt (point d) z (point a) (point p))
    (u.1^2+(1-u.2.1)^2)*area d (p-a) = Spine.sq (v-p)*(radius d)^2 := by
  let q := angle d z
  have b := move_formula d a p q
  rw [show back d q = z from back_angle d h z] at b
  dsimp only
  rw [b,impulse_size _ _ _ _ (unit_size h),unit,area_scaled]
  unfold q
  field_simp

variable {A M t B D : ℝ} {d a p : Point} {z : Spin}

theorem rate (h : 0 < radius d) (w : radius d ≤ 2*B) (k : 0 < D)
    (m : D ≤ radius (wedge d (p-a)))
    (v : dist (coords (turnAt (point d) z (point a) (point p))) p ≤ M*t) :
    |(angle d z).1|+|1-(angle d z).2.1| ≤ (8*B*M/D)*t := by
  have b := from_dist v
  have c := mul_le_mul b.bound (pow_le_pow_left₀ (Real.sqrt_nonneg _) w 2)
    (sq_nonneg _) (sq_nonneg _)
  have r := angle_length d a p z h
  dsimp only at r
  change Spine.sq (coords (turnAt (point d) z (point a) (point p))-p) * (radius d)^2 ≤ _ at c
  rw [← r] at c
  have u := pow_le_pow_left₀ k.le m 2
  rw [square_rad] at u
  have l (x : ℝ) (y : ℝ) (k' : x^2+y^2 ≤ (angle d z).1^2+(1-(angle d z).2.1)^2) :
      |x| ≤ (4*B*M/D)*t := by
    rw [div_mul_eq_mul_div,le_div_iff₀ k]
    have p₁ : 0 ≤ M*t := dist_nonneg.trans v
    have p₂ : 0 ≤ B := by linarith only [h,w]
    have p₃ : 0 ≤ 4*B*M*t := by rw [mul_assoc (4*B)]; positivity
    apply le_of_sq_le_sq _ p₃
    rw [mul_pow,sq_abs,show (4*B*M*t)^2 = (2*(M*t))^2*(2*B)^2 by ring]
    exact (mul_le_mul ((le_add_of_nonneg_right (sq_nonneg y)).trans k') u
      (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans c
  let x := (angle d z).1
  let y := 1-(angle d z).2.1
  exact (add_le_add (l x y le_rfl) (l y x (add_comm _ _).le)).trans_eq (by ring)

theorem still (h : 0 < radius d) (m : 0 < radius (wedge d (p-a)))
    (v : coords (turnAt (point d) z (point a) (point p)) = p) : z = 0 := by
  have e := rate (B:=radius d) h (by linarith only [h]) m le_rfl
    (z:=z) (M:=0) (t:=1) (by rw [v,dist_self,zero_mul])
  rw [mul_zero,zero_div,zero_mul] at e
  have a₀ := abs_nonneg (angle d z).1
  have b₀ := abs_nonneg (1-(angle d z).2.1)
  have a₁ : (angle d z).1 = 0 := abs_eq_zero.mp (le_antisymm (by linarith only [e,b₀]) a₀)
  have b₁ : 1-(angle d z).2.1 = 0 := abs_eq_zero.mp (le_antisymm (by linarith only [e,a₀]) b₀)
  exact (back_angle d h z).symm.trans (by simp [back,encode,a₁,b₁])

#print axioms rate
#print axioms still
end TriangleTree.Book.Development
