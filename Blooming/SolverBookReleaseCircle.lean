import SolverBookReleaseSpeed

noncomputable section
namespace TriangleTree.Book.Development
open SaddleShell (Point)
open FreeNet (Spin turnAt)
open SaddleKin (V point coords)
open Spine (ip wedge lagrange sq_ge sq_smul)
open Blade.Joint.Error (Close exact_bound)
open scoped Classical
set_option maxHeartbeats 205000
variable {x y p q a b u v : Point} {r s t ε L M R : ℝ}

def angle (x : Point) (z : Spin) : Point :=
  (radius x * z.1,1-Spine.sq x*z.2,0)

def back (x p : Point) := encode x p.1 p.2.1

def Circle (p : Point) := radius p = 1 ∧ p.2.2 = 0

variable {s₀ s₁ : Spin}

theorem angle_ok (z : FreeNet.Spin.valid (point x) s₀) : Circle (angle x s₀) := by
  refine ⟨?_,rfl⟩
  have d : s₀.1^2+Spine.sq x*s₀.2^2 = 2*s₀.2 := z
  have k : Spine.sq (angle x s₀) = 1 := by
    rw [show Spine.sq (angle x s₀) = _ from Blade.Joint.Error.norm_coords (angle x s₀)]
    simp only [angle,mul_pow,square_rad]
    linear_combination Spine.sq x*d
  exact (congrArg Real.sqrt k).trans Real.sqrt_one

theorem one_angle (x : Point) : angle x 0 = (0,1,0) := by simp [angle]

theorem back_angle (x : Point) (h : 0 < radius x) (z : Spin) :
    back x (angle x z) = z := by
  have k : 0 < Spine.sq x := by rw [← square_rad]; positivity
  simp only [back,angle,encode,sub_sub_cancel]
  ext <;> field_simp

theorem circle_parts (a : Circle p) : p.1^2 + p.2.1^2 = 1 := by
  have k := square_rad p
  rw [a.1] at k
  have t := Blade.Joint.Error.norm_coords p
  change Spine.sq p = _ at t
  rw [a.2] at t
  linarith only [k,t]

theorem back_ok (a : Circle p) (h : 0 < radius x) :
    FreeNet.Spin.valid (point x) (back x p) := by
  change (p.1/radius x)^2 + Spine.sq x*((1-p.2.1)/Spine.sq x)^2 = 2*((1-p.2.1)/Spine.sq x)
  rw [← square_rad]
  field_simp
  linarith only [circle_parts a]

theorem unit_circle (h : 0 < radius p) (z : p.2.2 = 0) : Circle (unit p) := by
  have a : Spine.sq (unit p) = 1 := by
    rw [unit,sq_smul,inv_pow,square_rad]
    exact inv_mul_cancel₀ (by rw [← square_rad]; positivity)
  refine ⟨(congrArg Real.sqrt a).trans Real.sqrt_one,?_⟩
  simp [unit,z]

def adjust (p q r : Point) (t : ℝ) := unit (p+t • (r-q))

theorem adjust_pos (a : Circle p) (e : Close (v-u) ε) (k : ε < 1)
    (lo : 0 ≤ t) (hi : t ≤ 1) :
    0 < radius (p+t • (v-u)) := by
  have m := e.scale t
  rw [abs_of_nonneg lo] at m
  have n := m.widen (mul_le_of_le_one_left e.nonneg hi)
  have d : Close (p+t • (v-u)-p) ε := by rw [add_sub_cancel_left]; exact n
  linarith only [abs_le.mp (limit_change d),a.1,k]

theorem adjusted (a : Circle p) (b : Circle u) (c : Circle v) (e : Close (v-u) ε)
    (k : ε < 1) (lo : 0 ≤ t) (hi : t ≤ 1) :
    Circle (adjust p u v t) ∧ Close (adjust p u v t-p) (2*ε) := by
  have z := adjust_pos a e k lo hi
  refine ⟨unit_circle z ?_,?_⟩
  · simp [b.2,c.2,a.2]
  have d : Close (p+t • (v-u)-p) ε := by
    rw [add_sub_cancel_left]
    have w := e.scale t
    rw [abs_of_nonneg lo] at w
    exact w.widen (mul_le_of_le_one_left e.nonneg hi)
  have r := unit_change d z zero_lt_one a.1.ge
  simpa only [adjust,show unit p = p by simp [unit,a.1],div_one] using r

theorem before (a : Circle p) (u v : Point) : adjust p u v 0 = p := by
  simp [adjust,unit,a.1]

theorem after (c : Circle v) (u : Point) : adjust u u v 1 = v := by
  simp [adjust,unit,c.1]

theorem rad_cont {U : Type} [TopologicalSpace U] {f : U → Point} (c : Continuous f) :
    Continuous fun y => radius (f y) := by
  unfold radius Spine.sq ip
  fun_prop

theorem angle_cont {U : Type} [TopologicalSpace U] {f : U → Spin} (x : Point)
    (c : Continuous f) : Continuous fun y => angle x (f y) := by
  unfold angle
  fun_prop

theorem corrected_cont {U : Type} [TopologicalSpace U] {f : U → Point} {g : U → ℝ}
    (x : Point) (c : Continuous f) (d : Continuous g) (a : ∀ y, Circle (f y))
    (e : Close (v-u) ε) (k : ε < 1) (lo : ∀ y, 0 ≤ g y) (hi : ∀ y, g y ≤ 1) :
    Continuous fun y => back x (adjust (f y) u v (g y)) := by
  let H := fun y => f y+g y • (v-u)
  have h : Continuous H := c.add (d.smul continuous_const)
  have r := (rad_cont h).inv₀ (fun y => (adjust_pos (a y) e k (lo y) (hi y)).ne')
  have w : Continuous (fun y => adjust (f y) u v (g y)) := r.smul h
  unfold back encode
  exact ((continuous_fst.comp w).div_const _).prodMk
    ((continuous_const.sub (continuous_fst.comp (continuous_snd.comp w))).div_const _)

#print axioms back_ok
#print axioms adjusted
#print axioms corrected_cont
end TriangleTree.Book.Development
