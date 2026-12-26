import SolverFanTolerance

noncomputable section
namespace TriangleTree.Blade.Joint.Error
open SaddleShell (Point sqDist)
open Book.Spine (ip wedge sq_ge sq_smul square)
open FreeNet.Distributed.Twelve.Hinge (X Y Z Rigid)
set_option maxHeartbeats 360000

def radius (u : Point) := Real.sqrt (u.1^2+u.2.1^2)
def axis (u : Point) : Point := (u.1/radius u,u.2.1/radius u,0)
def quarter (u : Point) : Point := (-u.2.1,u.1,0)
def determinant (u v : Point) := u.1*v.2.1-u.2.1*v.1

variable {u v : Point} {δ : ℝ}

theorem radius_sq (u : Point) : radius u ^ 2 = u.1^2+u.2.1^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem axis_unit (h : 0 < radius u) : (axis u).1^2+(axis u).2.1^2 = 1 := by
  simp only [axis,div_pow,← add_div,← radius_sq u, div_self (pow_ne_zero 2 h.ne')]

theorem axis_dot (h : 0 < radius u) : ip u (axis u) = radius u := by
  simp only [ip,axis,mul_zero,add_zero,← mul_div_assoc,← add_div,← pow_two,← radius_sq u]
  field_simp

theorem quarter_dot (u v : Point) : ip v (quarter (axis u)) = determinant u v / radius u := by
  unfold ip quarter axis determinant
  ring

theorem det_square (a : norm2 u = 1) (b : norm2 v = 1) (o : ip u v = 0) :
    determinant u v ^ 2 = 1 - u.2.2^2 - v.2.2^2 := by
  rw [norm_coords] at a b
  have x : u.1^2+u.2.1^2 = 1-u.2.2^2 := by linarith only [a]
  have y : v.1^2+v.2.1^2 = 1-v.2.2^2 := by linarith only [b]
  have t : u.1*v.1+u.2.1*v.2.1 = -(u.2.2*v.2.2) := by
    unfold ip at o
    linarith only [o]
  rw [show determinant u v ^ 2 = (u.1^2+u.2.1^2)*(v.1^2+v.2.1^2) -
    (u.1*v.1+u.2.1*v.2.1)^2 by unfold determinant; ring,x,y,t]
  ring

theorem almost (a : norm2 u = 1) (b : norm2 v = 1) (o : ip u v = 0)
    (x : |u.2.2| ≤ δ) (y : |v.2.2| ≤ δ) (small : δ ≤ 1/4) :
    0 < radius u ∧ determinant u v ≠ 0 ∧
      (0 < determinant u v → Close (u-axis u) (2*δ) ∧
        Close (v-quarter (axis u)) (2*δ)) := by
  have p := (abs_nonneg _).trans x
  have s : δ^2 ≤ (1/4:ℝ)^2 := pow_le_pow_left₀ p small 2
  have ex : u.2.2^2 ≤ δ^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) x _
  have ey : v.2.2^2 ≤ δ^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) y _
  have l : radius u ^ 2 + u.2.2^2 = 1 := by rw [radius_sq,← norm_coords,a]
  have k := det_square a b o
  have h : 0 < radius u := by
    have t : 0 < radius u ^ 2 := by linarith only [l,ex,s]
    apply (show 0 ≤ radius u from Real.sqrt_nonneg _).lt_of_ne
    intro e
    rw [← e] at t
    norm_num at t
  have r : radius u ≤ 1 := le_of_sq_le_sq (by rw [one_pow]; linarith [sq_nonneg u.2.2]) zero_le_one
  have g : determinant u v ^ 2 ≤ 1 := by
    rw [k]; linarith only [sq_nonneg u.2.2,sq_nonneg v.2.2]
  have d : determinant u v ≠ 0 := by
    intro e
    rw [e] at k
    linarith only [k,ex,ey,s]
  refine ⟨h,d,fun hd => ?_⟩
  have z : 0 ≤ 2*δ := by positivity
  have e : radius u ^ 2 ≤ radius u := by rw [pow_two]; exact mul_le_of_le_one_right h.le r
  have c : determinant u v ≤ 1 := le_of_sq_le_sq (by simpa using g) zero_le_one
  have f : determinant u v ^ 2 ≤ determinant u v / radius u := by
    refine le_trans ?_ ((le_div_iff₀ h).mpr (mul_le_of_le_one_right hd.le r))
    rw [pow_two]
    exact mul_le_of_le_one_right hd.le c
  have w : norm2 (axis u) = 1 := by rw [norm_coords,axis_unit h]; simp [axis]
  have q : norm2 (quarter (axis u)) = 1 := by
    rw [norm_coords]
    simp only [quarter,neg_sq,zero_pow (by decide : 2 ≠ 0),add_zero]
    rw [add_comm,axis_unit h]
  refine ⟨⟨z,?_⟩,⟨z,?_⟩⟩
  · rw [norm_sub,a,w,axis_dot h]
    linarith only [e,l,ex,sq_nonneg δ]
  rw [norm_sub,b,q,quarter_dot]
  linarith only [k,f,ex,ey]

#print axioms almost
end TriangleTree.Blade.Joint.Error
