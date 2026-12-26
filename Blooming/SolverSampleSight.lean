import SolverSampleGround
import SolverFanReach

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open SaddleMount
open Pair (abs_prod)

structure Sight (r u : ℝ) (x : V) : Prop where
  front : 1 ≤ r^40*x.y
  back : r^40*x.y ≤ 2
  along : |u-r^40*x.y| ≤ 2*r^20
  rise : |r^40*x.z| ≤ 4*r^10

structure Inclined (r a b : ℝ) (x : V) : Prop where
  offset : |a| ≤ r^10
  grade : |b| ≤ 1
  axis : x.x = a*x.y+b*x.z

variable {r u a b : ℝ} {x y : V}

theorem Sight.positive (e : Sight r u x) : 0 < x.y :=
  pos_of_mul_pos_right (zero_lt_one.trans_le e.front) (by positivity : 0 ≤ r^40)

theorem Sight.climb (e : Sight r u x) : |x.z / x.y| ≤ 4*r^10 := by
  have p := zero_lt_one.trans_le e.front
  have k : r^40 ≠ 0 := by
    intro k
    rw [k,zero_mul] at p
    exact lt_irrefl _ p
  have a : x.z / x.y = (r^40*x.z)/(r^40*x.y) :=
    (mul_div_mul_left _ _ k).symm
  rw [a,abs_div,abs_of_pos p]
  exact (div_le_self (abs_nonneg _) e.front).trans e.rise

theorem Sight.reach (e : Sight r u x) (g : Inclined r a b x) :
    Blade.Reach (sm ((1/r^40)⁻¹) x) r u 10 := by
  have h : |r^40*x.y| ≤ 2 := (abs_of_pos (zero_lt_one.trans_le e.front)).trans_le e.back
  rw [one_div,inv_inv]
  simp only [sm]
  refine ⟨by linarith only [e.front],⟨by norm_num,?_⟩,⟨by norm_num,?_⟩,⟨by norm_num,?_⟩⟩
  · rw [g.axis,show r^40*(a*x.y+b*x.z) = a*(r^40*x.y) + b*(r^40*x.z) by ring]
    apply (abs_add_le _ _).trans
    linarith only [abs_prod g.offset h,abs_prod g.grade e.rise,show 0 ≤ r^10 by positivity]
  · linarith only [e.rise,show 0 ≤ r^10 by positivity]
  linarith only [e.along,show 0 ≤ r^20 by positivity]

theorem Inclined.width (e : Inclined r a b x) (f : Inclined r a b y)
    (p : 0 < x.y) (q : 0 < y.y) :
    |y.x/y.y - x.x/x.y| ≤ |y.z/y.y - x.z/x.y| := by
  rw [e.axis,f.axis,add_div,add_div,mul_div_cancel_right₀ _ q.ne',
    mul_div_cancel_right₀ _ p.ne',add_sub_add_left_eq_sub,mul_div_assoc,mul_div_assoc,
    ← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) e.grade

#print axioms Sight.reach
#print axioms Inclined.width

end TriangleTree.FanSample
