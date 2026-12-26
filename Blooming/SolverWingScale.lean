import SolverWingMotion

noncomputable section
namespace TriangleTree
open SaddleKin
set_option maxHeartbeats 450000

namespace Scale

variable {r x y z a b : ℝ} {i j : ℕ}

structure Bound (r : ℝ) (i : ℕ) (a x : ℝ) : Prop where
  pos : 0 ≤ a
  size : |x| ≤ a * r ^ i

theorem Bound.weaken (u : Bound r i a x) (h : j ≤ i) (hr : 0 ≤ r) (hs : r ≤ 1) :
    Bound r j a x :=
  ⟨u.pos,u.size.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hr hs h) u.pos)⟩

theorem Bound.add (u : Bound r i a x) (v : Bound r i b y) : Bound r i (a+b) (x+y) := by
  refine ⟨add_nonneg u.pos v.pos,?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add u.size v.size)

theorem Bound.sub (u : Bound r i a x) (v : Bound r i b y) : Bound r i (a+b) (x-y) := by
  refine ⟨add_nonneg u.pos v.pos,?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add u.size v.size)

theorem Bound.mul (u : Bound r i a x) (v : Bound r j b y) : Bound r (i+j) (a*b) (x*y) := by
  refine ⟨mul_nonneg u.pos v.pos,?_⟩
  rw [abs_mul,pow_add,mul_mul_mul_comm a b]
  exact mul_le_mul u.size v.size (abs_nonneg _) ((abs_nonneg _).trans u.size)

theorem Bound.const (r : ℝ) (h : |x| ≤ a) : Bound r 0 a x :=
  ⟨(abs_nonneg _).trans h,by simpa using h⟩

theorem Bound.of_pos (h : 0 ≤ a) (q : 0 ≤ x) (u : x ≤ a * r^i) : Bound r i a x :=
  ⟨h,by rw [abs_of_nonneg q]; exact u⟩

theorem Bound.le (u : Bound r i a x) (h : |y| ≤ x) : Bound r i a y :=
  ⟨u.pos,h.trans ((le_abs_self _).trans u.size)⟩

theorem Bound.square (u : Bound r (i+i) a x) (h : y^2 ≤ x)
    (hr : 0 ≤ r) (hb : 0 ≤ b) (w : a ≤ b^2) : Bound r i b y := by
  refine ⟨hb,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [sq_abs,mul_pow,← pow_mul,mul_two]
  exact h.trans ((le_abs_self _).trans (u.size.trans
    (mul_le_mul_of_nonneg_right w (by positivity))))

#print axioms Bound.square
end Scale
end TriangleTree
