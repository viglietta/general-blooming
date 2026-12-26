import SolverDeformCubic

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped NNReal Classical
open Metric Set
set_option maxHeartbeats 240000

namespace Cubic
variable {a b c d s : ℝ}

theorem avoids (p : 0 < s) (h : s * cost a b c d < 1)
    (endpt : a+1*(b+1*(c+1*d)) ≠ 0) :
    a+s*(b+s*(c+s*d)) ≠ 0 := by
  have r := smaller p h
  have A : |a⁻¹| ≤ size a⁻¹ b⁻¹ c⁻¹ d⁻¹ ∧
      |b⁻¹| ≤ size a⁻¹ b⁻¹ c⁻¹ d⁻¹ ∧ |c⁻¹| ≤ size a⁻¹ b⁻¹ c⁻¹ d⁻¹ := by
    unfold size
    refine ⟨?_,?_,?_⟩ <;> linarith only [abs_nonneg a⁻¹,abs_nonneg b⁻¹,abs_nonneg c⁻¹,abs_nonneg d⁻¹]
  intro z
  have za := head (y:=b+s*(c+s*d)) p h A.1 (by
    unfold size
    linarith only [tail_bound b c d p r,abs_nonneg a]) z
  rw [za,zero_add] at z
  have y := (mul_eq_zero.mp z).resolve_left p.ne'
  have zb := head (y:=c+s*d) p h A.2.1 (by
    have k := tail_bound c d 0 p r
    simp only [mul_zero,add_zero,abs_zero] at k
    unfold size
    linarith only [k,abs_nonneg a,abs_nonneg b]) y
  rw [zb,zero_add] at y
  have x := (mul_eq_zero.mp y).resolve_left p.ne'
  have zc := head (y:=d) p h A.2.2 (by
    unfold size
    linarith only [abs_nonneg a,abs_nonneg b,abs_nonneg c]) x
  rw [zc,zero_add] at x
  exact endpt (by simp [za,zb,zc,(mul_eq_zero.mp x).resolve_left p.ne'])

#print axioms avoids
end Cubic
end TriangleTree.Deform
