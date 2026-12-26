import SolverDeformMatrix

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped NNReal Classical
open Metric Set
set_option maxHeartbeats 240000

open SaddleShell (volume)

def basis (t : ℝ) : Point :=
  (t*(t-2)*(t-3)/2, -(t*(t-1)*(t-3))/2, t*(t-1)*(t-2)/6)

def curve (a b c d : Point) (t : ℝ) := affine a b c d (basis t)

theorem knots (a b c d : Point) :
    curve a b c d 0 = a ∧ curve a b c d 1 = b ∧
    curve a b c d 2 = c ∧ curve a b c d 3 = d := by
  norm_num [curve,affine,basis]

theorem vandermonde (x y z w : ℝ) :
    orient (basis x) (basis y) (basis z) (basis w) =
    (y-x)*(z-x)*(w-x)*(z-y)*(w-y)*(w-z)/12 := by
  simp only [orient,basis,volume,Prod.fst_sub,Prod.snd_sub]
  ring

theorem curve_ok {a b c d : Point} (e : orient a b c d ≠ 0) {x y z w : ℝ}
    (xy : y ≠ x) (xz : z ≠ x) (xw : w ≠ x) (yz : z ≠ y) (yw : w ≠ y) (zw : w ≠ z) :
    orient (curve a b c d x) (curve a b c d y) (curve a b c d z) (curve a b c d w) ≠ 0 := by
  unfold curve
  rw [oriented,vandermonde]
  exact mul_ne_zero e (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr xy) (sub_ne_zero.mpr xz))
    (sub_ne_zero.mpr xw)) (sub_ne_zero.mpr yz)) (sub_ne_zero.mpr yw))
    (sub_ne_zero.mpr zw)) (by norm_num))

#print axioms knots
#print axioms curve_ok
end TriangleTree.Deform
