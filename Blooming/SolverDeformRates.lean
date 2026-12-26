import SolverDeformGap

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped NNReal Classical
open Metric Set
set_option maxHeartbeats 240000

variable {L M c η t : ℝ}
theorem change (x y p q a b u v : Point) (m : L ≤ 1) (l : 0 ≤ L)
    (nom : c*t ≤ dist p q)
    (speed : dist p x ≤ M*t) (speed' : dist q y ≤ M*t)
    (h : dist (a-x) (b-y) ≤ L * dist x y)
    (s : dist (u-a) (p-x) ≤ η*t) (r : dist (v-b) (q-y) ≤ η*t) :
    ((1-L)*c-2*L*M-2*η)*t ≤ dist u v := by
  have B : dist x y ≤ M*t + dist p q + M*t := by
    rw [dist_comm p x] at speed
    linarith only [speed,speed',dist_triangle x p q,dist_triangle x q y]
  have C : dist ((a-x)-(b-y)) ((u-p)-(v-q)) ≤ η*t+η*t := by
    rw [dist_comm,dist_eq_norm,show ((u-p)-(v-q))-((a-x)-(b-y)) =
      ((u-a)-(p-x))-((v-b)-(q-y)) by abel]
    rw [dist_eq_norm] at s r
    exact (norm_sub_le _ _).trans (add_le_add s r)
  have D : dist (a-x) (b-y) ≤ L * (M*t + dist p q + M*t) :=
    h.trans (mul_le_mul_of_nonneg_left B l)
  have G : dist p q ≤ dist u v + dist (a-x) (b-y) + (η*t+η*t) := by
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm]
    rw [dist_eq_norm] at C
    have z : p-q = ((u-v)-((a-x)-(b-y))) + (((a-x)-(b-y))-((u-p)-(v-q))) := by abel
    rw [z]
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) C)
  linarith only [G,D,mul_le_mul_of_nonneg_left nom (sub_nonneg.mpr m)]

#print axioms change
end TriangleTree.Deform
