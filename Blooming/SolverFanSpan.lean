import SolverFanProjective

noncomputable section
namespace TriangleTree.Blade
open Finset

variable {m : ℕ} {Q : Pose m} {b : Bool} {C : ℝ}

structure Slopes (Q : Pose m) (b : Bool) (C : ℝ) : Prop where
  bound : 0 ≤ C
  ahead : ∀ i ≤ m, 0 < (Q.ray b i).y
  width : ∀ i < m, |(Q.ray b (i+1)).x/(Q.ray b (i+1)).y -
    (Q.ray b i).x/(Q.ray b i).y| ≤ C
  climb : ∀ i < m, |(Q.ray b (i+1)).z/(Q.ray b (i+1)).y -
    (Q.ray b i).z/(Q.ray b i).y| ≤ C

theorem Slopes.chord (a : Slopes Q b C) (i : ℕ) (l : i < m) :
    Q.rays.fan.chord i ≤ 2*C := by
  have p := a.ahead i l.le
  have q := a.ahead (i+1) l
  exact le_of_sq_le_sq
    ((Q.ray_bound b i p q).trans (slope_bound q p (a.width i l) (a.climb i l)))
    (mul_nonneg (by norm_num) a.bound)

theorem Slopes.span (a : Slopes Q b C) : Q.rays.fan.span m ≤ m * (2*C) := by
  unfold Fan.span
  refine (sum_le_sum (s := range m) (g := fun _ => 2*C)
    (fun i l => a.chord i (mem_range.mp l))).trans_eq ?_
  simp

theorem Slopes.scaled {r H D : ℝ} (a : Slopes Q b (D*r^50)) (p : 0 < r)
    (h : m * (2*D) ≤ H) (z : 0 ≤ H) :
    Scale.Bound r 50 H (Q.rays.fan.span m) ∧
    Scale.Bound r 10 H ((1/r^40)*Q.rays.fan.span m) := by
  have k := a.span
  rw [← mul_assoc 2,← mul_assoc (m:ℝ)] at k
  have l := k.trans (mul_le_mul_of_nonneg_right h (pow_nonneg p.le 50))
  have g : 0 < 1/r^40 := by positivity
  refine ⟨Scale.Bound.of_pos z (Q.rays.fan.span_nonneg _) l,Scale.Bound.of_pos z
    (mul_nonneg g.le (Q.rays.fan.span_nonneg _)) ?_⟩
  exact (mul_le_mul_of_nonneg_left l g.le).trans_eq (by
    rw [show r^50 = r^40 * r^10 from pow_add r 40 10]
    field_simp)

end TriangleTree.Blade
