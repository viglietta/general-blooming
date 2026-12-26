import SolverWingBalance

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Scale
namespace Station

def energy (r u w e f : ℝ) := mean w (u*e) (u*f) * r^44

theorem energy_bounds {r u w e f : ℝ} (p : 0 ≤ u) (q : u ≤ 2)
    (a : 0 ≤ w) (b : w ≤ 1) (c : 0 ≤ e) (d : e ≤ 10000) (g : 0 ≤ f) (l : f ≤ 10000) :
    0 ≤ energy r u w e f ∧ energy r u w e f ≤ 20000*r^44 := by
  have A : u*e ≤ 20000 :=
    (mul_le_mul q d c (by norm_num)).trans_eq (by norm_num)
  have B : u*f ≤ 20000 :=
    (mul_le_mul q l g (by norm_num)).trans_eq (by norm_num)
  have m := mean_bounds a b (mul_nonneg p c) (mul_nonneg p g) A B
  have h : 0 ≤ r^44 := by positivity
  exact ⟨mul_nonneg m.1 h,mul_le_mul_of_nonneg_right m.2 h⟩

theorem admissible {r Z F x : ℝ} (p : 0 < Z) (a : 0 ≤ F) (b : F ≤ 20000*r^44)
    (c : |x| ≤ 10000*r^44) :
    |Z*((F+x)/Z)| ≤ 30000*r^44 := by
  rw [mul_div_cancel₀ _ p.ne']
  exact (abs_add_le _ _).trans (by rw [abs_of_nonneg a]; linarith only [b,c])

theorem terminal {r q u e f : ℝ} (p : 0 < r) :
    (energy r u (weight q) e f - 5*r^44)/r^44 = gain q u e f - 5 := by
  have t : mean (weight q) (u*e) (u*f) = gain q u e f := by unfold mean gain; ring
  rw [energy,t,← sub_mul,mul_div_cancel_right₀ _ (pow_ne_zero 44 p.ne')]

theorem support {S F x y : ℝ} (p : 0 < S) :
    (F + (S*(x-y)/2 - S*x)) / S = F/S - (x+y)/2 ∧
    (F + (-S*y - S*(x-y)/2)) / S = F/S - (x+y)/2 := by
  constructor <;> field_simp <;> ring

#print axioms energy_bounds
end Station
end TriangleTree.Crossing
