import SolverFanReach
import SolverFanBudget

noncomputable section
namespace TriangleTree.Blade
variable {m : ℕ} {Q : Pose m} {b : Bool} {r u D C H : ℝ}

structure Projected (Q : Pose m) (b : Bool) (r u D C H : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 1
  near : |u| ≤ 2
  large : 32 ≤ H
  scale : H*r^50 ≤ 1
  cap : u + H*r^20 ≤ 2
  lengths : D + (D*D+D*D) ≤ H
  count : m * (2*C) ≤ H
  reach : ∀ i ≤ m, Reach (Q.scaled b (1/r^40) i) r u D
  slopes : Slopes Q b (C*r^50)

theorem Projected.budget (a : Projected Q b r u D C H) :
    Budget Q r (1/r^40) u H := by
  have t := one_div_pos.mpr (pow_pos a.pos 40)
  have z : 0 ≤ H := (by norm_num : (0:ℝ) ≤ 32).trans a.large
  obtain ⟨span,width⟩ := a.slopes.scaled a.pos a.count z
  have k (i : Fin (m+1)) := scaled_radius (a.reach i.val (Nat.le_of_lt_succ i.isLt))
    t a.pos.le a.lengths a.cap
  exact ⟨a.pos,a.small,t,a.near,a.large,span,width,a.scale,
    fun i => (k i).1,fun i => (k i).2⟩

#print axioms Projected.budget
end TriangleTree.Blade
