import SolverFanShift

noncomputable section
namespace TriangleTree.Blade
open Scale
variable {m : ℕ} {r T u H : ℝ} {P Q : Pose m}

structure Budget (Q : Pose m) (r T u H : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 1
  time : 0 < T
  near : |u| ≤ 2
  large : 32 ≤ H
  span : Bound r 50 H (Q.rays.fan.span m)
  width : Bound r 10 H (T*Q.rays.fan.span m)
  scale : H*r^50 ≤ 1
  radius : ∀ i : Fin (m+1), Bound r 0 2 (Q.rays.r i.val / T)
  error : ∀ i : Fin (m+1), Bound r 20 H (u-Q.rays.r i.val / T)

theorem Budget.short (a : Budget Q r T u H) : Q.rays.fan.span m ≤ 1 :=
  (le_abs_self _).trans (a.span.size.trans a.scale)

theorem Budget.regime (a : Budget Q r T u H) (g : Rigid P Q)
    (b : P.cost T (r^44) ≤ 10000) (i : Fin (m+1)) :
    P.regime Q r T u H i := by
  obtain ⟨l,h⟩ := P.cost_box a.time.le (pow_pos a.pos 44) b m le_rfl
  refine ⟨a.pos,a.small,a.time,?_,a.span,a.width,Bound.of_pos (by norm_num) l h,?_⟩
  · rw [g.rays.radius]
    exact a.radius i
  · rw [g.rays.radius]
    exact a.error i

end TriangleTree.Blade
