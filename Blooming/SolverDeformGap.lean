import SolverDeformMass

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped NNReal Classical
open Metric Set
set_option maxHeartbeats 240000

variable {α : Type} [Fintype α] {K : Set (Set α)} {d : ℝ}
  {u v : α → ℝ} {p q : α → Point}

def Gap (K : Set (Set α)) (p : α → Point) (d : ℝ) : Prop :=
  ∀ u v, Allowed K u → Allowed K v → Apart u v → total u = 1 → total v = 1 →
    d ≤ dist (place p u) (place p v)

theorem Allowed.unit (h : Allowed K u) (a : 0 < total u) :
    Allowed K ((total u)⁻¹ • u) ∧ total ((total u)⁻¹ • u) = 1 := by
  obtain ⟨s,hs,e⟩ := h.localize
  refine ⟨⟨fun i => mul_nonneg (inv_pos.mpr a).le (h.pos i),s,hs,fun i hi => ?_⟩,?_⟩
  · simp only [Pi.smul_apply,e i hi,smul_zero]
  simp only [total,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  exact inv_mul_cancel₀ a.ne'

theorem scaled (p : α → Point) (u : α → ℝ) (c : ℝ) :
    place p (c • u) = c • place p u := by
  simp only [place, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem Gap.homogeneous (g : Gap K p d) (h : Allowed K u) (k : Allowed K v)
    (r : Apart u v) (a : total u = total v) :
    d * total u ≤ ‖place p u - place p v‖ := by
  have m : 0 ≤ total u := Finset.sum_nonneg (fun i _ => h.pos i)
  rcases m.eq_or_lt with e|e
  · rw [← e,mul_zero]
    exact norm_nonneg _
  have b := h.unit e
  have c := k.unit (a ▸ e)
  have w : Apart ((total u)⁻¹ • u) ((total v)⁻¹ • v) := by
    intro i
    rcases r i with t|t
    · exact .inl (by simp [t])
    exact .inr (by simp [t])
  have t := g _ _ b.1 c.1 w b.2 c.2
  rw [dist_eq_norm,scaled,scaled,← a,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr e),inv_mul_eq_div] at t
  exact (le_div_iff₀ e).mp t

theorem Gap.compare (g : Gap K p d) (h : Allowed K u) (k : Allowed K v)
    (a : total u = total v) (small : ∀ i, ‖q i‖ ≤ d/4) :
    dist (place q u) (place q v) ≤ (1/2 : ℝ) * dist (place p u) (place p v) := by
  have e := total_rem a
  have t := g.homogeneous (h.reduce k) (k.reduce h) reduced e
  rw [dist_eq_norm,dist_eq_norm,← place_rem q,← place_rem p]
  refine (norm_sub_le _ _).trans ?_
  have x := place_limit (h.reduce k) small
  have y := place_limit (k.reduce h) small
  rw [← e] at y
  linarith only [x,y,t]

#print axioms Gap.homogeneous
#print axioms Gap.compare
end TriangleTree.Deform
