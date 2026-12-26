import SolverBoundaryPerturbCross

namespace FiniteDrawing.FiniteZero.Boundary
open Filter Topology Set Metric
noncomputable section

variable {κ ι : Type} [Fintype κ] [Fintype ι]

theorem box_connected (p : κ → ℝ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (closedBall p r) := by
  have eq : closedBall p r = Set.pi Set.univ (fun i => Icc (p i - r) (p i + r)) := by
    ext x
    rw [mem_closedBall,dist_pi_le_iff hr.le]
    simp only [Real.dist_eq,abs_le,Set.mem_pi,Set.mem_univ,forall_const,Set.mem_Icc]
    exact forall_congr' fun i => by constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  rw [eq]
  exact isPreconnected_univ_pi fun _ => isPreconnected_Icc

variable (F : (κ → ℝ) → (ι → ℝ) → ℝ) (d : ℕ)
    (cf : Continuous (fun w : (κ → ℝ) × (ι → ℝ) => F w.1 w.2))
    (pos : ∀ t x, 0 ≤ F t x)
    {p : κ → ℝ} (front : p ∈ frontier (feasible F))

include cf pos front

theorem at_radius {r : ℝ} (hr : 0 < r) {a : κ → ℝ} (ha : a ∈ closedBall p r)
    {z : ι → ℝ} (zero : F a z = 0) {c : ℝ} (budget : penalty d z ≤ c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ t ∈ closedBall p r, (t,ε) ∈ events F d c := by
  rw [frontier_eq_closure_inter_closure] at front
  obtain ⟨q,bad,near⟩ := Metric.mem_closure_iff.mp front.2 r hr
  exact crossing F d cf pos (box_connected p hr) ha
    (mem_closedBall.mpr ((dist_comm q p).trans_le near.le)) zero bad budget

theorem feasible_frontier {z : ι → ℝ} (zero : F p z = 0)
    {c : ℝ} (budget : penalty d z ≤ c) :
    (p, (0 : ℝ)) ∈ closure (events F d c) := by
  apply Metric.mem_closure_iff.mpr
  intro r hr
  have near := at_radius F d cf pos front (half_pos hr)
    (mem_closedBall_self (half_pos hr).le) zero budget
  have small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < r := (gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,hε,t,ht,good⟩ := (small.and near).exists
  refine ⟨(t,ε),good,?_⟩
  rw [dist_comm,Prod.dist_eq,max_lt_iff]
  refine ⟨(mem_closedBall.mp ht).trans_lt (half_lt_self hr),?_⟩
  change Dist.dist ε (0 : ℝ) < r
  rwa [Real.dist_eq,sub_zero,abs_of_pos (show 0 < ε from good.1)]

theorem nearby_limits {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, ∀ c ≥ C, ∃ t ∈ closedBall p r, (t, (0 : ℝ)) ∈ closure (events F d c) := by
  obtain ⟨a,⟨z,zero⟩,near⟩ := Metric.mem_closure_iff.mp front.1 r hr
  have ha : a ∈ closedBall p r := mem_closedBall.mpr ((dist_comm a p).trans_le near.le)
  refine ⟨penalty d z,fun c budget => ?_⟩
  let M : Set (ℝ × (κ → ℝ)) := Prod.swap ⁻¹' events F d c
  obtain ⟨t,ht,lim⟩ := accumulation (M:=M) (isCompact_closedBall p r)
    (at_radius F d cf pos front hr ha zero budget)
  have sub : MapsTo Prod.swap M (events F d c) := fun _ h => h
  exact ⟨t,ht,sub.closure continuous_swap lim⟩

theorem all_frontier :
    (p, (0 : ℝ)) ∈ closure {w : (κ → ℝ) × ℝ | 0 < w.2 ∧
      (w.1, (0 : ℝ)) ∈ closure (events F d w.2⁻¹)} := by
  apply Metric.mem_closure_iff.mpr
  intro r hr
  obtain ⟨C,hC⟩ := nearby_limits F d cf pos front (half_pos hr)
  let c := max C (r/2)⁻¹
  have cp : 0 < c := (inv_pos.mpr (half_pos hr)).trans_le (le_max_right ..)
  have small : c⁻¹ ≤ r/2 := by
    rw [← inv_inv (r/2)]
    exact (inv_le_inv₀ cp (inv_pos.mpr (half_pos hr))).mpr (le_max_right ..)
  obtain ⟨t,ht,lim⟩ := hC c (le_max_left ..)
  refine ⟨(t,c⁻¹),⟨inv_pos.mpr cp,?_⟩,?_⟩
  · simpa only [inv_inv] using lim
  · rw [dist_comm,Prod.dist_eq,max_lt_iff]
    refine ⟨(mem_closedBall.mp ht).trans_lt (half_lt_self hr),?_⟩
    change Dist.dist c⁻¹ (0 : ℝ) < r
    rw [Real.dist_eq,sub_zero,abs_of_pos (inv_pos.mpr cp)]
    exact small.trans_lt (half_lt_self hr)

#print axioms feasible_frontier
#print axioms nearby_limits
#print axioms all_frontier

end
end FiniteDrawing.FiniteZero.Boundary
