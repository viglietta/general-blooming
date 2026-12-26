import SolverBoundaryStationary

namespace FiniteDrawing.FiniteZero.Boundary
open Filter Topology Set Metric
noncomputable section

variable {P κ ι : Type} [Fintype κ] [Fintype ι]

def inner (G : P → ℝ → ℝ → ℝ) (y : ℝ) :=
  {w : P × ℝ | 0 < w.2 ∧ G w.1 w.2⁻¹ y = 0}

def outer [TopologicalSpace P] (G : P → ℝ → ℝ → ℝ) :=
  {w : P × ℝ | 0 < w.2 ∧ (w.1,(0 : ℝ)) ∈ closure (inner G w.2⁻¹)}

theorem inner_limit [TopologicalSpace P]
    (F : P → (ι → ℝ) → ℝ) (d : ℕ) (g : P → (ι → ℝ) → ι → ℝ)
    (grad : Partials F g) (G : P → ℝ → ℝ → ℝ)
    (rel : ∀ p t x y, System F d g p t x y → G p t y = 0)
    {p : P} {y : ℝ} (lim : (p,(0 : ℝ)) ∈ closure (events F d (y^(2*d+1)))) :
    (p,(0 : ℝ)) ∈ closure (inner G y) := by
  let φ : P × ℝ → P × ℝ := fun w => (w.1,weight d * w.2)
  have cont : Continuous φ := continuous_fst.prodMk (continuous_const.mul continuous_snd)
  have sub : MapsTo φ (events F d (y^(2*d+1))) (inner G y) := by
    rintro ⟨a,ε⟩ e
    obtain ⟨x,hx⟩ := event_system F d g grad e
    exact ⟨mul_pos (weight_pos d) e.1,rel _ _ _ _ hx⟩
  simpa only [φ,mul_zero] using sub.closure cont lim

variable (F : (κ → ℝ) → (ι → ℝ) → ℝ) (d : ℕ) (g : (κ → ℝ) → (ι → ℝ) → ι → ℝ)
    (cf : Continuous (fun w : (κ → ℝ) × (ι → ℝ) => F w.1 w.2))
    (pos : ∀ t x, 0 ≤ F t x) (grad : Partials F g)
    (G : (κ → ℝ) → ℝ → ℝ → ℝ)
    (rel : ∀ p t x y, System F d g p t x y → G p t y = 0)
include cf pos grad rel

theorem frontier_relation {p : κ → ℝ} (front : p ∈ frontier (feasible F)) :
    (p,(0 : ℝ)) ∈ closure (outer G) := by
  apply Metric.mem_closure_iff.mpr
  intro r hr
  obtain ⟨C,hC⟩ := nearby_limits F d cf pos front (half_pos hr)
  let y := max (max 1 C) (r/2)⁻¹
  have big : 1 ≤ y := (le_max_left ..).trans (le_max_left ..)
  have yp : 0 < y := zero_lt_one.trans_le big
  have small : y⁻¹ ≤ r/2 := by
    rw [← inv_inv (r/2)]
    exact (inv_le_inv₀ yp (inv_pos.mpr (half_pos hr))).mpr (le_max_right ..)
  have enough : C ≤ y^(2*d+1) :=
    ((le_max_right ..).trans (le_max_left ..)).trans (le_self_pow₀ big (Nat.succ_ne_zero _))
  obtain ⟨a,ha,lim⟩ := hC (y^(2*d+1)) enough
  refine ⟨(a,y⁻¹),⟨inv_pos.mpr yp,?_⟩,?_⟩
  · simpa only [inv_inv] using inner_limit F d g grad G rel lim
  · rw [dist_comm,Prod.dist_eq,max_lt_iff]
    refine ⟨(mem_closedBall.mp ha).trans_lt (half_lt_self hr),?_⟩
    change Dist.dist y⁻¹ (0 : ℝ) < r
    rw [Real.dist_eq,sub_zero,abs_of_pos (inv_pos.mpr yp)]
    exact small.trans_lt (half_lt_self hr)

#print axioms inner_limit
#print axioms frontier_relation

end
end FiniteDrawing.FiniteZero.Boundary
