import SolverSamples
import SolverIDegree

namespace FiniteDrawing.FiniteZero
open Filter Topology

variable {ι : Type} {g : ι → (ι → ℝ) → ℝ} {D H : ℕ}

def double (g : ι → (ι → ℝ) → ℝ) (j : ι ⊕ ι) (x : ι ⊕ ι → ℝ) :=
  Sum.elim (fun i => g i (x ∘ Sum.inl)) (fun i => g i (x ∘ Sum.inr)) j

theorem IDegree.rename {κ : Type} {p : (ι → ℝ) → ℝ} (hp : IDegree D H p) (u : ι → κ) :
    IDegree D H (fun x : κ → ℝ => p (x ∘ u)) := by
  induction hp with
  | const => exact .const _
  | coord i => exact .coord (u i)
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | raise _ e h a => exact a.raise e h

theorem double_degree (hg : ∀ i, IDegree D H (g i)) (j : ι ⊕ ι) :
    IDegree D H (double g j) := by
  cases j with
  | inl i => exact (hg i).rename Sum.inl
  | inr i => exact (hg i).rename Sum.inr

theorem double_root {ε : ℝ} {x y : ι → ℝ} (hx : (ε,x) ∈ roots D g) (hy : (ε,y) ∈ roots D g) :
    (ε,Sum.elim x y) ∈ roots D (double g) := by
  refine ⟨hx.1,?_⟩
  rintro (i|i)
  · exact hx.2 i
  · exact hy.2 i

variable [Fintype ι] {x y : ι → ℝ}

theorem double_limit_of_degree (hg : ∀ i, Degree D (g i))
    (hx : x ∈ rootLimits D g) (hy : y ∈ rootLimits D g) :
    Sum.elim x y ∈ rootLimits D (double g) := by
  apply Metric.mem_closure_iff.mpr
  intro r hr
  have hit {z : ι → ℝ} (hz : z ∈ rootLimits D g) :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ w ∈ Metric.closedBall z (r/2), (ε,w) ∈ roots D g :=
    Fiber.eventual_hit (R:=roots D g) (fun _ h => h.1)
      (fun w _ hw => fiber_few hg w hw) hz (half_pos hr)
  have low : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < r := (gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,hε,⟨u,hu,ax⟩,⟨v,hv,ay⟩⟩ := (low.and ((hit hx).and (hit hy))).exists
  refine ⟨(ε,Sum.elim u v),double_root ax ay,?_⟩
  rw [dist_comm,Prod.dist_eq,max_lt_iff]
  constructor
  · change Dist.dist ε (0 : ℝ) < r
    rw [Real.dist_eq,sub_zero,abs_of_pos ax.1]
    exact hε
  · apply lt_of_le_of_lt _ (half_lt_self hr)
    have h := (half_pos hr).le
    rw [dist_pi_le_iff h]
    rintro (i|i)
    · exact (dist_pi_le_iff h).mp (Metric.mem_closedBall.mp hu) i
    · exact (dist_pi_le_iff h).mp (Metric.mem_closedBall.mp hv) i

theorem double_limit (hg : ∀ i, IDegree D H (g i))
    (hx : x ∈ rootLimits D g) (hy : y ∈ rootLimits D g) :
    Sum.elim x y ∈ rootLimits D (double g) :=
  double_limit_of_degree (fun i => (hg i).real) hx hy

#print axioms double_degree
#print axioms double_root
#print axioms double_limit
end FiniteDrawing.FiniteZero
