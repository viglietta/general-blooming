import SolverContactRadius
import SolverBoundaryStationaryTop

namespace FiniteDrawing.FiniteZero.ContactRadius
open Set Filter Topology Thom
open Bridge.Workspace.Extremum (twoValue ValueGap zero_everywhere)
noncomputable section

abbrev Coefficients := ℕ → ℕ → ℕ → ℝ

def equation (n N D : ℕ) (Q : Coefficients) (t u v : ℝ) :=
  value n (fun i => twoValue N D (Q i) t v) u

variable {n N D i b : ℕ} {Q : Coefficients} {R S δ : ℝ}

structure Cuts (n N D i b : ℕ) (Q : Coefficients) (R S δ : ℝ) : Prop where
  top : i ≤ n
  above : ∀ j, i < j → j ≤ n → ∀ t v, twoValue N D (Q j) t v = 0
  low : b ≤ N
  below : ∀ j < b, ∀ l ≤ D, Q i j l = 0
  clear : ∀ t ≥ R, value D (Q i b) t ≠ 0
  positive : 0 < δ
  small : ∀ v, 0 < v → v < δ → twoValue N D (Q i) R v ≠ 0
  cross : ∀ u ≥ S, equation n N D Q R u δ ≠ 0

namespace Cuts
variable (H : Cuts n N D i b Q R S δ)
include H

theorem limit_equation {g : ℝ → ℝ} {t v : ℝ} (lim : Tendsto g atTop (𝓝 v))
    (law : ∀ u ≥ S, equation n N D Q t u (g u) = 0) :
    twoValue N D (Q i) t v = 0 := by
  let c (z : ℝ) (j : ℕ) := twoValue N D (Q j) t z
  let L := {w : ℝ × ℝ | 0 < w.2 ∧ equation n N D Q t w.2⁻¹ w.1 = 0}
  have cont (j) : Continuous (fun z => c z j) := value_cont _ _
  have inv : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hit : (v,(0 : ℝ)) ∈ closure L := by
    apply mem_closure_of_tendsto (lim.prodMk_nhds inv)
    filter_upwards [eventually_ge_atTop S,eventually_gt_atTop (0 : ℝ)] with u hu pos
    refine ⟨inv_pos.mpr pos,?_⟩
    change equation n N D Q t ((u⁻¹)⁻¹) (g u) = 0
    rw [inv_inv]
    exact law u hu
  exact Boundary.leading c cont H.top (fun z j lt le => H.above j lt le t z)
    (S:=L) (fun _ h => h.1) (fun _ h => h.2) hit

theorem persist {f : ℝ → ℝ} (cf : ContinuousOn f (Ici R)) (pos : ∀ t ≥ R, 0 ≤ f t)
    (law : ∀ t ≥ R, twoValue N D (Q i) t (f t) = 0)
    (hit : ∃ t ≥ R, f t = 0) : f R = 0 := by
  let V (t v : ℝ) := 0 ≤ v ∧ twoValue N D (Q i) t v = 0
  have gaps (t) (ht : t ∈ Ici R) : ValueGap V t := by
    obtain ⟨d,dp,near⟩ := Sweep.two_gap_at H.low H.below (H.clear t ht)
    refine ⟨d,dp,?_⟩
    filter_upwards [near] with u hu
    rintro v ⟨nn,eq⟩ ne
    rw [abs_of_nonneg nn]
    exact le_of_not_gt fun lt => hu v (lt_of_le_of_ne nn (Ne.symm ne)) lt eq
  obtain ⟨t,ht,z⟩ := hit
  exact zero_everywhere isPreconnected_Ici cf gaps
    (fun u h => ⟨pos u h,law u h⟩) (show t ∈ Ici R from ht) z R (Set.mem_Ici.mpr le_rfl)

theorem threshold {g : ℝ → ℝ} (cg : ContinuousOn g (Ici S))
    (lim : Tendsto g atTop (𝓝 0))
    (law : ∀ u ≥ S, equation n N D Q R u (g u) = 0) : g S < δ := by
  by_contra! high
  obtain ⟨t,ht,lt⟩ := ((eventually_ge_atTop S).and
    (lim.eventually (gt_mem_nhds H.positive))).exists
  obtain ⟨u,hu,eq⟩ := intermediate_value_Icc' ht
    (cg.mono (show Icc S t ⊆ Ici S from fun _ h => h.1))
    (show δ ∈ Icc (g t) (g S) from ⟨le_of_lt (show g t < δ from lt),high⟩)
  apply H.cross u hu.1
  rw [← eq]
  exact law u hu.1

theorem finite_test {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (cf : ContinuousOn f (Ici R)) (cg : ContinuousOn (g R) (Ici S))
    (pos : ∀ t ≥ R, 0 ≤ f t) (le : f R ≤ g R S)
    (lim : ∀ t ≥ R, Tendsto (g t) atTop (𝓝 (f t)))
    (law : ∀ t ≥ R, ∀ u ≥ S, equation n N D Q t u (g t u) = 0) :
    (∃ t ≥ R, f t = 0) ↔ g R S < δ := by
  have top (t) (ht : R ≤ t) := H.limit_equation (lim t ht) (law t ht)
  constructor
  · intro hit
    have zero := H.persist cf pos top hit
    have l := lim R le_rfl
    rw [zero] at l
    exact H.threshold cg l (law R le_rfl)
  · intro lt
    refine ⟨R,le_rfl,?_⟩
    by_contra ne
    exact H.small _ (lt_of_le_of_ne (pos R le_rfl) (Ne.symm ne))
      (le.trans_lt lt) (top R le_rfl)

end Cuts
#print axioms Cuts.limit_equation
#print axioms Cuts.finite_test
end
end FiniteDrawing.FiniteZero.ContactRadius
