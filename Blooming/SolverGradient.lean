import SolverSamples
import SolverAxes
import SolverDerivative

namespace FiniteDrawing.FiniteZero.Reciprocal
open Signs LeanCanny.ETR Set
variable (n : ℕ) (f : Formula)

def derivative (i : Index n f) :=
  Diff.term (slot n f i) (equation n (tests f))

noncomputable def rightSide (i : Index n f) (z : Index n f → ℝ) :=
  -(((2*limit f+2 : ℕ) : ℝ)⁻¹) * (derivative n f i).eval (env n f (unpack n f z))

theorem right_degree (i : Index n f) : Degree (2*limit f) (rightSide n f i) := by
  have h := Diff.degree (p:=equation n (tests f)) (v:=fun z => env n f (unpack n f z))
    (degree n f) (env_axis n f i)
  exact ((Degree.const _).mul h).raise (by omega)

theorem stationary_root :
    stationary (limit f) (polynomial n f) ⊆ roots (2*limit f) (rightSide n f) := by
  rintro ⟨ε,x⟩ h
  refine ⟨h.1,fun i => ?_⟩
  obtain ⟨q,c,e,w⟩ := Diff.divided (slot n f i) (equation n (tests f)) (env n f (unpack n f x))
  change ε * (x i)^(2*limit f+1) = rightSide n f i x
  unfold rightSide derivative
  rw [← e]
  exact critical_axis h i c (fun t => by unfold polynomial; rw [env_axis,w])

theorem root_equations (ε : ℝ) (x : Index n f → ℝ) :
    (ε,x) ∈ roots (2*limit f) (rightSide n f) ↔ 0 < ε ∧ ∀ i,
      ((2*limit f+2 : ℕ) : ℝ) * (ε * (x i)^(2*limit f+1)) +
        (derivative n f i).eval (env n f (unpack n f x)) = 0 := by
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  let c := ((2*limit f+2 : ℕ) : ℝ)
  have hc : c ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  change ε * (x i)^(2*limit f+1) = rightSide n f i x ↔ _
  rw [← mul_right_inj' hc, rightSide, ← mul_assoc c (-(c⁻¹)), mul_neg, mul_inv_cancel₀ hc, neg_mul,
    one_mul, eq_neg_iff_add_eq_zero]

noncomputable def sampleSet := candidates (polynomial n f) (2*limit f) (rightSide n f)

theorem sample_spec :
    (sampleSet n f).Finite ∧
    (sampleSet n f).ncard ≤ (2*limit f+1)^(n+(tests f).length) ∧
    sampleSet n f ⊆ {z | polynomial n f z = 0} ∧
    ∀ x ∈ {z | polynomial n f z = 0}, ∃ y ∈ sampleSet n f,
      JoinedIn {z | polynomial n f z = 0} y x := by
  simpa only [sampleSet,Index,Fintype.card_sum,Fintype.card_fin] using
    candidate_cover (degree n f) (fun _ => equation_nonneg _ _ _)
      (right_degree n f) (stationary_root n f)

#print axioms right_degree
#print axioms stationary_root
#print axioms root_equations
#print axioms sample_spec
end FiniteDrawing.FiniteZero.Reciprocal
