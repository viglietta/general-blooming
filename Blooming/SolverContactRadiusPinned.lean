import SolverTriangularPinned
import SolverAxisSample

namespace Bridge.Workspace.Triangular.LocalAxis
open LeanCanny.ETR FiniteDrawing.FiniteZero Set
open SectionTerms (locus onVector)
open BoxCut (face projectTo)
noncomputable section

variable {n k : ℕ}

def pinnedCost (le : k ≤ n) (P h : Term) (z : Fin k → ℝ) (v : ℝ) (y : Fin n → ℝ) :=
  Param.sliceCost n P h v y + ∑ i : Fin k, (y ⟨i.val,i.isLt.trans_le le⟩ - z i)^2

theorem pinned_zero (le : k ≤ n) (P h : Term) (z : Fin k → ℝ) (v : ℝ) (y : Fin n → ℝ) :
    pinnedCost le P h z v y = 0 ↔
      y ∈ Sweep.fiber (face (locus n P) le z) (onVector n h) v := by
  have nn : 0 ≤ Param.sliceCost n P h v y := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [pinnedCost,add_eq_zero_iff_of_nonneg nn (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_sq_eq_zero_iff]
  have test : Param.sliceCost n P h v y = 0 ↔ y ∈ Sweep.fiber (locus n P) (onVector n h) v := by
    rw [← Param.slice_zero]
    rfl
  rw [test]
  simp [Sweep.fiber,face,funext_iff,projectTo,sub_eq_zero,and_assoc,and_comm]

theorem pinned_continuous (le : k ≤ n) (P h : Term) (z : Fin k → ℝ)
    {I : Set ℝ} {y : ℝ → Fin n → ℝ} (c : ContinuousOn y I) :
    ContinuousOn (fun v => pinnedCost le P h z v (y v)) I := by
  have ct (f : Term) := (SectionTerms.degree n f).continuous.comp_continuousOn c
  have test : ContinuousOn (fun v => Param.sliceCost n P h v (y v)) I :=
    ((ct P).pow _).add (((ct h).sub continuousOn_id).pow _)
  let term (i : Fin k) (w : Fin n → ℝ) := (w ⟨i.val,i.isLt.trans_le le⟩ - z i)^2
  have pin : Continuous (fun w => ∑ i, term i w) := continuous_finsetSum
    (f:=term) Finset.univ fun i _ =>
      ((show Continuous (fun w : Fin n → ℝ => w ⟨i.val,i.isLt.trans_le le⟩) from
        continuous_apply _).sub (continuous_const (y:=z i))).pow 2
  exact test.add (pin.comp_continuousOn c)

#print axioms pinned_zero
#print axioms pinned_continuous
end
end Bridge.Workspace.Triangular.LocalAxis
