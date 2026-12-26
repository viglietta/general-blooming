import SolverDeformQuad

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped NNReal Classical
open Metric Set
set_option maxHeartbeats 240000

variable {α : Type} {p q : α → Point} {s : ℝ}

def travel (p q : Point) := |(q-p).1| + |(q-p).2.1| + |(q-p).2.2|

theorem travel_bound (p q : Point) : ‖q-p‖ ≤ travel p q := by
  simp only [travel,Prod.norm_def,max_le_iff,Real.norm_eq_abs]
  refine ⟨?_,?_,?_⟩ <;>
    linarith only [abs_nonneg (q-p).1,abs_nonneg (q-p).2.1,abs_nonneg (q-p).2.2]

variable [Fintype α]
def budget (p q : α → Point) :=
  1 + (∑ i, Four.fee p q i) + ∑ i, travel (p i) (q i)

omit [Fintype α] in
theorem fee_pos (i : Four α) : 0 ≤ Four.fee p q i :=
  zero_le_one.trans (Cubic.one ..)

theorem travel_pos (p q : Point) : 0 ≤ travel p q :=
  (norm_nonneg _).trans (travel_bound p q)

theorem budget_bound (p q : α → Point) :
    0 < budget p q ∧ (∀ i, Four.fee p q i ≤ budget p q) ∧
    (∀ i, ‖q i-p i‖ ≤ budget p q) := by
  have f : 0 ≤ ∑ i, Four.fee p q i := Finset.sum_nonneg (fun i _ => fee_pos _)
  have t : 0 ≤ ∑ i, travel (p i) (q i) :=
    Finset.sum_nonneg (fun i _ => travel_pos _ _)
  unfold budget
  refine ⟨by linarith only [f,t],?_,?_⟩
  · intro i
    have h := Finset.single_le_sum (f:=Four.fee p q) (fun j _ => fee_pos j) (Finset.mem_univ i)
    linarith only [h,t]
  intro i
  have h := Finset.single_le_sum (f:=fun j => travel (p j) (q j)) (fun j _ => travel_pos _ _)
    (Finset.mem_univ i)
  linarith only [h,f,travel_bound (p i) (q i)]

#print axioms budget_bound
end TriangleTree.Deform
