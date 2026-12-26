import SolverSmallCombine

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

variable {ι J : Type}

theorem Poly.sum {F : J → (ι → ℝ) → ℝ} (h : ∀ j, Poly (F j)) (l : Finset J) :
    Poly (fun z => ∑ j ∈ l, F j z) := by
  induction l using Finset.induction_on with
  | empty => simpa using (Poly.zero (ι:=ι))
  | @insert j s a ih => simpa [Finset.sum_insert a] using (h j).add ih

theorem Test.every {P : J → (ι → ℝ) → Prop} (h : ∀ j, Test (P j)) (l : Finset J) :
    Test (fun z => ∀ j ∈ l, P j z) := by
  induction l using Finset.induction_on with
  | empty =>
    apply (Test.eqn (Poly.zero (ι:=ι))).change
    simp
  | @insert j s a ih =>
    apply ((h j).both ih).change
    intro z
    exact (Finset.forall_mem_insert j s (fun i => P i z)).symm

theorem Test.all_of [Fintype J] {P : J → (ι → ℝ) → Prop} (h : ∀ j, Test (P j)) :
    Test (fun z => ∀ j, P j z) := by
  apply (Test.every h univ).change
  simp

#print axioms Test.all_of

end TriangleTree.SmallTest
