import SolverSmallFree
import SolverSmallScalar

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
variable {X : Type} {s : X → Word} {f : X → ℝ}

open LeanCanny.ETR
variable {k : ℕ} {z : X → Fin k → ℝ}
    (h : ∀ i, Scalar s (fun x => z x i))

include h in
theorem param (j : ℕ) : Scalar s (fun x => Formula.extend (z x) j) := by
  by_cases t : j < k
  · simpa only [Formula.extend,dite_eq_left t] using h ⟨j,t⟩
  simpa only [Formula.extend,dite_eq_right t] using Scalar.zero s

include h in
theorem coefficient (M : ℕ) (c : Polar.Table) (a b i : ℕ) :
    Scalar s (fun x => sectionAt 1 M c a b (z x) i) := by
  unfold sectionAt
  apply series
  intro j
  apply (intCost s _).mul
  unfold Polar.mon
  apply product
  exact fun l => (param h l).pow _

theorem toll {g : X → ℕ → ℝ} (u : ∀ i, Scalar s (fun x => g x i)) (m : ℕ) :
    Scalar s (fun x => cost m (g x)) := by
  unfold cost
  apply series
  exact fun i => (absolute (u i)).add (absolute ((Scalar.one s).div (u i)))

include h in
theorem write (M N : ℕ) (c : Polar.Table) :
    Scalar s (fun x => safe M N c (z x)) := by
  have u : Scalar s (fun x => price M N c (z x)) := by
    unfold price
    apply series
    intro a
    apply series
    exact fun b => toll (coefficient h M c a b) M
  exact (Scalar.one s).div ((Scalar.one s).add (u.pow 2))

#print axioms write
end TriangleTree.SmallTest
