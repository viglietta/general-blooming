import SolverSampleChartRead
import SolverBookDyadic
import SolverWingTuning

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing Book.Attach
open scoped Classical
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

namespace Canonical

open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open TriangleTree.Scale
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
  {f g : Ω → ℝ} {i j : Ω → ℕ}

theorem readMin (a : Scalar s f) (b : Scalar s g) :
    Scalar s (fun x => min (f x) (g x)) := by
  apply (((a.add b).sub ((a.sub b).pow 2).sqrt).div (Scalar.numeral s 2)).change
  intro x
  rw [Real.sqrt_sq_eq_abs]
  rcases le_total (f x) (g x) with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
  ring

theorem readMax (a : Scalar s f) (b : Scalar s g) :
    Scalar s (fun x => max (f x) (g x)) := by
  apply (readMin a.neg b.neg).neg.change
  intro x
  rcases le_total (f x) (g x) with h|h
  · rw [min_eq_right (neg_le_neg h),neg_neg,max_eq_right h]
  rw [min_eq_left (neg_le_neg h),neg_neg,max_eq_left h]

theorem twice_read (a : Scalar s f) : Scalar s (fun x => twice (f x)) :=
  let b := (Scalar.numeral s 2).mul a
  b.add b

#print axioms readMin
#print axioms readMax
end Canonical
end TriangleTree.Crossing
