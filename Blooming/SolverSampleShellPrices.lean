import SolverSampleShellWrite
import SolverBookHingeGap
import SolverSmallVolume

noncomputable section
namespace TriangleTree.Book.Jacket
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
variable {X : Type} {s : X → Word} {μ c R g : X → ℝ}

theorem reserveGap_read (a : Scalar s μ) (b : Scalar s c) :
    Scalar s (fun x => reserveGap (μ x) (c x)) := by
  have t := (a.pow 10).pow 2
  exact SmallTest.min_read (t.div (Scalar.numeral s 4)) (SmallTest.min_read
    ((a.pow 10).div (a.pow 2)) ((b.mul t).div (Scalar.numeral s 38)))

theorem endPrice_read (a : Scalar s μ) (b : Scalar s R) (h : Scalar s g) :
    Scalar s (fun x => endPrice (μ x) (R x) (g x)) :=
  ((Gauge.force_read a b).mul (reserveGap_read a (Gauge.rate_read a b h))).div
    (Scalar.numeral s 16)

theorem endPrice_positive {μ R g : ℝ} (a : μ ∈ Set.Ioo (0:ℝ) (1/100)) (b : 0 < R) (h : 0 < g) :
    0 < endPrice μ R g :=
  div_pos (mul_pos (Gauge.force_pos a R) (reserveGap_pos a.1 (Gauge.positive a b h))) (by norm_num)

#print axioms reserveGap_read
#print axioms endPrice_read
end TriangleTree.Book.Jacket
