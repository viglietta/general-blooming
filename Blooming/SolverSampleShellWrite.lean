import SolverSampleShellGauge
import SolverBookSlots

noncomputable section
namespace TriangleTree.Book.Jacket.Gauge
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
variable {X : Type} {s : X → Word} {μ R g : X → ℝ}

theorem angle_read (a : Scalar s μ) (b : Scalar s R) :
    Scalar s (fun x => angle (μ x) (R x)) :=
  (a.pow 2).div (((Scalar.numeral s 8).mul (b.pow 2)).add (a.pow 2))

theorem force_read (a : Scalar s μ) (b : Scalar s R) :
    Scalar s (fun x => force (μ x) (R x)) :=
  ((((a.pow 10).pow 2).pow 3).mul (angle_read a b)).div (Scalar.numeral s 100)

theorem arm_read (b : Scalar s R) (h : Scalar s g) :
    Scalar s (fun x => arm (R x) (g x)) :=
  h.div ((((Scalar.numeral s 8).mul b).add ((Scalar.numeral s 2).mul h)).add (Scalar.one s))

theorem rate_read (a : Scalar s μ) (b : Scalar s R) (h : Scalar s g) :
    Scalar s (fun x => rate (μ x) (R x) (g x)) :=
  (force_read a b).mul (arm_read b h)

theorem speed_read (s : X → Word) : Scalar s (fun _ => (2:ℝ)) :=
  Scalar.numeral s 2

#print axioms rate_read
#print axioms speed_read

end TriangleTree.Book.Jacket.Gauge
