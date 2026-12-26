import SolverSmallSafe
import SolverBookReleaseLift

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
variable {X : Type} {s : X → Word} {f : X → ℝ}

open Book.Development
variable {A D B M c g d : X → ℝ} {n : X → ℕ}

theorem axis_read (a : Scalar s A) :
    Scalar s (fun x => axisFee (A x) 1) :=
  ((Scalar.numeral s 8).mul (Scalar.one s)).div a

theorem angle_read (a : Scalar s A) (u : Scalar s D) (b : Scalar s B) :
    Scalar s (fun x => angleFee (A x) (D x) (B x) 1) :=
  (axis_read a).add ((Scalar.numeral s 4).mul
    ((((Scalar.numeral s 48).mul (Scalar.one s)).mul b).div u))

theorem shift_read (a : Scalar s A) (u : Scalar s D) (b : Scalar s B) (w : Count s n) :
    Scalar s (fun x => Tolerance.cost (A x) (D x) (B x) 1 (n x)) := by
  have t := Scalar.numeral s 2
  have r := Scalar.natural w
  have y := b.add (((t.mul r).add (Scalar.one s)).mul b)
  have i := (Scalar.numeral s 3).mul ((t.mul (Scalar.one s)).add
    ((t.mul (axis_read a)).mul y))
  exact (t.mul (Scalar.one s)).add
    (r.mul (i.add ((t.mul (t.mul (angle_read a u b))).mul y)))

theorem speed_read (a : Scalar s A) (u : Scalar s D) (b : Scalar s B) (m : Scalar s M) :
    Scalar s (fun x => speedFee (A x) (D x) (B x) 1 (M x)) :=
  (((Scalar.numeral s 4).mul (Scalar.one s)).add
    ((((Scalar.numeral s 16).mul (Scalar.one s)).mul ((Scalar.numeral s 2).mul b)).div a)).mul
    ((((Scalar.numeral s 8).mul b).mul m).div u)

#print axioms shift_read
#print axioms speed_read

end TriangleTree.SmallTest
