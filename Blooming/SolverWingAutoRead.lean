import SolverWingRateRead
import SolverWingAutomatic
import SolverBookQuota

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

theorem scalar (h : Computes s (fun x => NCLWord.encode (I x)))
    (q : Scalar s (fun x => quota (I x))) :
    Scalar s (fun x => parameter (I x)) := by
  have u := Serial.board h
  have e : Scalar s (fun x => error (quota (I x))) :=
    readMin (q.div (Scalar.numeral s 32)) ((Scalar.one s).div (Scalar.numeral s 512))
  exact readMin (radius_read h) (e.div (coefficient_read u.1.card u.2.1.card))

theorem chosen (h : Computes s (fun x => NCLWord.encode (I x))) :
    Scalar s (fun x => parameter (I x)) :=
  scalar h (Book.Output.quota_read h)

#print axioms chosen
end Canonical
end TriangleTree.Crossing
