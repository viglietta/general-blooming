import SolverTriangularSerialWingOrder

noncomputable section
namespace TriangleTree.Comparisons.Wing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 120000
set_option synthInstance.maxSize 512

open Pattern Bridge
open Serial (Listed Layout labels list code nodup total Reads Policy)
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

theorem numbered {j : ∀ x, Large (n x)}
    (h : Count s n) (u : Computes s (fun x => code (j x))) :
    Count s (fun x => (finSumFinEquiv (j x)).val) := by
  let X := fun x => Small (n x)
  let Y := fun _ : Ω => Fin 18
  have a : Count (Computes.extend s (labels Y)) (fun y => n y.1 + 1) :=
    (Count.add h (Count.const s 1)).weaken (labels Y)
  have b : Count (Computes.extend s (labels Y)) (fun y => y.2.val) :=
    Computes.inner s (labels Y)
  exact Serial.readSum (A:=X) (B:=Y) (v:=j) u (fun _ i => ones (finSumFinEquiv i).val)
    (Computes.inner s (labels X)) (a.add b)

#print axioms numbered

end TriangleTree.Comparisons.Wing
