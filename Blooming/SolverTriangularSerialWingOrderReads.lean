import SolverTriangularSerialWingOrder

noncomputable section
namespace TriangleTree.Comparisons.Wing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512

open Pattern Bridge
open Serial (Listed Layout labels list code nodup total Reads Policy)
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

theorem orderL_read (h : Computes s (fun x => NCLWord.encode (I x)))
    {i : ∀ x, A (I x)} (u : Computes s (fun x => code (i x))) :
    Count s (fun x => (orderL (I x) (i x)).val) := by
  let C := labels (fun x => A (I x))
  have f : Listed s (fun x => A (I x)) := (Serial.board h).1
  exact tier_read (Y:=fun x => A (I x)) f (fun x => earlyL (I:=I x))
    (early_read (Ω:=Σ x, A (I x)) (s:=Computes.extend s C) (n:=fun y => n y.1)
      (I:=fun y => I y.1) (i:=fun y => y.2) (Computes.inner s C)) (i:=i) u

theorem orderR_read (h : Computes s (fun x => NCLWord.encode (I x)))
    {i : ∀ x, B (I x)} (u : Computes s (fun x => code (i x))) :
    Count s (fun x => (orderR (I x) (i x)).val) := by
  let C := labels (fun x => B (I x))
  have f : Listed s (fun x => B (I x)) := (Serial.board h).2.1
  exact tier_read (Y:=fun x => B (I x)) f (fun x j => ¬lateR (I:=I x) j)
    (late_read (Ω:=Σ x, B (I x)) (s:=Computes.extend s C) (n:=fun y => n y.1)
      (I:=fun y => I y.1) (i:=fun y => y.2) (Computes.inner s C)).neg (i:=i) u

#print axioms orderL_read
#print axioms orderR_read

end TriangleTree.Comparisons.Wing
