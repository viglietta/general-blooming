import SolverTriangularSerialWingOrderReads
import SolverTriangularSerialWingNumbers

noncomputable section
namespace TriangleTree.Comparisons.Wing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 512

open Pattern Bridge
open Serial (Listed Layout labels list code nodup total Reads Policy)
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

theorem init_read (h : Computes s (fun x => NCLWord.encode (I x)))
    {i : ∀ x, Small (links (I x))} (u : Count s (fun x => (i x).val)) :
    Computes s (fun x => code (init (I x) (i x))) := by
  let C := labels (fun x => A (I x))
  have c := orderL_read (h.weaken C) (i:=fun y => y.2) (Computes.inner s C)
  apply recover (Serial.board h).1 (fun x => init (I x) (i x))
  apply (Flag.eq c (u.weaken C)).iff
  intro y
  have eq := init_order (I y.1) (i y.1)
  exact ⟨fun e => (orderL (I y.1)).injective (Fin.ext (e.trans eq.symm)),
    fun e => (congrArg (fun node => (orderL (I y.1) node).val) e).trans eq⟩

theorem target_read (h : Computes s (fun x => NCLWord.encode (I x)))
    {j : ∀ x, Large (links (I x))} (u : Computes s (fun x => code (j x))) :
    Computes s (fun x => code (target (I x) (j x))) := by
  let C := labels (fun x => B (I x))
  have z := numbered (j:=j) (links_read h) u
  have c := orderR_read (h.weaken C) (i:=fun y => y.2) (Computes.inner s C)
  apply recover (Serial.board h).2.1 (fun x => target (I x) (j x))
  apply (Flag.eq c (z.weaken C)).iff
  intro y
  have eq := target_order (I y.1) (j y.1)
  exact ⟨fun e => (orderR (I y.1)).injective (Fin.ext (e.trans eq.symm)),
    fun e => (congrArg (fun node => (orderR (I y.1) node).val) e).trans eq⟩

#print axioms init_read

#print axioms target_read

end TriangleTree.Comparisons.Wing
