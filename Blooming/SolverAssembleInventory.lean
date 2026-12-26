import SolverAssembleActual
import SolverAssembleSerial
import SolverPairedFixed
import SolverPairedFlags

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity ConvexUnfolding SaddleShell SaddleShell.DividerMotion
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512
namespace Enumeration

set_option synthInstance.maxHeartbeats 100000
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {B : ∀ x, Model (I x)}

theorem stock (h : Platform s B) : Each s (fun x => actual (B x)) := by
  let T := fun x => Tile (I x)
  let c := Serial.labels T
  let t := Computes.extend s c
  let i := fun y : Sigma T => y.2
  let M := fun y : Sigma T => B y.1
  let m := fun y : Sigma T => (actual (M y)).n (i y)
  have a : Platform t M := h.lift Sigma.fst (Computes.outer s c)
  have k := Computes.inner s c
  have size : Count t m := a.size (i:=i) k
  let d := Computes.num (n:=m)
  let u := withEdge t m
  let P := fun z : Σ y, Fin (m y) => M z.1
  let j := fun z : Σ y, Fin (m y) => i z.1
  let E := fun z : Σ y, Fin (m y) => (actual (P z)).e (j z) z.2
  have q : RawCode u P j E :=
    Read.atIndex (fun z => page (P z) (j z)) (fun z => head (P z) (j z)) (fun z => z.2)
      (Computes.inner t d)
  have b : Platform u P := a.lift Sigma.fst (Computes.outer t d)
  exact ⟨size,b.positive (i:=j) (k:=E) (k.weaken d) q,
    b.unfixed (i:=j) (k:=E) (k.weaken d) q⟩

#print axioms stock
end Enumeration
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
