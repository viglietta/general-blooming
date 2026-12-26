import SolverAssembleSource
import SolverPairedScene
import SolverTriangularSerialDisk

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity ConvexUnfolding SaddleShell SaddleShell.DividerMotion
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512
namespace Enumeration

open Bridge
set_option synthInstance.maxHeartbeats 100000
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ}
    {I : ∀ x, SingleCut.Instance (n x)} {B : ∀ x, Model (I x)}
    {i j : ∀ x, Tile (I x)}

theorem Known.disk (a : Known s B) (k : TileCode s (I:=I) i) :
    Disk s (fun x => (B x).Z) (fun x => (B x).S) (fun x => (B x).σ) i := by
  rw [a.eq]
  have p := a.data
  exact Serial.disk a.read a.law (t:=i) k (fun x => (B x).S) p.radius p.reach p.phase

theorem Known.joints (a : Known s B) :
    JointData (Computes.extend s (Serial.labels (fun x => Tile (I x)))) (fun y => (B y.1).A.get y.2) := by
  let t := Serial.labels (fun x => Tile (I x))
  have c := a.lift Sigma.fst (Computes.outer s t)
  exact Disk.joint (B:=fun y : Σ x, Tile (I x) => B y.1) (i:=fun y : Σ x, Tile (I x) => y.2)
    (c.disk (i:=fun y : Σ x, Tile (I x) => y.2) (Computes.inner s t))

#print axioms Known.joints
end Enumeration
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
