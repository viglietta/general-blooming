import SolverAssembleDisk
import SolverTriangularSerialSteps
import SolverShellShiftTileShape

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

theorem Known.shape (a : Known s B) (k : TileCode s (I:=I) i) :
    ShapeData s (fun x => (page (B x) (i x)).outline)
      (fun x => head (B x) (i x)) := by
  have p := a.data
  let W (Z : ∀ x, Scheme (I x)) :=
    ShapeData s
      (fun x => ((Z x).sheet (B x).S (Front.finish (Z x) (B x).S) (i x)).outline)
      (fun x => (Z x).rawHead (B x).S (Front.finish (Z x) (B x).S) (i x))
  change W (fun x => (B x).Z)
  rw [a.eq]
  exact tileShape a.read a.law (fun x => (B x).S)
    (fun x => Front.finish (schedule a.law x) (B x).S)
    (t:=i) p.radius p.reach k

theorem Known.whole (a : Known s B) (k : TileCode s (I:=I) i) : Whole s B i := by
  have eq (x) : (B x).Z = schedule a.law x := congrFun a.eq x
  refine ⟨a.disk (i:=i) k,a.shape (i:=i) k,
    ⟨Serial.labels (fun x => Tile (I x)),?_,a.joints⟩,?_⟩
  · simp only [eq]
    exact Serial.stepCodes a.read a.law (j:=i) k
  · simp only [eq]
    exact Serial.reverseCodes a.read a.law (j:=i) k

#print axioms Known.whole
end Enumeration
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
