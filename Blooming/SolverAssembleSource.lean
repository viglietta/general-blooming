import SolverShellShiftCellSource
import SolverPairedCommon
import SolverPairedParameters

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

structure Known (s : Ω → Word) (B : ∀ x, Model (I x)) : Prop where
  read : Computes s (fun x => NCLWord.encode (I x))
  law : ∀ x, Serial.Policy (I x)
  eq : (fun x => (B x).Z) = schedule law
  scale : ∀ x, Matches (Source.Wire.wiring (I x)) (B x)

theorem Known.lift (a : Known s B) {Y : Type} {v : Y → Word} (f : Y → Ω)
    (h : Computes v (fun y => s (f y))) : Known v (fun y => B (f y)) :=
  ⟨a.read.lift f h,fun y => a.law (f y),funext fun y => congrFun a.eq (f y),
    fun y => a.scale (f y)⟩

theorem Known.data (a : Known s B) : Parameters s B := by
  have w := a.read.map Source.Wire.writer_poly
  exact parameters_read B _ (w.change fun x => Source.Wire.writer_spec (I x)) a.scale

abbrev Order := ∀ x : SourceInput, Serial.Policy x.2

def placement (o : Order) : Layout :=
  schedule (I:=fun x : SourceInput => x.2) o

theorem chosen_source (o : Order) : Known source (model (placement o)) :=
  ⟨Computes.source source,o,funext fun x => (model_spec (placement o) x).1,
    fun x => (model_spec (placement o) x).2.1⟩

#print axioms Known.data
#print axioms chosen_source
end Enumeration
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
