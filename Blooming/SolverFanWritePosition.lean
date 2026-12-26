import SolverFanWriteCasing

noncomputable section
namespace TriangleTree.Book.Jacket
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.GateInit Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout labels code Listed)
open Output (family vector_lift vector_cases vector_eq)
open SaddleShell (Point mix3)
open SaddleKin (V point coords)
open scoped Classical
set_option maxHeartbeats 230000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
variable {X : Type} {s : X → Word}
  {μ : X → ℝ} {n : X → ℕ}

open Comparisons Comparisons.Wing FanSample
open Output (Fans RowFan ColFan)
namespace Casing
variable {k : X → ℕ} {I : ∀ x, SingleCut.Instance (k x)}
    {C : ∀ x, Casing (I x) (μ x)}

theorem Read.position (h : Casing.Read s C) :
    VectorData (family s (fun x => Site (I x))) (fun y => point ((C y.1).position y.2)) := by
  let p := labels (fun x => Site (I x))
  have z : Computes (Computes.extend s p) (fun y => pairWords [y.2.1] (code y.2.2)) :=
    Computes.inner s p
  have one (b : Bool) := vector_lift (h.layer b)
    (fun y : Sigma (fun x => Site (I x)) => ⟨y.1,y.2.2⟩)
    ((Computes.outer s p).pair z.snd)
  have w : Computes (Computes.extend s p) (fun y => [decide (y.2.1 = true)]) := by
    apply z.fst.change
    rintro ⟨x,(_|_),i⟩ <;> rfl
  refine vector_eq (Output.decidePoint (P:=fun y => y.2.1 = true) w (one true) (one false)) ?_
  rintro ⟨x,(_|_),i⟩ <;> rfl

#print axioms Read.position
end Casing
end TriangleTree.Book.Jacket
