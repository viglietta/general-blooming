import SolverFanWriteFitted
import SolverFanWriteBoards
import SolverFanWriteTemplate

noncomputable section
namespace TriangleTree.Book.Jacket
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.GateInit Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Serial (labels code Listed)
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

open SaddleShell (Placement Side)
variable {Y : Type} {v : Y → Word} {m : X → ℕ} {φ : X → ℝ}
open Comparisons Comparisons.Wing FanSample
open SaddleKin (Frame)
open SaddlePolygon.Ortho (Slice)
open Paired (Spatial)
open Real
variable {r δ t : X → ℝ} {I : ∀ x, SingleCut.Instance (n x)}

namespace Grid.Source
open Clear.Writer
variable (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
  (M : ∀ x, Source (I x) (r x) (δ x))
  (a : Scalar s r) (c : Scalar s δ)
include h ord a c

theorem assembled
    (marks : Output.Inventory s I (fun x => (M x).file))
    (axes : Paired.FrameData s (fun x => (M x).base.frame))
    (z : FrameData s (fun x => (M x).swing))
    (p : PhaseData s (fun x => (M x).φ)) :
    Template.Read s (fun x => (M x).model) := by
  let U := labels (fun x => A (I x))
  let W := labels (fun x => B (I x))
  have l := Computes.outer s U
  have w := Computes.outer s W
  have F := row_mounted (h.weaken U) (fun y => ord y.1) (fun y => M y.1)
    (a.lift Sigma.fst l) (c.lift Sigma.fst l) (i:=fun y => y.2)
    (Computes.inner s U) marks.rows.lower marks.rows.upper (z.lift Sigma.fst l)
  have G := col_mounted (h.weaken W) (fun y => ord y.1) (fun y => M y.1)
    (a.lift Sigma.fst w) (c.lift Sigma.fst w) (i:=fun y => y.2)
    (Computes.inner s W) marks.cols.lower marks.cols.upper
  exact ⟨west_data M axes marks z,east_data M axes marks,F.1,G.1,p,F.2,G.2⟩

#print axioms assembled
end Grid.Source
end TriangleTree.Book.Jacket
