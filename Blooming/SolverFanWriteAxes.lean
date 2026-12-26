import SolverFanWriteFrame
import SolverSampleShellProject
import SolverBookWriterSpine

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

namespace Grid
open Attach
variable {a c : X → V} (l : VectorData s a) (k : VectorData s c)
    (G : ∀ x, Base (r x) (a x) (c x))
    (u : Scalar s t) (p : ∀ x, 0 < t x) (w : ∀ x, t x ≤ r x^140)
include l k

theorem frame_axes (h : Scalar s r) : Paired.FrameData s (fun x => (G x).frame) :=
  ⟨l,Paired.normalized_data (Paired.qDir_data (h.pow 10)),Paired.normalized_data (k.minus l)⟩

include G u p w

theorem opening : PhaseData s (fun x => Clear.startAngle (a x) (c x) (t x)) := by
  have d := (k.minus l).square
  have y := (Scalar.one s).add (d.mul (u.pow 2))
  have h := Scalar.numeral s 2
  exact ⟨(d.sqrt.mul ((h.mul u).div y)).change (fun x =>
    (Clear.chart_ok (G x).back (p x) (w x)).2.2.2.symm),
    ((Scalar.one s).sub (d.mul ((h.mul (u.pow 2)).div y))).change
      (fun x => (Clear.chart_cos (G x).back (p x) (w x)).symm)⟩

theorem motion : FrameData s
    (fun x => Clear.opened (G x).back (Clear.startAngle (a x) (c x) (t x))) := by
  constructor
  intro Y v e y P q
  exact Clear.Writer.turnStart (vector_lift l e y) (vector_lift k e y) (u.lift e y) q
    (r:=fun i => r (e i)) (fun i => (G (e i)).back) (fun i => p (e i)) (fun i => w (e i))

#print axioms motion
#print axioms opening
end Grid
end TriangleTree.Book.Jacket
