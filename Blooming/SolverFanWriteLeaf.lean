import SolverFanWriteFrame
import SolverSampleShellMember
import SolverShellShiftPose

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
set_option maxHeartbeats 350000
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
variable {R : ∀ x, Rail (r x)} {Z : X → Placement} {u : ∀ x, Fin (m x+3) → V}

theorem rail_lift (a : ShellScale.Code.RailData s R)
    (k : Y → X) (h : Computes v (fun y => s (k y))) :
    ShellScale.Code.RailData v (fun y => R (k y)) :=
  ⟨a.radius.lift k h,a.sign.lift k h,a.idx.lift k h,
    a.offset.lift k h,a.slope.lift k h,a.center.lift k h⟩

theorem yz_data (d : SaddleKin.Side) {p : X → V} (a : VectorData s p) :
    PointData s (fun x => yzOn d (p x)) := by
  cases d
  · exact ⟨a.snd,a.thd⟩
  exact ⟨a.fst,a.thd⟩

theorem flat_sample (d : SaddleKin.Side) (H : ∀ x, Front.Sound d (R x))
    (a : ShellScale.Code.RailData s R) {p : X → V} (e : VectorData s p) :
    PointData s (fun x => (H x).slice.chart.f (yzOn d (p x))) := by
  have f := a.finish d (p:=fun x => yzOn d (p x)) (yz_data d e)
  have U := (Paired.blade_frame d H a).localize
    (P:=fun x => (H x).slice.space (yzOn d (p x))) f
  exact ⟨U.fst,U.thd⟩

theorem leaf_read (d : SaddleKin.Side) (H : ∀ x, Front.Sound d (R x))
    (a : ShellScale.Code.RailData s R)
    (w : ∀ x, cyclic d (u x)) (size : Count s (fun x => m x + 3))
    (p : VectorData (family s (fun x => Fin (m x+3))) (fun y => u y.1 y.2))
    (z : FrameData s Z) (q : Scalar s t) :
    Mounted.Read s (fun x => leaf (H x) (Z x) (above d)
      (Polygon.transformed (by omega : 2 ≤ m x + 2) (blade_order (w x))
        (H x).slice.chart) (t x)) := by
  let D := labels (fun x => Fin (m x+3))
  have k := Computes.outer s D
  have C := flat_sample d (fun y => H y.1) (rail_lift a Sigma.fst k)
    (p:=fun y => u y.1 y.2) p
  exact ⟨Polygon.coords_read (P:=fun x =>
      Polygon.transformed (by omega : 2 ≤ m x + 2)
        (blade_order (w x)) (H x).slice.chart) size C,
    z.compose ((FrameData.leaf d H a q).inserted (above d))⟩

theorem blade_phase (d : SaddleKin.Side) (a : ShellScale.Code.RailData s R)
    (q : Scalar s t) :
    PhaseData s (fun x => Front.inclination d (R x) (t x)) := by
  have h := Paired.Angle.blade d a q
  exact ⟨h.u,h.c⟩

#print axioms leaf_read
#print axioms blade_phase
end Grid
end TriangleTree.Book.Jacket
