import SolverFanWriteOrientation
import SolverBookWriterTrim
import SolverSampleClipHull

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

def sampleNumber {m : ℕ} (i : Fin (m+3)) : Fin (m+1) := ⟨i.val - 2,by omega⟩

theorem node_cases {m : ℕ} (C : FanSample.Chart m) (i : Fin (m+3)) :
    C.corners i = if i.val = 0 then C.apex else if i.val = 1 then C.pivot
      else C.sample (sampleNumber i) := by
  induction i using Fin.cases with
  | zero => simp [FanSample.Chart.corners,extend]
  | succ j =>
    induction j using Fin.cases with
    | zero =>
      rw [ite_eq_right (by simp),ite_eq_left (by simp)]
      rfl
    | succ k =>
      have e : sampleNumber k.succ.succ = k := by ext; simp [sampleNumber]
      simp [e,Clip.station]

theorem node_data {C : ∀ x, FanSample.Chart (m x)} (h : ChartData s C)
    {i : ∀ x, Fin (m x+3)} (w : Count s (fun x => (i x).val)) :
    VectorData s (fun x => (C x).corners (i x)) := by
  have a := h.sample (fun x => sampleNumber (i x)) (Count.sub w (Count.const s 2))
  have b := Output.decidePoint (P:=fun x => (i x).val = 1)
    (Count.eq w (Count.const s 1)) h.pivot a
  exact vector_eq (Output.decidePoint (P:=fun x => (i x).val = 0)
    (Count.eq w (Count.const s 0)) h.apex b) (fun x => (node_cases _ _).symm)

#print axioms node_data
end Grid
end TriangleTree.Book.Jacket
