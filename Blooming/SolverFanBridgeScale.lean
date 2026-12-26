import SolverFanBridgeReady
import SolverFanBridgeGrid
import SolverSampleShellAvailable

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
open SmallTest
variable (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
    (M : ∀ x, Source (I x) (r x) (δ x)) (a : Production s M)

open Crossing.Canonical (board)

theorem manufactured_obstruction {k : ℕ} (J : SingleCut.Instance k) :
    StableSource (manufactured J) := by
  intro μ f b
  exact obstruction J (Crossing.Canonical.left J) (Crossing.Canonical.right J)
    (board J) (pow_pos (Crossing.Canonical.pos J) 140) le_rfl f b

theorem manufactured_paths {k : ℕ} (J : SingleCut.Instance k) :
    PathsReady (manufactured J) := by
  intro μ R g f e u m n z l
  exact (manufactured J).available rfl (board J) f e u m n z l

include h ord

theorem provisioned {w : X → ℝ} (u : Scalar s w)
    (q : ∀ x, 0 < w x ∧ ∀ t, 0 < t → t ≤ w x → (manufactured (I x)).Free t) :
    Writable s I :=
  Production.ready h ord (fun x => manufactured (I x)) (production h ord)
    (fun x => manufactured_obstruction (I x)) (fun x => manufactured_paths (I x)) u q

#print axioms provisioned
end Grid
end TriangleTree.Book.Jacket
