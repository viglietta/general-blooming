import SolverFanWriteAssembled
import SolverSampleShellProvision
import SolverBookOutputChoice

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
open Clear.Writer
variable (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
    (S : ∀ x, Space (r x) (Fintype.card (A (I x))))
    (T : ∀ x, Space (r x) (Fintype.card (B (I x))))
    (z : ∀ x, |δ x| ≤ 3) (a : Scalar s r) (c : Scalar s δ)
    (w : Scalar s t) (l : ∀ x, 0 < t x) (b : ∀ x, t x ≤ r x^140)
include h ord a c w

theorem actual_data :
    Template.Read s (fun x => (actual (I x) (S x) (T x) (z x) (l x) (b x)).model) := by
  let M := fun x => actual (I x) (S x) (T x) (z x) (l x) (b x)
  have L := leftFoot h ord S a
  have R := rightFoot h T a
  let G := fun x => (M x).base
  exact Source.assembled h ord M a c (Output.supply h ord S T z a)
    (frame_axes L R G a) (motion L R G w l b) (opening L R G w l b)

variable (e : Scalar s μ)
    (f : ∀ x, (actual (I x) (S x) (T x) (z x) (l x) (b x)).model.Fits (μ x))
include e

theorem actual_profile : Casing.Read s
    (fun x => (actual (I x) (S x) (T x) (z x) (l x) (b x)).model.wrap (f x)) :=
  (actual_data h ord S T z a c w l b).profile h e f

theorem actual_position :
    VectorData (family s (fun x => Casing.Site (I x)))
      (fun y => point (((actual (I y.1) (S y.1) (T y.1) (z y.1)
        (l y.1) (b y.1)).model.wrap (f y.1)).position y.2)) :=
  (actual_profile h ord S T z a c w l b e f).position

#print axioms actual_profile
#print axioms actual_position
end Grid
end TriangleTree.Book.Jacket
