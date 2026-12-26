import SolverFanBridgeWriter
import SolverFanBridgeFit
import SolverFanBridgeExtent
import SolverSampleShellPrices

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

def PathsReady {k : ℕ} {J : SingleCut.Instance k} {v z : ℝ}
    (U : Source J v z) :=
  ∀ {m R g : ℝ} (f : U.model.Fits m), U.Free m → m ≤ v^200/1000 →
    0 < R → 0 < g → (U.model.wrap f).extent R →
    Deform.Gap (Casing.complex J) (U.model.wrap f).position g →
    Nonempty (Route (U.model.wrap f) 2 (Gauge.rate m R g) (endPrice m R g))

def StableSource {k : ℕ} {J : SingleCut.Instance k} {v z : ℝ}
    (U : Source J v z) :=
  ∀ {m : ℝ} (f : U.model.Fits m), (U.model.wrap f).Closed →
    Obstruction (U.model.wrap f) (v^100 / 2)

include h ord a

theorem Production.ready (o : ∀ x, StableSource (M x))
    (k : ∀ x, PathsReady (M x))
    {w : X → ℝ} (u : Scalar s w)
    (q : ∀ x, 0 < w x ∧ ∀ t, 0 < t → t ≤ w x → (M x).Free t) :
    Writable s I := by
  obtain ⟨m,e,f,p⟩ := Production.fit h M a u q
  let C := fun x => (M x).model.wrap (f x)
  have v : OnSites s (fun x => (C x).position) := a.template.position h e f
  have b : ∀ x, (C x).Closed := fun x => (p x).2.1
  obtain ⟨R,z,l⟩ := jacket_extent C h ord v
  obtain ⟨g,t,y⟩ := jacket_gap C h ord v b
  have L := (a.radius.pow 100).div (Scalar.numeral s 2)
  exact writable C h ord v b L (fun x => half_pos (pow_pos (M x).S.pos 100))
    (fun x => o x (f x) (b x)) (Gauge.speed_read s) (Gauge.rate_read e z t)
    (endPrice_read e z t) (fun x => Gauge.positive (f x).seam.small (l x).1 (y x).1)
    (fun x => endPrice_positive (f x).seam.small (l x).1 (y x).1)
    (fun x => k x (f x) (p x).1 (p x).2.2 (l x).1 (y x).1 (l x).2 (y x).2)

#print axioms Production.ready
end Grid
end TriangleTree.Book.Jacket
