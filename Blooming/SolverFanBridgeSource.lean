import SolverFanWriteActual
import SolverWingAutoRead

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
set_option maxHeartbeats 320000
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

structure Production (s : X → Word) {n : X → ℕ}
    {I : ∀ x, SingleCut.Instance (n x)} {r δ : X → ℝ}
    (M : ∀ x, Source (I x) (r x) (δ x)) : Prop where
  sealed : ∀ x, (M x).Sealed
  fine : ∀ x, Clear.Fine (r x) (M x).φ
  low : ∀ x, r x^2 ≤ δ x
  inventory : Output.Inventory s I (fun x => (M x).file)
  swing : FrameData s (fun x => (M x).swing)
  phase : PhaseData s (fun x => (M x).φ)
  radius : Scalar s r
  color : Scalar s δ
  template : Template.Read s (fun x => (M x).model)

theorem actual_production
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
    (S : ∀ x, Space (r x) (Fintype.card (A (I x))))
    (T : ∀ x, Space (r x) (Fintype.card (B (I x))))
    (z : ∀ x, |δ x| ≤ 3) (low : ∀ x, r x^2 ≤ δ x)
    (a : Scalar s r) (c : Scalar s δ) (w : Scalar s t)
    (l : ∀ x, 0 < t x) (b : ∀ x, t x ≤ r x^140) :
    Production s (fun x => actual (I x) (S x) (T x) (z x) (l x) (b x)) := by
  let M := fun x => actual (I x) (S x) (T x) (z x) (l x) (b x)
  have L := leftFoot h ord S a
  have R := rightFoot h T a
  let G := fun x => (M x).base
  exact ⟨fun x => fused (I x) (S x) (T x) (z x) (l x) (b x) (low x),
    fun x => (Clear.chart_ok (G x).back (l x) (b x)).2.2.1,low,
    Output.supply h ord S T z a,motion L R G w l b,opening L R G w l b,a,c,
    actual_data h ord S T z a c w l b⟩

open Crossing.Canonical (board chosen)

def manufactured {k : ℕ} (J : SingleCut.Instance k) :
    Source J (Crossing.Canonical.parameter J) (Crossing.paint J (Crossing.Canonical.parameter J)) :=
  actual (δ:=Crossing.paint J (Crossing.Canonical.parameter J)) J (Crossing.Canonical.left J) (Crossing.Canonical.right J)
    (board J).modest (pow_pos (Crossing.Canonical.pos J) 140) le_rfl

theorem production (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Serial.Policy (I x)) : Production s (fun x => manufactured (I x)) :=
  actual_production (δ:=fun x => Crossing.paint (I x) (Crossing.Canonical.parameter (I x)))
    h ord (fun x => Crossing.Canonical.left (I x))
    (fun x => Crossing.Canonical.right (I x))
    (fun x => (board (I x)).modest) (fun x => (Crossing.paint_bounds (board (I x))).2)
    (chosen h) (Output.paint_read h (chosen h)) ((chosen h).pow 140)
    (fun x => pow_pos (Crossing.Canonical.pos (I x)) 140) (fun _ => le_rfl)

#print axioms production
end Grid
end TriangleTree.Book.Jacket
