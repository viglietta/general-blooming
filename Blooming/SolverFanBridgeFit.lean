import SolverFanBridgeSource
import SolverSampleShellTolerance
import SolverBookHingeGo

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

include h a

theorem Production.fit {w : X → ℝ} (g : Scalar s w)
    (q : ∀ x, 0 < w x ∧ ∀ t, 0 < t → t ≤ w x → (M x).Free t) :
    ∃ μ : X → ℝ, Scalar s μ ∧ ∃ f : ∀ x, (M x).model.Fits (μ x),
      ∀ x, (M x).Free (μ x) ∧ ((M x).model.wrap (f x)).Closed ∧
        μ x ≤ r x^200 / 1000 := by
  obtain ⟨b,v,p⟩ := Template.Read.slack h a.template
  have d := (a.radius.pow 200).div (Scalar.numeral s 1000)
  let u := fun x => min (b x) (min (w x) (r x^200 / 1000))
  have l (x) : 0 < u x := lt_min (p x).1
    (lt_min (q x).1 (div_pos (pow_pos (M x).S.pos 200) (by norm_num)))
  have F (x) : (M x).model.Fits (u x) := (p x).2 _ (l x) (min_le_left _ _)
  have G (x) : (M x).Free (u x) := (q x).2 _ (l x)
    ((min_le_right _ _).trans (min_le_left _ _))
  exact ⟨u,min_read v (min_read g d),F,fun x => ⟨G x,(M x).model.closure (F x)
    ((M x).model.apart (F x) ((M x).starting (G x) (l x))),
    (min_le_right _ _).trans (min_le_right _ _)⟩⟩

#print axioms Production.fit
end Grid
end TriangleTree.Book.Jacket
