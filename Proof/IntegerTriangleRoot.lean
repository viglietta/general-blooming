import IntegerTriangleAngle
import SolverFanBridgeSource

noncomputable section
namespace TriangleTree.Crossing.Canonical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing Book.Attach Scale
open scoped Classical
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

def number (m n : ℕ) : ℚ :=
  let H : ℚ := 640*((m:ℚ)+n+1)
  let a := 2*H*H
  let c := 4*a*H+H*10000
  let v := c + 2*10000
  let l := 300*H
  let q := a*1+v*1+l*1
  let p := a*1+v*H+l*H
  let d := p + c
  let rest := (2*d+2*d) + H*(2*10000) + H*(2*10000)
  let mov := max (max (2*q+2*q) (2*p+2*p)) (rest+20000)
  let prec := 1+mov+24*mov+rest
  2*(prec+2) + 8*(2*((m:ℚ)+1)^2+2*((n:ℚ)+1)^2+1)

theorem number_cast (m n : ℕ) :
    (number m n:ℝ) = coefficient (FanSample.budgetSize m n) m n := by
  unfold number
  dsimp only
  push_cast
  rfl

variable {k : ℕ} (I : SingleCut.Instance k)

theorem parameter_cast : ∃ q : ℚ, parameter I = (q:ℝ) := by
  have p : ∃ x : ℚ, Book.Attach.radius I = (x:ℝ) := by
    unfold Book.Attach.radius ShellScale.front
    refine ⟨1 / 2 ^ ShellScale.bits (ShellScale.bound I),?_⟩
    push_cast
    rfl
  have b : ∃ x : ℚ, quota I = (x:ℝ) := by
    rw [Book.Output.quota_eq,Wing.margin]
    refine ⟨(Fintype.card (Pattern.Edge (links I)) : ℚ)⁻¹ /
      (4*((4*links I+2 : ℕ) : ℚ)),?_⟩
    push_cast
    rfl
  obtain ⟨x,hx⟩ := p
  obtain ⟨q,hq⟩ := b
  refine ⟨min x (min (q/32) (1/512) / number (Fintype.card (A I)) (Fintype.card (B I))),?_⟩
  rw [parameter,hx,error,hq]
  push_cast
  rw [number_cast]

end TriangleTree.Crossing.Canonical

namespace TriangleTree.Book.Jacket.Grid
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Comparisons Comparisons.Wing Attach Attach.Backbone
open Crossing.Canonical (board chosen)
open Clear.Writer
open scoped Classical
set_option maxHeartbeats 320000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096

variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {r : X → ℝ}

theorem scale_read (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Serial.Policy (I x))
    (S : ∀ x, Space (r x) (Fintype.card (A (I x))))
    (T : ∀ x, Space (r x) (Fintype.card (B (I x))))
    (a : Scalar s r) : Scalar s
      (fun x => (r x ^ 140 / 2) / span (footL (I x) (S x)) (footR (I x) (T x))) :=
  ((a.pow 140).div (Scalar.numeral s 2)).div
    (((rightFoot h T a).minus (leftFoot h ord S a)).square.sqrt)

variable {k : ℕ}
def charted (J : SingleCut.Instance k) :
    Source J (Crossing.Canonical.parameter J) (Crossing.paint J (Crossing.Canonical.parameter J)) :=
  let L := Crossing.Canonical.left J
  let R := Crossing.Canonical.right J
  let h := Clear.scaled_parameter (binding J L R)
  actual (δ:=Crossing.paint J (Crossing.Canonical.parameter J)) J L R (board J).modest h.1 h.2

theorem charted_production (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Serial.Policy (I x)) : Production s (fun x => charted (I x)) := by
  let L := fun x => Crossing.Canonical.left (I x)
  let R := fun x => Crossing.Canonical.right (I x)
  have w (x) := Clear.scaled_parameter (binding (I x) (L x) (R x))
  exact actual_production (δ:=fun x => Crossing.paint (I x) (Crossing.Canonical.parameter (I x)))
    h ord L R (fun x => (board (I x)).modest)
    (fun x => (Crossing.paint_bounds (board (I x))).2)
    (chosen h) (Output.paint_read h (chosen h)) (scale_read h ord L R (chosen h))
    (fun x => (w x).1) (fun x => (w x).2)

#print axioms TriangleTree.Crossing.Canonical.parameter_cast
#print axioms charted_production
end TriangleTree.Book.Jacket.Grid
