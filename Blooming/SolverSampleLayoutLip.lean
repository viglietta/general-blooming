import SolverSampleLayoutView
noncomputable section
namespace TriangleTree.Book.Clear.Order
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount Crossing FanSample Deck Attach Balance.Zigzag
open scoped Classical
set_option maxHeartbeats 440000
set_option synthInstance.maxSize 512

namespace Layout
variable {n : ℕ} {d : Side}

open Comparisons Comparisons.Wing
open FanSample.Clip (Interval)
variable {r δ : ℝ} {w : |δ| ≤ 3}

namespace Axis
open SaddleKin (dot sub Q)
variable {a c p : V} {i : ℕ}

set_option maxRecDepth 4096

variable (I : SingleCut.Instance n) (S : Space r (Fintype.card (A I)))
    (T : Space r (Fintype.card (B I)))
    (m : Separated r (leftChain (K:=I) S))

set_option maxHeartbeats 90000
set_option diagnostics.threshold 1500
set_option diagnostics true

theorem lip_margin : margin I S T = cut r (footL I S) (footR I T) := rfl

theorem lip_form (x y : Pt) (z : 4*margin I S T < value I S T x)
    (h : y = coords (trim (trim (SaddleKin.point x) (rim I S T (cutSpine S.toSmall).l)
      (1/2)) (footL I S) (1/4))) : margin I S T < value I S T y := by
  with_reducible
    exact @bevel_at r (footL I S) (footR I T) (rim I S T (cutSpine S.toSmall).l)
      (binding I S T) (rim_l I S T) (value I S T) (margin I S T) (lip_margin I S T)
      (value_coords I S T) x y z h

include S in
theorem lip_lt : 2*Fintype.card (A I)-1 < 2*Fintype.card (A I) :=
  Nat.sub_lt (Nat.mul_pos (by decide) (long_chain (leftChain (K:=I) S))) (by decide)

theorem bevel_of_closure (F : Output.CutBook I)
    (h : Output.Closure F S T w (cutSpine S.toSmall))
    (z : ∀ k < 2*Fintype.card (A I), 4*margin I S T < value I S T (F.left k)) :
    margin I S T < value I S T (F.left (2*Fintype.card (A I))) := by
  with_reducible
    exact @lip_form n r I S T (F.left (2*Fintype.card (A I)-1)) (F.left (2*Fintype.card (A I)))
      (z (2*Fintype.card (A I)-1) (lip_lt I S)) h.bevel

#print axioms lip_margin
#print axioms lip_form
#print axioms lip_lt
#print axioms bevel_of_closure
end Axis
end Layout
end TriangleTree.Book.Clear.Order
