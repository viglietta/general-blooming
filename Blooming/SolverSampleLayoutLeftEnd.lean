import SolverSampleLayoutLimit

noncomputable section
namespace TriangleTree.Book.Clear.Order
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount Crossing FanSample Deck Attach Balance.Zigzag
open scoped Classical
set_option maxHeartbeats 140000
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

include m in
theorem bevel_strict : margin I S T <
    value I S T ((build I S T).left (2*Fintype.card (A I))) := by
  with_reducible
    exact bevel_of_closure I S T (build I S T) (realized I S T (δ:=0) (by norm_num))
      (fun _ h => rows_in I S T m h)

include m in
theorem left_bound (k : i < 2*Fintype.card (A I)+4) :
    margin I S T ≤ value I S T ((build I S T).left i) := by
  have h := realized I S T (δ:=0) (by norm_num)
  have p : margin I S T ≤ depth (footL I S) (footR I T)
      (trim (footR I T) (topL I S) (r^200)) :=
    (tail (binding I S T) (left_pin I S T m (long_chain (leftChain (K:=I) S)))).le
  have e : trim (footR I T) (topL I S) (cutSpine S.toSmall).l =
      trim (footR I T) (topL I S) (r^200) := rfl
  with_reducible
    exact compare_left (value I S T) (build I S T).left (Fintype.card (A I))
      (positive I S T) (fun _ z => rows_in I S T m z)
      (bevel_strict I S T m) (lower I S T h.rows.own) (higher I S T h.rows.opp)
      (above _ _ (value_coords I S T) p h.last e) k

#print axioms left_bound
end Axis
end Layout
end TriangleTree.Book.Clear.Order
