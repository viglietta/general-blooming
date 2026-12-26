import SolverSampleLayoutBarGap
import SolverSampleLayoutEqual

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
variable {I : SingleCut.Instance n} {r δ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {w : |δ| ≤ 3} {s : Interval} {l : A I → Interval} {t : B I → Interval} {u : ℕ → Pt}

namespace Axis
open SaddleKin (dot sub Q)
variable {a c p : V} {i : ℕ}

set_option maxRecDepth 4096

variable (I : SingleCut.Instance n) (S : Space r (Fintype.card (A I)))
    (T : Space r (Fintype.card (B I)))
    (m : Separated r (leftChain (K:=I) S))

def value (z : Pt) := depth (footL I S) (footR I T) (SaddleKin.point z)
def margin := cut r (footL I S) (footR I T)

theorem positive : 0 < margin I S T := (spare (binding I S T)).1

theorem value_coords (x : V) :
    value I S T (coords x) = depth (footL I S) (footR I T) x := rfl

theorem rim_l : rim I S T (cutSpine S.toSmall).l = trim (footL I S) (footR I T) (r^200) := rfl
theorem rim_u : rim I S T (cutSpine S.toSmall).u = trim (footL I S) (footR I T) (1-r^200) := rfl

theorem bevel_test {N : ℕ} (y : ℕ → Pt) (q : V) (e : q = trim a c (r^200))
    (b : Backbone r a c) (hn : 0 < N)
    (u : ∀ i < 2*N, 4*cut r a c < depth a c (SaddleKin.point (y i)))
    (h : y (2*N) = coords (trim (trim (SaddleKin.point (y (2*N-1))) q (1/2)) a (1/4))) :
    cut r a c < depth a c (SaddleKin.point (y (2*N))) := by
  rw [h,e]
  exact lip b (u _ (by omega))

include m in
theorem rows_in (u : i < 2*Fintype.card (A I)) :
    4*margin I S T < value I S T ((build I S T).left i) := row_gap I S T m u

#print axioms rows_in
end Axis
end Layout
end TriangleTree.Book.Clear.Order
