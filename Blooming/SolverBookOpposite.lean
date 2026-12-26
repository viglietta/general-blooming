import SolverBookScene
import SolverBookRelease

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing
variable {n : ℕ} {I : SingleCut.Instance n} {r δ : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (w : |δ| ≤ 3) (lo : r^2 ≤ δ) (i : A I) (j : B I)
    {P Q : V}

variable (p : (rowChart S T w i).contains P) (q : (colChart S T w j).contains Q)
    {s t : ℝ}

include lo p q

theorem chart {v : Signals I} (hc : v ∈ clear (padded I) (selector I) (Twelve.marked I)) :
    Front.Far r (leftAt S i (r^27*readL v i/2) P) (rightAt T j (r^27*readR v j/2) Q) := by
  obtain ⟨L,R,f,a,b,_,_⟩ := scenario S T w lo i j p q
  obtain ⟨hs,ht⟩ := pair_bounds hc.1.1 hc.1.2.1 hc.1.2.2 i j
  rw [a,b]
  apply f.chart hs ht
  cases e : entry I i j with
  | none => exact fun h => (h rfl).elim
  | some _ => exact fun _ => Distributed.margin _ _ _ hc e

theorem releaseL (a : Front.five r ≤ s) (b : s ≤ stopL S i) :
    Front.Far r (leftAt S i s P) (rightAt T j (Front.five r) Q) := by
  obtain ⟨L,R,f,c,d,e,_⟩ := scenario S T w lo i j p q
  rw [c,d]
  exact f.released_left a (b.trans_eq e)

theorem releaseR (a : Front.five r ≤ t) (b : t ≤ stopR T j) :
    leftAt S i (stopL S i) P ≠ rightAt T j t Q := by
  obtain ⟨L,R,f,c,d,e,h⟩ := scenario S T w lo i j p q
  rw [c,d,e]
  exact f.released_right a (b.trans_eq h)

#print axioms chart
#print axioms releaseL
#print axioms releaseR
end TriangleTree.Book.Clear
