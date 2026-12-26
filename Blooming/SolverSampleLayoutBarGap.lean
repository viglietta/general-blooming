import SolverSampleLayoutBuild
import SolverSampleLayoutGap
import SolverWingSeparated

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

theorem last_slack {N j : ℕ} {y : ℝ} {v : ℕ → V} (b : Backbone r a c)
    (g : ∀ i < N, Attach.reach r/4 ≤ depth a c (v i))
    (f : v N = a) (k : j < N) (l : 0 ≤ y) (u : y ≤ 1-r^143) :
    4*cut r a c < depth a c (trim (v j) (v (j+1)) y) := by
  refine reserve b (g _ k) ?_ l u
  rcases (show j+1 ≤ N from k).eq_or_lt with e|e
  · rw [e,f]; exact (at_foot _ _).ge
  exact (div_nonneg (reach_pos b.pos).le (by norm_num)).trans (g _ e)

theorem near_slack {Y : Type} {N : ℕ} (b : Pair.Small r) (e : Y ≃ Fin N)
    (s : Interval) (z : i < 2*N) :
    fractions e (fun j => tiny b (e j).val) s s.l i ≤ 1-r^143 := by
  rw [fractions,dite_eq_left (by omega : i/2 < N)]
  dsimp only
  split
  · exact (tiny b (e (e.symm ⟨i/2,by omega⟩)).val).lt.le
  exact le_rfl

include m in
theorem row_gap (z : i < 2*Fintype.card (A I)) :
    4*cut r (footL I S) (footR I T) <
      depth (footL I S) (footR I T) (SaddleKin.point ((build I S T).left i)) := by
  let N := Fintype.card (A I)
  let C := leftChain (K:=I) S
  let y := cutSpine S.toSmall
  let f := fractions (orderL I) (clipL I S) y y.l
  have k : i/2 < N := by unfold N; omega
  change _ < depth _ _ (left (old C .left r (footR I T)) f N i)
  rw [left,ite_eq_left z,line,mark,old_at _ _ _ _ k.le,old_at _ _ _ _ k]
  exact last_slack (v:=vertex C .left r) (binding I S T)
    (fun _ w => left_pin I S T m w) rfl k ((chosen_left I S).low _ (by omega))
    (near_slack S.toSmall (orderL I) y z)

theorem col_gap (z : i < 2*Fintype.card (B I)) :
    4*cut r (footL I S) (footR I T) <
      depth (footL I S) (footR I T) (SaddleKin.point ((build I S T).right i)) := by
  let N := Fintype.card (B I)
  let C := rightChain (K:=I) T
  let y := cutSpine S.toSmall
  let f := fractions (orderR I) (fun j => flip (clipR I T j)) (flip y) y.l
  have k : i/2 < N := by unfold N; omega
  change _ < depth _ _ (right (old C .right r (footL I S)) f (scaled (I:=I) S T y) N i)
  rw [right,ite_eq_left (by unfold N; omega),line,mark,old_at _ _ _ _ k.le,old_at _ _ _ _ k]
  exact wide (binding I S T) (right_pin I S T k.le) (right_pin I S T k)
    ((chosen_right I T).low _ (by omega)) ((chosen_right I T).high _ (by omega)).le

#print axioms row_gap
#print axioms col_gap
end Axis
end Layout
end TriangleTree.Book.Clear.Order
