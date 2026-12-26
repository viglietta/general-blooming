import SolverSampleLayoutAxial
import SolverSampleLayoutBorder
import SolverSampleLayoutClip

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

open Output Axis
set_option maxRecDepth 4096

variable (I : SingleCut.Instance n) (S : Space r (Fintype.card (A I)))
    (T : Space r (Fintype.card (B I)))

def build : CutBook I :=
  drawing (I:=I) S T (cutSpine S.toSmall) (clipL I S) (clipR I T)

theorem scale_aux {a c q : V} (B : Backbone r a c) (P : reach r /4 ≤ depth a c q) :
    0 < bevelScale a c q (r^200) ∧ bevelScale a c q (r^200) < 1 := by
  have u := spare B
  have l := reach_pos B.pos
  have w := (show 0 < reach r/4 by positivity).trans_le P
  have v := mul_le_of_le_one_left (by positivity : 0 ≤ reach r/4)
    (show r^143 ≤ 1 by simpa using B.mono (by decide : 0 ≤ 143))
  change 0 < r^200 * depth a c c / depth a c q ∧ r^200 * depth a c c / depth a c q < 1
  exact ⟨div_pos u.1 w,(div_lt_one w).mpr (by linarith only [v,P,u.1,u.2])⟩

theorem scale_bounds :
    0 < scaled (I:=I) S T (cutSpine S.toSmall) ∧ scaled (I:=I) S T (cutSpine S.toSmall) < 1 :=
  scale_aux (q:=topR I T) (binding I S T) (right_pin I S T (Nat.zero_le _))

theorem realized (w : |δ| ≤ 3) :
    Closure (build I S T) S T w (cutSpine S.toSmall) :=
  closure S T _ _ _ w (chosen_left I S) (chosen_right I T) (scale_bounds I S T)

theorem row_bounds (i : A I) :
    ((build I S T).rows i).l ≤ r^142 ∧ 1-((build I S T).rows i).u ≤ r^142 ∧
    ((build I S T).rows i).u < 1 :=
  tiny_bounds S.toSmall (orderL I i).val

theorem col_bounds (j : B I) :
    ((build I S T).cols j).l ≤ r^142 ∧ 1-((build I S T).cols j).u ≤ r^142 ∧
    0 < ((build I S T).cols j).l :=
  clipR_bounds I T j

#print axioms realized
#print axioms row_bounds
#print axioms col_bounds
end Layout
end TriangleTree.Book.Clear.Order
