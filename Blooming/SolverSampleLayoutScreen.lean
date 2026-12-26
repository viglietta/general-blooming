import SolverSampleLayoutLeftEnd

noncomputable section
namespace TriangleTree.Book.Clear.Order
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount Crossing FanSample Deck Attach Balance.Zigzag
open scoped Classical
set_option maxHeartbeats 145000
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

theorem right_bound (k : i < 2*Fintype.card (B I)+2) :
    margin I S T ≤ value I S T ((build I S T).right i) := by
  have h := realized I S T (δ:=0) (by norm_num)
  have q (j : ℕ) (p : j < 2*Fintype.card (B I)) :
      4*margin I S T < value I S T ((build I S T).right j) := by
    unfold margin value
    with_reducible exact col_gap I S T p
  with_reducible
    exact compare_right _ _ _ (positive I S T) q
      (higher I S T h.cols.own) (lower I S T h.cols.opp) k

theorem equal_at {b q : V} {t k : ℝ} {x : Pt}
    (u : depth a c b ≠ 0) (e : q = trim a c t)
    (m : k = t*depth a c c)
    (f : Bool) (g : Pt → ℝ) (s : ∀ y, g (coords y) = depth a c y)
    (p : x = coords (bridge q a b (Output.bevelScale a c b t) f)) :
    g x = k/2 := by
  rw [p,s,e,m,bridge_depth u]

theorem equal :
    value I S T ((build I S T).right (2*Fintype.card (B I)+2)) = margin I S T /2 ∧
    value I S T ((build I S T).right (2*Fintype.card (B I)+3)) = margin I S T /2 := by
  have h := realized I S T (δ:=0) (by norm_num)
  have z : reach r/4 ≤ depth (footL I S) (footR I T) (topR I T) := right_pin I S T (Nat.zero_le _)
  have u := (div_pos (reach_pos S.pos) (by norm_num : (0:ℝ)<4)).trans_le z
  have m : margin I S T = (cutSpine S.toSmall).l * depth (footL I S) (footR I T) (footR I T) :=
    rfl
  have e : rim I S T (cutSpine S.toSmall).l =
      trim (footL I S) (footR I T) (cutSpine S.toSmall).l := rfl
  with_reducible
    exact ⟨equal_at u.ne' e m false _ (value_coords I S T) h.inside,
      equal_at u.ne' e m true _ (value_coords I S T) h.outside⟩

#print axioms right_bound
#print axioms equal
end Axis
end Layout
end TriangleTree.Book.Clear.Order
