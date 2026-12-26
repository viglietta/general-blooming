import SolverWingCircle
import SolverWingFans

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Pattern Comparisons.Wing
open Book.Attach Balance.Zigzag
open SaddleShell (Placement)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} {I : SingleCut.Instance k} {r H : ℝ}
  {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}

open FanSample (rowTurns colTurns rowChart colChart bound rowSlot colSlot)
open SaddleKin (leftD rightD leftH rightH intercept)
open SaddleMount.DividerPose (Pivot Site)
open SaddleKin (V sq)
variable {U : Type} [TopologicalSpace U]

variable {n : ℕ}

def supportAxis (C : Balance.Chain n) (d : SaddleKin.Side) (r : ℝ) (j : Cut n) :=
  hingeTurn C d r 0 (fun _ => 0) (fun _ => 1) j

theorem support_one (C : Balance.Chain n) (d : SaddleKin.Side) (r : ℝ) (j : Cut n) :
    sq (supportAxis C d r j).d = 1 := drive_norm _ _ _ _ _ _

structure Hand (U : Type) [TopologicalSpace U] (C : Balance.Chain n) (d : SaddleKin.Side) (r : ℝ) where
  arm : (j : Cut n) → Spun U (supportAxis C d r j).d

namespace Hand
variable {C : Balance.Chain n} {d : SaddleKin.Side} (v : Hand U C d r)

def input (x : U) (j : Cut n) := (v.arm j).response (unit r) x
def facing (x : U) (j : Cut n) := (v.arm j).side x

theorem continuous (j : Cut n) : Continuous fun x => v.input x j :=
  (v.arm j).cont_response _

theorem continuous_side (j : Cut n) : Continuous fun x => v.facing x j :=
  (v.arm j).cont_side

variable {x : U}

theorem strict (a : SaddleMount.Pair.Small r) (j : Cut n) (b : |v.input x j| ≤ 1)
    (p : 0 ≤ v.facing x j) : 0 < v.facing x j :=
  (v.arm j).keep (by unfold unit; have := a.pos; positivity)
    (by unfold unit; linarith only [a.drop 45 0]) (support_one C d r j) b p

theorem angles (pr : 0 < r) (h : ∀ j, |v.input x j| ≤ 1)
    (f : ∀ j, 0 < v.facing x j) : Angles (unit r) (v.input x) (v.facing x) := by
  refine ⟨h,?_,fun j => (f j).le⟩
  intro j
  rw [input,(v.arm j).restore (show 0 < unit r by unfold unit; positivity)]
  exact (v.arm j).circle (support_one C d r j) x

theorem exact_turn (p : 0 < r) (x : U) (j : Cut n) (y : V) :
    (v.arm j).angle (supportAxis C d r j).o x y =
      (hingeTurn C d r (unit r) (v.input x) (v.facing x) j).move y := by
  rw [(v.arm j).pivot (support_one C d r j)]
  have h : ((v.arm j).spin x).1 = 2*unit r*v.input x j :=
    ((v.arm j).restore (show 0 < unit r by unfold unit; positivity) x).symm
  rw [h]
  cases d <;> rfl

#print axioms angles
#print axioms exact_turn
end Hand
end TriangleTree.Crossing
