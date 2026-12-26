import SolverWingGaugeRead
import Orbit

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open scoped Classical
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

open Blade.Joint (ContinuousAtPoints)
open Book.Attach.Backbone (direction moment)
open SaddleKin (coords)
variable {s t : U} {E G : U → Placement} {p : Data I}

variable {l h : ℝ} {L : LeftWing (I:=I) S G s p} {R : RightWing (I:=I) T E s p}
  {M : Center I S T E G s l h}

namespace Gauge
variable (a : Gauge L R M)

def controls : Controls U I S T :=
  ⟨a.left.turn,a.right.turn,a.left.support,a.right.support,a.center⟩

theorem left_start (c : ClosedBox p) (i : A I) :
    0 ≤ (a.controls.rows i).side s ∧ (a.controls.rows i).signal r s = FreeNet.readL p i :=
  a.left.root S.toSmall i (row_short S i) (pair_bounds (r:=p) c.1 c.2.1 c.2.2 i .g).1

theorem right_start (c : ClosedBox p) (j : B I) :
    0 ≤ (a.controls.cols j).side s ∧ (a.controls.cols j).signal r s = FreeNet.readR p j :=
  a.right.root T.toSmall j (col_short T j) (pair_bounds (r:=p) c.1 c.2.1 c.2.2 .s j).2

theorem initial (c : ClosedBox p) : a.controls.state s = p := by
  have l : (fun i => (a.controls.rows i).signal r s) = FreeNet.readL p :=
    funext fun i => (a.left_start c i).2
  have q : (fun j => (a.controls.cols j).signal r s) = FreeNet.readR p :=
    funext fun i => (a.right_start c i).2
  rw [Controls.state,l,q,unpack_signal]

theorem start_sides (c : ClosedBox p) : ∀ j, 0 ≤ a.controls.side j s := by
  rintro ((i|j)|(i|j))
  · exact (a.left_start c i).1
  · exact (a.right_start c j).1
  · exact (a.left.stationary i).1
  exact (a.right.stationary j).1

theorem start_side : 0 ≤ a.controls.center.side s := by
  change 0 ≤ a.center.side s
  rw [Spun.side,a.init,(binding I S T).unit,one_mul]
  exact M.near

theorem start_box :
    Book.Machine.box (a.controls.left.input s) (a.controls.right.input s) (a.controls.opening s) := by
  have e : a.controls.opening s = moment (footL I S) (footR I T)*M.start.1/unit r := by
    change moment _ _ * (a.center.spin s).1/unit r = _
    rw [a.init]
  rw [e]
  refine ⟨?_,?_,M.lower,M.upper⟩
  · intro i
    rw [show a.controls.left.input s i = 0 from (a.left.stationary i).2,abs_zero]
    exact zero_le_one
  intro j
  rw [show a.controls.right.input s j = 0 from (a.right.stationary j).2,abs_zero]
  exact zero_le_one

#print axioms start_box
#print axioms initial
end Gauge
end TriangleTree.Crossing
