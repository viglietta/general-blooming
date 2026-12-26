import SolverWingPageSystem
import SolverFanJointHub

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

theorem row_nonzero (S : Space r (Fintype.card (A I))) (i : A I) :
    0 < sq (rowAxis S i) := by
  have pos (q a : ℝ) : 0 < sq (leftD q a) := by
    simp only [SaddleKin.sq,SaddleKin.dot,leftD]
    linarith only [sq_nonneg a,sq_nonneg (q*(1-a))]
  exact pos _ _

theorem column_nonzero (T : Space r (Fintype.card (B I))) (j : B I) :
    0 < sq (colAxis T j) := by
  have pos (q a : ℝ) : 0 < sq (rightD q a) := by
    simp only [SaddleKin.sq,SaddleKin.dot,rightD]
    linarith only [sq_nonneg a,sq_nonneg (q*(1-a))]
  exact pos _ _

abbrev LeftWing (S : Space r (Fintype.card (A I))) (G : U → Placement) (s : U) (p : Data I) :=
  PageSystem (leftChain (K:=I) S) .left r (orderL I)
    (rowAxis S) (rowOrigin S) G s (FreeNet.readL p)

abbrev RightWing (T : Space r (Fintype.card (B I))) (E : U → Placement) (s : U) (p : Data I) :=
  PageSystem (rightChain (K:=I) T) .right r (orderR I)
    (colAxis T) (colOrigin T) E s (FreeNet.readR p)

structure Center (I : SingleCut.Instance k)
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (E G : U → Placement) (s : U) (l h : ℝ) where
  start : Spin
  valid : Spin.valid (direction (footL I S) (footR I T)) start
  near : 0 ≤ 1-start.2
  lower : 0 ≤ moment (footL I S) (footR I T)*start.1/unit r
  upper : moment (footL I S) (footR I T)*start.1/unit r ≤ 1
  fixed : ContinuousAtPoints E
  swing : ContinuousAtPoints G
  order : l < h
  pinL : ∀ x, (E x).f (coords (rim I S T l)) = (G x).f (coords (rim I S T l))
  pinH : ∀ x, (E x).f (coords (rim I S T h)) = (G x).f (coords (rim I S T h))
  initial : ∀ q : V, (G s).f (coords q) = (E s).f (coords
    (turnAt (direction (footL I S) (footR I T)) start (footL I S) q))

variable {l h : ℝ}

structure Gauge (L : LeftWing (I:=I) S G s p) (R : RightWing (I:=I) T E s p)
    (M : Center I S T E G s l h) where
  left : L.Measured
  right : R.Measured
  center : Spun U (direction (footL I S) (footR I T))
  init : center.spin s = M.start
  action : ∀ x q, (G x).f (coords q) = (E x).f (coords (center.angle (footL I S) x q))

theorem measure [PreconnectedSpace U] (L : LeftWing (I:=I) S G s p)
    (R : RightWing (I:=I) T E s p) (M : Center I S T E G s l h) : Nonempty (Gauge L R M) := by
  obtain ⟨a⟩ := L.measure (row_nonzero S)
  obtain ⟨b⟩ := R.measure (column_nonzero T)
  obtain ⟨c,u,v⟩ := Blade.Joint.center I S T M.fixed M.swing M.order M.pinL M.pinH M.valid M.initial
  exact ⟨⟨a,b,c,u,v⟩⟩

#print axioms measure
end TriangleTree.Crossing
