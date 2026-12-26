import SolverFanLinkPage
import SolverFanShiftAxis
import SolverWingTrimmed

noncomputable section
namespace TriangleTree.Crossing.Strip
open Blade.Joint (Entry Link Mount NearJoint Walk universal)
open Budget
open SaddleKin (V Side coords)
open Book.Attach Balance.Zigzag
open Blade.Joint.Error (Close)
open FreeNet (Spin)
set_option maxHeartbeats 355000
variable {ι : Type} {a b : ι → Face} {r : ℝ} {n : ℕ}
    {C : Balance.Chain n} {d : Side} {A : Entry a}
    {X : Type} [DecidableEq X] {e : X ≃ Fin n}
    {axis origin : X → V} {input : X → ℝ} {first : X → Entry a}
open Blade.Joint (Shift)
namespace Trimmed
variable {g bar : Fin n → Entry a} (U : Trimmed b C d r g bar)
    {f k : ι → Face} (s : Shift a b f k r)

include U s in
theorem skew_step (small : SaddleMount.Pair.Small r) (j : Cut n)
    (w : Axis r (supportAxis C d r j).d (supportAxis C d r j).o
      (corners C d r (start j)) (corners C d r (stop j))) :
    NearJoint k ((g (before j)).adjust f) ((g (after j)).adjust f)
      (supportAxis C d r j).d (supportAxis C d r j).o (0,0) (window r) (toll r) := by
  obtain ⟨x,y,z⟩ := order j
  obtain ⟨⟨w₁,w₂⟩,w₃,w₄⟩ := diagonal j
  exact s.still small w
    (U.between (x.le.trans (y.le.trans z)) w₁ w₂) (U.between z w₃ w₄)
    ((U.levelStart _).trans (U.levelStart _).symm)

include U s in
theorem skew_bar (small : SaddleMount.Pair.Small r) (j : Fin n) {u v : V}
    (w : Axis r u v (corners C d r j.val) (corners C d r (j.val+1))) :
    NearJoint k ((g (station j)).adjust f) ((bar j).adjust f) u v (0,0) (window r) (toll r) :=
  s.still small w (U.bar_pin j (.inl rfl)) (U.bar_pin j (.inr rfl))
    ((U.levelStart _).trans (U.barStart _).symm)

def skew (small : SaddleMount.Pair.Small r) (hub : ∀ h, g (root h) = A)
    (long : ∀ j, Axis r (supportAxis C d r j).d (supportAxis C d r j).o
      (corners C d r (start j)) (corners C d r (stop j)))
    (mount : ∀ i, Axis r (axis i) (origin i) (corners C d r (e i).val)
      (corners C d r ((e i).val+1)))
    (fixed : ∀ i, NearJoint k ((bar (e i)).adjust f) ((first i).adjust f) (axis i) (origin i)
      (Spin.dial (axis i) (r^27/2) (input i)) (window r) (toll r)) :
    Page k C d r e axis origin (A.adjust f) input (fun i => (first i).adjust f) where
  levels i := (g i).adjust f
  initial h := congrArg (fun y : Entry a => y.adjust f) (hub h)
  supports := ⟨fun j => U.skew_step s small j (long j),fun j => (long j).origin⟩
  brackets i := (Mount.single (fixed i) (mount i).origin).prepend
    (U.skew_bar s small (e i) (mount i))
  few _ := by change 1 ≤ 8; decide

#print axioms skew
end Trimmed
end TriangleTree.Crossing.Strip
