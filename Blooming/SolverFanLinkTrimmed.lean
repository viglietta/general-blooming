import SolverFanLinkPage
import SolverFanPlanExact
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

namespace Trimmed
variable {g bar : Fin n → Entry a} (U : Trimmed b C d r g bar)

def page (small : SaddleMount.Pair.Small r) (hub : ∀ h, g (root h) = A)
    (long : ∀ j, Axis r (supportAxis C d r j).d (supportAxis C d r j).o
      (corners C d r (start j)) (corners C d r (stop j)))
    (mount : ∀ i, Axis r (axis i) (origin i) (corners C d r (e i).val)
      (corners C d r ((e i).val+1)))
    (fixed : ∀ i, Blade.Joint.Bound b (bar (e i)) (first i) (axis i) (origin i)
      (Spin.dial (axis i) (r^27/2) (input i))) :
    Page b C d r e axis origin A input first where
  levels := g
  initial := hub
  supports := ⟨fun j => U.step small j (long j),fun j => (long j).origin⟩
  brackets i :=
    (Mount.single ((fixed i).toRoll (mount i).direction (pow_pos small.pos 55).le)
      (mount i).origin).prepend (U.bar_step small (e i) (mount i))
  few _ := by change 1 ≤ 8; decide

#print axioms page
end Trimmed
end TriangleTree.Crossing.Strip
