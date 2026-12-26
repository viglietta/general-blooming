import SolverBookBound
import SolverSamplePoint
import DividerPoseSafeOpen

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleMount
open SaddleKin (Side)
open FanSample (center)
variable {E : Type} [Fintype E] {n i : ℕ} {r : ℝ}
    (G : Incidence E n) (S : Space r n) (d : Side) (h : i < n)
    (t : ℝ) (lo : 1 ≤ t) (hi : t ≤ 501/500)

def bar : Rail r where
  s := d.base 1
  i := center i
  I := (G.track S (sign d)).line i
  A := (G.track S (sign d)).slope i / reach r
  u := t
  sign := sign d
  row := bounds S h
  intercept := small_line G S (sign d) h
  slope := small_rate G S (sign d) h
  lo := lo
  hi := hi

theorem bar_sound : Front.Sound d (bar G S d h t lo hi) := by
  have p := S.pos
  refine ⟨S.toSmall,?_,positive_line G S (sign d) h,?_,rfl,?_⟩
  · change 1 ≤ (i:ℝ)+1
    linarith only [Nat.cast_nonneg (α:=ℝ) i]
  · exact div_nonneg ((G.track S (sign d)).slope_bounds h).1
      (show 0 ≤ reach r by unfold reach; positivity)
  change interceptAt r (d.base 1) i =
    SaddleKin.intercept (center i) (tangent r i) (d.base (1/r^3)) (r^10)
  cases d <;> simp [interceptAt,Side.base,center,tangent]

#print axioms bar_sound
end TriangleTree.Book.Attach
