import SolverWingSelected
import SolverWingScreen
import SolverSpineScale
import SolverBookShut

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 160000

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

open Book.Machine
namespace Controls
variable (D : Controls U I S T) {x : U}

theorem lever_large : unit r < Backbone.moment (footL I S) (footR I T) := by
  have a : 1 ≤ Book.Attach.reach r := by
    unfold Book.Attach.reach
    have h := S.pos
    rw [le_div_iff₀ (by positivity)]
    linarith only [S.drop 40 0]
  exact lt_of_lt_of_le (show unit r < Book.Attach.reach r / 100 by
    unfold unit; linarith only [a,S.drop 45 0]) (binding I S T).large

theorem cont_opening : Continuous D.opening :=
  (continuous_const.mul D.center.cont.fst).div_const _

theorem strict_scaled {d : V} (v : Spun U d) (one : sq d = 1)
    {m σ : ℝ} (pos : 0 < σ) (large : σ < m)
    (l : 0 ≤ m * (v.spin x).1 / σ) (u : m * (v.spin x).1 / σ ≤ 1)
    (a : 0 ≤ v.side x) : 0 < v.side x := by
  have e : (v.side x)^2 + (v.spin x).1^2 = 1 :=
    (add_comm _ _).trans (v.circle one x)
  rw [← div_mul_eq_mul_div] at l u
  exact Book.Spine.strict ((one_lt_div pos).mpr large) e l u a

theorem strict_center (x : U) (l : 0 ≤ D.opening x) (u : D.opening x ≤ 1)
    (a : 0 ≤ D.center.side x) : 0 < D.center.side x := by
  have h : 0 < unit r := by have := S.pos; unfold unit; positivity
  exact strict_scaled D.center (binding I S T).unit h
    (lever_large (I:=I) (S:=S) (T:=T)) l u a

open SaddleKin (coords point)

def leftPage (x : U) (a : Face) : Face :=
  let g (p : SaddleShell.Point) := coords (D.center.angle (footL I S) x (point p))
  ⟨g a.apex,g a.lo,g a.hi⟩

theorem at_zero (x : U) (p : 0 < D.center.side x) (h : D.opening x = 0) (a : Face) :
    D.leftPage x a = a := by
  have v : Opening (footL I S) (footR I T) (unit r) 0 (D.center.side x) := by
    have e := D.center.circle (binding I S T).unit x
    rw [← D.open_sine,h] at e
    exact ⟨le_rfl,zero_le_one,e,p.le⟩
  have eq (q : V) : D.center.angle (footL I S) x q = q := by
    rw [D.center_turn,h]
    exact v.closed q
  simp only [leftPage,eq,coords,point]

theorem glue_branch {ι : Type} {F : U → ι → Face} {i j : ι} {s t : ℝ}
    (ne : i ≠ j) (lt : s < t) (z c : U → ℝ) (g : U → Face → Face)
    (cz : Continuous z) (cc : Continuous c)
    (strict : ∀ x, 0 ≤ z x → z x ≤ 1 → 0 ≤ c x → 0 < c x)
    (closed : ∀ x, 0 < c x → z x = 0 → ∀ a, g x a = a)
    (L : ∀ x, F x i = g x (coverL I S T s t))
    (R : ∀ x, F x j = coverR I S T s t) :
    Book.Branch F z c :=
  ⟨cz,cc,strict,fun y p h => shut_at_hub I S T (P:=F y) (i:=i) (j:=j)
    ne lt ((L y).trans (closed y p h _)) (R y)⟩

theorem branch {ι : Type} {F : U → ι → Face} {i j : ι} {s t : ℝ} (ne : i ≠ j) (lt : s < t)
    (L : ∀ x, F x i = D.leftPage x (coverL I S T s t))
    (R : ∀ x, F x j = coverR I S T s t) :
    Book.Branch F D.opening D.center.side := by
  exact glue_branch (I:=I) (S:=S) (T:=T) (F:=F) ne lt D.opening D.center.side D.leftPage
    (cont_opening D) (Spun.cont_side D.center) (strict_center D) (at_zero D) L R

#print axioms branch
end Controls
end TriangleTree.Crossing
