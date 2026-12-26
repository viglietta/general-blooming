import SolverFanGapThree
import SolverFanBallPosition

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Quilt
open FanSample.Deck (LinearTest constrained nonneg negative)
variable {α β : Type} {p : α → Point} {s t : Set α} {x y : Point}

open Casing (depth endpoint)
open Block (corner corner_on off_edge at_end)

abbrev Pin (n : ℕ) := Bool × Fin (n+1)

variable {n : ℕ} {μ : ℝ} (M : Profile n μ)
def point (w : Pin n) := corner M (depth w.1) w.2

def level (b : Bool) (P : Point) := if b then 1-P.2.2 else P.2.2
def slack (i : Fin (n+1)) (P : Point) := (M.K i).slack P.1 P.2.1 P.2.2

theorem between (b : Bool) : depth b ∈ UnitRange := by
  cases b <;> simp [depth,UnitRange]

theorem level_test (b : Bool) : LinearTest (level b) := by
  intro x y e u v
  change (if b then 1-(x*u.2.2+y*v.2.2) else x*u.2.2+y*v.2.2) = _
  cases b <;> simp [level]
  linarith only [e]

theorem slack_test (i : Fin (n+1)) : LinearTest (slack M i) := by
  intro x y e u v
  change (M.K i).slack (x*u.1+y*v.1) (x*u.2.1+y*v.2.1) (x*u.2.2+y*v.2.2) = _
  unfold slack Side.slack
  linear_combination -(M.K i).h*e

theorem satisfies (w : Pin n) : point M w ∈ cell M.K :=
  (corner_on M (between _) _).1

theorem level_ok (b : Bool) (w : Pin n) : 0 ≤ level b (point M w) := by
  change 0 ≤ if b then 1-depth w.1 else depth w.1
  split
  · exact sub_nonneg.mpr (between _).2
  exact (between _).1

theorem level_zero (b : Bool) (w : Pin n) : level b (point M w) = 0 ↔ w.1 = b := by
  change (if b then 1-depth w.1 else depth w.1) = 0 ↔ _
  cases w with
  | mk h i => cases b <;> cases h <;> simp [depth]

theorem slack_ok (i : Fin (n+1)) (w : Pin n) : 0 ≤ slack M i (point M w) :=
  (satisfies M w).2 i

theorem slack_zero (i : Fin (n+1)) (w : Pin n) :
    slack M i (point M w) = 0 ↔ w.2 = i ∨ w.2 = i+1 := by
  constructor
  · intro a
    by_contra! h
    exact (off_edge M (between w.1) _ _ h.1 h.2).ne' a
  rintro (h|h)
  · unfold point
    rw [h]
    exact (corner_on M (between _) _).2
  unfold point
  rw [h,at_end M (between _)]
  exact (M.A.edge_on M.F i (show (1:ℝ) ∈ UnitRange from ⟨zero_le_one,le_rfl⟩) (between _)).2

theorem sum_test {f g : Point → ℝ} (h : LinearTest f) (k : LinearTest g) :
    LinearTest (fun P => f P + g P) := by
  intro a b w p q
  simp only [h _ _ w,k _ _ w]
  ring

theorem exposed : Exposed (point M) := by
  rintro ⟨b,i⟩
  refine ⟨_,sum_test (level_test b) (sum_test (slack_test M i) (slack_test M (i-1))),
    fun w => add_nonneg (level_ok M b w) (add_nonneg (slack_ok M i w) (slack_ok M (i-1) w)),?_⟩
  intro w
  rw [add_eq_zero_iff_of_nonneg (level_ok M b w)
    (add_nonneg (slack_ok M i w) (slack_ok M (i-1) w)),
    add_eq_zero_iff_of_nonneg (slack_ok M i w) (slack_ok M (i-1) w),
    level_zero,slack_zero,slack_zero,sub_add_cancel]
  have e : i-1 ≠ i+1 := by simpa only [M.left,M.right] using M.A.distinct i
  rw [Prod.ext_iff]
  dsimp only
  grind

#print axioms exposed
end Quilt
end TriangleTree.Book.Jacket
