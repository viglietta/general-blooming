import SolverSampleLayoutLeft
import SolverSampleLayoutRight
import SolverSampleLayoutInside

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
variable {x : ℝ} {i j k : ℕ} {v : ℕ → V}
open SaddleShell (mix3)

variable {t : ℕ → ℝ} {hull : Set Pt}
    (h : Original d n v) (s : Fractions n t)
    (p : ∀ j ≤ n+1, coords (v j) ∈ hull)

include h s p in
theorem left_geometry : Geometry (fun i => coords (left v t n i)) d n hull := by
  refine geometry _ (left_sorted h s) ?_
  intro i u
  unfold left
  split
  · exact line_in h s p (by omega)
  split
  · exact trim_in
      (trim_in (line_in h s p (by omega)) (line_in h s p (by omega)) (by norm_num) (by norm_num))
      (subset_convexHull ℝ hull (p n (Nat.le_succ _))) (by norm_num) (by norm_num)
  exact line_in h s p (by omega)

include h s p in
theorem right_geometry (l : 0 < x) (u : x < 1) :
    Geometry (fun i => coords (right v t x n i)) d n hull := by
  refine geometry _ (right_sorted h s l u) ?_
  intro i _
  unfold right
  split
  · exact line_in h s p (by omega)
  exact bridge_in (line_in h s p (Nat.le_succ _))
    (subset_convexHull ℝ hull (p _ le_rfl)) (subset_convexHull ℝ hull (p _ (Nat.zero_le _))) l u _

def old (C : Balance.Chain n) (d : Side) (r : ℝ) (p : V) (i : ℕ) :=
  if i = n+1 then p else if i = n+2 then vertex C d r 0 else vertex C d r i

variable (C : Balance.Chain n) (d : Side) (r : ℝ) (a : V)

theorem old_at (g : i ≤ n) : old C d r a i = vertex C d r i :=
  (ite_eq_right (by omega : i ≠ n+1)).trans (ite_eq_right (by omega : i ≠ n+2))
theorem old_end : old C d r a (n+1) = a := ite_eq_left rfl

theorem old_inside (i : ℕ) (e : i ≤ n+1) :
    coords (old C d r a i) ∈ insert (coords a) (stations C d r) := by
  rcases e.eq_or_lt with rfl|g
  · exact .inl (congrArg coords (old_end _ _ _ _))
  exact .inr ⟨i,by omega,congrArg coords (old_at C d r a (by omega : i ≤ n))⟩

theorem original (w : 0 < r) (e : beyond C d r a) : Original d n (old C d r a) := by
  refine ⟨long_chain C,?_,?_⟩
  · intro i j k p q u
    rw [old_at C d r a (by omega : i ≤ n),old_at C d r a (by omega : j ≤ n)]
    rcases u.eq_or_lt with rfl|g
    · rw [old_end]
      exact back C d w e p (by omega)
    rw [old_at C d r a (by omega)]
    exact turns C d w p q (by omega)
  rw [old_at C d r a (Nat.zero_le n)]
  simp [old]

#print axioms left_geometry
#print axioms right_geometry
#print axioms original
end Layout
end TriangleTree.Book.Clear.Order
