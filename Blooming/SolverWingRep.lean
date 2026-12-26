import SolverSampleLayoutFaces
import SolverFanClipLimits
import SolverBookShut

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Blade.Joint (Entry Corner)
open Blade.Joint.Error (Close)
open SaddleShell (Point Placement)
open SaddleKin (coords V Side)
open Book.Attach Balance.Zigzag
open Book.Clear Book.Clear.Order.Layout
open FanSample.Clip (Interval)
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing
open scoped Classical
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
namespace Strip
variable {ι : Type} {a b : ι → Face} {r : ℝ} {n : ℕ}
    {C : Balance.Chain n} {d : Side} {u : ℕ → Point}
    {F : Tile d n → Entry a}
variable {k : ℕ} {I : SingleCut.Instance k} {δ θ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {w : |δ| ≤ 3} {s : Interval} {l : A I → Interval} {t : B I → Interval}

theorem rim_bounds (I : SingleCut.Instance k) (S : Space r (Fintype.card (A I)))
    (T : Space r (Fintype.card (B I))) (lo : s.l ≤ r^142) (hi : 1-s.u ≤ r^142) :
    Close (coords (rim I S T s.l) - coords (footL I S)) (r^100) ∧
    Close (coords (rim I S T s.u) - coords (footR I T)) (r^100) := by
  have h : Close (coords (footL I S)) (Budget.radius r) := Budget.left_end (S:=S) (T:=T) le_rfl
  have j : Close (coords (footR I T)) (Budget.radius r) := Budget.right_end (S:=S) (T:=T) le_rfl
  have y : Close (coords (footL I S) - coords (footR I T)) (Budget.arm r) :=
    (h.sub j).widen (by rw [← two_mul]; exact Budget.arm_upper S.toSmall)
  have p := S.pos
  have z : r^142 * Budget.arm r = r^100 := by unfold Budget.arm; field_simp
  unfold rim
  rw [FanSample.Clip.trim_left,FanSample.Clip.trim_right]
  constructor
  · apply (y.reverse.scale s.l).widen
    rw [abs_of_nonneg s.low]
    exact (mul_le_mul_of_nonneg_right lo y.nonneg).trans z.le
  apply (y.scale (1-s.u)).widen
  rw [abs_of_nonneg (sub_nonneg.mpr s.high)]
  exact (mul_le_mul_of_nonneg_right hi y.nonneg).trans z.le

theorem rep_bounds {X : Type} (e : X ≃ Fin n)
    (bars : ∀ i, Close (u (2*(e i).val) - corners C d r (e i).val) (r^100))
    (last : Close (u (upper d n) - corners C d r n) (r^100)) :
    ∀ k ≤ n, Close (u (rep d n k) - corners C d r k) (r^100) := by
  intro k h
  rcases h.eq_or_lt with rfl|p
  · rw [Book.Clear.Order.Layout.last]
    exact last
  rw [rep,ite_eq_left p]
  obtain ⟨i,l⟩ := e.surjective ⟨k,p⟩
  simpa only [l] using bars i

#print axioms rim_bounds
#print axioms rep_bounds
end Strip
end TriangleTree.Crossing
