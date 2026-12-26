import SolverSampleLayoutScreen
import SolverSampleLayoutSafe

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

open Comparisons Comparisons.Wing
open FanSample.Clip (Interval)
variable {I : SingleCut.Instance n} {r δ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {w : |δ| ≤ 3} {s : Interval} {l : A I → Interval} {t : B I → Interval} {u : ℕ → Pt}

namespace Axis
open SaddleKin (dot sub Q)
variable {a c p : V} {i : ℕ}

set_option maxRecDepth 4096
set_option maxHeartbeats 146000

theorem endpoint_bound {x : Pt} {z : V} (e : x = coords z)
    (w : 4*cut r a c < depth a c (SaddleKin.point x)) : 4*cut r a c ≤ depth a c z :=
  w.le.trans_eq (congrArg (fun t => depth a c (SaddleKin.point t)) e)

theorem sample_bound {x : V} (b : Backbone r a c)
    (w : reach r/4 ≤ depth a c x) : 4*cut r a c ≤ depth a c x :=
  (moving_bound b).trans w

theorem over_cut {m : ℕ} (F : Chart m) (s : Interval) (z : cyclic F.side F.corners)
    (P : SaddleShell.Placement) (T : V → V) (e : ∀ q, P.f (coords q) = coords (T q))
    (b : Backbone r a c) (h : (Clip.blade F s z).contains p)
    (u : P.f (coords F.apex) = coords F.apex)
    (v : P.f (coords F.pivot) = coords F.pivot)
    (hl : 4*cut r a c ≤ depth a c (Clip.blade F s z).apex)
    (hr : 4*cut r a c ≤ depth a c (Clip.blade F s z).pivot)
    (w : ∀ j, reach r/4 ≤ depth a c (T (F.sample j))) :
    4*cut r a c ≤ depth a c (T p) := by
  have t (j : Fin (m+1)) :
      4*cut r a c ≤ depth a c (SaddleKin.point (P.f (coords (F.sample j)))) := by
    rw [e]
    exact sample_bound b (w j)
  have g := moving a c P (4*cut r a c) h (fixed_line u v s.l) (fixed_line u v s.u) hl hr t
  rw [e] at g
  exact g

variable (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (w : |δ| ≤ 3) (m : Separated r (leftChain (K:=I) S))

theorem twice_le {n : ℕ} {i : ℕ} (h : i < n) : 2*i < 2*n := by omega
theorem twice_lt {n : ℕ} {i : ℕ} (h : i < n) : 2*i+1 < 2*n := by omega

theorem from_row (k : A I) (a : PinsL S T w s l u)
    (v : ∀ i < 2*Fintype.card (A I), 4*cut r (footL I S) (footR I T) <
      depth (footL I S) (footR I T) (SaddleKin.point (u i))) :
    4*cut r (footL I S) (footR I T) ≤ depth (footL I S) (footR I T) (rowTrim S T w k (l k)).apex ∧
    4*cut r (footL I S) (footR I T) ≤ depth (footL I S) (footR I T) (rowTrim S T w k (l k)).pivot := by
  have b := (orderL I k).isLt
  with_reducible
    exact ⟨endpoint_bound (a.near k) (v _ (twice_le b)),endpoint_bound (a.far k) (v _ (twice_lt b))⟩

theorem from_col (k : B I) (a : PinsR S T w s t u)
    (v : ∀ i < 2*Fintype.card (B I), 4*cut r (footL I S) (footR I T) <
      depth (footL I S) (footR I T) (SaddleKin.point (u i))) :
    4*cut r (footL I S) (footR I T) ≤ depth (footL I S) (footR I T) (colTrim S T w k (t k)).apex ∧
    4*cut r (footL I S) (footR I T) ≤ depth (footL I S) (footR I T) (colTrim S T w k (t k)).pivot := by
  have b := (orderR I k).isLt
  with_reducible
    exact ⟨endpoint_bound (a.far k) (v _ (twice_lt b)),endpoint_bound (a.near k) (v _ (twice_le b))⟩

theorem row_pins (k : A I) (x : ℝ) :
    let P := press .left r (orderL I k).val (rowRate S k) x
    let C := rowChart S T w k
    P.f (coords C.apex) = coords C.apex ∧ P.f (coords C.pivot) = coords C.pivot := by
  have b := (orderL I k).isLt
  exact ⟨press_pin (rows I) S .left b (front_edge .left _) x,
    press_pin (rows I) S .left b (back_edge .left _) x⟩

theorem col_pins (k : B I) (x : ℝ) :
    let P := press .right r (orderR I k).val (colRate T k) x
    let C := colChart S T w k
    P.f (coords C.apex) = coords C.apex ∧ P.f (coords C.pivot) = coords C.pivot := by
  have b := (orderR I k).isLt
  exact ⟨press_pin (cols I) T .right b (front_edge .right _) x,
    press_pin (cols I) T .right b (back_edge .right _) x⟩

include m in
theorem row_at (k : A I) :
    let C := rowTrim S T w k ((build I S T).rows k)
    4*cut r (footL I S) (footR I T) ≤ depth (footL I S) (footR I T) C.apex ∧
    4*cut r (footL I S) (footR I T) ≤ depth (footL I S) (footR I T) C.pivot := by
  with_reducible exact from_row S T w k (realized I S T w).rows (fun _ => row_gap I S T m)

theorem col_at (k : B I) :
    let C := colTrim S T w k ((build I S T).cols k)
    4*cut r (footL I S) (footR I T) ≤ depth (footL I S) (footR I T) C.apex ∧
    4*cut r (footL I S) (footR I T) ≤ depth (footL I S) (footR I T) C.pivot := by
  with_reducible exact from_col S T w k (realized I S T w).cols (fun _ => col_gap I S T)

include m in
theorem left_blade (k : A I) (x : ℝ)
    (h : (rowTrim S T w k ((build I S T).rows k)).contains p) :
    4 * cut r (footL I S) (footR I T) ≤ depth (footL I S) (footR I T) (leftAt S k x p) := by
  exact over_cut (p:=p) (r:=r) (a:=footL I S) (c:=footR I T) (rowChart S T w k) ((build I S T).rows k) (rowCycle S T w k)
    (press .left r (orderL I k).val (rowRate S k) x) (leftAt S k x)
    (press_apply .left r (orderL I k).val (rowRate S k) x)
    (binding I S T) h (row_pins S T w k x).1 (row_pins S T w k x).2
    (row_at S T w m k).1 (row_at S T w m k).2
    (row_sample S T w k x)

theorem right_blade (k : B I) (x : ℝ)
    (h : (colTrim S T w k ((build I S T).cols k)).contains p) :
    4 * cut r (footL I S) (footR I T) ≤ depth (footL I S) (footR I T) (rightAt T k x p) := by
  exact over_cut (p:=p) (r:=r) (a:=footL I S) (c:=footR I T) (colChart S T w k) ((build I S T).cols k) (colCycle S T w k)
    (press .right r (orderR I k).val (colRate T k) x) (rightAt T k x)
    (press_apply .right r (orderR I k).val (colRate T k) x)
    (binding I S T) h (col_pins S T w k x).1 (col_pins S T w k x).2
    (col_at S T w k).1 (col_at S T w k).2
    (col_sample S T w k x)

#print axioms left_blade
#print axioms right_blade
end Axis
end Layout
end TriangleTree.Book.Clear.Order
