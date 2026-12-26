import SolverSampleLayoutBridge
import SolverSampleLayoutPanel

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
variable {p q a b c : V} {x y z : ℝ} {i j k : ℕ} {v : ℕ → V}
open SaddleShell (mix3)

variable {hull : Set Pt} {o : V} {t : ℕ → ℝ}

theorem trim_in (p : coords a ∈ convexHull ℝ hull) (q : coords b ∈ convexHull ℝ hull)
    (i : 0 ≤ x) (j : x ≤ 1) : coords (trim a b x) ∈ convexHull ℝ hull :=
  convex_convexHull ℝ _ p q (sub_nonneg.mpr j) i (by ring)

theorem combine_in (p : coords o ∈ convexHull ℝ hull) (q : coords a ∈ convexHull ℝ hull)
    (r : coords b ∈ convexHull ℝ hull) (i : 0 ≤ x) (j : 0 ≤ z) (k : x+z < 1) :
    coords (combine o a b x z) ∈ convexHull ℝ hull := by
  have l : 0 < 1-x := by linarith
  have e : combine o a b x z = trim (trim a b (z/(1-x))) o x := by
    ext <;> simp only [combine,trim,SaddleKin.point,coords,mix3,SaddleKin.sm,SaddleKin.add] <;>
      field_simp <;> ring
  rw [e]
  exact trim_in (trim_in q r (div_nonneg j l.le) ((div_le_one l).mpr (by linarith))) p i
    (by linarith)

theorem bridge_in (p : coords o ∈ convexHull ℝ hull) (q : coords a ∈ convexHull ℝ hull)
    (r : coords b ∈ convexHull ℝ hull) (i : 0 < x) (j : x < 1) (f : Bool) :
    coords (bridge o a b x f) ∈ convexHull ℝ hull := by
  unfold bridge
  split <;> exact combine_in p q r (by norm_num) (by linarith) (by linarith)

theorem line_in (h : Original d n v) (s : Fractions n t)
    (p : ∀ j ≤ n+1, coords (v j) ∈ hull) (u : i ≤ 2*n+2) :
    coords (line v t i) ∈ convexHull ℝ hull := by
  have b : coords (v (i/2+1)) ∈ hull := by
    rcases (show i/2+1 ≤ n+2 by omega).eq_or_lt with e|e
    · rw [e,h.wrap]; exact p 0 (Nat.zero_le _)
    exact p _ (by omega)
  exact trim_in (subset_convexHull ℝ hull (p (i/2) (by omega))) (subset_convexHull ℝ hull b)
    (s.low i u) (s.high i u).le

theorem geometry (v : ℕ → V)
    (h : ∀ {i j k : ℕ}, i < j → j < k → k < 2*n+4 → det d (v i) (v j) (v k) < 0)
    (b : ∀ i < 2*n+4, coords (v i) ∈ convexHull ℝ hull) :
    Geometry (fun i => coords (v i)) d n hull := by
  refine ⟨?_,b⟩
  intro i j k e l r
  change det d (v i) (v j) (v k) < 0
  have a : i.val < j.val := by omega
  rcases (show k.val < i.val ∨ j.val < k.val by omega) with p|p
  · rw [cycle]
    exact h p a j.isLt
  exact h a p k.isLt

#print axioms geometry
#print axioms line_in
end Layout
end TriangleTree.Book.Clear.Order
