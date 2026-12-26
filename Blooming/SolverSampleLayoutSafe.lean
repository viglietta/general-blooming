import SolverSampleLayoutSamples
import SolverBookAxes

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

open SaddleShell (Placement mix3)

def zone (a c : V) (P : Placement) (e : ℝ) :=
  {x : Pt | e ≤ depth a c (SaddleKin.point (P.f x))}

theorem convex_zone (a c : V) (P : Placement) (e : ℝ) : Convex ℝ (zone a c P e) := by
  intro x u y v s t l h k
  have z : s = 1-t := by linarith only [k]
  rw [z]
  change e ≤ depth a c (SaddleKin.point (P.f (mix3 x y t)))
  rw [P.affine]
  change e ≤ depth a c (trim (SaddleKin.point (P.f x)) (SaddleKin.point (P.f y)) t)
  rw [blend,← z]
  change e ≤ depth a c (SaddleKin.point (P.f x)) at u
  change e ≤ depth a c (SaddleKin.point (P.f y)) at v
  linarith only [mul_le_mul_of_nonneg_left u l,mul_le_mul_of_nonneg_left v h,congrArg (· * e) k]

theorem moving {m : ℕ} {C : Chart m} (a c : V) (P : Placement) (e : ℝ)
    (h : C.contains p)
    (u : P.f (coords C.apex) = coords C.apex)
    (v : P.f (coords C.pivot) = coords C.pivot)
    (s : e ≤ depth a c C.apex) (t : e ≤ depth a c C.pivot)
    (z : ∀ i, e ≤ depth a c (SaddleKin.point (P.f (coords (C.sample i))))) :
    e ≤ depth a c (SaddleKin.point (P.f (coords p))) := by
  refine Chart.convex_mem h (convex_zone a c P e) ?_ ?_ z
  · change e ≤ depth a c (SaddleKin.point (P.f (coords C.apex)))
    rw [u]; exact s
  change e ≤ depth a c (SaddleKin.point (P.f (coords C.pivot)))
  rw [v]; exact t

set_option maxRecDepth 4096 in
theorem moving_bound (b : Backbone r a c) :
    4*(r^200 * depth a c c) ≤ reach r/4 := by
  have w := reach_pos b.pos
  exact (spare b).2.le.trans (mul_le_of_le_one_left (by positivity)
    (by simpa using b.mono (by decide : 0 ≤ 143)))

#print axioms moving
#print axioms moving_bound
end Axis
end Layout
end TriangleTree.Book.Clear.Order
