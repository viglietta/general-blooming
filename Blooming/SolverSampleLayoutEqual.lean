import SolverSampleLayoutAxis
import SolverBookOutputClosure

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

open Output (bevelScale)

theorem average (a c o p q : V) (x z : ℝ) :
    depth a c (combine o p q x z) =
      x * depth a c o + (1-x-z)*depth a c p + z*depth a c q := by
  simp only [depth,dot,sub,combine,SaddleKin.add,SaddleKin.sm]
  ring

theorem bridge_depth {b : V} (u : depth a c b ≠ 0) (t : ℝ) (f : Bool) :
    depth a c (bridge (trim a c t) a b (bevelScale a c b t) f) =
      (t*depth a c c)/2 := by
  have q : bevelScale a c b t * depth a c b = t*depth a c c :=
    div_mul_cancel₀ (t*depth a c c) u
  unfold bridge
  split <;> rw [average,blend,at_foot] <;> linarith only [q]

theorem same_projection {b : V} (u : depth a c b ≠ 0) (t : ℝ) :
    let e := bridge (trim a c t) a b (bevelScale a c b t) false
    let f := bridge (trim a c t) a b (bevelScale a c b t) true
    dot (sub a c) (sub e f) = 0 := by
  let e := bridge (trim a c t) a b (bevelScale a c b t) false
  let f := bridge (trim a c t) a b (bevelScale a c b t) true
  have h : depth a c e = depth a c f := (bridge_depth u t false).trans (bridge_depth u t true).symm
  change dot (sub a c) (sub e f) = 0
  simp only [depth,dot,sub] at h ⊢
  linarith only [h]

#print axioms bridge_depth
#print axioms same_projection
end Axis
end Layout
end TriangleTree.Book.Clear.Order
