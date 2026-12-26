import SolverSampleLayoutAxial
import SolverSampleLayoutClip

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

def cut (r : ℝ) (a c : V) := r^200 * depth a c c

theorem reserve (b : Backbone r a c) {q : V} {x : ℝ}
    (u : reach r/4 ≤ depth a c p) (v : 0 ≤ depth a c q)
    (i : 0 ≤ x) (j : x ≤ 1-r^143) :
    4*cut r a c < depth a c (trim p q x) := by
  rw [blend]
  refine lt_of_lt_of_le (spare b).2 ?_
  have w := reach_pos b.pos
  have g : r^143 ≤ 1-x := by linarith only [j]
  exact le_add_of_le_of_nonneg
    (mul_le_mul g u (by positivity) ((pow_pos b.pos _).le.trans g)) (mul_nonneg i v)

theorem wide (b : Backbone r a c) {q : V} {x : ℝ}
    (u : reach r/4 ≤ depth a c p) (v : reach r/4 ≤ depth a c q)
    (i : 0 ≤ x) (j : x ≤ 1) :
    4*cut r a c < depth a c (trim p q x) := by
  rw [blend]
  refine lt_of_lt_of_le (spare b).2 ?_
  have w := reach_pos b.pos
  have y := mul_le_of_le_one_left (by positivity : 0 ≤ reach r/4)
    (show r^143 ≤ 1 by simpa using b.mono (by decide : 0 ≤ 143))
  linarith only [y,mul_le_mul_of_nonneg_left u (sub_nonneg.mpr j),mul_le_mul_of_nonneg_left v i]

theorem ends (b : Backbone r a c) :
    depth a c (trim a c (r^200)) = cut r a c ∧
    cut r a c < depth a c (trim a c (1-r^200)) := by
  rw [blend,blend,at_foot]
  have w := (width b).1
  have h := (cutSpine b.toSmall).lt
  unfold cut
  refine ⟨by ring,?_⟩
  rw [mul_zero,zero_add]
  exact mul_lt_mul_of_pos_right h w

theorem lip (b : Backbone r a c) (u : 4*cut r a c < depth a c p) :
    cut r a c < depth a c (trim (trim p (trim a c (r^200)) (1/2)) a (1/4)) := by
  rw [blend,blend,at_foot,(ends b).1]
  have h : 0 < cut r a c := (spare b).1
  linarith only [h,u]

theorem tail (b : Backbone r a c) (u : reach r/4 ≤ depth a c p) :
    cut r a c < depth a c (trim c p (r^200)) := by
  rw [blend]
  have z : 0 ≤ depth a c p := (div_nonneg (reach_pos b.pos).le (by norm_num)).trans u
  have w := mul_lt_mul_of_pos_right (cutSpine b.toSmall).lt (width b).1
  exact lt_add_of_lt_of_nonneg w (mul_nonneg (pow_pos b.pos _).le z)

#print axioms reserve
#print axioms lip
#print axioms tail
end Axis
end Layout
end TriangleTree.Book.Clear.Order
