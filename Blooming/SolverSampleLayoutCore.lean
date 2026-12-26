import SolverSampleLayoutAxis
import SolverBookCone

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

def Central (r : ℝ) (a c p : V) :=
  |p.x| ≤ reach r/10 ∧ |p.y| ≤ reach r/10 ∧
    (|p.z-a.z| ≤ reach r/10 ∨ |p.z-c.z| ≤ reach r/10)

variable (b : Backbone r a c)
include b

theorem centralL (h : Cone .left a p) (g : |p.y| ≤ reach r/100) : Central r a c p := by
  have x := abs_le.mp h.width
  have z := abs_le.mp h.depth
  simp only [Side.X,Side.Y] at x z
  refine ⟨?_,?_,.inl ?_⟩ <;> rw [abs_le] <;> constructor <;>
    linarith only [x,z,abs_le.mp g,b.ay,abs_le.mp b.ax,reach_pos b.pos]

theorem centralR (h : Cone .right c p) (g : |p.x| ≤ reach r/100) : Central r a c p := by
  have y := abs_le.mp h.width
  have z := abs_le.mp h.depth
  simp only [Side.X,Side.Y] at y z
  refine ⟨?_,?_,.inr ?_⟩ <;> rw [abs_le] <;> constructor <;>
    linarith only [y,z,abs_le.mp g,b.bx,abs_le.mp b.bySide,reach_pos b.pos]

theorem centralZ (h : Central r a c p) : -(reach r)^2/5 ≤ (a.z-c.z)*(a.z-p.z) := by
  have m : |a.z-c.z| ≤ 2*reach r := by
    rw [abs_le]; constructor <;> linarith only [abs_le.mp b.az,abs_le.mp b.bz]
  rcases h.2.2 with u|u
  · linarith only [abs_le.mp (Pair.abs_prod m u)]
  linarith only [abs_le.mp (Pair.abs_prod m u),sq_nonneg (a.z-c.z)]

theorem central_gap (h : Central r a c p) : reach r/4 ≤ depth a c p := by
  have l := reach_pos b.pos
  have x : |a.x-c.x| ≤ 2*reach r := by
    rw [abs_le]; constructor <;> linarith only [b.bx,abs_le.mp b.ax,l]
  have y : |a.x-p.x| ≤ 11*reach r/100 := by
    rw [abs_le]; constructor <;> linarith only [abs_le.mp h.1,abs_le.mp b.ax]
  have u : 9*reach r/10 ≤ c.y-a.y := by linarith only [abs_le.mp b.bySide,b.ay,l]
  have v : 9*reach r/10 ≤ p.y-a.y := by linarith only [abs_le.mp h.2.1,b.ay,l]
  have t := mul_le_mul u v (by positivity) ((show 0 ≤ 9*reach r/10 by positivity).trans u)
  have w : 1 ≤ reach r := by obtain ⟨f,g,_⟩ := reach_large b.toSmall; linarith only [f,g,show 6/r = 6*(1/r) by ring]
  simp only [depth,dot,sub]
  linarith only [abs_le.mp (Pair.abs_prod x y),centralZ b h,t,mul_le_mul_of_nonneg_left w l.le,l]

omit b in
theorem center_limit (d : Side) (s : Pair.Small r)
    (m : |Junction.countAt d r p| ≤ r^8) : |d.Y p| ≤ reach r/100 := by
  rw [Junction.countAt,neg_mul,abs_neg,abs_mul,abs_of_pos (pow_pos s.pos 40)] at m
  apply le_of_mul_le_mul_left _ (pow_pos s.pos 40)
  have q : r^40 * (reach r/100) = 1/100 := by
    have := s.pos
    unfold Attach.reach
    field_simp
  rw [q]
  exact m.trans (by linarith only [s.drop 8 0])

#print axioms central_gap
#print axioms center_limit
end Axis
end Layout
end TriangleTree.Book.Clear.Order
