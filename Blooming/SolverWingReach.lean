import SolverWingStation

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Book.Attach
open FreeNet.Distributed.Twelve
open FanSample (longitudinal Fits)

namespace Station
variable {E : Type} [Fintype E] {n : ℕ} (s : Station E n)

theorem sight {u : ℝ} (v : |u| ≤ 5) :
    s.r^40 * |longitudinal s.r s.j u - s.tip.y| ≤ 3 := by
  have a : s.k ≤ n := by have := s.blade; have := s.endpoint; omega
  have eq : s.tip.y = -(1/s.r^40)*s.C.time s.k := by
    have h (x y : ℝ) (d : SaddleKin.Side) : (FanSample.expose d (lift d s.r x y)).y = y := by
      cases d <;> rfl
    exact h _ _ s.d
  have p := s.space.pos
  have d : s.r^40 * |s.tip.y| ≤ 1001/1000 := by
    rw [eq,abs_mul,abs_neg,abs_of_pos (show 0 < 1/s.r^40 by positivity),
      abs_of_nonneg (zero_le_one.trans (times s.C a).1),← mul_assoc,
      mul_one_div_cancel (pow_ne_zero 40 p.ne'),one_mul]
    exact (times s.C a).2
  have small : s.r^40 * |longitudinal s.r s.j u| ≤ 1 := by
    unfold longitudinal
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg p.le 40)).trans
    have j : |FanSample.center s.j| ≤ 1/s.r := s.index
    rw [abs_mul,abs_of_nonneg (pow_nonneg p.le _)]
    have c := add_le_add j (mul_le_mul_of_nonneg_left v (pow_nonneg p.le 24))
    apply (mul_le_mul_of_nonneg_left c (pow_nonneg p.le 40)).trans
    rw [show s.r^40*(1/s.r+s.r^24*5)=s.r^39+5*s.r^64 by field_simp]
    linarith only [s.space.drop 39 0,s.space.drop 64 0]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (pow_nonneg p.le 40)).trans
  linarith only [small,d]

#print axioms sight
end Station
end TriangleTree.Crossing
