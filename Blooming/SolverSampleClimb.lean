import SolverSampleSight

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open SaddleMount
open Pair (abs_prod)

variable {r u : ℝ} {x y : V} {n : ℕ}

def allowance (n : ℕ) := 20*((n:ℝ)+1)

theorem Sight.error (s : Pair.Small r) (p : Sight r u x)
    (a : |y.y - x.y| ≤ 2*((n:ℝ)+1)) (b : |y.z - x.z| ≤ 6*r^18) :
    |y.z-x.z - x.z/x.y*(y.y-x.y)| ≤ allowance n*r^10 := by
  have d := abs_prod p.climb a
  apply (abs_sub _ _).trans
  unfold allowance
  have g := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (pow_pos s.pos 10).le
  linarith only [d,b,g,s.mono (by decide : 10 ≤ 18),pow_pos s.pos 10]

theorem Sight.diff (s : Pair.Small r) (p : Sight r u x) (q : Sight r u y)
    (a : |y.y - x.y| ≤ 2*((n:ℝ)+1)) (b : |y.z - x.z| ≤ 6*r^18) :
    |y.z/y.y - x.z/x.y| ≤ allowance n*r^50 := by
  have l := p.positive
  have t := q.positive
  have g := s.pos
  have eq : y.z/y.y - x.z/x.y =
      r^40*(y.z-x.z - x.z/x.y*(y.y-x.y)) / (r^40*y.y) := by
    field_simp
    ring
  rw [eq,abs_div,abs_of_pos (zero_lt_one.trans_le q.front)]
  apply (div_le_self (abs_nonneg _) q.front).trans
  exact (abs_prod (abs_of_pos (pow_pos s.pos 40)).le (p.error s a b)).trans_eq (by ring)

#print axioms Sight.diff

end TriangleTree.FanSample
