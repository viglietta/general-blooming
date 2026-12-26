import SolverWingCapError

noncomputable section
namespace TriangleTree
open SaddleKin
set_option maxHeartbeats 450000

namespace Scale

open SaddleMount.DividerPose
open SaddleMount.Pair (abs_prod)

variable {r s : ℝ} {d v : V}

theorem quarter (a : SaddleMount.Pair.Small r) (q : |s| ≤ 4) :
    |U d (r^27*s/2)| ≤ 4*r^27 ∧ |SaddleKin.B d (r^27*s/2)| ≤ 4*r^27 := by
  let z := r^27*s/2
  have b : |z| ≤ 2*r^27 := by
    unfold z
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_prod (abs_of_pos (pow_pos a.pos 27)).le q]
  have c : 2*r^27 ≤ 1 := by linarith only [a.drop 27 0,pow_pos a.pos 27]
  have f : 1 ≤ 1+SaddleKin.sq d*z^2 := le_add_of_nonneg_right (mul_nonneg (sq_nn d) (sq_nonneg z))
  have e : 0 < 1+SaddleKin.sq d*z^2 := zero_lt_one.trans_le f
  have g (x : ℝ) (h : |x| ≤ 4*r^27) :
      |x/(1+SaddleKin.sq d*z^2)| ≤ 4*r^27 := by
    rw [abs_div,abs_of_pos e,div_le_iff₀ e]
    exact h.trans (le_mul_of_one_le_right ((abs_nonneg _).trans h) f)
  constructor
  · apply g
    have j := abs_prod (show |(2:ℝ)| ≤ 2 by norm_num) b
    change |2*z| ≤ _
    linarith only [j]
  apply g
  change |2*z^2| ≤ _
  have j := abs_prod b (b.trans c)
  rw [pow_two,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [j]

theorem correction {H : ℝ} (a : SaddleMount.Pair.Small r)
    (q : |s| ≤ 4) (h : Capped (H*r^27) v) (p : UnitBox d) (o x : V) :
    Capped ((24*H)*r^54)
      (SaddleKin.sub (turn d o (r^27*s/2) (SaddleKin.add x v))
        (SaddleKin.add (turn d o (r^27*s/2) x) v)) := by
  obtain ⟨u,t⟩ := quarter (d:=d) a q
  exact (h.perturb p u t o x).lift (le_of_eq (by ring))

#print axioms correction
end Scale
end TriangleTree
