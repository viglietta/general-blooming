import SolverWingStability

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

namespace Pair
variable {a b : Face} {δ ε : ℝ} {p : Pair}

def move (p : Pair) (a b : Face) := { p with a, b }

private theorem change_ratio {u v x y d : ℝ} (h : 0 < d)
    (b : 690*δ ≤ d*ε) (l : |u-x| ≤ 69*δ) (r : |v-y| ≤ 69*δ) :
    |(u-v)/d-(x-y)/d| ≤ ε/5 := by
  rw [← sub_div,abs_div,abs_of_pos h,div_le_iff₀ h,abs_le]
  constructor <;> linarith only [abs_le.mp l,abs_le.mp r,b]

structure Shift (p : Pair) (a b : Face) (δ ε : ℝ) : Prop where
  base : p.Precise ε
  small : ε ≤ 1/24
  across : 690*δ ≤ p.lateral*ε
  up : 690*δ ≤ p.vertical*ε
  tinyL : p.L.Tiny
  tinyR : p.R.Tiny
  left : NearFace δ p.a a
  right : NearFace δ p.b b

namespace Shift
variable (s : Shift p a b δ ε)
include s

theorem close {x : Vec} (h : ∀ i, |x i| ≤ 1) (i : Fin 4) :
    |p.residual x i - (p.move a b).residual x i| ≤ ε/5 := by
  have l := Sample.stable s.base.left s.tinyL s.left x h
  have r := Sample.stable s.base.right s.tinyR s.right x h
  have t : |p.target-p.target| ≤ 69*δ := by
    rw [sub_self,abs_zero]
    exact le_trans (abs_nonneg _) l.1
  fin_cases i
  · exact change_ratio p.width s.across l.2.1 r.2.1
  · exact change_ratio p.width s.across r.1 l.1
  · exact change_ratio p.depth s.up l.2.2 t
  exact change_ratio p.depth s.up t r.2.2

theorem precise : (p.move a b).Precise (6*ε/5) := by
  have z : Near (p.move a b).residual (6*ε/5) := by
    constructor
    · intro i
      have h := s.close (x:=0) (by simp) i
      exact abs_le.mpr ⟨by linarith only [abs_le.mp (s.base.near.origin i),abs_le.mp h],
        by linarith only [abs_le.mp (s.base.near.origin i),abs_le.mp h]⟩
    intro j i
    have u : ∀ k, |axis j k| ≤ 1 := by
      intro k
      unfold axis
      rw [Pi.single_apply]
      split <;> norm_num
    have h := s.close u i
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (s.base.near.basis j i),abs_le.mp h]
  exact ⟨z,by linarith only [s.small],s.base.left,s.base.right,s.base.tiltL,s.base.tiltR⟩

#print axioms precise
end Shift
end Pair
end TriangleTree.Crossing
