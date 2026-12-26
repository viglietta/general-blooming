import Spin
import SolverWingTuning
import DividerPoseChain

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open FreeNet
open SaddleKin (V sq)
open SaddleMount.DividerPose (Pivot)
open SaddleShell (Placement)

structure Spun (U : Type) [TopologicalSpace U] (d : V) where
  spin : U → Spin
  cont : Continuous spin
  valid : ∀ x, Spin.valid d (spin x)

namespace Spun
variable {U : Type} [TopologicalSpace U] {d : V} (p : Spun U d) {r : ℝ}

def side (x : U) := 1-sq d*(p.spin x).2
def signal (r : ℝ) (x : U) := Spin.read d (r^27/2) (p.spin x)
def response (σ : ℝ) (x : U) := (p.spin x).1/(2*σ)
def angle (o : V) (x : U) : V → V := turnAt d (p.spin x) o

theorem cont_side : Continuous p.side :=
  continuous_const.sub (continuous_const.mul p.cont.snd)

theorem cont_signal (r : ℝ) : Continuous (p.signal r) :=
  (Spin.read_cont _ _).comp p.cont

theorem cont_response (σ : ℝ) : Continuous (p.response σ) := p.cont.fst.div_const _

theorem reconstruct {x : U} (openSide : 0 ≤ p.side x)
    (a : 0 < r) (o y : V) :
    p.angle o x y = SaddleKin.turn d o (r^27*p.signal r x/2) y := by
  have k : sq d*(p.spin x).2 ≤ 1 := sub_nonneg.mp openSide
  have eq := Spin.dial_read (p.valid x) (by positivity : 0 < r^27/2) k
  rw [show r^27*p.signal r x/2 = r^27/2*p.signal r x by ring]
  change turnAt d (p.spin x) o y = turnAt d (Spin.dial d (r^27/2) (p.signal r x)) o y
  rw [signal,eq]

theorem root_pos {x : U} (s : SaddleMount.Pair.Small r) (k : sq d ≤ 3)
    (v : |p.signal r x| ≤ 4) (a : 0 ≤ p.side x) : 0 < p.side x := by
  apply a.lt_of_ne
  intro h
  have b : sq d * (p.spin x).2 = 1 := (sub_eq_zero.mp h.symm).symm
  have q : 0 < r^27/2 := half_pos (pow_pos s.pos _)
  have t : r^27/2 ≤ 1/100 := by linarith only [s.drop 27 0]
  exact (Spin.boundary (p.valid x) q t k b).not_ge v

theorem circle (one : sq d = 1) (x : U) :
    (p.spin x).1^2 + (p.side x)^2 = 1 := by
  have w := p.valid x
  rw [Spin.valid,one] at w
  rw [side,one]
  linarith only [w]

theorem pivot (one : sq d = 1) (o y : V) (x : U) :
    p.angle o x y = (Pivot.mk d o (p.spin x).1 (p.side x)).move y := by
  simp only [Pivot.move,side,one,one_mul,sub_sub_cancel]
  rfl

theorem restore {σ : ℝ} (q : 0 < σ) (x : U) :
    2*σ*p.response σ x = (p.spin x).1 :=
  mul_div_cancel₀ _ (mul_pos (by norm_num : (0:ℝ)<2) q).ne'

theorem keep {σ : ℝ} (q : 0 < σ) (a : 2*σ < 1)
    (one : sq d = 1) {x : U} (v : |p.response σ x| ≤ 1) (l : 0 ≤ p.side x) :
    0 < p.side x := by
  have f : |(p.spin x).1| < 1 := by
    rw [← p.restore q x,abs_mul,abs_of_pos (mul_pos (by norm_num) q)]
    exact (mul_le_of_le_one_right (mul_pos (by norm_num) q).le v).trans_lt a
  apply l.lt_of_ne
  intro e
  have h := p.circle one x
  rw [← e] at h
  nlinarith only [abs_lt.mp f,h]

#print axioms reconstruct
#print axioms keep
end Spun
end TriangleTree.Crossing
