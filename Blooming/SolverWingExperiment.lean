import SolverWingWitness

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

variable {α : Type} {P : α → Face} {r Z ε u v F G x y : ℝ}

structure Experiment (P : α → Face) (r Z ε u v F G x y : ℝ) : Prop where
  positive : 0 < r
  zoom : 0 < Z
  low : 0 ≤ F
  high : 0 ≤ G
  capL : F ≤ 20000*r^44
  capR : G ≤ 20000*r^44
  read : ∀ l w : ℝ, |Z*l| ≤ 30000*r^44 → |Z*w| ≤ 30000*r^44 →
    Z*l - F + u = -Z*w + G + v →
    Witness P ε l w (r^44*x/Z) (r^44*y/Z)

namespace Experiment
variable (e : Experiment P r (r^44) ε 0 0 F G x y)
include e

theorem offsets (b : ℝ) (a : |b| ≤ 5) :
    Witness P ε (F/r^44+b) (G/r^44-b) x y := by
  have h := pow_pos e.positive 44
  have c := mul_le_mul_of_nonneg_left (abs_le.mp a).1 h.le
  have d := mul_le_mul_of_nonneg_left (abs_le.mp a).2 h.le
  have p : r^44*(F/r^44+b) = F+r^44*b := by rw [mul_add,mul_div_cancel₀ _ h.ne']
  have q : r^44*(G/r^44-b) = G-r^44*b := by rw [mul_sub,mul_div_cancel₀ _ h.ne']
  have l : |r^44*(F/r^44+b)| ≤ 30000*r^44 := by
    rw [p,abs_le]
    constructor <;> linarith only [e.low,e.capL,c,d,h]
  have k : |r^44*(G/r^44-b)| ≤ 30000*r^44 := by
    rw [q,abs_le]
    constructor <;> linarith only [e.high,e.capR,c,d,h]
  have t := e.read _ _ l k (by rw [neg_mul,p,q]; ring)
  rwa [mul_div_cancel_left₀ _ h.ne',mul_div_cancel_left₀ _ h.ne'] at t

theorem logic (b : 4*ε ≤ 1/128) (a : x ≤ -1/64) (c : y ≤ -1/64) :
    ∃ t : Trial P, LogicTest t := by
  have w := e.offsets 0 (by norm_num)
  rw [add_zero,sub_zero] at w
  exact w.logic b (div_nonneg e.low e.zoom.le) (div_nonneg e.high e.zoom.le) a c

theorem first {q a f : ℝ} (s : 4*ε ≤ 1) (hq : |q| ≤ 4) (ha : 1 ≤ a)
    (m : x ≤ 3) (n : y ≤ 3) (l : ∃ j, 0 ≤ j ∧ F/r^44 = gain q a j f) :
    ∃ t : Trial P, TerminalTest t f := by
  obtain ⟨j,jp,k⟩ := l
  have w := e.offsets (-5) (by norm_num)
  exact w.end_test s hq ha jp (div_nonneg e.high e.zoom.le) (by rw [k,sub_eq_add_neg])
    (by rw [sub_neg_eq_add]) m n

theorem second {q a f : ℝ} (s : 4*ε ≤ 1) (hq : |q| ≤ 4) (ha : 1 ≤ a)
    (m : x ≤ 3) (n : y ≤ 3) (l : ∃ j, 0 ≤ j ∧ G/r^44 = gain q a j f) :
    ∃ t : Trial P, TerminalTest t f := by
  obtain ⟨j,jp,k⟩ := l
  have w := e.offsets 5 (by norm_num)
  exact w.flip.end_test s hq ha jp (div_nonneg e.low e.zoom.le) (by rw [k]) rfl n m

#print axioms logic
#print axioms first
#print axioms second
end Experiment
end TriangleTree.Crossing
