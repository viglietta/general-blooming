import SolverBookBound
import SolverSamplePoint

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open TriangleTree.Book.Attach
open FreeNet.Distributed.Twelve
open SaddleKin
variable {r x y : ℝ}

theorem far (s : SaddleMount.Pair.Small r)
    (low : -(6/r) ≤ x) (h : y ≤ -(1/r^40)) :
    3/4 ≤ r^30 * (-(1/r^3) + r^10*(x-y)) := by
  have p := s.pos
  have b := mul_le_mul_of_nonneg_left (sub_le_sub low h) (pow_nonneg p.le 40)
  rw [show r^40 * (-(6/r) - -(1/r^40)) = 1 - 6*r^39 by field_simp; ring] at b
  rw [show r^30 * (-(1/r^3) + r^10*(x-y)) = -r^27 + r^40 * (x-y) by field_simp]
  linarith only [b,s.drop 39 0,s.drop 27 0]

theorem height (d : Side) (s : SaddleMount.Pair.Small r)
    (low : -(6/r) ≤ x) (h : y ≤ -(1/r^40)) :
    3/4 ≤ r^30 * (FanSample.expose d (lift d r x y)).z := by
  have b := far s low h
  cases d
  · change 3/4 ≤ r^30 * (1/r^3 + r^10*(x-y))
    have p := s.pos
    linarith only [b,mul_nonneg (pow_nonneg p.le 30) (show 0 ≤ 1/r^3 by positivity)]
  change 3/4 ≤ r^30 * -(1/r^3 + r^10*(y-x))
  linarith only [b]

variable {n : ℕ} (C : Balance.Chain n) {i : ℕ}

theorem times (a : i ≤ n) : 1 ≤ C.time i ∧ C.time i ≤ 1001/1000 := by
  constructor
  · rcases Nat.eq_zero_or_pos i with h|h
    · rw [h,C.ends.1]
    exact C.ends.1.ge.trans (C.increasing h a).le
  rcases a.eq_or_lt with h|h
  · rw [h,C.ends.2.1]
  exact (C.increasing h le_rfl).le.trans C.ends.2.1.le

variable {E : Type} [Fintype E]
    (G : Incidence E n) (S : Space r n) {q : ℝ} (p : q*q = 1)

theorem place_low (a : i < n) {k : ℕ} (b : k = i ∨ k = i+1) :
    -(6/r) ≤ (G.track S p).place k := by
  let D := G.track S p
  have l : 0 < D.line i := positive_line G S p a
  have m : D.line i ≤ 2/r := (abs_le.mp (small_line G S p a)).2
  obtain ⟨u,v⟩ := D.slope_bounds a
  have t : 0 < D.line 0 := positive_line G S p (by omega : 0 < n)
  have g := mul_le_mul_of_nonneg_left (times D (i:=k) (by omega)).2 u
  have e : D.atTime i (D.time k) = D.place k := by
    rcases b with rfl | rfl
    · exact D.touches a.le
    exact D.meets a
  change -(6/r) ≤ D.place k
  rw [← e,Balance.Chain.atTime]
  rw [show 6/r=3*(2/r) by ring]
  linarith only [l,m,t,v,g]

#print axioms place_low
end TriangleTree.Crossing
