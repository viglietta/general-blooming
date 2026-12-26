import SolverSampleStrip
import SolverSampleSecant

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open SaddleMount
namespace Strip

variable {m : ℕ} (L : Strip m) (d : Side) {r : ℝ} (i : ℕ) (a : ℝ)
    (s : Pair.Small r) (ok : ∀ j, Fits (L.profile j)) {x y z : Index m}

include s ok

theorem estimate (h : x < y) :
    |secant d (L.node d r i a x) (L.node d r i a y) -
      middle r (L.station (cell x)) (L.station (cell y))| ≤ r^20/4 := by
  simp only [node]
  rcases successive h with ⟨c,f,g⟩ | c
  · have t (k : ℕ) : middle r k k = Book.Attach.tangent r k := by
      simp only [middle,center,Book.Attach.tangent]
      ring
    rw [c,f,g,t]
    simp only [atEnd,Bool.false_eq_true,ite_false,ite_true]
    rw [chord_secant d s (ok _)]
    exact near_tangent s (ok _) _
  · have b : 40*r^44 ≤ r^20/4 := by linarith only [s.drop 44 20,pow_pos s.pos 44]
    exact (near_middle d s (L.ordered c) (ok _) (ok _)
      ((ok _).endpoint (upper x)) ((ok _).endpoint (upper y))).trans b

theorem bend_gap (h : x < y) (k : y < z) :
    r^20/2 ≤ secant d (L.node d r i a y) (L.node d r i a z) -
      secant d (L.node d r i a x) (L.node d r i a y) := by
  have l := (abs_le.mp (L.estimate d i a s ok h)).2
  have u := (abs_le.mp (L.estimate d i a s ok k)).1
  have b := mul_le_mul_of_nonneg_left (center_gap (L.distant h k)) (pow_nonneg s.pos.le 20)
  unfold middle at l u
  linarith only [l,u,b]

theorem strict_bend (h : x < y) (k : y < z) :
    secant d (L.node d r i a x) (L.node d r i a y) <
      secant d (L.node d r i a y) (L.node d r i a z) :=
  sub_pos.mp ((div_pos (pow_pos s.pos 20) (by norm_num : (0:ℝ)<2)).trans_le
    (L.bend_gap d i a s ok h k))

#print axioms strict_bend
end Strip

end TriangleTree.FanSample
