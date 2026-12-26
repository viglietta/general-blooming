import SolverSampleShellCos

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Gauge
variable {R g x y : ℝ}

theorem cap (F : Panel L μ) (i : ι) : (wall b (L i)).shift ≤ 1 := by
  have y := abs_le.mp ((F.bounded i).trans (slope F.small))
  cases b
  · exact y.2
  exact neg_le.mp y.1

theorem lower (h : μ ∈ Set.Ioo (0:ℝ) (1/100))
    (a : μ^10*μ/3 < x) : thickness μ ≤ x := by
  linarith only [flat h,(thick h).1,a]

theorem basic (h : μ ∈ Set.Ioo (0:ℝ) (1/100)) (R : ℝ)
    (a : μ^10*μ/3 < (wall b I).shift) :
    2*force μ R ≤ baseRate b I (thickness μ) := by
  have v := thick h
  have f : (thickness μ)^2 ≤ thickness μ := by
    rw [sq]; exact mul_le_of_le_one_right v.1.le v.2
  exact le_min (by linarith only [lower h a,force_bound h R,f,v.1])
    (by linarith only [force_bound h R,f,v.1])

theorem mixed_bound (h : μ ∈ Set.Ioo (0:ℝ) (1/100)) (R : ℝ)
    (a : μ^10*μ/3 < I.shift) (b : H.shift < 0)
    (g : I.shift ≤ 1) (r : -H.shift ≤ 1) :
    2*force μ R ≤ mixedRate I H (thickness μ) := by
  have v := thick h
  have d : thickness μ ≤ I.shift-H.shift := by linarith only [b,lower h a]
  rw [mixedRate,le_div_iff₀ (by linarith only [v.1,d])]
  have u : 4*thickness μ+2*(I.shift-H.shift) ≤ 8 := by linarith only [g,r,v.2]
  linarith only [mul_le_mul_of_nonneg_left u (force_pos h R).le,
    mul_le_mul_of_nonneg_left d v.1.le,force_pos h R,force_bound h R]

theorem both (h : μ ∈ Set.Ioo (0:ℝ) (1/100)) (R : ℝ) {z : ℝ}
    (a : μ^10*μ/3 < x) (b : 0 < y) (g : x ≤ 1) (r : y ≤ 1)
    (l : angle μ R ≤ 1-z) : 2*force μ R ≤ pairRate x y z (thickness μ) := by
  have v := thick h
  have p := lower h a
  have t := v.1.trans_le p
  have w : (thickness μ)^2/3 ≤ Jacket.rate x (thickness μ) := by
    rw [Jacket.rate,le_div_iff₀ (by have := v.1; positivity)]
    linarith only [mul_le_mul_of_nonneg_right
      (show 2*x+thickness μ ≤ 3 by linarith only [g,v.2]) (sq_nonneg (thickness μ))]
  have e := mul_le_mul p l (angle_pos h R).le t.le
  have j := mul_le_mul e w (by positivity) ((mul_pos t ((angle_pos h R).trans_le l)).le)
  rw [pairRate,le_div_iff₀ (by have := v.1; positivity)]
  have u : 2*(x+y+2*thickness μ) ≤ 8 := by linarith only [g,r,v.2]
  have d := mul_le_mul_of_nonneg_left u (force_pos h R).le
  have s := force_pos h R
  unfold force at d s ⊢
  linarith only [d,s,j]

#print axioms both
#print axioms mixed_bound
end Gauge
end TriangleTree.Book.Jacket
