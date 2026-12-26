import SolverBookAngle

noncomputable section
namespace TriangleTree.Book.Clear
open SaddleKin Attach Backbone

def rationalSin (q : ℚ) := 2*q / (1+q^2)
def rationalCos (q : ℚ) := (1-q^2) / (1+q^2)

theorem rational_opening {r : ℝ} {a b : V} (h : Backbone r a b)
    {q : ℚ} (g : 0 < q) (m : (q:ℝ) ≤ span a b * r^140) :
    let t := (q:ℝ) / span a b
    0 < t ∧ t ≤ r^140 ∧
      Real.sin (startAngle a b t) = ↑(rationalSin q) ∧
      Real.cos (startAngle a b t) = ↑(rationalCos q) := by
  intro t
  have spanPos := h.positive
  have positive : 0 < t := div_pos (by exact_mod_cast g) spanPos
  have small : t ≤ r^140 := (div_le_iff₀ spanPos).mpr (by rwa [mul_comm])
  have u : SaddleKin.sq (sub b a) = span a b ^ 2 := (Real.sq_sqrt (sq_nn _)).symm
  have e : span a b ^ 2 * t^2 = (q:ℝ)^2 := by
    rw [← mul_pow,show span a b * t = q from mul_div_cancel₀ _ spanPos.ne']
  refine ⟨positive,small,?_,?_⟩
  · rw [(chart_ok h positive small).2.2.2, U,u,e,rationalSin]
    push_cast
    unfold t
    field_simp
  · rw [chart_cos h positive small,C,B,u,e,rationalCos]
    push_cast
    have k : 1 + (q:ℝ)^2 ≠ 0 := by positivity
    field_simp
    linarith only [e]

#print axioms rational_opening

theorem span_lower {r : ℝ} {a b : V} (h : Backbone r a b) : 1/2 ≤ span a b := by
  have large : 1 ≤ reach r := by
    unfold reach
    have z := h.pos
    rw [le_div_iff₀ (by positivity)]
    linarith only [h.drop 40 0]
  have base : (1:ℝ)/2 ≤ a.x - b.x := by
    linarith only [large, h.bx, abs_le.mp h.ax]
  refine base.trans ?_
  exact Real.le_sqrt_of_sq_le (by
    simp only [SaddleKin.sq,dot,sub]
    linarith only [sq_nonneg (b.y-a.y),sq_nonneg (b.z-a.z)])

set_option maxRecDepth 4096 in
theorem scaled_parameter {r : ℝ} {a b : V} (h : Backbone r a b) :
    0 < (r^140/2)/span a b ∧ (r^140/2)/span a b ≤ r^140 := by
  have p := h.pos
  refine ⟨div_pos (half_pos (pow_pos p 140)) h.positive, (div_le_iff₀ h.positive).mpr ?_⟩
  linarith only [mul_le_mul_of_nonneg_left (span_lower h) (pow_nonneg p.le 140)]

theorem rational_scale {c : ℚ} {a b : V} (h : Backbone (c:ℝ) a b) :
    let t := ((c:ℝ)^140/2)/span a b
    Real.sin (startAngle a b t) = ↑(rationalSin (c^140/2)) ∧
    Real.cos (startAngle a b t) = ↑(rationalCos (c^140/2)) := by
  have p : 0 < c := by exact_mod_cast h.pos
  have m : ((c^140/2:ℚ) : ℝ) ≤ span a b * c^140 := by
    push_cast
    rw [mul_comm]
    exact (div_le_iff₀ h.positive).mp (scaled_parameter h).2
  have t := (rational_opening h (by positivity) m).2.2
  push_cast at t ⊢
  exact t

#print axioms rational_scale
end TriangleTree.Book.Clear
