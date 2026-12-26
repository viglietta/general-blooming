import SolverSampleShellProfile

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

open Real

structure Aperture (μ φ : ℝ) : Prop where
  small : μ ∈ Set.Ioo (0:ℝ) (1/100)
  sine : μ ≤ sin φ
  back : -(19/100) ≤ cos φ

theorem blade (h : μ ∈ Set.Ioo (0:ℝ) (1/100))
    (x : φ ∈ Set.Icc (4*π/9) (5*π/9)) : Aperture μ φ :=
  ⟨h,by linarith only [h.2,(initial_section x).2.2],(initial_section x).1⟩

theorem spine (h : μ ∈ Set.Ioo (0:ℝ) (1/100))
    (p : 0 < φ) (q : φ ≤ π/2) (u : μ ≤ sin φ) : Aperture μ φ :=
  ⟨h,u,le_trans (by norm_num) (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],q⟩)⟩

def offset (μ φ : ℝ) := inset φ (thickness μ) (thickness μ)

namespace Aperture

theorem aligned (h : Aperture μ φ) :
    inLeaf φ (offset μ φ) (thickness μ) = (offset μ φ,thickness μ) := by
  have hs := (h.small.1.trans_le h.sine).ne'
  apply Prod.ext <;> simp only [inLeaf,offset,inset]
  · apply mul_right_cancel₀ hs
    rw [add_mul,mul_right_comm,div_mul_cancel₀ _ hs]
    linear_combination thickness μ * sin_sq_add_cos_sq φ
  · rw [div_mul_cancel₀ _ hs]
    ring

theorem lower (h : Aperture μ φ) : 4/5*thickness μ < offset μ φ := by
  have t : 0 < thickness μ := sq_pos_of_pos (pow_pos h.small.1 _)
  rw [offset,inset,lt_div_iff₀ (h.small.1.trans_le h.sine)]
  linarith only [mul_le_mul_of_nonneg_left h.back t.le,
    mul_le_mul_of_nonneg_left (sin_le_one φ) t.le,t]

theorem upper (h : Aperture μ φ) : offset μ φ ≤ μ^10*μ/20 := by
  have u := h.small.1
  have s := pow_pos u 10
  have t : 0 < thickness μ := sq_pos_of_pos s
  have k : 40*μ^10 ≤ μ^2 := by
    have z : μ^3 ≤ μ^2 := pow_le_pow_of_le_one u.le (by linarith [h.small.2]) (by decide)
    linarith only [z,s,(scale_separation h.small).1]
  rw [offset,inset,div_le_iff₀ (u.trans_le h.sine)]
  have l : 40 * thickness μ ≤ μ^10 * μ^2 := by
    unfold thickness
    linarith only [mul_le_mul_of_nonneg_left k s.le]
  linarith only [l,mul_le_mul_of_nonneg_left (cos_le_one φ) t.le,
    mul_le_mul_of_nonneg_left h.sine (mul_pos s u).le]

theorem range (h : Aperture μ φ) : offset μ φ ∈ Set.Icc 0 (μ^10*μ/20) :=
  ⟨(show 0 ≤ 4/5*thickness μ by unfold thickness; positivity).trans h.lower.le,h.upper⟩

theorem clearance (h : Aperture μ φ) {s : ℝ} (w : μ^10*μ/3 < s) :
    (thickness μ)^2 < s*offset μ φ := by
  refine (scale_clearance h.small w ⟨le_rfl,?_⟩ h.lower).1
  exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (by positivity))

end Aperture

#print axioms Aperture.aligned
#print axioms Aperture.range
#print axioms Aperture.clearance
end TriangleTree.Book.Jacket
