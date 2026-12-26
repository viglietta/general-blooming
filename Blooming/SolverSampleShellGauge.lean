import SolverSampleShellDuel

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Gauge
variable {R g x y : ℝ}

def angle (μ R : ℝ) := μ^2 / (8*R^2 + μ^2)

def force (μ R : ℝ) := (thickness μ)^3 * angle μ R / 100

def arm (R g : ℝ) := g / (8*R + 2*g + 1)

def rate (μ R g : ℝ) := force μ R * arm R g

variable (h : μ ∈ Set.Ioo (0:ℝ) (1/100))

theorem radius_pos (r : 0 < R) (q : 0 < g) : 0 < arm R g := by
  unfold arm
  positivity

theorem arm_eq (r : 0 < R) (q : 0 < g) :
    arm R g * (8*R+2*g+1) = g := div_mul_cancel₀ _ (by positivity)

theorem arm_le (r : 0 < R) (q : 0 < g) : arm R g ≤ 1 ∧ arm R g ≤ g := by
  constructor
  · rw [arm,div_le_iff₀ (by positivity)]
    linarith only [r,q]
  exact div_le_self q.le (by linarith only [r,q])

include h

theorem thick : 0 < thickness μ ∧ thickness μ ≤ 1 := by
  have p := h.1
  refine ⟨sq_pos_of_pos (pow_pos p _),?_⟩
  exact pow_le_one₀ (pow_pos p _).le (pow_le_one₀ p.le (by linarith only [h.2]))

theorem slope : 3*μ^10/μ ≤ 1 :=
  (div_le_iff₀ h.1).mpr (by linarith only [(scale_separation h).2,h.1])

theorem flat : 10*thickness μ ≤ μ^10*μ/3 := by
  unfold thickness
  linarith only [mul_le_mul_of_nonneg_left (scale_separation h).2.le (pow_pos h.1 10).le,
    mul_pos (pow_pos h.1 10) h.1]

theorem angle_pos (R : ℝ) : 0 < angle μ R :=
  div_pos (sq_pos_of_pos h.1) (add_pos_of_nonneg_of_pos
    (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_pos_of_pos h.1))

theorem force_pos (R : ℝ) : 0 < force μ R :=
  div_pos (mul_pos (pow_pos (thick h).1 _) (angle_pos h R)) (by norm_num)

theorem force_bound (R : ℝ) : 100*force μ R ≤ (thickness μ)^2 := by
  have a : angle μ R ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_left
    (mul_nonneg (by norm_num) (sq_nonneg _))) (by positivity)
  have b := thick h
  unfold force
  linarith only [mul_le_of_le_one_right (pow_pos b.1 3).le a,
    pow_le_pow_of_le_one b.1.le b.2 (by decide : 2 ≤ 3)]

theorem tiny (R : ℝ) : force μ R ≤ 1/2 := by
  have b := thick h
  linarith only [force_bound h R,pow_le_one₀ b.1.le b.2 (n:=2)]

theorem positive (r : 0 < R) (q : 0 < g) : 0 < rate μ R g :=
  mul_pos (force_pos h R) (radius_pos r q)

#print axioms positive
#print axioms force_bound
end Gauge
end TriangleTree.Book.Jacket
