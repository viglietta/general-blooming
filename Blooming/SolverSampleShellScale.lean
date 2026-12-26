import SolverSampleShellRoute

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

def Proper (μ : ℝ) (b : Bool) (s : ℝ) :=
  μ^10*μ/3 < sign b * s ∧ |s| ≤ 3*μ^10/μ

theorem nominal (h : μ ∈ Set.Ioo (0:ℝ) (1/100)) (b : Bool) :
    Proper μ b (sign b * μ^10) := by
  have p := h.1
  have r := pow_pos p 10
  have e : |sign b| = 1 := by cases b <;> norm_num [sign]
  unfold Proper
  rw [← mul_assoc,sign_sq,one_mul,abs_mul,e,one_mul,abs_of_pos r,le_div_iff₀ p]
  have y := mul_lt_mul_of_pos_left h.2 r
  exact ⟨by linarith,by linarith⟩

theorem shaft (h : Aperture μ φ) (b : Bool) :
    |-sign b * offset μ φ| ≤ 3*μ^10/μ := by
  have e : |sign b| = 1 := by cases b <;> norm_num [sign]
  rw [abs_mul,abs_neg,e,one_mul,abs_of_nonneg h.range.1]
  have r : 0 < μ^10 := pow_pos h.small.1 _
  have w := (nominal h.small false).2
  rw [show sign false = 1 from rfl,one_mul,abs_of_pos r] at w
  exact h.upper.trans (le_trans (by
    linarith only [mul_lt_mul_of_pos_left h.small.2 r,r]) w)

theorem Proper.active {s : ℝ} (e : I.shift = s) (p : Proper μ b s) :
    μ^10*μ/3 < (wall b I).shift := by
  have z : I.shift = sign b * (sign b * s) := by rw [← mul_assoc,sign_sq,one_mul,e]
  rw [shifted z]
  exact p.1

namespace Polygon
variable {n : ℕ}

def around (i : Fin (n+1)) (f : Bool → ℝ) (s : ℝ) (j : Fin (n+1)) :=
  if j = adj i false then f false else if j = adj i true then f true else s

theorem around_eq (A : Polygon n) (i : Fin (n+1)) (f : Bool → ℝ) (s : ℝ) (g : Bool) :
    around i f s (adj i g) = f g := by
  cases g
  · simp [around]
  simp [around,adj,(A.separate i).symm]

theorem around_ne {i j : Fin (n+1)} {f : Bool → ℝ} {s : ℝ}
    (u : ∀ g, j ≠ adj i g) : around i f s j = s := by
  rw [around,ite_eq_right (u false),ite_eq_right (u true)]

theorem around_ok {f : Bool → ℝ} {s : ℝ}
    (a : ∀ g, Proper μ b (f g)) (p : Proper μ b s) (i j : Fin (n+1)) :
    Proper μ b (around i f s j) := by
  unfold around
  split
  · exact a _
  split
  · exact a _
  exact p

#print axioms shaft
#print axioms nominal
#print axioms around_ok
end Polygon
end TriangleTree.Book.Jacket
