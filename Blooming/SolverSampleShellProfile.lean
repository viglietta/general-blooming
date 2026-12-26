import ShellChart

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

structure Profile (n : ℕ) (μ : ℝ) where
  K : Fin (n+1) → Side
  F : Panel K μ
  A : Corners K μ
  left : ∀ i, A.left i = i - 1
  right : ∀ i, A.right i = i + 1
  E : Placement

def thickness (μ : ℝ) := (μ^10)^2

theorem Profile.positive {n : ℕ} (M : Profile n μ) : 0 < thickness μ :=
  sq_pos_of_pos (pow_pos M.F.small.1 _)

#print axioms Profile.positive
end TriangleTree.Book.Jacket
