import SolverBookReleaseLift

noncomputable section
namespace TriangleTree.SmallTest
open scoped Classical
set_option maxHeartbeats 200000

open Book.Development

theorem angle_linear (A D B δ : ℝ) :
    angleFee A D B δ = δ * angleFee A D B 1 := by
  unfold angleFee axisFee normalFee
  ring

theorem shift_linear (A D B δ : ℝ) (n : ℕ) :
    Tolerance.cost A D B δ n = δ * Tolerance.cost A D B 1 n := by
  unfold Tolerance.cost price
  rw [angle_linear A D B δ]
  unfold axisFee
  ring

def release_rate (A D B M c g : ℝ) := 2/g*c + 2*(2/g)*M + 2*speedFee A D B 1 M

theorem speed_linear (A D B M c g δ : ℝ) :
    (1-δ*(2/g))*c - 2*(δ*(2/g))*M - 2*speedFee A D B δ M =
      c - δ * release_rate A D B M c g := by
  unfold release_rate speedFee
  ring

#print axioms angle_linear
#print axioms shift_linear
#print axioms speed_linear

end TriangleTree.SmallTest
