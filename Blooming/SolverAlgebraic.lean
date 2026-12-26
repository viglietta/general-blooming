import SolverEliminate
import SolverIntegral
import SolverCanonical

namespace FiniteDrawing.FiniteZero.Reciprocal
open LeanCanny.ETR Signs Complexity SaddleShell

def orderBound (n : ℕ) (f : Formula) := (2*limit f+1)^(n+(tests f).length)

theorem order_bound (n : ℕ) (f : Formula) : orderBound n f ≤ 2^Signs.budget n f := by
  apply le_trans _ (component_bit_bound _ _)
  exact (Nat.pow_le_pow_left (show 2*limit f+1 ≤ 2*(2*limit f+4)+1 by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem integer_sample (n : ℕ) (f : Formula) (i : Index n f) :
    ∃ g : Fin (orderBound n f + 1) → ℤ, (∃ b, g b ≠ 0) ∧
      ∀ z ∈ sampleSet n f, (∑ b, (g b : ℝ) * (z i)^b.val) = 0 := by
  obtain ⟨g,ne,eq⟩ := sample_eliminant n f i
  obtain ⟨h,ne',same⟩ := integral_coefficients g ne
  exact ⟨h,ne',fun z hz => (same _).mp (eq z hz)⟩

theorem word_eliminants (r : ContactPolicy) (s : Bool) :
    ∃ p, PolynomialBound p ∧ ∀ x : Binary.File,
      let a := Compile.dataSpace r s x
      ∃ N ≤ 2^p (Binary.code x).length, ∀ i : Index a.dimension a.formula,
        ∃ g : Fin (N+1) → ℤ, (∃ b, g b ≠ 0) ∧
          ∀ z ∈ sampleSet a.dimension a.formula, (∑ b, (g b : ℝ) * (z i)^b.val) = 0 := by
  obtain ⟨p,hp,h⟩ := width_poly r s
  refine ⟨p,hp,fun x => ?_⟩
  let a := Compile.dataSpace r s x
  exact ⟨orderBound a.dimension a.formula,
    (order_bound _ _).trans (Nat.pow_le_pow_right (by decide) (h x)),integer_sample _ _⟩

#print axioms integer_sample
#print axioms word_eliminants
end FiniteDrawing.FiniteZero.Reciprocal
