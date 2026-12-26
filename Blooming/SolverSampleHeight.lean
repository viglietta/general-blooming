import SolverAlgebraic
import SolverIGradient
import SolverHeight
import SolverBitHeight

namespace FiniteDrawing.FiniteZero.Reciprocal
open Signs LeanCanny.ETR Set
variable (n : ℕ) (f : Formula)

theorem integer_limits :
    rootLimits (2*limit f) (rightSide n f) ⊆ rootLimits (2*limit f) (negative n f) := by
  let c := ((2*limit f+2 : ℕ) : ℝ)
  have hc : 0 < c := Nat.cast_pos.mpr (by omega)
  let φ (p : ℝ × (Index n f → ℝ)) := (c * p.1,p.2)
  have cont : Continuous φ := (continuous_const.mul continuous_fst).prodMk continuous_snd
  have sub : MapsTo φ (roots (2*limit f) (rightSide n f)) (roots (2*limit f) (negative n f)) := by
    rintro ⟨ε,x⟩ h
    rw [root_equations] at h
    refine ⟨mul_pos hc h.1,fun i => ?_⟩
    change c * ε * (x i)^(2*limit f+1) = negative n f i x
    rw [mul_assoc]
    exact eq_neg_of_add_eq_zero_left (h.2 i)
  intro x h
  have a := sub.closure cont h
  simp only [φ,mul_zero] at a
  exact a

theorem sample_height (i : Index n f) :
    ∃ c : Fin (orderBound n f+1) → ℤ, (∃ b, c b ≠ 0) ∧
      (∀ b, (c b).natAbs ≤ 2^bitBound (orderBound n f) (2*f.toData.size)) ∧
      ∀ z ∈ sampleSet n f, (∑ b, (c b : ℝ) * (z i)^b.val) = 0 := by
  have cheap (j) : IDegree (2*limit f) (2^(2*f.toData.size)) (negative n f j) :=
    (negative_tight n f j).raise (by omega) le_rfl
  have card : Fintype.card (Index n f) = n + (tests f).length := by simp [Index]
  unfold orderBound
  rw [← card]
  obtain ⟨c,ne,bound,eq⟩ := height_eliminant cheap Nat.one_le_two_pow i
  exact ⟨c,ne,fun b => (bound b).trans (coeff_bits _ _),
    fun z hz => eq z (integer_limits n f hz.2)⟩

#print axioms integer_limits
#print axioms sample_height
end FiniteDrawing.FiniteZero.Reciprocal
