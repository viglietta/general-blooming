import SolverGradient

namespace FiniteDrawing.FiniteZero

theorem integral_coefficients {N : ℕ} (g : Fin (N+1) → ℚ) (ne : ∃ b, g b ≠ 0) :
    ∃ h : Fin (N+1) → ℤ, (∃ b, h b ≠ 0) ∧ ∀ x : ℝ,
      ((∑ b, (g b : ℝ) * x^b.val) = 0 ↔ (∑ b, (h b : ℝ) * x^b.val) = 0) := by
  let D := ∏ b, (g b).den
  have pos : 0 < D := Finset.prod_pos (fun b _ => (g b).den_pos)
  have nonzero : (D : ℝ) ≠ 0 := (Nat.cast_pos.mpr pos).ne'
  let h (b : Fin (N+1)) : ℤ := ((D / (g b).den : ℕ) : ℤ) * (g b).num
  have scale (b : Fin (N+1)) : (h b : ℝ) = (D : ℝ) * (g b : ℝ) := by
    have dv : (g b).den ∣ D := Finset.dvd_prod_of_mem (fun j => (g j).den) (Finset.mem_univ b)
    have nz : ((g b).den : ℝ) ≠ 0 := (Nat.cast_pos.mpr (g b).den_pos).ne'
    have eq : ((D / (g b).den : ℕ) : ℝ) * ((g b).den : ℝ) = D := by
      exact_mod_cast Nat.div_mul_cancel dv
    unfold h
    rw [Int.cast_mul,Int.cast_natCast,Rat.cast_def,← eq,mul_assoc,mul_div_cancel₀ _ nz]
  refine ⟨h,?_,fun x => ?_⟩
  · obtain ⟨b,hb⟩ := ne
    refine ⟨b,fun z => ?_⟩
    have contra := mul_ne_zero nonzero (show (g b : ℝ) ≠ 0 by exact_mod_cast hb)
    exact contra ((scale b).symm.trans (by rw [z,Int.cast_zero]))
  · simp only [scale,mul_assoc,← Finset.mul_sum,mul_eq_zero,nonzero,false_or]

#print axioms integral_coefficients
end FiniteDrawing.FiniteZero
