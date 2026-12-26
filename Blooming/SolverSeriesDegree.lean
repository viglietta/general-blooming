import SolverSeries

namespace Bridge.Workspace.Walk

def Small (n : ℕ) (f : Series) := ∀ j, n < j → f.coeff j = 0

variable {n m : ℕ} {f g : Series}

theorem Small.raise (hf : Small n f) (h : n ≤ m) : Small m f :=
  fun j hj => hf j (h.trans_lt hj)

theorem small_zero (n : ℕ) : Small n 0 := fun _ _ => rfl

theorem small_one (n : ℕ) : Small n 1 := by
  intro j hj
  rw [coeff_one,ite_eq_right (by omega)]

theorem Small.add (hf : Small n f) (hg : Small n g) : Small n (f + g) := by
  intro j hj
  simp [hf j hj,hg j hj]

theorem Small.sub (hf : Small n f) (hg : Small n g) : Small n (f - g) := by
  intro j hj
  simp [hf j hj,hg j hj]

theorem Small.step_mul (hf : Small n f) (a : ℤ) : Small (n+1) (step a * f) := by
  rintro (_ | j) hj
  · exact coeff_step_mul_zero a f
  · rw [coeff_step_mul_succ,hf j (by omega),mul_zero]

theorem Small.mul_step (hf : Small n f) (a : ℤ) : Small (n+1) (f * step a) := by
  rw [mul_comm]
  exact hf.step_mul a

theorem small_sum (S : Finset ℕ) (f : ℕ → Series) (h : ∀ i ∈ S, Small n (f i)) :
    Small n (∑ i ∈ S, f i) := by
  intro j hj
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi j hj

#print axioms Small.mul_step
#print axioms small_sum
end Bridge.Workspace.Walk
