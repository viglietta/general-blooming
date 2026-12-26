import CannyProblem

namespace FiniteDrawing.Signs
open LeanCanny.ETR

def tests : Formula → List Term
  | .falsum => []
  | .eqZero p | .ltZero p => [p]
  | .not f => tests f
  | .and f g | .or f g => tests f ++ tests g

noncomputable def value {n : ℕ} (p : Term) (x : Fin n → ℝ) :=
  p.eval (Formula.extend x)

theorem continuous_value {n : ℕ} (p : Term) : Continuous (value (n:=n) p) := by
  induction p with
  | const z => exact continuous_const
  | var i =>
    by_cases h : i < n
    · unfold value
      simp only [Term.eval,Formula.extend,dite_eq_left h]
      exact continuous_apply _
    · unfold value
      simp only [Term.eval,Formula.extend,dite_eq_right h]
      exact continuous_const
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem arity_of_mem {p : Term} {f : Formula} (h : p ∈ tests f) : p.arity ≤ f.arity := by
  induction f with
  | falsum => simp [tests] at h
  | eqZero q | ltZero q =>
    have e : p = q := List.mem_singleton.mp h
    subst q
    exact le_rfl
  | not _ ih => exact ih h
  | and f g a b | or f g a b =>
    rcases List.mem_append.mp h with l|r
    · exact (a l).trans (Nat.le_max_left ..)
    · exact (b r).trans (Nat.le_max_right ..)

theorem test_congr {n : ℕ} (f : Formula) (x y : Fin n → ℝ)
    (h : ∀ p ∈ tests f, (value p x = 0 ↔ value p y = 0) ∧
      (value p x < 0 ↔ value p y < 0)) :
    f.Holds (Formula.extend x) ↔ f.Holds (Formula.extend y) := by
  induction f with
  | falsum => rfl
  | eqZero p => exact (h p (by simp [tests])).1
  | ltZero p => exact (h p (by simp [tests])).2
  | not _ a => exact not_congr (a h)
  | and _ _ a b =>
    exact and_congr (a fun p hp => h p (List.mem_append_left _ hp))
      (b fun p hp => h p (List.mem_append_right _ hp))
  | or _ _ a b =>
    exact or_congr (a fun p hp => h p (List.mem_append_left _ hp))
      (b fun p hp => h p (List.mem_append_right _ hp))

#print axioms continuous_value
#print axioms arity_of_mem
#print axioms test_congr
end FiniteDrawing.Signs
