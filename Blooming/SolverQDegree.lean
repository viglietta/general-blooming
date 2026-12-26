import SolverDegree

namespace FiniteDrawing.FiniteZero

inductive QDegree {ι : Type} : ℕ → ((ι → ℝ) → ℝ) → Prop
  | const (a : ℚ) : QDegree 0 (fun _ => (a : ℝ))
  | coord (i : ι) : QDegree 1 (fun x => x i)
  | add {n : ℕ} {f g : (ι → ℝ) → ℝ} :
      QDegree n f → QDegree n g → QDegree n (fun x => f x + g x)
  | mul {n m : ℕ} {f g : (ι → ℝ) → ℝ} :
      QDegree n f → QDegree m g → QDegree (n+m) (fun x => f x * g x)
  | raise {n m : ℕ} {f : (ι → ℝ) → ℝ} :
      QDegree n f → n ≤ m → QDegree m f

theorem QDegree.real {ι : Type} {n : ℕ} {f : (ι → ℝ) → ℝ} (h : QDegree n f) :
    Degree n f := by
  induction h with
  | const => exact .const _
  | coord => exact .coord _
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | raise _ h a => exact a.raise h

#print axioms QDegree.real
end FiniteDrawing.FiniteZero
