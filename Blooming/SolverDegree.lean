import SolverFew
import Mathlib.LinearAlgebra.Dimension.Finite

namespace FiniteDrawing.FiniteZero

inductive Degree {ι : Type} : ℕ → ((ι → ℝ) → ℝ) → Prop
  | const (a : ℝ) : Degree 0 (fun _ => a)
  | coord (i : ι) : Degree 1 (fun x => x i)
  | add {n : ℕ} {f g : (ι → ℝ) → ℝ} :
      Degree n f → Degree n g → Degree n (fun x => f x + g x)
  | mul {n m : ℕ} {f g : (ι → ℝ) → ℝ} :
      Degree n f → Degree m g → Degree (n+m) (fun x => f x * g x)
  | raise {n m : ℕ} {f : (ι → ℝ) → ℝ} :
      Degree n f → n ≤ m → Degree m f

def PolynomialFn {ι : Type} (f : (ι → ℝ) → ℝ) := ∃ d, Degree d f
end FiniteDrawing.FiniteZero
