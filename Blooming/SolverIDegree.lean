import SolverDegree

namespace FiniteDrawing.FiniteZero

inductive IDegree {ι : Type} : ℕ → ℕ → ((ι → ℝ) → ℝ) → Prop
  | const (a : ℤ) : IDegree 0 a.natAbs (fun _ => (a : ℝ))
  | coord (i : ι) : IDegree 1 1 (fun x => x i)
  | add {n h k : ℕ} {f g : (ι → ℝ) → ℝ} :
      IDegree n h f → IDegree n k g → IDegree n (h+k) (fun x => f x + g x)
  | mul {n m h k : ℕ} {f g : (ι → ℝ) → ℝ} :
      IDegree n h f → IDegree m k g → IDegree (n+m) (h*k) (fun x => f x * g x)
  | raise {n m h k : ℕ} {f : (ι → ℝ) → ℝ} :
      IDegree n h f → n ≤ m → h ≤ k → IDegree m k f

theorem IDegree.real {ι : Type} {n h : ℕ} {f : (ι → ℝ) → ℝ} (a : IDegree n h f) :
    Degree n f := by
  induction a with
  | const => exact .const _
  | coord => exact .coord _
  | add _ _ u v => exact u.add v
  | mul _ _ u v => exact u.mul v
  | raise _ e _ u => exact u.raise e

def Rep {X Y : Type} [Fintype Y] (g : Y → X → ℝ) (H : ℕ) (v : X → ℝ) :=
  ∃ c : Y → ℤ, (∀ y, (c y).natAbs ≤ H) ∧ ∀ x, v x = ∑ y, (c y : ℝ) * g y x

#print axioms IDegree.real
end FiniteDrawing.FiniteZero
