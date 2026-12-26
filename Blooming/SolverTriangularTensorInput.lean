import SolverTriangularMenu
import SolverTriangularAppend
import SolverRewriteSpace

namespace Bridge.Workspace.Triangular.Tensor
open Complexity FiniteDrawing.FiniteZero Rewrite

structure Input (k n E B R : ℕ) where
  e : ℕ → ℕ → ℕ
  Q : (Fin (k+1) → ℝ) → ℕ → ℝ
  T : ℕ → ℕ → ℕ → ℤ
  bound : ∀ l < R, ∀ j < n, e l j ≤ E
  degree : ∀ l, Degree B (fun z => Q z l)
  grid : ∀ H u l, Q (Grid.point Fin.val H u) l = (T H u l : ℝ)

variable {X : Type} {k n E B R : X → ℕ}

structure Input.Read (s : X → Word) (f : ∀ x, Input (k x) (n x) (E x) (B x) (R x)) : Prop where
  power : FastPowers s (fun x _ => (f x).e)
  right : Polar.WeightAccess s (fun x => (f x).T)

end Bridge.Workspace.Triangular.Tensor
