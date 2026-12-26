import SolverTriangularTensorDegree
import SolverTriangularLive
import SolverTriangularEquation

namespace Bridge.Workspace.Triangular.Tensor
open Finset FiniteDrawing.FiniteZero
open Rewrite (digits)
noncomputable section

theorem points_grid {k : ℕ} (t : Fin k → ℕ) :
    ∃ H u, points t = Grid.point Fin.val H u := by
  let v (j : ℕ) := if lt : j < k then t ⟨j,lt⟩ else 0
  let H := ∑ j ∈ range k, v j
  have bound : ∀ j < k, v j < H+1 := fun j hj =>
    Nat.lt_succ_of_le (single_le_sum (f:=v) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj))
  refine ⟨H,Radix.pack (H+1) k v,?_⟩
  funext i
  have eq := Radix.get_pack (H+1) k v (Nat.succ_pos _) bound i.val i.isLt
  simp only [Grid.point,points,digits,eq,v,dite_eq_left i.isLt]

structure Frame (k n m E B R : ℕ) where
  d : ℕ → ℕ
  e : Rows ℕ
  P : (Fin (k+1) → ℝ) → Rows ℝ
  Q : (Fin (k+1) → ℝ) → ℕ → ℝ
  S : ℕ → ℕ → Rows ℤ
  T : ℕ → ℕ → ℕ → ℤ
  cap : ∀ j < n, d j ≤ 2^m
  bound : ∀ l < R, ∀ j < n, e l j ≤ E
  left : ∀ j < n, RowDegree B (fun z => P z j)
  right : RowDegree B Q
  gridP : ∀ H u j l, P (Grid.point Fin.val H u) j l = (S H u j l : ℝ)
  gridQ : ∀ H u l, Q (Grid.point Fin.val H u) l = (T H u l : ℝ)

namespace Frame
variable {k n m E B R : ℕ} (f : Frame k n m E B R)

theorem integral_left (j : ℕ) : IntegralRow (fun z => f.P z j) := by
  intro t
  obtain ⟨H,u,h⟩ := points_grid t
  rw [h]
  exact ⟨f.S H u j,funext (f.gridP H u j)⟩

theorem integral_right : IntegralRow f.Q := by
  intro t
  obtain ⟨H,u,h⟩ := points_grid t
  rw [h]
  exact ⟨f.T H u,funext (f.gridQ H u)⟩

def coeff (l : ℕ) (v : Fin (k+1) → ℝ) :=
  char (m*n) (matrix n m E R f.d f.e (f.P v) (f.Q v)) l

def grid (l H u : ℕ) :=
  Walk.characteristic (m*n) (intMatrix n m E R f.d f.e (f.S H u) (f.T H u)) l

theorem coeff_grid (l H u : ℕ) :
    f.coeff l (Grid.point Fin.val H u) = (f.grid l H u : ℝ) := by
  have pl : f.P (Grid.point Fin.val H u) = fun j => castRow (f.S H u j) :=
    funext fun j => funext (f.gridP H u j)
  have qr : f.Q (Grid.point Fin.val H u) = castRow (f.T H u) := funext (f.gridQ H u)
  rw [coeff,pl,qr,matrix_cast,char_cast]
  rfl

theorem coeff_degree {l : ℕ} (hl : l ≤ 2^(m*n)) :
    Degree (2^(m*n)*cost n B E) (f.coeff l) :=
  ((matrix_degree f.left f.right f.bound f.d m).char_deg (m*n) l).raise
    (Nat.mul_le_mul_right _ hl)

#print axioms coeff_degree
#print axioms coeff_grid
end Frame
end
end Bridge.Workspace.Triangular.Tensor
